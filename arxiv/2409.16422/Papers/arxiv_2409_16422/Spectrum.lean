module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lucas Shoji, Kenta Suzuki, Leo Kozachkov,
   "Is All Learning (Natural) Gradient Descent?", arXiv:2409.16422 (v1),
   https://arxiv.org/abs/2409.16422. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianInverse
public import PaperLib.Analysis.Matrix.MetricEquivalence
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Papers.arxiv_2409_16422.ContinuousTime

import Mathlib.Topology.Algebra.Order.Field
import TauCeti.Analysis.InnerProductSpace.CourantFischer

/-!
# Spectral Theory and Global Optimality of Natural Gradient Metrics

This module formalizes the eigenvalue spectrum, global condition-number optimality, extremal
eigenvalue bounds, and orthogonal-angle asymptotics of positive-definite natural gradient metrics
from Section 2.1 and Appendix A of Shoji, Suzuki, and Kozachkov (*Is All Learning (Natural)
Gradient Descent?*, `arXiv:2409.16422v1`).

## Main declarations

- **Angle and parallelism helpers**: `cos_angle_pos_of_inner_pos`,
  `cos_angle_eq_one_iff_parallel`.
- **Spectrum of the one-parameter metric family**: `eigenvalues₀_gammaMetric_zero`,
  `eigenvalues₀_gammaMetric_last`, `eigenvalues₀_gammaMetric_middle`,
  `maxEigenvalue_gammaMetric`, `minEigenvalue_gammaMetric`,
  `maxEigenvalue_gammaMetric_fin_one`, `minEigenvalue_gammaMetric_fin_one`.
- **Optimal metric spectrum and condition number**: `maxEigenvalue_gammaMetric_one`,
  `minEigenvalue_gammaMetric_one`, `eigenvalues₀_gammaMetric_one_middle`,
  `maxEigenvalue_div_minEigenvalue_gammaMetric_one`, `condNum_gammaMetric_one`,
  `inv_condNum_gammaMetric_one_mem_Ioc`.
- **Quadratic-form uniqueness lemmas**: `eq_or_eq_neg_of_forall_isSymm_inner_eq`,
  `exists_smul_add_of_forall_isSymm_ker_inner_eq`.
- **Global condition-number optimality**: `le_condNum_of_posDef_toEuclideanLin_eq`,
  `condNum_gammaMetric_one_le`.
- **Extremal eigenvalue bounds, parallel attainment, and parameter limits**:
  `minEigenvalue_le_norm_div_mul_cos_angle`, `norm_div_mul_cos_angle_le_maxEigenvalue`,
  `minEigenvalue_lt_of_not_parallel`, `lt_maxEigenvalue_of_not_parallel`,
  `exists_posDef_minEigenvalue_eq_of_parallel`, `exists_posDef_maxEigenvalue_eq_of_parallel`,
  `forall_posDef_minEigenvalue_lt_iff_not_parallel`,
  `forall_posDef_maxEigenvalue_gt_iff_not_parallel`,
  `tendsto_minEigenvalue_gammaMetric_atTop`, `tendsto_maxEigenvalue_gammaMetric_nhdsWithin_zero`.
- **Orthogonal-angle metric asymptotics**:
  `tendsto_minEigenvalue_gammaMetric_zero_of_cos_tendsto_zero`,
  `tendsto_maxEigenvalue_gammaMetric_atTop_of_cos_tendsto_zero`,
  `tendsto_middle_eigenvalue_gammaMetric_atTop_of_cos_tendsto_zero`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.16422v1`), Section 2.1 and
Appendix A:
- Appendix A, Lemma 1 (Eq. (12)) and Section 2.1, Eq. (7): `eigenvalues₀_gammaMetric_zero`,
  `eigenvalues₀_gammaMetric_last`, `eigenvalues₀_gammaMetric_middle`,
  `maxEigenvalue_gammaMetric`, `minEigenvalue_gammaMetric`,
  `maxEigenvalue_gammaMetric_fin_one`, `minEigenvalue_gammaMetric_fin_one`.
- Section 2.1, Optimal Metrics (Eq. (8) and condition-number identity on line 226):
  `maxEigenvalue_gammaMetric_one`, `minEigenvalue_gammaMetric_one`,
  `eigenvalues₀_gammaMetric_one_middle`, `maxEigenvalue_div_minEigenvalue_gammaMetric_one`,
  `condNum_gammaMetric_one`, `inv_condNum_gammaMetric_one_mem_Ioc`.
- Appendix A, Lemmas 2 and 3 (lines 483–521): `eq_or_eq_neg_of_forall_isSymm_inner_eq`,
  `exists_smul_add_of_forall_isSymm_ker_inner_eq`.
- Appendix A, Proposition 1 (lines 523–544): `le_condNum_of_posDef_toEuclideanLin_eq`,
  `condNum_gammaMetric_one_le`.
- Section 2.1 (lines 227–232) and Appendix A, Propositions 2 and 3 (lines 548–581):
  `minEigenvalue_le_norm_div_mul_cos_angle`, `norm_div_mul_cos_angle_le_maxEigenvalue`,
  `minEigenvalue_lt_of_not_parallel`, `lt_maxEigenvalue_of_not_parallel`,
  `exists_posDef_minEigenvalue_eq_of_parallel`, `exists_posDef_maxEigenvalue_eq_of_parallel`,
  `forall_posDef_minEigenvalue_lt_iff_not_parallel`,
  `forall_posDef_maxEigenvalue_gt_iff_not_parallel`,
  `tendsto_minEigenvalue_gammaMetric_atTop`, `tendsto_maxEigenvalue_gammaMetric_nhdsWithin_zero`.
- Section 2.1, Metric Asymptotics (lines 248–252):
  `tendsto_minEigenvalue_gammaMetric_zero_of_cos_tendsto_zero`,
  `tendsto_maxEigenvalue_gammaMetric_atTop_of_cos_tendsto_zero`,
  `tendsto_middle_eigenvalue_gammaMetric_atTop_of_cos_tendsto_zero`.

## Formalization Notes

- Appendix A, Proposition 2 (lines 548–564) and the unnumbered Proposition (lines 565–581) of
  `arXiv:2409.16422v1` state the strict bounds $\lambda_{\min}(M) < (\|y\| / \|g\|) \cos\psi$ and
  $\lambda_{\max}(M) > \|y\| / (\|g\| \cos\psi)$ for every positive-definite matrix $M$ with
  $M g = y$ and $y^\top g > 0$, asserting in their proofs that $g$ and $y$ cannot be eigenvectors
  of $M$. When $y$ and $g$ are positively parallel ($y = c g$ with $c > 0$, so $\psi = 0$ and
  $\cos\psi = 1$), $g$ and $y$ can be eigenvectors of $M$, and equality is attained (for instance
  by `gammaMetric y g 2` for $\lambda_{\min}$ and `gammaMetric y g (1 / 2)` for $\lambda_{\max}$,
  or by the identity matrix when $y = g$). Here we prove the non-strict inequalities unconditionally
  and prove that strict inequalities hold for all positive-definite $M$ with $M g = y$ if and only
  if $y$ and $g$ are not parallel.
- In the proof of the unnumbered Proposition on line 575 of `arXiv:2409.16422v1`, the display
  $\lambda_{\max}(M) \le y^\top y / (y^\top M^{-1} y)$ has a reversed inequality sign; from the
  max-Rayleigh characterization $\lambda_{\max}(M) = \max_{v \ne 0} (v^\top v) / (v^\top M^{-1} v)$,
  evaluating at $v = y$ gives the lower bound $\lambda_{\max}(M) \ge y^\top y / (y^\top M^{-1} y)$.
-/

@[expose] public section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2409_16422

/-! ### 1. Angle and Parallelism Helpers -/

section AngleHelpers

private lemma left_ne_zero_of_inner_pos {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) : y ≠ 0 := by
  rintro rfl; simp at hyg

private lemma right_ne_zero_of_inner_pos {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) : g ≠ 0 := by
  rintro rfl; simp at hyg

/-- When `⟪y, g⟫ > 0`, the cosine of the unoriented angle between `y` and `g` lies in `(0, 1]`. -/
theorem cos_angle_pos_of_inner_pos {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) :
    0 < Real.cos (InnerProductGeometry.angle y g) ∧
      Real.cos (InnerProductGeometry.angle y g) ≤ 1 := by
  have hy := norm_pos_iff.mpr (left_ne_zero_of_inner_pos hyg)
  have hg := norm_pos_iff.mpr (right_ne_zero_of_inner_pos hyg)
  rw [InnerProductGeometry.cos_angle]
  exact ⟨div_pos hyg (mul_pos hy hg),
    by rw [← InnerProductGeometry.cos_angle]; exact Real.cos_le_one _⟩

/-- When `⟪y, g⟫ > 0`, `cos (angle y g) = 1` holds if and only if `y` and `g` are parallel. -/
theorem cos_angle_eq_one_iff_parallel {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) :
    Real.cos (InnerProductGeometry.angle y g) = 1 ↔ ∃ c : ℝ, y = c • g := by
  rw [InnerProductGeometry.cos_eq_one_iff_angle_eq_zero, InnerProductGeometry.angle_comm,
    InnerProductGeometry.angle_eq_zero_iff]
  refine ⟨fun ⟨_, r, _, hr⟩ ↦ ⟨r, hr⟩, fun ⟨c, hc⟩ ↦ ⟨right_ne_zero_of_inner_pos hyg, c, ?_, hc⟩⟩
  by_contra! hc_nonpos
  have hgg : 0 ≤ ⟪g, g⟫_ℝ := by rw [real_inner_self_eq_norm_sq]; positivity
  have hcg : ⟪y, g⟫_ℝ ≤ 0 := by
    rw [hc, inner_smul_left, RCLike.conj_to_real]
    exact mul_nonpos_of_nonpos_of_nonneg hc_nonpos hgg
  linarith

private lemma abs_sin_angle_lt_one_of_inner_pos {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) : |Real.sin (InnerProductGeometry.angle y g)| < 1 := by
  set ψ := InnerProductGeometry.angle y g
  have hcos := (cos_angle_pos_of_inner_pos hyg).1
  have hsq : |Real.sin ψ| ^ 2 < 1 ^ 2 := by
    rw [sq_abs]; have hpyth := Real.cos_sq_add_sin_sq ψ; nlinarith [sq_pos_of_pos hcos]
  exact lt_of_pow_lt_pow_left₀ 2 zero_le_one hsq

private lemma norm_div_mul_cos_angle_eq {D : ℕ} {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) :
    (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g) = ⟪y, g⟫_ℝ / ‖g‖ ^ 2 := by
  have hy : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr (left_ne_zero_of_inner_pos hyg)
  have hg : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr (right_ne_zero_of_inner_pos hyg)
  rw [InnerProductGeometry.cos_angle]; field_simp

end AngleHelpers

/-! ### 2. Spectrum of the One-Parameter Metric Family -/

section GammaMetricSpectrum

private lemma toEuclideanLin_one_apply {D : ℕ} (x : EuclideanSpace ℝ (Fin D)) :
    (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin x = x := by
  apply WithLp.ofLp_injective 2; simp

private lemma toEuclideanLin_gammaMetric_apply {D : ℕ} (y g : EuclideanSpace ℝ (Fin D))
    (γ : ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    (gammaMetric y g γ).toEuclideanLin v =
      (⟪y, g⟫_ℝ)⁻¹ • (⟪y, v⟫_ℝ • y) +
        (γ * (‖y‖ ^ 2 / ⟪y, g⟫_ℝ)) • (v - (‖g‖ ^ 2)⁻¹ • (⟪g, v⟫_ℝ • g)) := by
  rw [gammaMetric_eq, map_add, map_smul, map_smul, map_sub, map_smul, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
    toEuclideanLin_one_apply, toEuclideanLin_rankOneMatrix, toEuclideanLin_rankOneMatrix]

private lemma inner_comb_left {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : ℝ) (u v w : V) : ⟪a • u + b • v, w⟫_ℝ = a * ⟪u, w⟫_ℝ + b * ⟪v, w⟫_ℝ := by
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]

private lemma inner_comb_right {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (a b : ℝ) (u v w : V) : ⟪w, a • u + b • v⟫_ℝ = a * ⟪w, u⟫_ℝ + b * ⟪w, v⟫_ℝ := by
  rw [inner_add_right, inner_smul_right, inner_smul_right]

private lemma inner_comb_comb {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e₀ e₁ : V} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₀₁ : ⟪e₀, e₁⟫_ℝ = 0) (a₀ a₁ b₀ b₁ : ℝ) :
    ⟪a₀ • e₀ + a₁ • e₁, b₀ • e₀ + b₁ • e₁⟫_ℝ = a₀ * b₀ + a₁ * b₁ := by
  have h00 : ⟪e₀, e₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₀, one_pow]
  have h11 : ⟪e₁, e₁⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, he₁, one_pow]
  have h10 : ⟪e₁, e₀⟫_ℝ = 0 := by rw [real_inner_comm, he₀₁]
  rw [inner_comb_left, inner_comb_right, inner_comb_right, h00, h11, he₀₁, h10]; ring

private lemma norm_comb_eq_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {e₀ e₁ : V} (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₀₁ : ⟪e₀, e₁⟫_ℝ = 0)
    {a₀ a₁ : ℝ} (hsum : a₀ ^ 2 + a₁ ^ 2 = 1) : ‖a₀ • e₀ + a₁ • e₁‖ = 1 := by
  have hsq : ‖a₀ • e₀ + a₁ • e₁‖ ^ 2 = 1 ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_comb_comb he₀ he₁ he₀₁, ← sq, ← sq, hsum, one_pow]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

private lemma exists_orthonormalBasis_with_first {d : ℕ}
    {e₀ : EuclideanSpace ℝ (Fin (d + 2))} (he₀ : ‖e₀‖ = 1) :
    ∃ b : OrthonormalBasis (Fin (d + 2)) ℝ (EuclideanSpace ℝ (Fin (d + 2))), b 0 = e₀ := by
  have horth : Orthonormal ℝ (({(0 : Fin (d + 2))} : Set (Fin (d + 2))).domRestrict
      (fun _ : Fin (d + 2) ↦ e₀)) := by rw [orthonormal_subsingleton_iff]; intro _; exact he₀
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = Fintype.card (Fin (d + 2))) horth
  exact ⟨b, hb 0 (Set.mem_singleton 0)⟩

private lemma exists_orthonormalBasis_with_two {d : ℕ}
    {e₀ e₁ : EuclideanSpace ℝ (Fin (d + 2))}
    (he₀ : ‖e₀‖ = 1) (he₁ : ‖e₁‖ = 1) (he₀₁ : ⟪e₀, e₁⟫_ℝ = 0) :
    ∃ b : OrthonormalBasis (Fin (d + 2)) ℝ (EuclideanSpace ℝ (Fin (d + 2))),
      b 0 = e₀ ∧ b 1 = e₁ := by
  have h01 : (0 : Fin (d + 2)) ≠ 1 := fun h ↦ by
    have hv := congrArg Fin.val h; rw [Fin.val_zero, Fin.val_one] at hv; exact Nat.zero_ne_one hv
  let s : Set (Fin (d + 2)) := {0, 1}
  let v : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2)) := fun i ↦ if i = 0 then e₀ else e₁
  have hv : Orthonormal ℝ (s.domRestrict v) := by
    rw [orthonormal_iff_ite]; intro ⟨i, hi⟩ ⟨j, hj⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq]
    rcases (by simpa [s] using hi : i = 0 ∨ i = 1) with rfl | rfl <;>
      rcases (by simpa [s] using hj : j = 0 ∨ j = 1) with rfl | rfl
    · simp [v, he₀]
    · simp [v, h01, he₀₁]
    · simp only [v, h01.symm, ↓reduceIte]; rw [real_inner_comm]; exact he₀₁
    · simp [v, h01.symm, he₁]
  obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (by simp : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 2))) = Fintype.card (Fin (d + 2))) hv
  exact ⟨b, by simpa [v] using hb 0 (by simp [s]), by simpa [v, h01.symm] using hb 1 (by simp [s])⟩

private lemma eigenvalues₀_eq_of_fin_eigenbasis {d : ℕ} {M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℝ}
    (hM : M.IsHermitian)
    (w : OrthonormalBasis (Fin (d + 2)) ℝ (EuclideanSpace ℝ (Fin (d + 2))))
    {μ : Fin (d + 2) → ℝ} (hμ : Antitone μ)
    (hw : ∀ i : Fin (d + 2), M.toEuclideanLin (w i) = μ i • w i)
    (k : Fin (Fintype.card (Fin (d + 2)))) :
    hM.eigenvalues₀ k = μ (finCongr (Fintype.card_fin (d + 2)) k) := by
  let e : Fin (Fintype.card (Fin (d + 2))) ≃ Fin (d + 2) := finCongr (Fintype.card_fin (d + 2))
  let w' := w.reindex e.symm
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM) finrank_euclideanSpace w'
    (fun a b hab ↦ hμ (Fin.mk_le_mk.mpr hab))
    (fun i ↦ by
      have hwi : w' i = w (e i) := by simp [w']
      rw [hwi]; exact hw (e i))
  exact congrFun heq k

private lemma orthonormalBasis_cons_snoc {d : ℕ}
    {u₀ u₁ : EuclideanSpace ℝ (Fin (d + 2))} {f : Fin d → EuclideanSpace ℝ (Fin (d + 2))}
    (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (hu₀₁ : ⟪u₀, u₁⟫_ℝ = 0)
    (hf : Orthonormal ℝ f) (hfu₀ : ∀ i, ⟪u₀, f i⟫_ℝ = 0) (hfu₁ : ∀ i, ⟪u₁, f i⟫_ℝ = 0) :
    ∃ w : OrthonormalBasis (Fin (d + 2)) ℝ (EuclideanSpace ℝ (Fin (d + 2))),
      w 0 = u₀ ∧ w (Fin.last (d + 1)) = u₁ ∧ ∀ i : Fin d, w i.castSucc.succ = f i := by
  let tail_w : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 2)) := Fin.snoc f u₁
  have htail_orth : Orthonormal ℝ tail_w := by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [tail_w, hu₁]
    · simp only [tail_w, Fin.snoc_last, Fin.snoc_castSucc,
        ite_eq_right (Fin.castSucc_lt_last j').ne']; exact hfu₁ j'
    · simp only [tail_w, Fin.snoc_castSucc, Fin.snoc_last,
        ite_eq_right (Fin.castSucc_lt_last i').ne]; rw [real_inner_comm]; exact hfu₁ i'
    · simp only [tail_w, Fin.snoc_castSucc, Fin.castSucc_inj]; exact orthonormal_iff_ite.mp hf i' j'
  let w_vec : Fin (d + 2) → EuclideanSpace ℝ (Fin (d + 2)) := Fin.cons u₀ tail_w
  have hw_orth : Orthonormal ℝ w_vec := by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simp [w_vec, hu₀]
    · simp only [w_vec, Fin.cons_zero, Fin.cons_succ, ite_eq_right (Fin.succ_ne_zero j').symm]
      refine Fin.lastCases (by simp [tail_w, hu₀₁]) (fun k' ↦ by simp [tail_w, hfu₀ k']) j'
    · simp only [w_vec, Fin.cons_succ, Fin.cons_zero, ite_eq_right (Fin.succ_ne_zero i')]
      refine Fin.lastCases (by simp only [tail_w, Fin.snoc_last]; rw [real_inner_comm]; exact hu₀₁)
        (fun k' ↦ by simp only [tail_w, Fin.snoc_castSucc]; rw [real_inner_comm]; exact hfu₀ k') i'
    · simp only [w_vec, Fin.cons_succ, Fin.succ_inj]; exact orthonormal_iff_ite.mp htail_orth i' j'
  let w : OrthonormalBasis (Fin (d + 2)) ℝ (EuclideanSpace ℝ (Fin (d + 2))) :=
    (basisOfOrthonormalOfCardEqFinrank hw_orth (by simp)).toOrthonormalBasis
      (by simpa [coe_basisOfOrthonormalOfCardEqFinrank] using hw_orth)
  have hw_apply : ∀ j : Fin (d + 2), w j = w_vec j := fun j ↦ by
    simp [w, coe_basisOfOrthonormalOfCardEqFinrank]
  refine ⟨w, by simp [hw_apply, w_vec], ?_, fun i ↦ by simp [hw_apply, w_vec, tail_w]⟩
  rw [hw_apply, show Fin.last (d + 1) = (Fin.last d).succ from (Fin.succ_last d).symm]
  simp [w_vec, tail_w]

private lemma antitone_cons_snoc {d : ℕ} {μ_max μ_mid μ_min : ℝ}
    (hmin_mid : μ_min ≤ μ_mid) (hmid_max : μ_mid ≤ μ_max) :
    Antitone (@Fin.cons (d + 1) (fun _ ↦ ℝ) μ_max (Fin.snoc (fun _ : Fin d ↦ μ_mid) μ_min)) := by
  let tail_μ : Fin (d + 1) → ℝ := Fin.snoc (fun _ : Fin d ↦ μ_mid) μ_min
  have htail : Antitone tail_μ := by
    intro i j hij; revert hij
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · intro _
      refine Fin.lastCases (by simp [tail_μ]) (fun i' ↦ by simp [tail_μ, hmin_mid]) i
    · intro hij
      refine Fin.lastCases (fun hij' ↦ ?_) (fun i' _ ↦ by simp [tail_μ]) i hij
      exfalso
      have hle := Fin.le_iff_val_le_val.mp hij'
      rw [Fin.val_last, Fin.val_castSucc] at hle
      have := j'.2; omega
  intro i j hij; revert hij
  refine Fin.cases ?_ (fun i' ↦ ?_) i
  · intro _
    refine Fin.cases le_rfl (fun j' ↦ ?_) j
    refine Fin.lastCases (by simp [hmin_mid.trans hmid_max]) (fun _ ↦ by simp [hmid_max]) j'
  · refine Fin.cases (fun hij ↦ False.elim (Nat.not_succ_le_zero i'.val hij))
      (fun j' hij ↦ by simp only [Fin.cons_succ]; exact htail (Fin.succ_le_succ_iff.mp hij)) j

private lemma eval_cons_snoc_at_finCongr {d : ℕ} (a m z : ℝ)
    (k : Fin (Fintype.card (Fin (d + 2)))) :
    (@Fin.cons (d + 1) (fun _ ↦ ℝ) a (Fin.snoc (fun _ : Fin d ↦ m) z))
        (finCongr (Fintype.card_fin (d + 2)) k) =
      if k.val = 0 then a else if k.val = (d + 2) - 1 then z else m := by
  generalize hek : finCongr (Fintype.card_fin (d + 2)) k = ek
  have hval : ek.val = k.val := by rw [← hek]; rfl
  revert hval
  refine Fin.cases ?_ (fun j' ↦ ?_) ek
  · intro hval; rw [Fin.cons_zero]
    have hk0 : k.val = 0 := by rw [← hval, Fin.val_zero]
    split_ifs; rfl
  · intro hval; rw [Fin.cons_succ]
    have hsucc : j'.val + 1 = k.val := by rw [← hval, Fin.val_succ]
    revert hsucc
    refine Fin.lastCases ?_ (fun k' ↦ ?_) j'
    · intro hsucc; rw [Fin.snoc_last]; rw [Fin.val_last] at hsucc
      split_ifs <;> first | rfl | omega
    · intro hsucc; rw [Fin.snoc_castSucc]; rw [Fin.val_castSucc] at hsucc
      have hk'lt : k'.val < d := k'.2
      split_ifs <;> first | rfl | omega

private lemma eigenvalues₀_gammaMetric_parallel {d : ℕ}
    {y g : EuclideanSpace ℝ (Fin (d + 2))} (hyg : 0 < ⟪y, g⟫_ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hpar : ∃ c : ℝ, y = c • g) (k : Fin (Fintype.card (Fin (d + 2)))) :
    (isHermitian_gammaMetric y g γ).eigenvalues₀ k =
      let ψ := InnerProductGeometry.angle y g
      if k.val = 0 then
        (‖y‖ / (2 * ‖g‖ * Real.cos ψ)) *
          ((1 + γ) + Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos ψ ^ 2))
      else if k.val = (d + 2) - 1 then
        (‖y‖ / (2 * ‖g‖ * Real.cos ψ)) *
          ((1 + γ) - Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos ψ ^ 2))
      else
        (‖y‖ / (‖g‖ * Real.cos ψ)) * γ := by
  have hcψ1 : Real.cos (InnerProductGeometry.angle y g) = 1 :=
    (cos_angle_eq_one_iff_parallel hyg).mpr hpar
  rcases hpar with ⟨c, rfl⟩
  have hg_ne : g ≠ 0 := right_ne_zero_of_inner_pos hyg
  have hg_norm : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  have hc_pos : 0 < c := by
    have h1 : 0 < c * ‖g‖ ^ 2 := by
      simpa [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] using hyg
    exact pos_of_mul_pos_left h1 (sq_nonneg _)
  have hnorm_cg : ‖c • g‖ = c * ‖g‖ := by rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
  have hdiv2 : ‖c • g‖ / (2 * ‖g‖ * Real.cos (InnerProductGeometry.angle (c • g) g)) = c / 2 := by
    rw [hcψ1, hnorm_cg]; have hg0 : ‖g‖ ≠ 0 := hg_norm.ne'; field_simp
  have hscale : ‖c • g‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle (c • g) g)) = c := by
    rw [hcψ1, hnorm_cg, mul_one, mul_div_cancel_right₀ c hg_norm.ne']
  have hcoeff : γ * (‖c • g‖ ^ 2 / ⟪c • g, g⟫_ℝ) = c * γ := by
    rw [hnorm_cg, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hg2 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 hg_norm.ne'
    have hc0 : c ≠ 0 := hc_pos.ne'
    field_simp
  obtain ⟨b, hb0⟩ := exists_orthonormalBasis_with_first (norm_smul_inv_norm hg_ne : ‖‖g‖⁻¹ • g‖ = 1)
  have hMb0 : (gammaMetric (c • g) g γ).toEuclideanLin (b 0) = c • b 0 := by
    rw [hb0, map_smul, toEuclideanLin_gammaMetric_self hyg γ, smul_smul,
      mul_comm _ c, ← smul_smul]
  have hMbj : ∀ j : Fin (d + 2), j ≠ 0 →
      (gammaMetric (c • g) g γ).toEuclideanLin (b j) = (c * γ) • b j := by
    intro j hj
    have hgbj : ⟪g, b j⟫_ℝ = 0 := by
      have hg_eq : g = ‖g‖ • b 0 := by rw [hb0, smul_smul]; simp [hg_norm.ne']
      rw [hg_eq, inner_smul_left, RCLike.conj_to_real,
        b.orthonormal.inner_eq_zero hj.symm, mul_zero]
    have hcbj : ⟪c • g, b j⟫_ℝ = 0 := by
      rw [inner_smul_left, RCLike.conj_to_real, hgbj, mul_zero]
    change (oneParamMetric (c • g) g (γ * (‖c • g‖ ^ 2 / ⟪c • g, g⟫_ℝ))).toEuclideanLin (b j) = _
    rw [toEuclideanLin_oneParamMetric_of_mem_orthogonal (c • g) g _ hcbj hgbj, hcoeff]
  by_cases hγ1 : γ ≤ 1
  · have hsqrt : Real.sqrt ((1 + γ) ^ 2 - 4 * γ *
        Real.cos (InnerProductGeometry.angle (c • g) g) ^ 2) = 1 - γ := by
      rw [hcψ1, show (1 + γ) ^ 2 - 4 * γ * 1 ^ 2 = (1 - γ) ^ 2 by ring,
        Real.sqrt_sq (sub_nonneg.mpr hγ1)]
    let μ : Fin (d + 2) → ℝ := @Fin.cons (d + 1) (fun _ ↦ ℝ) c
      (Fin.snoc (fun _ : Fin d ↦ c * γ) (c * γ))
    have hμ : Antitone μ := antitone_cons_snoc le_rfl (mul_le_of_le_one_right hc_pos.le hγ1)
    have hw_eig : ∀ j : Fin (d + 2),
        (gammaMetric (c • g) g γ).toEuclideanLin (b j) = μ j • b j := fun j ↦ by
      refine Fin.cases (by simpa [μ] using hMb0) (fun j' ↦ ?_) j
      refine Fin.lastCases ?_ (fun k' ↦ ?_) j'
      · simpa [μ] using hMbj (Fin.last d).succ (Fin.succ_ne_zero _)
      · simpa [μ] using hMbj k'.castSucc.succ (Fin.succ_ne_zero _)
    rw [eigenvalues₀_eq_of_fin_eigenbasis (isHermitian_gammaMetric (c • g) g γ) b hμ hw_eig k]
    dsimp only [μ]
    rw [eval_cons_snoc_at_finCongr]
    simp only [hsqrt, hdiv2, hscale]; split_ifs <;> ring
  · push Not at hγ1
    have hsqrt : Real.sqrt ((1 + γ) ^ 2 - 4 * γ *
        Real.cos (InnerProductGeometry.angle (c • g) g) ^ 2) = γ - 1 := by
      rw [hcψ1, show (1 + γ) ^ 2 - 4 * γ * 1 ^ 2 = (γ - 1) ^ 2 by ring,
        Real.sqrt_sq (sub_nonneg.mpr hγ1.le)]
    let σ_sw : Equiv.Perm (Fin (d + 2)) := Equiv.swap 0 (Fin.last (d + 1))
    let w := b.reindex σ_sw
    let μ : Fin (d + 2) → ℝ := @Fin.cons (d + 1) (fun _ ↦ ℝ) (c * γ)
      (Fin.snoc (fun _ : Fin d ↦ c * γ) c)
    have hμ : Antitone μ :=
      antitone_cons_snoc (le_mul_of_one_le_right hc_pos.le hγ1.le) le_rfl
    have hw_eig : ∀ j : Fin (d + 2),
        (gammaMetric (c • g) g γ).toEuclideanLin (w j) = μ j • w j := fun j ↦ by
      have hwj : w j = b (σ_sw j) := by rw [OrthonormalBasis.reindex_apply, Equiv.symm_swap]
      rw [hwj]
      refine Fin.cases ?_ (fun j' ↦ ?_) j
      · rw [Equiv.swap_apply_left]; simpa [μ] using hMbj _ (Fin.succ_last d ▸ Fin.succ_ne_zero _)
      · refine Fin.lastCases ?_ (fun k' ↦ ?_) j'
        · rw [Fin.succ_last, Equiv.swap_apply_right]; simpa [μ] using hMb0
        · have hne_last : k'.castSucc.succ ≠ Fin.last (d + 1) := fun h ↦ by
            have hv := congrArg Fin.val h; rw [Fin.val_succ, Fin.val_castSucc, Fin.val_last] at hv
            have := k'.2; omega
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) hne_last]
          simpa [μ] using hMbj k'.castSucc.succ (Fin.succ_ne_zero _)
    rw [eigenvalues₀_eq_of_fin_eigenbasis (isHermitian_gammaMetric (c • g) g γ) w hμ hw_eig k]
    dsimp only [μ]
    rw [eval_cons_snoc_at_finCongr]
    simp only [hsqrt, hdiv2, hscale]; split_ifs <;> ring

private lemma eigenvalues₀_gammaMetric_nonparallel {d : ℕ}
    {y g : EuclideanSpace ℝ (Fin (d + 2))} (hyg : 0 < ⟪y, g⟫_ℝ) {γ : ℝ} (hγ : 0 < γ)
    (hnp : ¬ ∃ c : ℝ, y = c • g) (k : Fin (Fintype.card (Fin (d + 2)))) :
    (isHermitian_gammaMetric y g γ).eigenvalues₀ k =
      let ψ := InnerProductGeometry.angle y g
      if k.val = 0 then
        (‖y‖ / (2 * ‖g‖ * Real.cos ψ)) *
          ((1 + γ) + Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos ψ ^ 2))
      else if k.val = (d + 2) - 1 then
        (‖y‖ / (2 * ‖g‖ * Real.cos ψ)) *
          ((1 + γ) - Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos ψ ^ 2))
      else
        (‖y‖ / (‖g‖ * Real.cos ψ)) * γ := by
  have hy_ne : y ≠ 0 := left_ne_zero_of_inner_pos hyg
  have hg_ne : g ≠ 0 := right_ne_zero_of_inner_pos hyg
  have hy_norm : 0 < ‖y‖ := norm_pos_iff.mpr hy_ne
  have hg_norm : 0 < ‖g‖ := norm_pos_iff.mpr hg_ne
  set ψ := InnerProductGeometry.angle y g
  set cψ := Real.cos ψ
  have hcψ_pos : 0 < cψ := (cos_angle_pos_of_inner_pos hyg).1
  have hcψ_lt1 : cψ < 1 := lt_of_le_of_ne (cos_angle_pos_of_inner_pos hyg).2
    (fun h1 ↦ hnp ((cos_angle_eq_one_iff_parallel hyg).mp h1))
  have h1mc2_pos : 0 < 1 - cψ ^ 2 := by nlinarith
  set σ := Real.sqrt (1 - cψ ^ 2)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr h1mc2_pos
  have hσ_sq : σ ^ 2 = 1 - cψ ^ 2 := Real.sq_sqrt h1mc2_pos.le
  have hpyth : cψ ^ 2 + σ ^ 2 = 1 := by linarith
  generalize he₀_def : (‖g‖⁻¹ • g : EuclideanSpace ℝ (Fin (d + 2))) = e₀
  have he₀ : ‖e₀‖ = 1 := by rw [← he₀_def]; exact norm_smul_inv_norm hg_ne
  have hg_eq : g = ‖g‖ • e₀ := by
    have hmul : ‖g‖ * ‖g‖⁻¹ = 1 := mul_inv_cancel₀ hg_norm.ne'
    rw [← he₀_def, smul_smul, hmul, one_smul]
  have hy_inner_g : ⟪y, g⟫_ℝ = cψ * (‖y‖ * ‖g‖) :=
    (InnerProductGeometry.cos_angle_mul_norm_mul_norm y g).symm
  have he₀_inner_y : ⟪e₀, y⟫_ℝ = ‖y‖ * cψ := by
    rw [← he₀_def, inner_smul_left, RCLike.conj_to_real, real_inner_comm, hy_inner_g]
    have hg0 : ‖g‖ ≠ 0 := hg_norm.ne'; field_simp
  generalize hw_def : (y - (‖y‖ * cψ) • e₀ : EuclideanSpace ℝ (Fin (d + 2))) = w_perp
  have hw_perp_ne : w_perp ≠ 0 := by
    intro h0
    have hy_e₀ : y = (‖y‖ * cψ) • e₀ := sub_eq_zero.mp (hw_def.trans h0)
    have hc : y = (‖y‖ * cψ * ‖g‖⁻¹) • g := by
      calc
        y = (‖y‖ * cψ) • e₀ := hy_e₀
        _ = (‖y‖ * cψ * ‖g‖⁻¹) • g := by rw [← he₀_def, smul_smul]
    exact hnp ⟨_, hc⟩
  have he₀_perp : ⟪e₀, w_perp⟫_ℝ = 0 := by
    rw [← hw_def, inner_sub_right, inner_smul_right, he₀_inner_y, real_inner_self_eq_norm_sq, he₀]
    ring
  have hw_perp_norm : ‖w_perp‖ = ‖y‖ * σ := by
    have hy_e₀ : ⟪y, e₀⟫_ℝ = ‖y‖ * cψ := (real_inner_comm _ _).trans he₀_inner_y
    have hsq : ‖w_perp‖ ^ 2 = (‖y‖ * σ) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← hw_def, inner_sub_left, inner_sub_right,
        inner_sub_right, inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, he₀,
        hy_e₀, he₀_inner_y]
      calc
        ‖y‖ ^ 2 - ‖y‖ * cψ * (‖y‖ * cψ) -
            (‖y‖ * cψ * (‖y‖ * cψ) - ‖y‖ * cψ * (‖y‖ * cψ * 1 ^ 2))
            = ‖y‖ ^ 2 * (1 - cψ ^ 2) := by ring
        _ = (‖y‖ * σ) ^ 2 := by rw [← hσ_sq]; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg hy_norm.le hσ_pos.le)).mp hsq
  generalize he₁_def : (‖w_perp‖⁻¹ • w_perp : EuclideanSpace ℝ (Fin (d + 2))) = e₁
  have he₁ : ‖e₁‖ = 1 := by rw [← he₁_def]; exact norm_smul_inv_norm hw_perp_ne
  have he₀₁ : ⟪e₀, e₁⟫_ℝ = 0 := by rw [← he₁_def, inner_smul_right, he₀_perp, mul_zero]
  have hy_eq : y = (‖y‖ * cψ) • e₀ + (‖y‖ * σ) • e₁ := by
    have hmul : ‖w_perp‖ * ‖w_perp‖⁻¹ = 1 := mul_inv_cancel₀ (norm_ne_zero_iff.mpr hw_perp_ne)
    exact eq_add_of_sub_eq'
      (hw_def.trans (by rw [← he₁_def, smul_smul, ← hw_perp_norm, hmul, one_smul]))
  set s := ‖y‖ / (‖g‖ * cψ)
  have hs_pos : 0 < s := div_pos hy_norm (mul_pos hg_norm hcψ_pos)
  have hcoeff : γ * (‖y‖ ^ 2 / ⟪y, g⟫_ℝ) = s * γ := by
    rw [hy_inner_g]; have hy0 := hy_norm.ne'; have hg0 := hg_norm.ne'; have hc0 := hcψ_pos.ne'
    dsimp [s]; field_simp
  let a := cψ ^ 2; let b := cψ * σ; let d_val := σ ^ 2 + γ
  have hM_span : ∀ α₀ α₁ : ℝ,
      (gammaMetric y g γ).toEuclideanLin (α₀ • e₀ + α₁ • e₁) =
        (s * (a * α₀ + b * α₁)) • e₀ + (s * (b * α₀ + d_val * α₁)) • e₁ := fun α₀ α₁ ↦ by
    have hy_dot : ⟪y, α₀ • e₀ + α₁ • e₁⟫_ℝ = ‖y‖ * (cψ * α₀ + σ * α₁) := by
      have h : ⟪(‖y‖ * cψ) • e₀ + (‖y‖ * σ) • e₁, α₀ • e₀ + α₁ • e₁⟫_ℝ =
          ‖y‖ * (cψ * α₀ + σ * α₁) := by rw [inner_comb_comb he₀ he₁ he₀₁]; ring
      rwa [← hy_eq] at h
    have hg_dot : ⟪g, α₀ • e₀ + α₁ • e₁⟫_ℝ = ‖g‖ * α₀ := by
      have h : ⟪‖g‖ • e₀ + (0 : ℝ) • e₁, α₀ • e₀ + α₁ • e₁⟫_ℝ = ‖g‖ * α₀ := by
        rw [inner_comb_comb he₀ he₁ he₀₁]; ring
      rwa [zero_smul, add_zero, ← hg_eq] at h
    rw [toEuclideanLin_gammaMetric_apply, hy_dot, hg_dot, hcoeff]
    have hy0 := hy_norm.ne'; have hg0 := hg_norm.ne'; have hc0 := hcψ_pos.ne'
    have hterm1 : (⟪y, g⟫_ℝ)⁻¹ • ((‖y‖ * (cψ * α₀ + σ * α₁)) • y) =
        (s * (cψ * (cψ * α₀ + σ * α₁))) • e₀ + (s * (σ * (cψ * α₀ + σ * α₁))) • e₁ := by
      rw [hy_inner_g]
      have h : (cψ * (‖y‖ * ‖g‖))⁻¹ • ((‖y‖ * (cψ * α₀ + σ * α₁)) •
          ((‖y‖ * cψ) • e₀ + (‖y‖ * σ) • e₁)) =
          (s * (cψ * (cψ * α₀ + σ * α₁))) • e₀ + (s * (σ * (cψ * α₀ + σ * α₁))) • e₁ := by
        rw [smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
        congr 2 <;> (dsimp [s]; field_simp)
      rwa [← hy_eq] at h
    have hterm2 : (s * γ) • ((α₀ • e₀ + α₁ • e₁) - (‖g‖ ^ 2)⁻¹ • ((‖g‖ * α₀) • g)) =
        (s * (γ * α₁)) • e₁ := by
      have h : (s * γ) • ((α₀ • e₀ + α₁ • e₁) - (‖g‖ ^ 2)⁻¹ • ((‖g‖ * α₀) • (‖g‖ • e₀))) =
          (s * (γ * α₁)) • e₁ := by
        rw [smul_smul, smul_smul]
        have hcoef_g : (‖g‖ ^ 2)⁻¹ * (‖g‖ * α₀) * ‖g‖ = α₀ := by field_simp
        rw [hcoef_g, add_sub_cancel_left, smul_smul]; ring_nf
      rwa [← hg_eq] at h
    rw [hterm1, hterm2, add_assoc, ← add_smul]
    congr 2
    · dsimp [a, b]; ring
    · dsimp [b, d_val]; ring
  set Δ := (1 + γ) ^ 2 - 4 * γ * cψ ^ 2
  have hΔ_eq : Δ = (1 - γ) ^ 2 + 4 * γ * σ ^ 2 := by dsimp [Δ]; rw [hσ_sq]; ring
  have hΔ_char : (a - d_val) ^ 2 + 4 * b ^ 2 = Δ := by
    dsimp [a, b, d_val, Δ]
    calc
      (cψ ^ 2 - (σ ^ 2 + γ)) ^ 2 + 4 * (cψ * σ) ^ 2
          = (cψ ^ 2 + σ ^ 2 - γ) ^ 2 + 4 * γ * σ ^ 2 := by ring
      _ = (1 + γ) ^ 2 - 4 * γ * cψ ^ 2 := by rw [hpyth, hσ_sq]; ring
  have hΔ_pos : 0 < Δ := by
    rw [hΔ_eq]
    have h1 : 0 ≤ (1 - γ) ^ 2 := sq_nonneg _
    have h2 : 0 < 4 * γ * σ ^ 2 := by positivity
    linarith
  set δ := Real.sqrt Δ
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hΔ_pos
  have hδ_sq : δ ^ 2 = Δ := Real.sq_sqrt hΔ_pos.le
  let μ_max := ((1 + γ) + δ) / 2; let μ_min := ((1 + γ) - δ) / 2
  have habs_le_δ : |1 - γ| ≤ δ := by
    rw [← Real.sqrt_sq_eq_abs]; apply Real.sqrt_le_sqrt; rw [hΔ_eq]
    have h2 : 0 ≤ 4 * γ * σ ^ 2 := by positivity
    linarith
  have hμ_min_le : μ_min ≤ γ := by have := (abs_le.mp habs_le_δ).2; dsimp [μ_min]; linarith
  have hγ_le_μ_max : γ ≤ μ_max := by have := (abs_le.mp habs_le_δ).1; dsimp [μ_max]; linarith
  have hb_pos : 0 < b := mul_pos hcψ_pos hσ_pos
  have hr2_pos : 0 < b ^ 2 + (μ_max - a) ^ 2 := by positivity
  set r := Real.sqrt (b ^ 2 + (μ_max - a) ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr hr2_pos
  have hr_sq : r ^ 2 = b ^ 2 + (μ_max - a) ^ 2 := Real.sq_sqrt hr2_pos.le
  let α₀ := b / r; let α₁ := (μ_max - a) / r
  have hα_norm : α₀ ^ 2 + α₁ ^ 2 = 1 := by
    dsimp [α₀, α₁]; rw [div_pow, div_pow, ← add_div, ← hr_sq, div_self (pow_ne_zero 2 hr_pos.ne')]
  have had : a + d_val = 1 + γ := by dsimp [a, d_val]; linarith
  have hquad_root : b ^ 2 + d_val * (μ_max - a) - μ_max * (μ_max - a) = 0 := by
    have hμ_max_eq : μ_max = ((a + d_val) + δ) / 2 := by dsimp [μ_max]; rw [had]
    rw [hμ_max_eq]
    have hring : b ^ 2 + d_val * (((a + d_val) + δ) / 2 - a) -
        (((a + d_val) + δ) / 2) * (((a + d_val) + δ) / 2 - a) =
        ((a - d_val) ^ 2 + 4 * b ^ 2 - δ ^ 2) / 4 := by ring
    rw [hring, hΔ_char, hδ_sq, sub_self, zero_div]
  generalize hu_max_def : (α₀ • e₀ + α₁ • e₁ : EuclideanSpace ℝ (Fin (d + 2))) = u_max
  generalize hu_min_def : ((-α₁) • e₀ + α₀ • e₁ : EuclideanSpace ℝ (Fin (d + 2))) = u_min
  have hu_max_norm : ‖u_max‖ = 1 := by
    rw [← hu_max_def]; exact norm_comb_eq_one he₀ he₁ he₀₁ hα_norm
  have hu_min_norm : ‖u_min‖ = 1 := by
    rw [← hu_min_def]; exact norm_comb_eq_one he₀ he₁ he₀₁ (by rw [neg_sq, add_comm]; exact hα_norm)
  have hu_orth : ⟪u_max, u_min⟫_ℝ = 0 := by
    rw [← hu_max_def, ← hu_min_def, inner_comb_comb he₀ he₁ he₀₁]; ring
  have hMu_max : (gammaMetric y g γ).toEuclideanLin u_max = (s * μ_max) • u_max := by
    rw [← hu_max_def, hM_span, smul_add, smul_smul, smul_smul]
    congr 2
    · dsimp [α₀, α₁]; ring
    · dsimp [α₀, α₁]; have hr0 := hr_pos.ne'
      have hdiff : s * (b * (b / r) + d_val * ((μ_max - a) / r)) -
          s * μ_max * ((μ_max - a) / r) =
          s * (b ^ 2 + d_val * (μ_max - a) - μ_max * (μ_max - a)) / r := by field_simp
      exact sub_eq_zero.mp (by rw [hdiff, hquad_root, mul_zero, zero_div])
  have hMu_min : (gammaMetric y g γ).toEuclideanLin u_min = (s * μ_min) • u_min := by
    rw [← hu_min_def, hM_span, smul_add, smul_smul, smul_smul]
    have hμ_min_eq : μ_min = (a + d_val) - μ_max := by dsimp [μ_min, μ_max]; rw [had]; ring
    congr 2
    · dsimp [α₀, α₁]; have hr0 := hr_pos.ne'
      have hdiff : s * (a * -((μ_max - a) / r) + b * (b / r)) -
          s * μ_min * -((μ_max - a) / r) =
          s * (b ^ 2 + d_val * (μ_max - a) - μ_max * (μ_max - a)) / r := by
        rw [hμ_min_eq]; field_simp; ring
      exact sub_eq_zero.mp (by rw [hdiff, hquad_root, mul_zero, zero_div])
    · dsimp [α₀, α₁]; rw [hμ_min_eq]; ring
  obtain ⟨b_ext, hb0, hb1⟩ := exists_orthonormalBasis_with_two he₀ he₁ he₀₁
  let f : Fin d → EuclideanSpace ℝ (Fin (d + 2)) := fun i ↦ b_ext i.succ.succ
  have hf_e₀ : ∀ i : Fin d, ⟪e₀, f i⟫_ℝ = 0 := fun i ↦ by
    rw [← hb0]
    exact b_ext.orthonormal.inner_eq_zero (fun h ↦ by have hv := congrArg Fin.val h; simp at hv)
  have hf_e₁ : ∀ i : Fin d, ⟪e₁, f i⟫_ℝ = 0 := fun i ↦ by
    rw [← hb1]; refine b_ext.orthonormal.inner_eq_zero (fun h ↦ ?_)
    have hv := congrArg Fin.val h; rw [Fin.val_one, Fin.val_succ, Fin.val_succ] at hv; omega
  have hf_umax : ∀ i : Fin d, ⟪u_max, f i⟫_ℝ = 0 := fun i ↦ by
    rw [← hu_max_def, inner_comb_left, hf_e₀ i, hf_e₁ i]; ring
  have hf_umin : ∀ i : Fin d, ⟪u_min, f i⟫_ℝ = 0 := fun i ↦ by
    rw [← hu_min_def, inner_comb_left, hf_e₀ i, hf_e₁ i]; ring
  have hMf : ∀ i : Fin d, (gammaMetric y g γ).toEuclideanLin (f i) = (s * γ) • f i := fun i ↦ by
    have hgf : ⟪g, f i⟫_ℝ = 0 := by
      rw [hg_eq, inner_smul_left, RCLike.conj_to_real, hf_e₀ i, mul_zero]
    have hyf : ⟪y, f i⟫_ℝ = 0 := by rw [hy_eq, inner_comb_left, hf_e₀ i, hf_e₁ i]; ring
    change (oneParamMetric y g (γ * (‖y‖ ^ 2 / ⟪y, g⟫_ℝ))).toEuclideanLin (f i) = _
    rw [toEuclideanLin_oneParamMetric_of_mem_orthogonal y g _ hyf hgf, hcoeff]
  obtain ⟨w, hw0, hw_last, hw_mid⟩ := orthonormalBasis_cons_snoc hu_max_norm hu_min_norm hu_orth
    (b_ext.orthonormal.comp _ (fun i j hij ↦ Fin.succ_injective _ (Fin.succ_injective _ hij)))
    hf_umax hf_umin
  let μ : Fin (d + 2) → ℝ := @Fin.cons (d + 1) (fun _ ↦ ℝ) (s * μ_max)
    (Fin.snoc (fun _ : Fin d ↦ s * γ) (s * μ_min))
  have hμ : Antitone μ :=
    antitone_cons_snoc (mul_le_mul_of_nonneg_left hμ_min_le hs_pos.le)
      (mul_le_mul_of_nonneg_left hγ_le_μ_max hs_pos.le)
  have hw_eig : ∀ j : Fin (d + 2), (gammaMetric y g γ).toEuclideanLin (w j) = μ j • w j := by
    intro j
    refine Fin.cases ?_ (fun j' ↦ ?_) j
    · simpa [hw0, μ] using hMu_max
    · refine Fin.lastCases ?_ (fun k' ↦ ?_) j'
      · have hlast : (Fin.last d : Fin (d + 1)).succ = Fin.last (d + 1) := Fin.succ_last d
        simpa [hlast, hw_last, μ] using hMu_min
      · simpa [hw_mid k', μ] using hMf k'
  rw [eigenvalues₀_eq_of_fin_eigenbasis (isHermitian_gammaMetric y g γ) w hμ hw_eig k]
  dsimp only [μ]
  rw [eval_cons_snoc_at_finCongr]
  dsimp [s, μ_max, μ_min, Δ, ψ, cψ]
  split_ifs <;> ring

private lemma eigenvalues₀_gammaMetric_eq {D : ℕ} (hD : 2 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) {γ : ℝ} (hγ : 0 < γ)
    (k : Fin (Fintype.card (Fin D))) :
    (isHermitian_gammaMetric y g γ).eigenvalues₀ k =
      let ψ := InnerProductGeometry.angle y g
      if k.val = 0 then
        (‖y‖ / (2 * ‖g‖ * Real.cos ψ)) *
          ((1 + γ) + Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos ψ ^ 2))
      else if k.val = D - 1 then
        (‖y‖ / (2 * ‖g‖ * Real.cos ψ)) *
          ((1 + γ) - Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos ψ ^ 2))
      else
        (‖y‖ / (‖g‖ * Real.cos ψ)) * γ := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 2 := ⟨D - 2, by omega⟩
  by_cases hpar : ∃ c : ℝ, y = c • g
  · exact eigenvalues₀_gammaMetric_parallel hyg hγ hpar k
  · exact eigenvalues₀_gammaMetric_nonparallel hyg hγ hpar k

/-- Largest eigenvalue of `gammaMetric y g γ` in decreasing enumeration (`k = 0`) for `D ≥ 2`. -/
theorem eigenvalues₀_gammaMetric_zero {D : ℕ} (hD : 2 ≤ D) {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (isHermitian_gammaMetric y g γ).eigenvalues₀ ⟨0, by rw [Fintype.card_fin]; omega⟩ =
      (‖y‖ / (2 * ‖g‖ * Real.cos (InnerProductGeometry.angle y g))) *
        ((1 + γ) +
          Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos (InnerProductGeometry.angle y g) ^ 2)) := by
  rw [eigenvalues₀_gammaMetric_eq hD hyg hγ]; dsimp only
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))

/-- Smallest eigenvalue of `gammaMetric y g γ` in decreasing enumeration (`k = D - 1`) for
`D ≥ 2`. -/
theorem eigenvalues₀_gammaMetric_last {D : ℕ} (hD : 2 ≤ D) {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {γ : ℝ} (hγ : 0 < γ) :
    (isHermitian_gammaMetric y g γ).eigenvalues₀ ⟨D - 1, by rw [Fintype.card_fin]; omega⟩ =
      (‖y‖ / (2 * ‖g‖ * Real.cos (InnerProductGeometry.angle y g))) *
        ((1 + γ) -
          Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos (InnerProductGeometry.angle y g) ^ 2)) := by
  rw [eigenvalues₀_gammaMetric_eq hD hyg hγ]; dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ by omega)]
  exact ite_eq_left_iff.mpr (fun h ↦ False.elim (h rfl))

/-- Interior eigenvalues (`0 < k < D - 1`) of `gammaMetric y g γ` for `D ≥ 2`, each equal to
`γ * (‖y‖ / (‖g‖ * cos ψ))` (multiplicity `D - 2`). -/
theorem eigenvalues₀_gammaMetric_middle {D : ℕ} (hD : 2 ≤ D) {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {γ : ℝ} (hγ : 0 < γ)
    (k : Fin (Fintype.card (Fin D))) (hk0 : 0 < k.val) (hk1 : k.val < D - 1) :
    (isHermitian_gammaMetric y g γ).eigenvalues₀ k =
      (‖y‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle y g))) * γ := by
  rw [eigenvalues₀_gammaMetric_eq hD hyg hγ]; simp [hk0.ne', hk1.ne]

/-- Maximum eigenvalue of `gammaMetric y g γ` for `D ≥ 2`. -/
theorem maxEigenvalue_gammaMetric {D : ℕ} (hD : 2 ≤ D) {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {γ : ℝ} (hγ : 0 < γ) :
    @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
      (gammaMetric y g γ) (isHermitian_gammaMetric y g γ) =
      (‖y‖ / (2 * ‖g‖ * Real.cos (InnerProductGeometry.angle y g))) *
        ((1 + γ) +
          Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos (InnerProductGeometry.angle y g) ^ 2)) := by
  rw [@Matrix.IsHermitian.maxEigenvalue_def ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩]
  exact eigenvalues₀_gammaMetric_zero hD hyg hγ

/-- Minimum eigenvalue of `gammaMetric y g γ` for `D ≥ 2`. -/
theorem minEigenvalue_gammaMetric {D : ℕ} (hD : 2 ≤ D) {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) {γ : ℝ} (hγ : 0 < γ) :
    @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
      (gammaMetric y g γ) (isHermitian_gammaMetric y g γ) =
      (‖y‖ / (2 * ‖g‖ * Real.cos (InnerProductGeometry.angle y g))) *
        ((1 + γ) -
          Real.sqrt ((1 + γ) ^ 2 - 4 * γ * Real.cos (InnerProductGeometry.angle y g) ^ 2)) := by
  rw [@Matrix.IsHermitian.minEigenvalue_eq_eigenvalues₀_last ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩]
  exact (congrArg _ (Fin.ext (by simp))).trans (eigenvalues₀_gammaMetric_last hD hyg hγ)

private lemma finOne_parallel {y g : EuclideanSpace ℝ (Fin 1)} (hyg : 0 < ⟪y, g⟫_ℝ) :
    ∃ c : ℝ, y = c • g := by
  let w := EuclideanSpace.basisFun (Fin 1) ℝ
  have hg_eq : g = g.ofLp 0 • w 0 := by ext i; fin_cases i; simp [w]
  have hy_eq : y = y.ofLp 0 • w 0 := by ext i; fin_cases i; simp [w]
  have hg0 : g.ofLp 0 ≠ 0 := fun h0 ↦ right_ne_zero_of_inner_pos hyg (by rw [hg_eq, h0, zero_smul])
  refine ⟨y.ofLp 0 / g.ofLp 0, ?_⟩
  calc
    y = y.ofLp 0 • w 0 := hy_eq
    _ = (y.ofLp 0 / g.ofLp 0) • (g.ofLp 0 • w 0) := by rw [smul_smul, div_mul_cancel₀ _ hg0]
    _ = (y.ofLp 0 / g.ofLp 0) • g := by rw [← hg_eq]

private lemma eigenvalues₀_gammaMetric_fin_one {y g : EuclideanSpace ℝ (Fin 1)}
    (hyg : 0 < ⟪y, g⟫_ℝ) (γ : ℝ) (k : Fin (Fintype.card (Fin 1))) :
    (isHermitian_gammaMetric y g γ).eigenvalues₀ k =
      (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g) := by
  rcases finOne_parallel hyg with ⟨c, rfl⟩
  have hg_ne : g ≠ 0 := right_ne_zero_of_inner_pos hyg
  have hc_pos : 0 < c := pos_of_mul_pos_left
    (by simpa [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq] using hyg)
    (sq_nonneg _)
  let w := EuclideanSpace.basisFun (Fin 1) ℝ
  have hw0 : (gammaMetric (c • g) g γ).toEuclideanLin (w 0) = c • w 0 := by
    have hg_eq : g = g.ofLp 0 • w 0 := by ext i; fin_cases i; simp [w]
    have hg0 : g.ofLp 0 ≠ 0 := fun h0 ↦ hg_ne (by rw [hg_eq, h0, zero_smul])
    have hw0_eq : w 0 = (g.ofLp 0)⁻¹ • g := by
      calc
        w 0 = ((g.ofLp 0)⁻¹ * g.ofLp 0) • w 0 := by rw [inv_mul_cancel₀ hg0, one_smul]
        _ = (g.ofLp 0)⁻¹ • (g.ofLp 0 • w 0) := (smul_smul _ _ _).symm
        _ = (g.ofLp 0)⁻¹ • g := by rw [← hg_eq]
    rw [hw0_eq, map_smul, toEuclideanLin_gammaMetric_self hyg γ, smul_smul,
      mul_comm _ c, ← smul_smul]
  let e : Fin (Fintype.card (Fin 1)) ≃ Fin 1 := finCongr (Fintype.card_fin 1)
  have heq := LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_gammaMetric (c • g) g γ))
    finrank_euclideanSpace (w.reindex e.symm) (fun _ _ _ ↦ le_rfl)
    (fun i ↦ by
      have hwi : (w.reindex e.symm) i = w (e i) := by simp
      rw [hwi]; generalize hei : e i = ei; rcases ei with ⟨_ | n, hlt⟩
      · exact hw0
      · omega)
  have hk_eq : (isHermitian_gammaMetric (c • g) g γ).eigenvalues₀ k = c := congrFun heq k
  rw [hk_eq, (cos_angle_eq_one_iff_parallel hyg).mpr ⟨c, rfl⟩,
    norm_smul, Real.norm_of_nonneg hc_pos.le, mul_one,
    mul_div_cancel_right₀ c (norm_ne_zero_iff.mpr hg_ne)]

/-- Maximum eigenvalue of `gammaMetric y g γ` in dimension `D = 1`. -/
theorem maxEigenvalue_gammaMetric_fin_one {y g : EuclideanSpace ℝ (Fin 1)}
    (hyg : 0 < ⟪y, g⟫_ℝ) (γ : ℝ) :
    (isHermitian_gammaMetric y g γ).maxEigenvalue =
      (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g) := by
  rw [Matrix.IsHermitian.maxEigenvalue_def]; exact eigenvalues₀_gammaMetric_fin_one hyg γ _

/-- Minimum eigenvalue of `gammaMetric y g γ` in dimension `D = 1`. -/
theorem minEigenvalue_gammaMetric_fin_one {y g : EuclideanSpace ℝ (Fin 1)}
    (hyg : 0 < ⟪y, g⟫_ℝ) (γ : ℝ) :
    (isHermitian_gammaMetric y g γ).minEigenvalue =
      (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g) := by
  rw [Matrix.IsHermitian.minEigenvalue_def, Matrix.IsHermitian.eigenvaluesInc_def]
  exact eigenvalues₀_gammaMetric_fin_one hyg γ _

end GammaMetricSpectrum

/-! ### 3. Optimal Metric Spectrum and Condition Number (`γ = 1`) -/

section OptimalMetricSpectrum

private lemma sqrt_one_sub_cos_sq_eq_abs_sin (ψ : ℝ) :
    Real.sqrt ((1 + 1) ^ 2 - 4 * 1 * Real.cos ψ ^ 2) = 2 * |Real.sin ψ| := by
  have hid : (1 + 1) ^ 2 - 4 * 1 * Real.cos ψ ^ 2 = (2 * |Real.sin ψ|) ^ 2 := by
    rw [mul_pow, sq_abs]; have hpyth := Real.cos_sq_add_sin_sq ψ; linarith
  rw [hid, Real.sqrt_sq (by positivity)]

private lemma inv_cos_add_abs_tan_eq {ψ : ℝ} (hcos : 0 < Real.cos ψ) :
    (Real.cos ψ)⁻¹ + |Real.tan ψ| = (1 + |Real.sin ψ|) / Real.cos ψ := by
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos, inv_eq_one_div, ← add_div]

private lemma inv_cos_sub_abs_tan_eq {ψ : ℝ} (hcos : 0 < Real.cos ψ) :
    (Real.cos ψ)⁻¹ - |Real.tan ψ| = (1 - |Real.sin ψ|) / Real.cos ψ := by
  rw [Real.tan_eq_sin_div_cos, abs_div, abs_of_pos hcos, inv_eq_one_div, ← sub_div]

/-- Maximum eigenvalue of the optimal metric `gammaMetric y g 1` for `D ≥ 2`. -/
theorem maxEigenvalue_gammaMetric_one {D : ℕ} (hD : 2 ≤ D) {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) :
    @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
      (gammaMetric y g 1) (isHermitian_gammaMetric y g 1) =
      (‖y‖ / ‖g‖) * ((Real.cos (InnerProductGeometry.angle y g))⁻¹ +
        |Real.tan (InnerProductGeometry.angle y g)|) := by
  rw [maxEigenvalue_gammaMetric hD hyg zero_lt_one, sqrt_one_sub_cos_sq_eq_abs_sin,
    inv_cos_add_abs_tan_eq (cos_angle_pos_of_inner_pos hyg).1]; ring

/-- Minimum eigenvalue of the optimal metric `gammaMetric y g 1` for `D ≥ 2`. -/
theorem minEigenvalue_gammaMetric_one {D : ℕ} (hD : 2 ≤ D) {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) :
    @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
      (gammaMetric y g 1) (isHermitian_gammaMetric y g 1) =
      (‖y‖ / ‖g‖) * ((Real.cos (InnerProductGeometry.angle y g))⁻¹ -
        |Real.tan (InnerProductGeometry.angle y g)|) := by
  rw [minEigenvalue_gammaMetric hD hyg zero_lt_one, sqrt_one_sub_cos_sq_eq_abs_sin,
    inv_cos_sub_abs_tan_eq (cos_angle_pos_of_inner_pos hyg).1]; ring

/-- Interior eigenvalues (`0 < k < D - 1`) of `gammaMetric y g 1` for `D ≥ 2`. -/
theorem eigenvalues₀_gammaMetric_one_middle {D : ℕ} (hD : 2 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ)
    (k : Fin (Fintype.card (Fin D))) (hk0 : 0 < k.val) (hk1 : k.val < D - 1) :
    (isHermitian_gammaMetric y g 1).eigenvalues₀ k =
      (‖y‖ / ‖g‖) * (Real.cos (InnerProductGeometry.angle y g))⁻¹ := by
  rw [eigenvalues₀_gammaMetric_middle hD hyg zero_lt_one k hk0 hk1, mul_one, ← div_div,
    div_eq_mul_inv]

private lemma condNum_eq_maxEigenvalue_div_minEigenvalue {D : ℕ} (hD : 1 ≤ D)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) :
    Matrix.condNum M =
      @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian /
        @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian := by
  have hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  rw [Matrix.condNum_def,
    @Matrix.PosSemidef.l2_opNorm_eq_maxEigenvalue ℝ (Fin D) _ _ _ hne M hM.posSemidef,
    @Matrix.minEig_eq_inv_l2_opNorm_inv (Fin D) _ _ hne M hM,
    @Matrix.PosDef.l2_opNorm_inv_eq_inv_minEigenvalue ℝ (Fin D) _ _ _ hne M hM, inv_inv]

/-- Eigenvalue ratio `λ_max / λ_min = (1 + |sin ψ|) / (1 - |sin ψ|)` of `gammaMetric y g 1` for
all `D ≥ 1`. -/
theorem maxEigenvalue_div_minEigenvalue_gammaMetric_one {D : ℕ} (hD : 1 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) :
    @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
        (gammaMetric y g 1) (isHermitian_gammaMetric y g 1) /
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
        (gammaMetric y g 1) (isHermitian_gammaMetric y g 1) =
      (1 + |Real.sin (InnerProductGeometry.angle y g)|) /
        (1 - |Real.sin (InnerProductGeometry.angle y g)|) := by
  rcases eq_or_lt_of_le hD with rfl | hD2
  · rw [maxEigenvalue_gammaMetric_fin_one hyg 1, minEigenvalue_gammaMetric_fin_one hyg 1]
    have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (left_ne_zero_of_inner_pos hyg)
    have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (right_ne_zero_of_inner_pos hyg)
    have hcos_pos := (cos_angle_pos_of_inner_pos hyg).1
    rw [div_self (by positivity), Real.abs_sin_eq_sqrt_one_sub_cos_sq,
      (cos_angle_eq_one_iff_parallel hyg).mpr (finOne_parallel hyg)]
    norm_num
  · have hcos_pos := (cos_angle_pos_of_inner_pos hyg).1
    have hsin_lt := abs_sin_angle_lt_one_of_inner_pos hyg
    rw [maxEigenvalue_gammaMetric_one hD2 hyg, minEigenvalue_gammaMetric_one hD2 hyg,
      inv_cos_add_abs_tan_eq hcos_pos, inv_cos_sub_abs_tan_eq hcos_pos]
    have hy0 := norm_ne_zero_iff.mpr (left_ne_zero_of_inner_pos hyg)
    have hg0 := norm_ne_zero_iff.mpr (right_ne_zero_of_inner_pos hyg)
    have hc0 : Real.cos (InnerProductGeometry.angle y g) ≠ 0 := hcos_pos.ne'
    have hsub0 : 1 - |Real.sin (InnerProductGeometry.angle y g)| ≠ 0 := by linarith
    field_simp

/-- Condition number `κ(M_opt) = (1 + |sin ψ|) / (1 - |sin ψ|)` of `gammaMetric y g 1` for
all `D ≥ 1`. -/
theorem condNum_gammaMetric_one {D : ℕ} (hD : 1 ≤ D) {y g : EuclideanSpace ℝ (Fin D)}
    (hyg : 0 < ⟪y, g⟫_ℝ) :
    Matrix.condNum (gammaMetric y g 1) =
      (1 + |Real.sin (InnerProductGeometry.angle y g)|) /
        (1 - |Real.sin (InnerProductGeometry.angle y g)|) := by
  rw [condNum_eq_maxEigenvalue_div_minEigenvalue hD (posDef_gammaMetric hyg zero_lt_one),
    maxEigenvalue_div_minEigenvalue_gammaMetric_one hD hyg]

/-- The reciprocal condition number `κ(M_opt)⁻¹` lies in `(0, 1]`. -/
theorem inv_condNum_gammaMetric_one_mem_Ioc {D : ℕ} (hD : 1 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) :
    0 < (Matrix.condNum (gammaMetric y g 1))⁻¹ ∧
      (Matrix.condNum (gammaMetric y g 1))⁻¹ ≤ 1 := by
  have h1 : 1 ≤ Matrix.condNum (gammaMetric y g 1) :=
    @Matrix.one_le_condNum (Fin D) _ _ ⟨⟨0, by omega⟩⟩ _ (posDef_gammaMetric hyg zero_lt_one)
  exact ⟨inv_pos.mpr (zero_lt_one.trans_le h1), inv_le_one_of_one_le₀ h1⟩

end OptimalMetricSpectrum

/-! ### 4. Quadratic-Form Uniqueness Lemmas -/

section QuadraticUniqueness

/-- Two vectors induce the same quadratic form on all real symmetric matrices if and only if they
agree up to sign (`v₀ = ±v₁`). -/
theorem eq_or_eq_neg_of_forall_isSymm_inner_eq {D : ℕ}
    (v₀ v₁ : EuclideanSpace ℝ (Fin D)) :
    (∀ B : Matrix (Fin D) (Fin D) ℝ, B.IsSymm →
      ⟪v₀, B.toEuclideanLin v₀⟫_ℝ = ⟪v₁, B.toEuclideanLin v₁⟫_ℝ) ↔
      (v₀ = v₁ ∨ v₀ = -v₁) := by
  refine ⟨fun h ↦ ?_, fun h B _ ↦ ?_⟩
  · have hcoord : ∀ i j : Fin D, v₀ i * v₀ j = v₁ i * v₁ j := by
      intro i j
      let ei : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single i 1
      let ej : EuclideanSpace ℝ (Fin D) := EuclideanSpace.single j 1
      let B : Matrix (Fin D) (Fin D) ℝ := rankOneMatrix ei ej + rankOneMatrix ej ei
      have hB : B.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_add, rankOneMatrix_transpose, rankOneMatrix_transpose,
          add_comm]
      have heval : ∀ x : EuclideanSpace ℝ (Fin D), ⟪x, B.toEuclideanLin x⟫_ℝ = 2 * (x i * x j) := by
        intro x
        have hxi : ⟪x, ei⟫_ℝ = x i := by simp [ei, PiLp.inner_apply, RCLike.inner_apply]
        have hxj : ⟪x, ej⟫_ℝ = x j := by simp [ej, PiLp.inner_apply, RCLike.inner_apply]
        have heix : ⟪ei, x⟫_ℝ = x i := by rw [real_inner_comm, hxi]
        have hejx : ⟪ej, x⟫_ℝ = x j := by rw [real_inner_comm, hxj]
        dsimp [B]
        rw [map_add, LinearMap.add_apply, inner_add_right, inner_toEuclideanLin_rankOneMatrix,
          inner_toEuclideanLin_rankOneMatrix, hxi, hxj, heix, hejx]
        ring
      have hBeq := h B hB
      rw [heval v₀, heval v₁] at hBeq
      linarith
    by_cases hv₁ : v₁ = 0
    · left; ext i
      have hi : v₀.ofLp i * v₀.ofLp i = 0 := by simpa [hv₁] using hcoord i i
      rw [hv₁]; exact mul_self_eq_zero.mp hi
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin D, v₁ i₀ ≠ 0 := by
        by_contra! hall; exact hv₁ (by ext i; exact hall i)
      have hsq : v₀ i₀ * v₀ i₀ = v₁ i₀ * v₁ i₀ := hcoord i₀ i₀
      have hpm : v₀ i₀ = v₁ i₀ ∨ v₀ i₀ = -v₁ i₀ := by
        rcases mul_eq_zero.mp (show (v₀ i₀ - v₁ i₀) * (v₀ i₀ + v₁ i₀) = 0 by linarith) with h1 | h2
        · left; linarith
        · right; linarith
      rcases hpm with hpos | hneg
      · left; ext j; have hj := hcoord i₀ j; rw [hpos] at hj; exact mul_left_cancel₀ hi₀ hj
      · right; ext j; have hj := hcoord i₀ j; rw [hneg] at hj
        refine mul_left_cancel₀ (neg_ne_zero.mpr hi₀) ?_
        calc
          -v₁.ofLp i₀ * v₀.ofLp j = v₁.ofLp i₀ * v₁.ofLp j := hj
          _ = -v₁.ofLp i₀ * (-v₁).ofLp j := by simp [PiLp.neg_apply]
  · rcases h with rfl | rfl
    · rfl
    · rw [map_neg, inner_neg_neg]

/-- Two vectors induce the same quadratic form on all real symmetric matrices annihilating `g ≠ 0`
if and only if `v₀ = ±v₁ + α • g` for some `α ∈ ℝ`. -/
theorem exists_smul_add_of_forall_isSymm_ker_inner_eq {D : ℕ}
    (v₀ v₁ : EuclideanSpace ℝ (Fin D)) {g : EuclideanSpace ℝ (Fin D)} (hg : g ≠ 0) :
    (∀ B : Matrix (Fin D) (Fin D) ℝ, B.IsSymm → B.toEuclideanLin g = 0 →
      ⟪v₀, B.toEuclideanLin v₀⟫_ℝ = ⟪v₁, B.toEuclideanLin v₁⟫_ℝ) ↔
      ∃ α : ℝ, v₀ = v₁ + α • g ∨ v₀ = -v₁ + α • g := by
  have hg_norm : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)
  let P : Matrix (Fin D) (Fin D) ℝ := 1 - (‖g‖ ^ 2)⁻¹ • rankOneMatrix g g
  have hP_symm : P.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      rankOneMatrix_transpose]
  have hPg : P.toEuclideanLin g = 0 := by
    dsimp [P]; rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, toEuclideanLin_rankOneMatrix, real_inner_self_eq_norm_sq,
      smul_smul, inv_mul_cancel₀ hg_norm, one_smul, sub_self]
  have hPx : ∀ x : EuclideanSpace ℝ (Fin D),
      P.toEuclideanLin x = x - (⟪g, x⟫_ℝ / ‖g‖ ^ 2) • g := fun x ↦ by
    dsimp [P]; rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      toEuclideanLin_one_apply, toEuclideanLin_rankOneMatrix, smul_smul, div_eq_inv_mul]
  refine ⟨fun h ↦ ?_, fun ⟨α, hα⟩ B hB hBg ↦ ?_⟩
  · have hA_all : ∀ A : Matrix (Fin D) (Fin D) ℝ, A.IsSymm →
        ⟪P.toEuclideanLin v₀, A.toEuclideanLin (P.toEuclideanLin v₀)⟫_ℝ =
          ⟪P.toEuclideanLin v₁, A.toEuclideanLin (P.toEuclideanLin v₁)⟫_ℝ := fun A hA ↦ by
      let B : Matrix (Fin D) (Fin D) ℝ := P * A * P
      have hB_symm : B.IsSymm := by
        rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul, hP_symm.eq, hA.eq]
        exact (Matrix.mul_assoc P A P).symm
      have hB_apply : ∀ x : EuclideanSpace ℝ (Fin D),
          B.toEuclideanLin x = P.toEuclideanLin (A.toEuclideanLin (P.toEuclideanLin x)) :=
        fun x ↦ by simp [B, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]
      have hB_inner : ∀ x : EuclideanSpace ℝ (Fin D),
          ⟪x, B.toEuclideanLin x⟫_ℝ =
            ⟪P.toEuclideanLin x, A.toEuclideanLin (P.toEuclideanLin x)⟫_ℝ := fun x ↦ by
        rw [hB_apply]
        exact ((Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (Matrix.isHermitian_iff_isSymm.mpr hP_symm)) x _).symm
      have heq := h B hB_symm (by rw [hB_apply, hPg, map_zero, map_zero])
      rwa [hB_inner v₀, hB_inner v₁] at heq
    have hdecomp : ∀ x : EuclideanSpace ℝ (Fin D),
        x = P.toEuclideanLin x + (⟪g, x⟫_ℝ / ‖g‖ ^ 2) • g := fun x ↦ by rw [hPx]; abel
    rcases (eq_or_eq_neg_of_forall_isSymm_inner_eq
        (P.toEuclideanLin v₀) (P.toEuclideanLin v₁)).mp hA_all with hpos | hneg
    · refine ⟨⟪g, v₀⟫_ℝ / ‖g‖ ^ 2 - ⟪g, v₁⟫_ℝ / ‖g‖ ^ 2, Or.inl ?_⟩
      calc
        v₀ = P.toEuclideanLin v₀ + (⟪g, v₀⟫_ℝ / ‖g‖ ^ 2) • g := hdecomp v₀
        _ = (P.toEuclideanLin v₁ + (⟪g, v₁⟫_ℝ / ‖g‖ ^ 2) • g) +
              (⟪g, v₀⟫_ℝ / ‖g‖ ^ 2 - ⟪g, v₁⟫_ℝ / ‖g‖ ^ 2) • g := by
            rw [hpos, add_assoc, ← add_smul]; congr 2; ring
        _ = v₁ + (⟪g, v₀⟫_ℝ / ‖g‖ ^ 2 - ⟪g, v₁⟫_ℝ / ‖g‖ ^ 2) • g := by rw [← hdecomp v₁]
    · refine ⟨⟪g, v₀⟫_ℝ / ‖g‖ ^ 2 + ⟪g, v₁⟫_ℝ / ‖g‖ ^ 2, Or.inr ?_⟩
      calc
        v₀ = P.toEuclideanLin v₀ + (⟪g, v₀⟫_ℝ / ‖g‖ ^ 2) • g := hdecomp v₀
        _ = -(P.toEuclideanLin v₁ + (⟪g, v₁⟫_ℝ / ‖g‖ ^ 2) • g) +
              (⟪g, v₀⟫_ℝ / ‖g‖ ^ 2 + ⟪g, v₁⟫_ℝ / ‖g‖ ^ 2) • g := by
            rw [hneg, neg_add, ← neg_smul, add_assoc, ← add_smul]; congr 2; ring
        _ = -v₁ + (⟪g, v₀⟫_ℝ / ‖g‖ ^ 2 + ⟪g, v₁⟫_ℝ / ‖g‖ ^ 2) • g := by rw [← hdecomp v₁]
  · have hshift : ∀ w : EuclideanSpace ℝ (Fin D),
        ⟪w + α • g, B.toEuclideanLin (w + α • g)⟫_ℝ = ⟪w, B.toEuclideanLin w⟫_ℝ := fun w ↦ by
      have hgw : ⟪g, B.toEuclideanLin w⟫_ℝ = 0 := by
        rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr
          (Matrix.isHermitian_iff_isSymm.mpr hB)) g w, hBg, inner_zero_left]
      rw [map_add, map_smul, hBg, smul_zero, add_zero, inner_add_left, inner_smul_left,
        RCLike.conj_to_real, hgw, mul_zero, add_zero]
    rcases hα with rfl | rfl
    · exact hshift v₁
    · rw [hshift (-v₁), map_neg, inner_neg_neg]

end QuadraticUniqueness

/-! ### 5. Global Condition-Number Optimality -/

section ConditionNumberOptimality

/-- Kantorovich condition-number lower bound: for any positive-definite `M` mapping `g` to `y`
with `⟪y, g⟫ > 0`, `λ_max(M) / λ_min(M) ≥ (1 + |sin ψ|) / (1 - |sin ψ|)`. -/
theorem le_condNum_of_posDef_toEuclideanLin_eq {D : ℕ} (hD : 1 ≤ D)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {y g : EuclideanSpace ℝ (Fin D)}
    (hMg : M.toEuclideanLin g = y) (hyg : 0 < ⟪y, g⟫_ℝ) :
    (1 + |Real.sin (InnerProductGeometry.angle y g)|) /
        (1 - |Real.sin (InnerProductGeometry.angle y g)|) ≤
      @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian /
        @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian := by
  have hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  set lmax := @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ hne M hM.isHermitian
  set lmin := @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne M hM.isHermitian
  have hmin_pos : 0 < lmin := @Matrix.PosDef.minEigenvalue_pos ℝ (Fin D) _ _ _ hne M hM
  have hmin_le_max : lmin ≤ lmax :=
    @Matrix.IsHermitian.minEigenvalue_le_maxEigenvalue ℝ (Fin D) _ _ _ hne M hM.isHermitian
  have hmax_pos : 0 < lmax := hmin_pos.trans_le hmin_le_max
  have hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
  let b := hT.eigenvectorBasis finrank_euclideanSpace
  let μ : Fin (Fintype.card (Fin D)) → ℝ := hM.isHermitian.eigenvalues₀
  have hw : ∀ i, M.toEuclideanLin (b i) = (μ i : ℝ) • b i := fun i ↦
    hT.apply_eigenvectorBasis finrank_euclideanSpace i
  have hy_norm : ‖y‖ ^ 2 = ∑ i, ‖μ i‖ ^ 2 * ‖b.repr g i‖ ^ 2 := by
    rw [← hMg]; exact LinearMap.sq_norm_apply_eq_sum_of_eigenbasis M.toEuclideanLin b hw g
  have hyg_sum : ⟪y, g⟫_ℝ = ∑ i, μ i * ‖b.repr g i‖ ^ 2 := by
    have hsum := hT.re_inner_apply_self_eq_sum_eigenvalues_mul_sq finrank_euclideanSpace g
    rw [RCLike.re_to_real] at hsum; rw [← hMg]; exact hsum
  have hg_norm : ‖g‖ ^ 2 = ∑ i, ‖b.repr g i‖ ^ 2 := by
    simp_rw [b.repr_apply_apply]; exact (b.sum_sq_norm_inner_right g).symm
  have hkant : ‖y‖ ^ 2 + lmin * lmax * ‖g‖ ^ 2 ≤ (lmin + lmax) * ⟪y, g⟫_ℝ := by
    rw [hy_norm, hg_norm, hyg_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hlo : lmin ≤ μ i :=
      @Matrix.IsHermitian.minEigenvalue_le_eigenvalues₀ ℝ (Fin D) _ _ _ hne M hM.isHermitian i
    have hhi : μ i ≤ lmax :=
      @Matrix.IsHermitian.eigenvalues₀_le_maxEigenvalue ℝ (Fin D) _ _ _ hne M hM.isHermitian i
    rw [Real.norm_eq_abs, sq_abs]
    have hquad : μ i ^ 2 + lmin * lmax ≤ (lmin + lmax) * μ i := by nlinarith
    calc
      μ i ^ 2 * ‖b.repr g i‖ ^ 2 + lmin * lmax * ‖b.repr g i‖ ^ 2
          = (μ i ^ 2 + lmin * lmax) * ‖b.repr g i‖ ^ 2 := by ring
      _ ≤ ((lmin + lmax) * μ i) * ‖b.repr g i‖ ^ 2 := mul_le_mul_of_nonneg_right hquad (sq_nonneg _)
      _ = (lmin + lmax) * (μ i * ‖b.repr g i‖ ^ 2) := by ring
  have hamgm : 4 * (lmin * lmax * ‖g‖ ^ 2 * ‖y‖ ^ 2) ≤ (‖y‖ ^ 2 + lmin * lmax * ‖g‖ ^ 2) ^ 2 := by
    nlinarith [sq_nonneg (‖y‖ ^ 2 - lmin * lmax * ‖g‖ ^ 2)]
  have hsq_le : (‖y‖ ^ 2 + lmin * lmax * ‖g‖ ^ 2) ^ 2 ≤ ((lmin + lmax) * ⟪y, g⟫_ℝ) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hkant 2
  have hcombined : 4 * lmin * lmax * ‖y‖ ^ 2 * ‖g‖ ^ 2 ≤ (lmin + lmax) ^ 2 * ⟪y, g⟫_ℝ ^ 2 := by
    linarith
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr (left_ne_zero_of_inner_pos hyg)
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (right_ne_zero_of_inner_pos hyg)
  set ψ := InnerProductGeometry.angle y g; set κ := lmax / lmin
  have hκ_ge1 : 1 ≤ κ := (one_le_div hmin_pos).mpr hmin_le_max
  have hcos_bound : 4 * κ ≤ (κ + 1) ^ 2 * Real.cos ψ ^ 2 := by
    rw [(InnerProductGeometry.cos_angle_mul_norm_mul_norm y g).symm] at hcombined
    have hden_pos : 0 < lmin ^ 2 * ‖y‖ ^ 2 * ‖g‖ ^ 2 := by positivity
    have hdiv := div_le_div_of_nonneg_right hcombined hden_pos.le
    have hmin0 := hmin_pos.ne'; have hy0 := hy_pos.ne'; have hg0 := hg_pos.ne'
    have hlhs : 4 * lmin * lmax * ‖y‖ ^ 2 * ‖g‖ ^ 2 / (lmin ^ 2 * ‖y‖ ^ 2 * ‖g‖ ^ 2) = 4 * κ := by
      dsimp [κ]; field_simp
    have hrhs : (lmin + lmax) ^ 2 * (Real.cos ψ * (‖y‖ * ‖g‖)) ^ 2 /
        (lmin ^ 2 * ‖y‖ ^ 2 * ‖g‖ ^ 2) = (κ + 1) ^ 2 * Real.cos ψ ^ 2 := by
      dsimp [κ]; field_simp; ring
    rwa [hlhs, hrhs] at hdiv
  have hsin_sq : ((κ + 1) * |Real.sin ψ|) ^ 2 ≤ (κ - 1) ^ 2 := by
    rw [mul_pow, sq_abs]; have hpyth := Real.cos_sq_add_sin_sq ψ
    have hid : (κ + 1) ^ 2 * Real.sin ψ ^ 2 = (κ + 1) ^ 2 - (κ + 1) ^ 2 * Real.cos ψ ^ 2 := by
      calc
        (κ + 1) ^ 2 * Real.sin ψ ^ 2 = (κ + 1) ^ 2 * (1 - Real.cos ψ ^ 2) := by
          rw [← hpyth]; ring
        _ = (κ + 1) ^ 2 - (κ + 1) ^ 2 * Real.cos ψ ^ 2 := by ring
    linarith
  have hsin_lin : (κ + 1) * |Real.sin ψ| ≤ κ - 1 := by
    have hκ1 : 0 ≤ κ - 1 := sub_nonneg.mpr hκ_ge1
    have hκp : 0 ≤ (κ + 1) * |Real.sin ψ| := by positivity
    nlinarith [sq_nonneg ((κ - 1) - (κ + 1) * |Real.sin ψ|)]
  rw [div_le_iff₀ (sub_pos.mpr (abs_sin_angle_lt_one_of_inner_pos hyg))]; linarith

/-- Global condition-number optimality of `gammaMetric y g 1`: for every positive-definite `M`
satisfying `M g = y` with `⟪y, g⟫ > 0`, `κ(gammaMetric y g 1) ≤ κ(M)`. -/
theorem condNum_gammaMetric_one_le {D : ℕ} (hD : 1 ≤ D)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {y g : EuclideanSpace ℝ (Fin D)}
    (hMg : M.toEuclideanLin g = y) (hyg : 0 < ⟪y, g⟫_ℝ) :
    Matrix.condNum (gammaMetric y g 1) ≤ Matrix.condNum M := by
  rw [condNum_gammaMetric_one hD hyg, condNum_eq_maxEigenvalue_div_minEigenvalue hD hM]
  exact le_condNum_of_posDef_toEuclideanLin_eq hD hM hMg hyg

end ConditionNumberOptimality

/-! ### 6. Extremal Eigenvalue Bounds, Sharp Parallel Characterization, and Parameter Limits -/

section ExtremalEigenvalueBounds

private lemma inv_toEuclideanLin_of_posDef_eq {D : ℕ} {M : Matrix (Fin D) (Fin D) ℝ}
    (hM : M.PosDef) {y g : EuclideanSpace ℝ (Fin D)} (hMg : M.toEuclideanLin g = y) :
    M⁻¹.toEuclideanLin y = g := by
  rw [← hMg]; apply WithLp.ofLp_injective 2; change M⁻¹ *ᵥ (M *ᵥ g.ofLp) = g.ofLp
  rw [Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM.isUnit),
    Matrix.one_mulVec]

/-- Universal upper bound on the minimum eigenvalue: `λ_min(M) ≤ (‖y‖ / ‖g‖) cos ψ`. -/
theorem minEigenvalue_le_norm_div_mul_cos_angle {D : ℕ} (hD : 1 ≤ D)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {y g : EuclideanSpace ℝ (Fin D)}
    (hMg : M.toEuclideanLin g = y) (hyg : 0 < ⟪y, g⟫_ℝ) :
    @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian ≤
      (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g) := by
  have hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hray := @Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner ℝ (Fin D) _ _ _ hne
    M hM.isHermitian g
  rw [RCLike.re_to_real, hMg, real_inner_comm] at hray
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (right_ne_zero_of_inner_pos hyg))
  rw [norm_div_mul_cos_angle_eq hyg]; exact (le_div_iff₀ hg_pos).mpr hray

/-- Universal lower bound on the maximum eigenvalue: `‖y‖ / (‖g‖ cos ψ) ≤ λ_max(M)`. -/
theorem norm_div_mul_cos_angle_le_maxEigenvalue {D : ℕ} (hD : 1 ≤ D)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {y g : EuclideanSpace ℝ (Fin D)}
    (hMg : M.toEuclideanLin g = y) (hyg : 0 < ⟪y, g⟫_ℝ) :
    ‖y‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle y g)) ≤
      @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian := by
  have hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hgy : 0 < ⟪g, y⟫_ℝ := by rwa [real_inner_comm]
  have hinv_le :=
    minEigenvalue_le_norm_div_mul_cos_angle hD hM.inv (inv_toEuclideanLin_of_posDef_eq hM hMg) hgy
  rw [@Matrix.PosDef.minEigenvalue_inv ℝ (Fin D) _ _ _ hne M hM,
    InnerProductGeometry.angle_comm] at hinv_le
  have hmax_pos : 0 < @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ hne M hM.isHermitian :=
    lt_of_lt_of_le (@Matrix.PosDef.minEigenvalue_pos ℝ (Fin D) _ _ _ hne M hM)
      (@Matrix.IsHermitian.minEigenvalue_le_maxEigenvalue ℝ (Fin D) _ _ _ hne M hM.isHermitian)
  have hle := inv_anti₀ (inv_pos.mpr hmax_pos) hinv_le
  rw [inv_inv] at hle; refine le_trans ?_ hle
  have hy0 := norm_ne_zero_iff.mpr (left_ne_zero_of_inner_pos hyg)
  have hg0 := norm_ne_zero_iff.mpr (right_ne_zero_of_inner_pos hyg)
  have hc0 : Real.cos (InnerProductGeometry.angle y g) ≠ 0 :=
    (cos_angle_pos_of_inner_pos hyg).1.ne'
  field_simp; exact le_rfl

private lemma eq_smul_of_inner_eq_minEigenvalue_mul_norm_sq {D : ℕ} (hD : 1 ≤ D)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin D))
    (heq : ⟪x, M.toEuclideanLin x⟫_ℝ =
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM * ‖x‖ ^ 2) :
    M.toEuclideanLin x =
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM • x := by
  have hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  set lmin := @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ hne M hM
  set v := M.toEuclideanLin x - lmin • x
  have hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM
  set C := ⟪v, M.toEuclideanLin v⟫_ℝ - lmin * ‖v‖ ^ 2
  have hC_nonneg : 0 ≤ C := by
    have hray :=
      @Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner ℝ (Fin D) _ _ _ hne M hM v
    rw [RCLike.re_to_real] at hray; dsimp [C]; linarith
  let t : ℝ := -‖v‖ ^ 2 / (C + 1)
  have hray_t := @Matrix.IsHermitian.minEigenvalue_mul_norm_sq_le_re_inner ℝ (Fin D) _ _ _ hne
    M hM (x + t • v)
  rw [RCLike.re_to_real] at hray_t
  have hexp : ⟪x + t • v, M.toEuclideanLin (x + t • v)⟫_ℝ - lmin * ‖x + t • v‖ ^ 2 =
      2 * t * ‖v‖ ^ 2 + t ^ 2 * C := by
    have hxv : ⟪x, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin x⟫_ℝ := by
      rw [← hsym x v, real_inner_comm]
    have hv_norm : ‖v‖ ^ 2 = ⟪v, M.toEuclideanLin x⟫_ℝ - lmin * ⟪v, x⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq]; dsimp [v]; rw [inner_sub_right, inner_smul_right]
    have hnorm_xtv : ‖x + t • v‖ ^ 2 = ‖x‖ ^ 2 + 2 * t * ⟪v, x⟫_ℝ + t ^ 2 * ‖v‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
        inner_smul_left, inner_smul_left, inner_smul_right, inner_smul_right,
        real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_comm x v]
      simp only [RCLike.conj_to_real]; ring
    dsimp [C]
    rw [map_add, map_smul, inner_add_left, inner_add_right, inner_add_right, inner_smul_left,
      inner_smul_left, inner_smul_right, inner_smul_right, hxv, hnorm_xtv, heq, hv_norm]
    simp only [RCLike.conj_to_real]; ring
  have hC1_pos : 0 < C + 1 := by linarith
  have hval : 2 * t * ‖v‖ ^ 2 + t ^ 2 * C = -(‖v‖ ^ 4 * (C + 2)) / (C + 1) ^ 2 := by
    dsimp [t]; have hden0 := hC1_pos.ne'; field_simp; ring
  have hnonneg_t : 0 ≤ -(‖v‖ ^ 4 * (C + 2)) / (C + 1) ^ 2 := by linarith
  have hmul_le : ‖v‖ ^ 4 * (C + 2) ≤ 0 := by
    rcases div_nonneg_iff.mp hnonneg_t with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact neg_nonneg.mp h1
    · exfalso; linarith [sq_pos_of_pos hC1_pos]
  have hmul_zero : ‖v‖ ^ 4 * (C + 2) = 0 :=
    le_antisymm hmul_le (mul_nonneg (by positivity) (by linarith))
  have hv4_zero : ‖v‖ ^ 4 = 0 := (mul_eq_zero.mp hmul_zero).resolve_right (by linarith)
  have hv_norm0 : ‖v‖ = 0 := by_contra fun h ↦ pow_ne_zero 4 h hv4_zero
  exact sub_eq_zero.mp (norm_eq_zero.mp hv_norm0)

/-- Strict upper bound on `λ_min(M)` when `y` and `g` are not parallel:
`λ_min(M) < (‖y‖ / ‖g‖) cos ψ`. -/
theorem minEigenvalue_lt_of_not_parallel {D : ℕ} (hD : 1 ≤ D)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {y g : EuclideanSpace ℝ (Fin D)}
    (hMg : M.toEuclideanLin g = y) (hyg : 0 < ⟪y, g⟫_ℝ)
    (hnp : ¬ ∃ c : ℝ, y = c • g) :
    @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian <
      (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g) := by
  refine lt_of_le_of_ne (minEigenvalue_le_norm_div_mul_cos_angle hD hM hMg hyg) ?_
  intro heq
  have hg_pos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (right_ne_zero_of_inner_pos hyg))
  have hinner_eq : ⟪g, M.toEuclideanLin g⟫_ℝ =
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
        M hM.isHermitian * ‖g‖ ^ 2 := by
    rw [hMg, real_inner_comm, heq, norm_div_mul_cos_angle_eq hyg, div_mul_cancel₀ _ hg_pos.ne']
  have heig := eq_smul_of_inner_eq_minEigenvalue_mul_norm_sq hD hM.isHermitian g hinner_eq
  rw [hMg] at heig; exact hnp ⟨_, heig⟩

/-- Strict lower bound on `λ_max(M)` when `y` and `g` are not parallel:
`‖y‖ / (‖g‖ cos ψ) < λ_max(M)`. -/
theorem lt_maxEigenvalue_of_not_parallel {D : ℕ} (hD : 1 ≤ D)
    {M : Matrix (Fin D) (Fin D) ℝ} (hM : M.PosDef) {y g : EuclideanSpace ℝ (Fin D)}
    (hMg : M.toEuclideanLin g = y) (hyg : 0 < ⟪y, g⟫_ℝ)
    (hnp : ¬ ∃ c : ℝ, y = c • g) :
    ‖y‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle y g)) <
      @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian := by
  have hne : Nonempty (Fin D) := ⟨⟨0, by omega⟩⟩
  have hgy : 0 < ⟪g, y⟫_ℝ := by rwa [real_inner_comm]
  have hnp' : ¬ ∃ c : ℝ, g = c • y := by
    rintro ⟨c, rfl⟩
    have hc_pos : 0 < c := pos_of_mul_pos_left
      (by simpa [inner_smul_right, real_inner_self_eq_norm_sq] using hyg) (sq_nonneg _)
    exact hnp ⟨c⁻¹, by rw [smul_smul, inv_mul_cancel₀ hc_pos.ne', one_smul]⟩
  have hinv_lt :=
    minEigenvalue_lt_of_not_parallel hD hM.inv (inv_toEuclideanLin_of_posDef_eq hM hMg) hgy hnp'
  rw [@Matrix.PosDef.minEigenvalue_inv ℝ (Fin D) _ _ _ hne M hM,
    InnerProductGeometry.angle_comm] at hinv_lt
  have hmax_pos : 0 < @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ hne M hM.isHermitian :=
    lt_of_lt_of_le (@Matrix.PosDef.minEigenvalue_pos ℝ (Fin D) _ _ _ hne M hM)
      (@Matrix.IsHermitian.minEigenvalue_le_maxEigenvalue ℝ (Fin D) _ _ _ hne M hM.isHermitian)
  have hlt := inv_strictAnti₀ (inv_pos.mpr hmax_pos) hinv_lt
  rw [inv_inv] at hlt; refine lt_of_eq_of_lt ?_ hlt
  have hy0 := norm_ne_zero_iff.mpr (left_ne_zero_of_inner_pos hyg)
  have hg0 := norm_ne_zero_iff.mpr (right_ne_zero_of_inner_pos hyg)
  have hc0 : Real.cos (InnerProductGeometry.angle y g) ≠ 0 :=
    (cos_angle_pos_of_inner_pos hyg).1.ne'
  field_simp

/-- Attainment of `λ_min(M) = (‖y‖ / ‖g‖) cos ψ` when `y` and `g` are parallel
(`M = gammaMetric y g 2`). -/
theorem exists_posDef_minEigenvalue_eq_of_parallel {D : ℕ} (hD : 1 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) (hpar : ∃ c : ℝ, y = c • g) :
    ∃ M : Matrix (Fin D) (Fin D) ℝ, ∃ hM : M.PosDef,
      M.toEuclideanLin g = y ∧
        @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian =
          (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g) := by
  refine ⟨gammaMetric y g 2, posDef_gammaMetric hyg two_pos,
    toEuclideanLin_gammaMetric_self hyg 2, ?_⟩
  rcases eq_or_lt_of_le hD with rfl | hD2
  · exact minEigenvalue_gammaMetric_fin_one hyg 2
  · rw [minEigenvalue_gammaMetric hD2 hyg two_pos, (cos_angle_eq_one_iff_parallel hyg).mpr hpar]
    have hsqrt : Real.sqrt ((1 + (2 : ℝ)) ^ 2 - 4 * 2 * 1 ^ 2) = 1 := by norm_num
    rw [hsqrt]; ring

/-- Attainment of `λ_max(M) = ‖y‖ / (‖g‖ cos ψ)` when `y` and `g` are parallel
(`M = gammaMetric y g (1 / 2)`). -/
theorem exists_posDef_maxEigenvalue_eq_of_parallel {D : ℕ} (hD : 1 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) (hpar : ∃ c : ℝ, y = c • g) :
    ∃ M : Matrix (Fin D) (Fin D) ℝ, ∃ hM : M.PosDef,
      M.toEuclideanLin g = y ∧
        @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian =
          ‖y‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle y g)) := by
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  have hcos1 : Real.cos (InnerProductGeometry.angle y g) = 1 :=
    (cos_angle_eq_one_iff_parallel hyg).mpr hpar
  refine ⟨gammaMetric y g (1 / 2), posDef_gammaMetric hyg hhalf,
    toEuclideanLin_gammaMetric_self hyg (1 / 2), ?_⟩
  rcases eq_or_lt_of_le hD with rfl | hD2
  · rw [maxEigenvalue_gammaMetric_fin_one hyg (1 / 2), hcos1]; ring
  · rw [maxEigenvalue_gammaMetric hD2 hyg hhalf, hcos1]
    have hsqrt : Real.sqrt ((1 + (1 / 2 : ℝ)) ^ 2 - 4 * (1 / 2) * 1 ^ 2) = 1 / 2 := by
      have hid : (1 + (1 / 2 : ℝ)) ^ 2 - 4 * (1 / 2) * 1 ^ 2 = (1 / 2 : ℝ) ^ 2 := by norm_num
      rw [hid, Real.sqrt_sq (by norm_num)]
    rw [hsqrt]; ring

/-- Sharp characterization: `λ_min(M) < (‖y‖ / ‖g‖) cos ψ` holds for every positive-definite
metric `M` with `M g = y` if and only if `y` and `g` are not parallel. -/
theorem forall_posDef_minEigenvalue_lt_iff_not_parallel {D : ℕ} (hD : 1 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) :
    (∀ (M : Matrix (Fin D) (Fin D) ℝ) (hM : M.PosDef), M.toEuclideanLin g = y →
      @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian <
        (‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g)) ↔ ¬ ∃ c : ℝ, y = c • g := by
  refine ⟨fun hall hpar ↦ ?_,
    fun hnp M hM hMg ↦ minEigenvalue_lt_of_not_parallel hD hM hMg hyg hnp⟩
  obtain ⟨M, hM, hMg, heq⟩ := exists_posDef_minEigenvalue_eq_of_parallel hD hyg hpar
  exact lt_irrefl _ (heq ▸ hall M hM hMg)

/-- Sharp characterization: `λ_max(M) > ‖y‖ / (‖g‖ cos ψ)` holds for every positive-definite
metric `M` with `M g = y` if and only if `y` and `g` are not parallel. -/
theorem forall_posDef_maxEigenvalue_gt_iff_not_parallel {D : ℕ} (hD : 1 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) :
    (∀ (M : Matrix (Fin D) (Fin D) ℝ) (hM : M.PosDef), M.toEuclideanLin g = y →
      ‖y‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle y g)) <
        @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ M hM.isHermitian) ↔
      ¬ ∃ c : ℝ, y = c • g := by
  refine ⟨fun hall hpar ↦ ?_,
    fun hnp M hM hMg ↦ lt_maxEigenvalue_of_not_parallel hD hM hMg hyg hnp⟩
  obtain ⟨M, hM, hMg, heq⟩ := exists_posDef_maxEigenvalue_eq_of_parallel hD hyg hpar
  exact lt_irrefl _ (heq ▸ hall M hM hMg)

private lemma rationalize_one_add_sub_sqrt {γ c : ℝ} (hγ : 0 < γ) (hc_pos : 0 < c) (hc_le : c ≤ 1) :
    (1 + γ) - Real.sqrt ((1 + γ) ^ 2 - 4 * γ * c ^ 2) =
      4 * γ * c ^ 2 / ((1 + γ) + Real.sqrt ((1 + γ) ^ 2 - 4 * γ * c ^ 2)) := by
  have hrad_nonneg : 0 ≤ (1 + γ) ^ 2 - 4 * γ * c ^ 2 := by
    have hid : (1 + γ) ^ 2 - 4 * γ * c ^ 2 = (1 - γ) ^ 2 + 4 * γ * (1 - c ^ 2) := by ring
    rw [hid]; have h1 : 0 ≤ 1 - c ^ 2 := by nlinarith
    positivity
  set S := Real.sqrt ((1 + γ) ^ 2 - 4 * γ * c ^ 2)
  have hS_sq : S ^ 2 = (1 + γ) ^ 2 - 4 * γ * c ^ 2 := Real.sq_sqrt hrad_nonneg
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hsum_pos : 0 < (1 + γ) + S := by linarith
  rw [eq_div_iff hsum_pos.ne']
  calc ((1 + γ) - S) * ((1 + γ) + S) = (1 + γ) ^ 2 - S ^ 2 := by ring
    _ = 4 * γ * c ^ 2 := by rw [hS_sq]; ring

/-- Asymptotic attainment of the minimum-eigenvalue upper bound as `γ → +∞`:
`lim_{γ → ∞} λ_min(gammaMetric y g γ) = (‖y‖ / ‖g‖) cos ψ`. -/
theorem tendsto_minEigenvalue_gammaMetric_atTop {D : ℕ} (hD : 2 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) :
    Filter.Tendsto
      (fun γ ↦ @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
        (gammaMetric y g γ) (isHermitian_gammaMetric y g γ))
      Filter.atTop (nhds ((‖y‖ / ‖g‖) * Real.cos (InnerProductGeometry.angle y g))) := by
  set c := Real.cos (InnerProductGeometry.angle y g)
  have hc_pos : 0 < c := (cos_angle_pos_of_inner_pos hyg).1
  have hc_le : c ≤ 1 := (cos_angle_pos_of_inner_pos hyg).2
  have hg_pos : 0 < ‖g‖ := norm_pos_iff.mpr (right_ne_zero_of_inner_pos hyg)
  let f : ℝ → ℝ := fun γ ↦
    ((‖y‖ / ‖g‖) * c) * (2 / (γ⁻¹ + 1 + Real.sqrt ((γ⁻¹ + 1) ^ 2 - 4 * γ⁻¹ * c ^ 2)))
  have hcongr : (fun γ ↦ @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
      (gammaMetric y g γ) (isHermitian_gammaMetric y g γ)) =ᶠ[Filter.atTop] f := by
    refine Filter.eventuallyEq_of_mem (Filter.eventually_gt_atTop 0) fun γ hγ ↦ ?_
    have hγ_pos : 0 < γ := hγ
    rw [minEigenvalue_gammaMetric hD hyg hγ_pos, rationalize_one_add_sub_sqrt hγ_pos hc_pos hc_le]
    set S := Real.sqrt ((1 + γ) ^ 2 - 4 * γ * c ^ 2)
    change (‖y‖ / (2 * ‖g‖ * c)) * (4 * γ * c ^ 2 / ((1 + γ) + S)) =
      ((‖y‖ / ‖g‖) * c) * (2 / (γ⁻¹ + 1 + Real.sqrt ((γ⁻¹ + 1) ^ 2 - 4 * γ⁻¹ * c ^ 2)))
    have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
    have hsum_pos : 0 < (1 + γ) + S := by linarith
    have hS_inv : γ⁻¹ * S = Real.sqrt ((γ⁻¹ + 1) ^ 2 - 4 * γ⁻¹ * c ^ 2) := by
      have h1 : γ⁻¹ * S = Real.sqrt (γ⁻¹ ^ 2 * ((1 + γ) ^ 2 - 4 * γ * c ^ 2)) := by
        rw [Real.sqrt_mul (sq_nonneg γ⁻¹), Real.sqrt_sq (inv_nonneg.mpr hγ_pos.le)]
      rw [h1]; congr 1; have hγ0 := hγ_pos.ne'; field_simp
    have hγ0 := hγ_pos.ne'; have hg0 := hg_pos.ne'; have hc0 := hc_pos.ne'
    have hden_eq : γ⁻¹ + 1 + Real.sqrt ((γ⁻¹ + 1) ^ 2 - 4 * γ⁻¹ * c ^ 2) =
        γ⁻¹ * ((1 + γ) + S) := by rw [← hS_inv]; field_simp
    rw [hden_eq]; have hsum0 := hsum_pos.ne'; field_simp; ring
  refine Filter.Tendsto.congr' hcongr.symm ?_
  have hinv : Filter.Tendsto (fun γ : ℝ ↦ γ⁻¹) Filter.atTop (nhds 0) := tendsto_inv_atTop_zero
  have h1 := hinv.add (tendsto_const_nhds (x := (1 : ℝ)))
  have h2 := (h1.pow 2).sub
    (((tendsto_const_nhds (x := (4 : ℝ))).mul hinv).mul (tendsto_const_nhds (x := c ^ 2)))
  have h3 := (Real.continuous_sqrt.tendsto _).comp h2
  have hden : Filter.Tendsto
      (fun γ : ℝ ↦ γ⁻¹ + 1 + Real.sqrt ((γ⁻¹ + 1) ^ 2 - 4 * γ⁻¹ * c ^ 2))
      Filter.atTop (nhds 2) := by
    convert h1.add h3 using 2
    · rfl
    · simp; norm_num
  have hlim := (tendsto_const_nhds (x := (‖y‖ / ‖g‖) * c)).mul
    ((tendsto_const_nhds (x := (2 : ℝ))).div hden (by norm_num : (2 : ℝ) ≠ 0))
  rw [div_self (by norm_num : (2 : ℝ) ≠ 0), mul_one] at hlim
  exact hlim

/-- Asymptotic attainment of the maximum-eigenvalue lower bound as `γ → 0⁺`:
`lim_{γ → 0⁺} λ_max(gammaMetric y g γ) = ‖y‖ / (‖g‖ cos ψ)`. -/
theorem tendsto_maxEigenvalue_gammaMetric_nhdsWithin_zero {D : ℕ} (hD : 2 ≤ D)
    {y g : EuclideanSpace ℝ (Fin D)} (hyg : 0 < ⟪y, g⟫_ℝ) :
    Filter.Tendsto
      (fun γ ↦ @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
        (gammaMetric y g γ) (isHermitian_gammaMetric y g γ))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (‖y‖ / (‖g‖ * Real.cos (InnerProductGeometry.angle y g)))) := by
  set c := Real.cos (InnerProductGeometry.angle y g)
  let f : ℝ → ℝ := fun γ ↦
    (‖y‖ / (2 * ‖g‖ * c)) * ((1 + γ) + Real.sqrt ((1 + γ) ^ 2 - 4 * γ * c ^ 2))
  have hcongr : (fun γ ↦ @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
      (gammaMetric y g γ) (isHermitian_gammaMetric y g γ)) =ᶠ[nhdsWithin 0 (Set.Ioi 0)] f :=
    Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun γ hγ ↦ maxEigenvalue_gammaMetric hD hyg hγ
  refine Filter.Tendsto.congr' hcongr.symm ?_
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf0 : f 0 = ‖y‖ / (‖g‖ * c) := by dsimp [f]; norm_num; ring
  rw [← hf0]; exact hf_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds

end ExtremalEigenvalueBounds

/-! ### 7. Orthogonal-Angle Metric Asymptotics (`ψ → ±π / 2`) -/

section OrthogonalAsymptotics

private lemma tendsto_inv_cos_angle_atTop {D : ℕ} {α : Type*} {l : Filter α}
    {y_seq g_seq : α → EuclideanSpace ℝ (Fin D)} (hyg : ∀ n, 0 < ⟪y_seq n, g_seq n⟫_ℝ)
    (hcos : Filter.Tendsto (fun n ↦ Real.cos (InnerProductGeometry.angle (y_seq n) (g_seq n)))
      l (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ (Real.cos (InnerProductGeometry.angle (y_seq n) (g_seq n)))⁻¹)
      l Filter.atTop :=
  (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hcos
    (Filter.Eventually.of_forall
      fun n ↦ (cos_angle_pos_of_inner_pos (hyg n)).1)).inv_tendsto_nhdsGT_zero

/-- As `cos ψ → 0⁺` for fixed positive vector norms `‖y_n‖ = r_y` and `‖g_n‖ = r_g` and fixed
`γ > 0`, the smallest eigenvalue `λ_min(gammaMetric y_n g_n γ)` tends to `0`. -/
theorem tendsto_minEigenvalue_gammaMetric_zero_of_cos_tendsto_zero {D : ℕ} (hD : 2 ≤ D)
    {α : Type*} {l : Filter α} {r_y r_g γ : ℝ} (hry : 0 < r_y) (hrg : 0 < r_g) (hγ : 0 < γ)
    {y_seq g_seq : α → EuclideanSpace ℝ (Fin D)}
    (hy_norm : ∀ n, ‖y_seq n‖ = r_y) (hg_norm : ∀ n, ‖g_seq n‖ = r_g)
    (hyg : ∀ n, 0 < ⟪y_seq n, g_seq n⟫_ℝ)
    (hcos : Filter.Tendsto (fun n ↦ Real.cos (InnerProductGeometry.angle (y_seq n) (g_seq n)))
      l (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ @Matrix.IsHermitian.minEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
        (gammaMetric (y_seq n) (g_seq n) γ) (isHermitian_gammaMetric (y_seq n) (g_seq n) γ))
      l (nhds 0) := by
  let upper : α → ℝ := fun n ↦
    ((r_y / r_g) * (2 * γ / (1 + γ))) * Real.cos (InnerProductGeometry.angle (y_seq n) (g_seq n))
  have hupper : Filter.Tendsto upper l (nhds 0) := by
    simpa [upper] using (tendsto_const_nhds (x := (r_y / r_g) * (2 * γ / (1 + γ)))).mul hcos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper
    (fun n ↦ (@Matrix.PosDef.minEigenvalue_pos ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩ _
      (posDef_gammaMetric (hyg n) hγ)).le) (fun n ↦ ?_)
  rw [minEigenvalue_gammaMetric hD (hyg n) hγ, hy_norm n, hg_norm n]
  set c := Real.cos (InnerProductGeometry.angle (y_seq n) (g_seq n))
  have hc_pos := (cos_angle_pos_of_inner_pos (hyg n)).1
  have hc_le := (cos_angle_pos_of_inner_pos (hyg n)).2
  rw [rationalize_one_add_sub_sqrt hγ hc_pos hc_le]
  set S := Real.sqrt ((1 + γ) ^ 2 - 4 * γ * c ^ 2)
  have hS_nonneg : 0 ≤ S := Real.sqrt_nonneg _
  have hsum_pos : 0 < (1 + γ) + S := by linarith
  have hrew : (r_y / (2 * r_g * c)) * (4 * γ * c ^ 2 / ((1 + γ) + S)) =
      ((r_y / r_g) * (2 * γ / ((1 + γ) + S))) * c := by
    have hrg0 := hrg.ne'; have hc0 := hc_pos.ne'; have hsum0 := hsum_pos.ne'; field_simp; ring
  rw [hrew]; dsimp [upper]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith))
    (div_nonneg hry.le hrg.le)) hc_pos.le

/-- As `cos ψ → 0⁺` for fixed positive vector norms `‖y_n‖ = r_y` and `‖g_n‖ = r_g` and fixed
`γ > 0`, the largest eigenvalue `λ_max(gammaMetric y_n g_n γ)` diverges to `+∞`. -/
theorem tendsto_maxEigenvalue_gammaMetric_atTop_of_cos_tendsto_zero {D : ℕ} (hD : 2 ≤ D)
    {α : Type*} {l : Filter α} {r_y r_g γ : ℝ} (hry : 0 < r_y) (hrg : 0 < r_g) (hγ : 0 < γ)
    {y_seq g_seq : α → EuclideanSpace ℝ (Fin D)}
    (hy_norm : ∀ n, ‖y_seq n‖ = r_y) (hg_norm : ∀ n, ‖g_seq n‖ = r_g)
    (hyg : ∀ n, 0 < ⟪y_seq n, g_seq n⟫_ℝ)
    (hcos : Filter.Tendsto (fun n ↦ Real.cos (InnerProductGeometry.angle (y_seq n) (g_seq n)))
      l (nhds 0)) :
    Filter.Tendsto
      (fun n ↦ @Matrix.IsHermitian.maxEigenvalue ℝ (Fin D) _ _ _ ⟨⟨0, by omega⟩⟩
        (gammaMetric (y_seq n) (g_seq n) γ) (isHermitian_gammaMetric (y_seq n) (g_seq n) γ))
      l Filter.atTop := by
  refine Filter.tendsto_atTop_mono (fun n ↦ ?_)
    (Filter.Tendsto.const_mul_atTop (by positivity : 0 < r_y * (1 + γ) / (2 * r_g))
      (tendsto_inv_cos_angle_atTop hyg hcos))
  rw [maxEigenvalue_gammaMetric hD (hyg n) hγ, hy_norm n, hg_norm n]
  set c := Real.cos (InnerProductGeometry.angle (y_seq n) (g_seq n))
  have hc_pos := (cos_angle_pos_of_inner_pos (hyg n)).1
  have hsqrt_nn : 0 ≤ Real.sqrt ((1 + γ) ^ 2 - 4 * γ * c ^ 2) := Real.sqrt_nonneg _
  calc
    (r_y * (1 + γ) / (2 * r_g)) * c⁻¹ = (r_y / (2 * r_g * c)) * (1 + γ) := by
      have hrg0 := hrg.ne'; have hc0 := hc_pos.ne'; field_simp
    _ ≤ (r_y / (2 * r_g * c)) * ((1 + γ) + Real.sqrt ((1 + γ) ^ 2 - 4 * γ * c ^ 2)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hsqrt_nn) (by positivity)

/-- As `cos ψ → 0⁺` for fixed positive vector norms `‖y_n‖ = r_y` and `‖g_n‖ = r_g` and fixed
`γ > 0`, every interior eigenvalue (`0 < k < D - 1`, for `D ≥ 3`) diverges to `+∞`. -/
theorem tendsto_middle_eigenvalue_gammaMetric_atTop_of_cos_tendsto_zero {D : ℕ} (hD : 3 ≤ D)
    {α : Type*} {l : Filter α} {r_y r_g γ : ℝ} (hry : 0 < r_y) (hrg : 0 < r_g) (hγ : 0 < γ)
    {y_seq g_seq : α → EuclideanSpace ℝ (Fin D)}
    (hy_norm : ∀ n, ‖y_seq n‖ = r_y) (hg_norm : ∀ n, ‖g_seq n‖ = r_g)
    (hyg : ∀ n, 0 < ⟪y_seq n, g_seq n⟫_ℝ)
    (hcos : Filter.Tendsto (fun n ↦ Real.cos (InnerProductGeometry.angle (y_seq n) (g_seq n)))
      l (nhds 0))
    (k : Fin (Fintype.card (Fin D))) (hk0 : 0 < k.val) (hk1 : k.val < D - 1) :
    Filter.Tendsto
      (fun n ↦ (isHermitian_gammaMetric (y_seq n) (g_seq n) γ).eigenvalues₀ k)
      l Filter.atTop := by
  refine (Filter.Tendsto.const_mul_atTop (by positivity : 0 < r_y * γ / r_g)
    (tendsto_inv_cos_angle_atTop hyg hcos)).congr fun n ↦ ?_
  rw [eigenvalues₀_gammaMetric_middle (by omega) (hyg n) hγ k hk0 hk1, hy_norm n, hg_norm n]
  have hrg0 := hrg.ne'; have hc0 := (cos_angle_pos_of_inner_pos (hyg n)).1.ne'; field_simp

end OrthogonalAsymptotics

end Papers.arxiv_2409_16422
