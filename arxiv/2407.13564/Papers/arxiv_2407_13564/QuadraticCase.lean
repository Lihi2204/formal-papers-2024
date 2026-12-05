module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hyogi Choi, Woocheol Choi, Gwangil Kim,
   "Convergence result for the gradient-push algorithm and its application to boost up the
   Push-DIging algorithm", arXiv:2407.13564 (v1), https://arxiv.org/abs/2407.13564. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_13564.PerronVec
public import Papers.arxiv_2407_13564.QuadraticProps

import Mathlib.Topology.Compactness.Compact

/-!
# Theorem 2.3 (Case 2): Contraction of $T_\alpha$ for Convex Quadratic Costs

Formalizes Theorem 2.3 Case 2 and Section 3's compactness argument for
convex quadratic local costs $f_k(x) = \frac{1}{2} x^\top A_k x + \langle b_k, x \rangle$ from
`Gradient_push_v33.tex` (`arXiv:2407.13564v1`):

- Unit sphere compactness/nonemptiness (`isCompact_and_nonempty_piVecSphere`) and the Case 2
  linearized difference operator $L_\alpha$ (`quadLOp`, `quadLOpLin`).
- Strict contraction on the unit sphere at
  $\alpha_0 = \mathrm{quadStepBound}\,\pi\,A\,hA\,\varepsilon$ (`quadLOp_strict_unit_sphere`).
- **Theorem 2.3 (Case 2)**: contraction under explicit aggregate positive
  definiteness (`gradPushOp_contraction_case2_of_posDef`) and under `StrongConvexOn` of the
  aggregate cost (`gradPushOp_contraction_case2`), with explicit rate
  $C = (1 - \eta) / \alpha_0 > 0$ ($\eta \in (0, 1)$).

## Main declarations

- `Papers.arxiv_2407_13564.gradPushOp_contraction_case2_of_posDef`,
  `Papers.arxiv_2407_13564.gradPushOp_contraction_case2` (Theorem `\label{thm-2-3}` Case 2)

## Source correspondence

Corresponds to `Gradient_push_v33.tex` (`arXiv:2407.13564v1`):
- Section 2 (`\label{thm-2-3}` Case 2).
- Section 3 (proof of `\label{thm-2-3}` Case 2).

## Formalization Notes

Theorem `\label{thm-2-3}` (line 416) asserts $\eta_\varepsilon \in (0, 1)$ for the sharp
contraction constant of $T_{\alpha_0}$; when $T_{\alpha_0} = 0$, the exact operator norm vanishes,
whereas replacing $\eta$ by $\max(\eta_{\mathrm{raw}}, 1/2)$ yields a valid contraction factor in
$(0, 1)$.
-/

@[expose] public section

open scoped Matrix RealInnerProductSpace InnerProductSpace BigOperators

namespace Papers.arxiv_2407_13564

section Case2Contraction

variable {n d : ℕ}

/-- Compactness and nonemptiness of the unit sphere `{x | piVecNorm π x = 1}` when `0 < n`,
`0 < d`, and `π > 0`. -/
private lemma isCompact_and_nonempty_piVecSphere [NeZero n] [NeZero d]
    {π : Fin n → ℝ} (hπ : ∀ k, 0 < π k) :
    IsCompact {x : Fin n → EuclideanSpace ℝ (Fin d) | piVecNorm π x = 1} ∧
      ({x : Fin n → EuclideanSpace ℝ (Fin d) | piVecNorm π x = 1}).Nonempty := by
  let S : Set (Fin n → EuclideanSpace ℝ (Fin d)) := {x | piVecNorm π x = 1}
  have hS_closed : IsClosed S := isClosed_eq (continuous_piVecNorm π) continuous_const
  have hS_bdd : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    let R : ℝ := Real.sqrt (Finset.univ.sup' Finset.univ_nonempty π)
    refine ⟨R, fun x hx ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro j
    have hxj : (1 / π j) * ‖x j‖ ^ 2 ≤ (piVecNorm π x) ^ 2 := by
      rw [piVecNorm_sq hπ]
      exact Finset.single_le_sum (f := fun k ↦ (1 / π k) * ‖x k‖ ^ 2)
        (fun k _ ↦ mul_nonneg (div_nonneg zero_le_one (hπ k).le) (sq_nonneg _))
        (Finset.mem_univ j)
    have h1 : (piVecNorm π x) ^ 2 = 1 := by rw [hx, one_pow]
    rw [h1] at hxj
    have hsq : ‖x j‖ ^ 2 ≤ π j := by
      have hmul := mul_le_mul_of_nonneg_left hxj (hπ j).le
      have hcancel : π j * ((1 / π j) * ‖x j‖ ^ 2) = ‖x j‖ ^ 2 := by
        have hπ0 : π j ≠ 0 := (hπ j).ne'
        field_simp
      linarith
    have hle_sup : π j ≤ Finset.univ.sup' Finset.univ_nonempty π :=
      Finset.le_sup' π (Finset.mem_univ j)
    rw [← Real.sqrt_sq (norm_nonneg (x j))]
    exact Real.sqrt_le_sqrt (hsq.trans hle_sup)
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bdd
  have hS_ne : S.Nonempty := by
    let e0 : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single 0 (1 : ℝ)
    have he0 : ‖e0‖ = 1 := by simp [e0]
    let x0 : Fin n → EuclideanSpace ℝ (Fin d) :=
      fun j ↦ if j = 0 then Real.sqrt (π 0) • e0 else 0
    refine ⟨x0, ?_⟩
    rw [Set.mem_ofPred_eq, piVecNorm_def]
    have hsum_x0 : ∑ j : Fin n, (1 / π j) * ‖x0 j‖ ^ 2 = 1 := by
      rw [Finset.sum_eq_single (0 : Fin n)]
      · simp only [x0, ↓reduceIte, norm_smul, he0, mul_one, Real.norm_eq_abs,
          abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hπ 0).le]
        exact one_div_mul_cancel (hπ 0).ne'
      · intro j _ hj; simp [x0, hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    rw [hsum_x0, Real.sqrt_one]
  exact ⟨hS_compact, hS_ne⟩

/-- Linear difference operator $L_\alpha$ for Case 2
(`T_\alpha(w) - T_\alpha(v) = L_\alpha(w - v)`). -/
private noncomputable def quadLOp (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (α : ℝ)
    (w : Fin n → EuclideanSpace ℝ (Fin d)) :
    Fin n → EuclideanSpace ℝ (Fin d) :=
  mixOp W (fun j ↦ w j - (α / ((n : ℝ) * π j)) •
    (EuclideanSpace.equiv (Fin d) ℝ).symm (A j *ᵥ w j))

/-- `quadLOp` packaged as an `ℝ`-linear map for finite-dimensional continuity and homogeneity. -/
private noncomputable def quadLOpLin (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (α : ℝ) :
    (Fin n → EuclideanSpace ℝ (Fin d)) →ₗ[ℝ] (Fin n → EuclideanSpace ℝ (Fin d)) where
  toFun := quadLOp W π A α
  map_add' w v := by
    refine funext fun i ↦ ?_
    simp only [quadLOp, mixOp_apply, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_add]
    congr 1
    ext m
    have hmv : (A j *ᵥ (w j + v j).ofLp) m =
        (A j *ᵥ (w j).ofLp) m + (A j *ᵥ (v j).ofLp) m := by
      change (A j *ᵥ ((w j).ofLp + (v j).ofLp)) m = _
      rw [Matrix.mulVec_add]
      rfl
    change ((w j).ofLp m + (v j).ofLp m) -
        (α / ((n : ℝ) * π j)) * (A j *ᵥ (w j + v j).ofLp) m =
      ((w j).ofLp m - (α / ((n : ℝ) * π j)) * (A j *ᵥ (w j).ofLp) m) +
        ((v j).ofLp m - (α / ((n : ℝ) * π j)) * (A j *ᵥ (v j).ofLp) m)
    rw [hmv]
    ring
  map_smul' c w := by
    refine funext fun i ↦ ?_
    simp only [quadLOp, mixOp_apply, RingHom.id_apply, Pi.smul_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_comm]
    congr 1
    ext m
    have hmv : (A j *ᵥ (c • w j).ofLp) m = c * (A j *ᵥ (w j).ofLp) m := by
      change (A j *ᵥ (c • (w j).ofLp)) m = _
      rw [Matrix.mulVec_smul]
      rfl
    change c * (w j).ofLp m - (α / ((n : ℝ) * π j)) * (A j *ᵥ (c • w j).ofLp) m =
      c * ((w j).ofLp m - (α / ((n : ℝ) * π j)) * (A j *ᵥ (w j).ofLp) m)
    rw [hmv]
    ring

private lemma gradPushOp_sub_eq_quadLOp (W : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ)
    (A : Fin n → Matrix (Fin d) (Fin d) ℝ) (b : Fin n → EuclideanSpace ℝ (Fin d))
    (α : ℝ) (w v : Fin n → EuclideanSpace ℝ (Fin d)) :
    gradPushOp W π (fun k x ↦ quadGrad (A k) (b k) x) α w -
        gradPushOp W π (fun k x ↦ quadGrad (A k) (b k) x) α v =
      quadLOp W π A α (w - v) := by
  ext i l
  simp only [gradPushOp_apply, quadGrad_def, mixOp_apply, quadLOp, Pi.sub_apply]
  have hdiff_vec : ∀ j, (w j - α • ((EuclideanSpace.equiv (Fin d) ℝ).symm
      (A j *ᵥ (((n : ℝ) * π j)⁻¹ • w j)) + b j)) -
      (v j - α • ((EuclideanSpace.equiv (Fin d) ℝ).symm
      (A j *ᵥ (((n : ℝ) * π j)⁻¹ • v j)) + b j)) =
      (w - v) j - (α / ((n : ℝ) * π j)) •
        (EuclideanSpace.equiv (Fin d) ℝ).symm (A j *ᵥ (w - v) j) := by
    intro j
    ext m
    have hmv1 : (A j *ᵥ (((n : ℝ) * π j)⁻¹ • w j).ofLp) m =
        ((n : ℝ) * π j)⁻¹ * (A j *ᵥ (w j).ofLp) m := by
      change (A j *ᵥ (((n : ℝ) * π j)⁻¹ • (w j).ofLp)) m = _
      rw [Matrix.mulVec_smul]
      rfl
    have hmv2 : (A j *ᵥ (((n : ℝ) * π j)⁻¹ • v j).ofLp) m =
        ((n : ℝ) * π j)⁻¹ * (A j *ᵥ (v j).ofLp) m := by
      change (A j *ᵥ (((n : ℝ) * π j)⁻¹ • (v j).ofLp)) m = _
      rw [Matrix.mulVec_smul]
      rfl
    have hmv3 : (A j *ᵥ ((w - v) j).ofLp) m =
        (A j *ᵥ (w j).ofLp) m - (A j *ᵥ (v j).ofLp) m := by
      change (A j *ᵥ ((w j).ofLp - (v j).ofLp)) m = _
      rw [Matrix.mulVec_sub]
      rfl
    change ((w j).ofLp m - α * ((A j *ᵥ (((n : ℝ) * π j)⁻¹ • w j).ofLp) m + (b j).ofLp m)) -
        ((v j).ofLp m - α * ((A j *ᵥ (((n : ℝ) * π j)⁻¹ • v j).ofLp) m + (b j).ofLp m)) =
      ((w j).ofLp m - (v j).ofLp m) - (α / ((n : ℝ) * π j)) * (A j *ᵥ ((w - v) j).ofLp) m
    rw [hmv1, hmv2, hmv3, div_eq_mul_inv]
    ring
  have hsum_sub : (∑ j : Fin n, W i j • (w j - α • ((EuclideanSpace.equiv (Fin d) ℝ).symm
      (A j *ᵥ (((n : ℝ) * π j)⁻¹ • w j)) + b j))) -
      (∑ j : Fin n, W i j • (v j - α • ((EuclideanSpace.equiv (Fin d) ℝ).symm
      (A j *ᵥ (((n : ℝ) * π j)⁻¹ • v j)) + b j))) =
      ∑ j : Fin n, W i j • ((w - v) j - (α / ((n : ℝ) * π j)) •
        (EuclideanSpace.equiv (Fin d) ℝ).symm (A j *ᵥ (w - v) j)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← smul_sub, hdiff_vec j]
  exact congrFun (congrArg (fun u ↦ u.ofLp) hsum_sub) l

private lemma quadLOp_strict_unit_sphere [NeZero n]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (hAsum_pd : (∑ k : Fin n, A k).PosDef)
    {α₀ : ℝ} (hα₀_pos : 0 < α₀)
    (hα₀_eig : ∀ j : Fin n, ∀ i : Fin d,
      (α₀ / ((n : ℝ) * hW.perronVec j)) * (hA j).isHermitian.eigenvalues i < 2)
    (x₀ : Fin n → EuclideanSpace ℝ (Fin d)) (hx₀_norm : piVecNorm hW.perronVec x₀ = 1) :
    piVecNorm hW.perronVec (quadLOp W hW.perronVec A α₀ x₀) < 1 := by
  set π := hW.perronVec
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hWπ : W *ᵥ π = π := hW.mulVec_perronVec
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let y : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun j ↦ x₀ j - (α₀ / ((n : ℝ) * π j)) • (EuclideanSpace.equiv (Fin d) ℝ).symm (A j *ᵥ x₀ j)
  have hy_le_x : piVecNorm π y ≤ piVecNorm π x₀ := by
    rw [← sq_le_sq₀ (piVecNorm_nonneg _ _) (piVecNorm_nonneg _ _), piVecNorm_sq hπ, piVecNorm_sq hπ]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (hπ j).le)
    have hcontr := symm_posSemidef_sub_mul_contraction (hA j)
      (div_nonneg hα₀_pos.le (mul_pos hn_pos (hπ j)).le) (fun i ↦ (hα₀_eig j i).le) (x₀ j)
    exact pow_le_pow_left₀ (norm_nonneg _) hcontr 2
  have hJy_le_y : piVecNorm π (mixOp W y) ≤ piVecNorm π y :=
    piVecNorm_mixOp_le hW.mem_colStochastic hπ hWπ y
  have hle1 : piVecNorm π (mixOp W y) ≤ 1 := hJy_le_y.trans (hy_le_x.trans_eq hx₀_norm)
  refine hle1.lt_of_ne ?_
  intro hJy_eq1
  have hy_eq1 : piVecNorm π y = 1 := le_antisymm (hy_le_x.trans_eq hx₀_norm) (hJy_eq1 ▸ hJy_le_y)
  have hAj_zero : ∀ j : Fin n, A j *ᵥ (x₀ j) = 0 := by
    intro j
    have hy_sq : ∑ k : Fin n, (1 / π k) * ‖y k‖ ^ 2 = ∑ k : Fin n, (1 / π k) * ‖x₀ k‖ ^ 2 := by
      rw [← piVecNorm_sq hπ, ← piVecNorm_sq hπ, hy_eq1, hx₀_norm]
    have hterm_le : ∀ k : Fin n, (1 / π k) * ‖y k‖ ^ 2 ≤ (1 / π k) * ‖x₀ k‖ ^ 2 := by
      intro k
      refine mul_le_mul_of_nonneg_left ?_ (div_nonneg zero_le_one (hπ k).le)
      have hcontr := symm_posSemidef_sub_mul_contraction (hA k)
        (div_nonneg hα₀_pos.le (mul_pos hn_pos (hπ k)).le) (fun i ↦ (hα₀_eig k i).le) (x₀ k)
      exact pow_le_pow_left₀ (norm_nonneg _) hcontr 2
    have hdiff_sum : ∑ k : Fin n, ((1 / π k) * ‖x₀ k‖ ^ 2 - (1 / π k) * ‖y k‖ ^ 2) = 0 := by
      rw [Finset.sum_sub_distrib, hy_sq, sub_self]
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sub_nonneg.mpr (hterm_le k)).mp
      hdiff_sum j (Finset.mem_univ j)
    have hnorm_eq_sq : ‖y j‖ ^ 2 = ‖x₀ j‖ ^ 2 :=
      (mul_eq_mul_left_iff.mp (sub_eq_zero.mp hk).symm).resolve_right
        (div_pos zero_lt_one (hπ j)).ne'
    have hnorm_eq : ‖y j‖ = ‖x₀ j‖ := by
      rw [← Real.sqrt_sq (norm_nonneg (y j)), ← Real.sqrt_sq (norm_nonneg (x₀ j)), hnorm_eq_sq]
    exact (symm_posSemidef_sub_mul_eq_iff (hA j)
      (div_pos hα₀_pos (mul_pos hn_pos (hπ j))) (hα₀_eig j) (x₀ j)).mp hnorm_eq
  have hy_eq_x₀ : y = x₀ := by
    ext j l
    simp [y, hAj_zero j]
  have hJx₀_eq : piVecNorm π (mixOp W x₀) = piVecNorm π x₀ := by
    calc piVecNorm π (mixOp W x₀) = piVecNorm π (mixOp W y) := by rw [hy_eq_x₀]
      _ = 1 := hJy_eq1
      _ = piVecNorm π x₀ := hx₀_norm.symm
  obtain ⟨ζ, hζ⟩ := (piVecNorm_mixOp_eq_iff hW hπ hWπ x₀).mp hJx₀_eq
  have hsum_Aζ : (∑ j : Fin n, A j) *ᵥ ζ = 0 := by
    rw [Matrix.sum_mulVec]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have h1 : A j *ᵥ (π j • ζ) = 0 := by simpa [hζ j] using hAj_zero j
    rw [Matrix.mulVec_smul] at h1
    exact (smul_eq_zero.mp h1).resolve_left (hπ j).ne'
  have hζ0 : ζ = 0 := by
    by_contra hζ_ne
    have hpos := hAsum_pd.dotProduct_mulVec_pos (x := fun k ↦ ζ k) fun h ↦ by
      apply hζ_ne; ext k; exact congrFun h k
    simp only [hsum_Aζ, dotProduct_zero, lt_self_iff_false] at hpos
  have hx₀0 : x₀ = 0 := by
    ext j k
    simp [hζ j, hζ0]
  rw [hx₀0, piVecNorm_zero] at hx₀_norm
  norm_num at hx₀_norm

/-- Contraction of $T_\alpha$ for convex quadratic local costs with positive-definite sum:
if `W` is a mixing matrix with Perron vector `π`, each `A k` is symmetric PSD, and `∑ k, A k` is
positive definite, then for any `ε > 0` and `α₀ = quadStepBound π A hA ε`, there exists
`η ∈ [0, 1)` such that for all `α ∈ [0, α₀]`, `gradPushOp W π g α` is a
`(1 - ((1 - η) / α₀) * α)`-contraction in `piVecNorm π`. -/
theorem gradPushOp_contraction_case2_of_posDef [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (hAsum_pd : (∑ k : Fin n, A k).PosDef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {ε : ℝ} (hε : 0 < ε) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    ∃ η : ℝ, 0 ≤ η ∧ η < 1 ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ → ∀ w v : Fin n → EuclideanSpace ℝ (Fin d),
        piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
          (1 - ((1 - η) / α₀) * α) * piVecNorm π (w - v) := by
  intro π α₀ g
  have hπ : ∀ k, 0 < π k := hW.perronVec_pos
  have hWπ : W *ᵥ π = π := hW.mulVec_perronVec
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hπ A hA hε
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hα₀_eig : ∀ j : Fin n, ∀ i : Fin d,
      (α₀ / ((n : ℝ) * π j)) * (hA j).isHermitian.eigenvalues i < 2 := by
    intro j i
    have hnπ_pos : 0 < (n : ℝ) * π j := mul_pos hn_pos (hπ j)
    have hα₀_le : α₀ ≤ 2 * ((n : ℝ) * π j) / (quadHessianMaxEig (A j) (hA j) + ε) := by
      rw [show α₀ = quadStepBound π A hA ε from rfl, quadStepBound_def]
      exact Finset.inf'_le (fun k ↦ 2 * ((n : ℝ) * π k) / (quadHessianMaxEig (A k) (hA k) + ε))
        (Finset.mem_univ j)
    have hden_pos : 0 < quadHessianMaxEig (A j) (hA j) + ε :=
      add_pos_of_nonneg_of_pos (quadHessianMaxEig_nonneg (hA j)) hε
    have h1 : α₀ / ((n : ℝ) * π j) ≤ 2 / (quadHessianMaxEig (A j) (hA j) + ε) := by
      rw [div_le_div_iff₀ hnπ_pos hden_pos]
      have hmul := (le_div_iff₀ hden_pos).mp hα₀_le
      linarith
    have hev_nn : 0 ≤ (hA j).isHermitian.eigenvalues i := (hA j).eigenvalues_nonneg i
    have hev_lt : (hA j).isHermitian.eigenvalues i < quadHessianMaxEig (A j) (hA j) + ε := by
      linarith [eigenvalue_le_quadHessianMaxEig (hA j) i]
    have hmul1 : (α₀ / ((n : ℝ) * π j)) * (hA j).isHermitian.eigenvalues i ≤
        (2 / (quadHessianMaxEig (A j) (hA j) + ε)) * (hA j).isHermitian.eigenvalues i :=
      mul_le_mul_of_nonneg_right h1 hev_nn
    have hmul2 : (2 / (quadHessianMaxEig (A j) (hA j) + ε)) *
        (hA j).isHermitian.eigenvalues i < 2 := by
      rw [div_mul_eq_mul_div, div_lt_iff₀ hden_pos]
      linarith
    exact hmul1.trans_lt hmul2
  obtain ⟨hS_compact, hS_ne⟩ := isCompact_and_nonempty_piVecSphere (d := d) hπ
  have hcont_LOp : Continuous (fun x ↦ piVecNorm π (quadLOp W π A α₀ x)) :=
    (continuous_piVecNorm π).comp (quadLOpLin W π A α₀).continuous_of_finiteDimensional
  obtain ⟨x₀, hx₀S, hx₀_max⟩ := hS_compact.exists_isMaxOn hS_ne hcont_LOp.continuousOn
  set η : ℝ := piVecNorm π (quadLOp W π A α₀ x₀)
  have hη_nn : 0 ≤ η := piVecNorm_nonneg _ _
  have hη_lt : η < 1 := quadLOp_strict_unit_sphere hW hA hAsum_pd hα₀_pos hα₀_eig x₀ hx₀S
  have hLα₀_bound : ∀ x, piVecNorm π (quadLOp W π A α₀ x) ≤ η * piVecNorm π x := by
    intro x
    by_cases hx : x = 0
    · subst hx
      rw [show quadLOp W π A α₀ 0 = 0 from (quadLOpLin W π A α₀).map_zero,
        piVecNorm_zero, mul_zero]
    · have hx_pos : 0 < piVecNorm π x :=
        lt_of_le_of_ne (piVecNorm_nonneg π x) (Ne.symm (mt (piVecNorm_eq_zero_iff hπ).mp hx))
      let u : Fin n → EuclideanSpace ℝ (Fin d) := (piVecNorm π x)⁻¹ • x
      have huS : u ∈ {x : Fin n → EuclideanSpace ℝ (Fin d) | piVecNorm π x = 1} := by
        change piVecNorm π u = 1
        rw [piVecNorm_smul, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_cancel₀ hx_pos.ne']
      have hu_le : piVecNorm π (quadLOp W π A α₀ u) ≤ η := hx₀_max huS
      have hL_hom : quadLOp W π A α₀ u = (piVecNorm π x)⁻¹ • quadLOp W π A α₀ x :=
        (quadLOpLin W π A α₀).map_smul (piVecNorm π x)⁻¹ x
      rw [hL_hom, piVecNorm_smul, abs_of_pos (inv_pos.mpr hx_pos), inv_mul_le_iff₀ hx_pos] at hu_le
      linarith
  refine ⟨η, hη_nn, hη_lt, fun α hα0 hαα₀ w v ↦ ?_⟩
  rw [gradPushOp_sub_eq_quadLOp]
  have hcomb : quadLOp W π A α (w - v) =
      (α / α₀) • quadLOp W π A α₀ (w - v) + (1 - α / α₀) • mixOp W (w - v) := by
    ext i l
    simp only [quadLOp, mixOp_apply, Pi.add_apply, Pi.smul_apply, Finset.smul_sum,
      ← Finset.sum_add_distrib]
    have hsum_eq : (∑ j : Fin n, W i j • ((w - v) j - (α / ((n : ℝ) * π j)) •
        (EuclideanSpace.equiv (Fin d) ℝ).symm (A j *ᵥ (w - v) j))) =
        ∑ j : Fin n, ((α / α₀) • (W i j • ((w - v) j - (α₀ / ((n : ℝ) * π j)) •
          (EuclideanSpace.equiv (Fin d) ℝ).symm (A j *ᵥ (w - v) j))) +
          (1 - α / α₀) • (W i j • (w - v) j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ext m
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
      field_simp [hα₀_pos.ne']
      ring
    exact congrFun (congrArg (fun u ↦ u.ofLp) hsum_eq) l
  rw [hcomb]
  have h1 : 0 ≤ α / α₀ := div_nonneg hα0 hα₀_pos.le
  have h2 : 0 ≤ 1 - α / α₀ := sub_nonneg.mpr ((div_le_one hα₀_pos).mpr hαα₀)
  calc piVecNorm π ((α / α₀) • quadLOp W π A α₀ (w - v) + (1 - α / α₀) • mixOp W (w - v))
      ≤ piVecNorm π ((α / α₀) • quadLOp W π A α₀ (w - v)) +
          piVecNorm π ((1 - α / α₀) • mixOp W (w - v)) := piVecNorm_add_le hπ _ _
    _ = (α / α₀) * piVecNorm π (quadLOp W π A α₀ (w - v)) +
          (1 - α / α₀) * piVecNorm π (mixOp W (w - v)) := by
        rw [piVecNorm_smul, piVecNorm_smul, abs_of_nonneg h1, abs_of_nonneg h2]
    _ ≤ (α / α₀) * (η * piVecNorm π (w - v)) + (1 - α / α₀) * piVecNorm π (w - v) := by
        gcongr
        · exact hLα₀_bound (w - v)
        · exact piVecNorm_mixOp_le hW.mem_colStochastic hπ hWπ (w - v)
    _ = (1 - ((1 - η) / α₀) * α) * piVecNorm π (w - v) := by
        field_simp [hα₀_pos.ne']
        ring

/-- Contraction of $T_\alpha$ for convex quadratic local costs with strongly convex aggregate:
if `W` is a mixing matrix with Perron vector `π`, each local cost is convex quadratic
$f_k(x) = \frac{1}{2} x^\top A_k x + \langle b_k, x \rangle$ with symmetric PSD `A k`, and the
aggregate cost $f = \frac{1}{n} \sum_k f_k$ is $\mu$-strongly convex ($\mu > 0$), then for any
fixed $\varepsilon > 0$ and $\alpha_0 = \min_k \frac{2 n \pi_k}{\max \lambda(A_k) + \varepsilon}$,
there exists $\eta_\varepsilon \in (0, 1)$ such that for every $\alpha \in [0, \alpha_0]$,
$T_\alpha$ is a $(1 - C \alpha)$-contraction in $\|\cdot\|_{\pi \otimes \mathbf{1}_d}$ with
$C = \frac{1 - \eta_\varepsilon}{\alpha_0} > 0$. -/
theorem gradPushOp_contraction_case2 [NeZero n] [NeZero d]
    {W : Matrix (Fin n) (Fin n) ℝ} (hW : IsMixingMatrix W)
    {A : Fin n → Matrix (Fin d) (Fin d) ℝ} (hA : ∀ k, (A k).PosSemidef)
    (b : Fin n → EuclideanSpace ℝ (Fin d))
    {μ ε : ℝ} (hμ : 0 < μ)
    (hf_sc : StrongConvexOn Set.univ μ
      (fun x ↦ ((n : ℝ)⁻¹) * ∑ k : Fin n, quadCost (A k) (b k) x))
    (hε : 0 < ε) :
    let π := hW.perronVec
    let α₀ := quadStepBound π A hA ε
    let g := fun k x ↦ quadGrad (A k) (b k) x
    ∃ η : ℝ, 0 < η ∧ η < 1 ∧
      ∀ α : ℝ, 0 ≤ α → α ≤ α₀ → ∀ w v : Fin n → EuclideanSpace ℝ (Fin d),
        piVecNorm π (gradPushOp W π g α w - gradPushOp W π g α v) ≤
          (1 - ((1 - η) / α₀) * α) * piVecNorm π (w - v) := by
  intro π α₀ g
  have hAsum_pd : (∑ k : Fin n, A k).PosDef :=
    sum_posDef_of_strongConvexOn_quadCost (fun k ↦ (hA k).isHermitian) b hμ hf_sc
  obtain ⟨η₀, _, hη₀_lt, hcontr⟩ := gradPushOp_contraction_case2_of_posDef hW hA hAsum_pd b hε
  let η : ℝ := max η₀ (1 / 2)
  have hη_pos : 0 < η := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hη_lt : η < 1 := max_lt hη₀_lt (by norm_num)
  refine ⟨η, hη_pos, hη_lt, fun α hα0 hαα₀ w v ↦ ?_⟩
  refine (hcontr α hα0 hαα₀ w v).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (piVecNorm_nonneg _ _)
  have hα₀_pos : 0 < α₀ := quadStepBound_pos hW.perronVec_pos A hA hε
  have h1 : (1 - η) / α₀ ≤ (1 - η₀) / α₀ :=
    div_le_div_of_nonneg_right (by linarith [le_max_left η₀ (1 / 2)]) hα₀_pos.le
  nlinarith

end Case2Contraction

end Papers.arxiv_2407_13564
