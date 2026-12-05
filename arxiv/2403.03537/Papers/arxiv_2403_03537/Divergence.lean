module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. V. Harsha, Jithin Ravi, Tobias Koch, "On
   the Second-Order Asymptotics of the Hoeffding Test and Other Divergence Tests",
   arXiv:2403.03537, https://arxiv.org/abs/2403.03537, DOI:
   https://doi.org/10.1109/tit.2025.3588194. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_03537.SimplexGeometry

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Matrix.Spectrum

/-!
# Smooth Simplex Divergences, Hessian Matrices, Invariance, and Local Taylor Bounds

Smooth information-geometric divergences on `PosPMF k`, Hessian matrices $\bm{A}_{D,\mathbf{R}}$,
boundary `liminf` extensions, Fisher invariance, reverse-Pinsker coordinate bounds, and
second-order KL Taylor remainder bounds (`arXiv:2403.03537`).

## Main declarations

* `Papers.«arxiv-2403.03537».coordDivergence`, `IsSimplexDivergence`, `divergenceMatrix`,
  `divergenceMatrix_eq_half_smul`, `posDef_divergenceMatrix`, `divergenceExt`,
  `divergenceExt_posPMF`, `exists_pos_le_divergenceExt_of_exists_eq_zero`,
  `sublevel_divergenceExt_eq_of_le_bdry`, `IsInvariantDivergence`, `IsNonInvariantDivergence`,
  `IsLocallyInvariantAt`, `div_sub_fisherQuadForm_isBigO_cube`,
  `exists_norm_sub_posPMFCoord_le_mul_sqrt`, `norm_sub_posPMFCoord_isBigO_sqrt`,
  `div_isBigO_iff_div_isBigO`, `exists_klSimplex_sub_taylor_le_cube`,
  `klSimplex_sub_taylor_isBigO_cube`.

## Source correspondence

* `model.tex`: `\label{divdef}`, `\eqref{eq:divdef1}`, `\eqref{eq:divdefexcon}`,
  `\eqref{eq:matrixa}`, `\eqref{eq:tayldivA}`, `\label{invariancediv}`, `\eqref{eq:tylpfd}`.
* `part1proof.tex`: `\label{pinskercon}`, `\label{ctaylor}`, `\eqref{eq:tylq}`,
  `\eqref{eq:index3}`; `apdxB_pinsker.tex`, `apdxC_kldiv.tex`.
-/

@[expose] public section

noncomputable section

open Asymptotics Filter InformationTheory MeasureTheory Set Topology WithLp
open scoped BigOperators ContDiff ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2403_03537

variable {k : ℕ}

/-! ### 1. Smooth simplex divergences, Hessian matrix, and Taylor expansion -/

/-- Characterization of strictly positive `ℝ≥0∞`-valued `liminf` for a nonnegative real sequence. -/
theorem ennreal_ofReal_liminf_pos_iff {u : ℕ → ℝ} (_hu : ∀ n : ℕ, 0 ≤ u n) :
    0 < Filter.liminf (fun n ↦ ENNReal.ofReal (u n)) Filter.atTop ↔
      ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in Filter.atTop, c ≤ u n := by
  refine ⟨fun hpos ↦ ?_, fun ⟨c, hc, hev⟩ ↦ (ENNReal.ofReal_pos.mpr hc).trans_le
    (le_liminf_of_le (isCoboundedUnder_ge_of_le atTop fun _ ↦ le_top)
      (by filter_upwards [hev] with n hn using ENNReal.ofReal_le_ofReal hn))⟩
  obtain ⟨z, hz0, hzlt⟩ := exists_between hpos; have hzne : z ≠ ⊤ := ne_top_of_lt hzlt
  refine ⟨z.toReal, ENNReal.toReal_pos hz0.ne' hzne, ?_⟩
  filter_upwards [eventually_lt_of_lt_liminf (by rwa [ENNReal.ofReal_toReal hzne] :
    ENNReal.ofReal z.toReal < _)] with n hn
  by_contra hlt_u; push Not at hlt_u; exact not_le_of_gt hn (ENNReal.ofReal_le_ofReal hlt_u.le)
/-- Coordinate representation of `D : PosPMF k → PosPMF k → ℝ` (`2 ≤ k`), extending by `0` outside
`simplexChartDomain k`. -/
def coordDivergence (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (x y : EuclideanSpace ℝ (Fin (k - 1))) : ℝ :=
  @dite ℝ (x ∈ simplexChartDomain k ∧ y ∈ simplexChartDomain k) (Classical.dec _)
    (fun h ↦ D (posPMFOfCoord (Nat.le_of_succ_le hk) x h.1)
      (posPMFOfCoord (Nat.le_of_succ_le hk) y h.2)) (fun _ ↦ 0)
lemma coordDivergence_def (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (x y : EuclideanSpace ℝ (Fin (k - 1))) : coordDivergence hk D x y =
      @dite ℝ (x ∈ simplexChartDomain k ∧ y ∈ simplexChartDomain k) (Classical.dec _)
        (fun h ↦ D (posPMFOfCoord (Nat.le_of_succ_le hk) x h.1)
          (posPMFOfCoord (Nat.le_of_succ_le hk) y h.2)) (fun _ ↦ 0) := rfl
lemma coordDivergence_of_mem (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    {x y : EuclideanSpace ℝ (Fin (k - 1))} (hx : x ∈ simplexChartDomain k)
    (hy : y ∈ simplexChartDomain k) : coordDivergence hk D x y =
      D (posPMFOfCoord (Nat.le_of_succ_le hk) x hx)
        (posPMFOfCoord (Nat.le_of_succ_le hk) y hy) := dite_eq_left_of_eq_true (eq_true ⟨hx, hy⟩)
@[simp, grind =] theorem coordDivergence_posPMFCoord (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (T R : PosPMF k) : coordDivergence hk D (posPMFCoord T) (posPMFCoord R) = D T R := by
  rw [coordDivergence_of_mem hk D (posPMFCoord_mem_simplexChartDomain hk T)
    (posPMFCoord_mem_simplexChartDomain hk R), posPMFOfCoord_posPMFCoord hk,
    posPMFOfCoord_posPMFCoord hk]
/-- Information-geometric divergence on `PosPMF k` (`2 ≤ k`): joint $C^\infty$ smoothness on
$\Xi \times \Xi$, nonnegativity, identity of indiscernibles, positive-definite quadratic Taylor
expansion with $O(\|\varepsilon\|_2^3)$ remainder, and strictly positive boundary `liminf`. -/
def IsSimplexDivergence (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) : Prop :=
  ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk D p.1 p.2) (simplexChartDomain k ×ˢ simplexChartDomain k) ∧
  (∀ T R : PosPMF k, 0 ≤ D T R) ∧ (∀ T R : PosPMF k, D T R = 0 ↔ T = R) ∧
  (∀ R : PosPMF k, ∃ G : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ, G.PosDef ∧
    (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk D (posPMFCoord R + ε) (posPMFCoord R) -
        (1 / 2 : ℝ) * ⟪ε, G.toEuclideanLin ε⟫) =O[𝓝 0] (fun ε ↦ ‖ε‖ ^ 3)) ∧
  (∀ (R : PosPMF k) (T : ℕ → PosPMF k) (T' : PMF (Fin k)), (∃ i : Fin k, T' i = 0) →
    (∀ i : Fin k, Filter.Tendsto (fun n ↦ (T n).real i) Filter.atTop (𝓝 (T' i).toReal)) →
    0 < Filter.liminf (fun n ↦ ENNReal.ofReal (D (T n) R)) Filter.atTop)
lemma isSimplexDivergence_iff (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) :
    IsSimplexDivergence hk D ↔ ContDiffOn ℝ ∞
        (fun p : EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) ↦
          coordDivergence hk D p.1 p.2) (simplexChartDomain k ×ˢ simplexChartDomain k) ∧
      (∀ T R : PosPMF k, 0 ≤ D T R) ∧ (∀ T R : PosPMF k, D T R = 0 ↔ T = R) ∧
      (∀ R : PosPMF k, ∃ G : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ, G.PosDef ∧
        (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
          coordDivergence hk D (posPMFCoord R + ε) (posPMFCoord R) -
            (1 / 2 : ℝ) * ⟪ε, G.toEuclideanLin ε⟫) =O[𝓝 0] (fun ε ↦ ‖ε‖ ^ 3)) ∧
      (∀ (R : PosPMF k) (T : ℕ → PosPMF k) (T' : PMF (Fin k)), (∃ i : Fin k, T' i = 0) →
        (∀ i : Fin k, Filter.Tendsto (fun n ↦ (T n).real i) Filter.atTop (𝓝 (T' i).toReal)) →
        0 < Filter.liminf (fun n ↦ ENNReal.ofReal (D (T n) R)) Filter.atTop) := Iff.rfl
lemma IsSimplexDivergence.contDiffOn {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) : ContDiffOn ℝ ∞ (fun p :
      EuclideanSpace ℝ (Fin (k - 1)) × EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk D p.1 p.2) (simplexChartDomain k ×ˢ simplexChartDomain k) := hD.1
lemma IsSimplexDivergence.nonneg {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (T R : PosPMF k) : 0 ≤ D T R := hD.2.1 T R
lemma IsSimplexDivergence.eq_zero_iff {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (T R : PosPMF k) : D T R = 0 ↔ T = R := hD.2.2.1 T R
lemma IsSimplexDivergence.self {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) : D R R = 0 := (hD.eq_zero_iff R R).mpr rfl
lemma IsSimplexDivergence.pos_of_ne {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) {T R : PosPMF k} (hne : T ≠ R) : 0 < D T R :=
  lt_of_le_of_ne' (hD.nonneg T R) ((hD.eq_zero_iff T R).not.mpr hne)
lemma IsSimplexDivergence.contDiffOn_left {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) : ContDiffOn ℝ ∞ (fun y ↦
      coordDivergence hk D y (posPMFCoord R)) (simplexChartDomain k) := hD.contDiffOn.comp
  (contDiffOn_id.prodMk contDiffOn_const) fun _ hy ↦ ⟨hy, posPMFCoord_mem_simplexChartDomain hk R⟩
lemma IsSimplexDivergence.contDiffAt_left {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) {x : EuclideanSpace ℝ (Fin (k - 1))}
    (hx : x ∈ simplexChartDomain k) : ContDiffAt ℝ ∞ (fun y ↦
      coordDivergence hk D y (posPMFCoord R)) x :=
  (hD.contDiffOn_left R).contDiffAt ((isOpen_simplexChartDomain k).mem_nhds hx)
/-- Matrix $\bm{A}_{D, R}$ with entries $\bm{A}_{D, R}(i, j) =
\frac{1}{2} \frac{\partial^2 D(T \Vert R)}{\partial T_i \partial T_j}\big|_{T = R}$. -/
def divergenceMatrix (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (R : PosPMF k) :
    Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ := Matrix.of fun i j ↦ (1 / 2 : ℝ) * fderiv ℝ (fun x ↦
  fderiv ℝ (fun y ↦ coordDivergence hk D y (posPMFCoord R)) x (EuclideanSpace.single j 1))
  (posPMFCoord R) (EuclideanSpace.single i 1)
lemma divergenceMatrix_def (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (R : PosPMF k) :
    divergenceMatrix hk D R = Matrix.of fun i j ↦ (1 / 2 : ℝ) * fderiv ℝ (fun x ↦ fderiv ℝ
      (fun y ↦ coordDivergence hk D y (posPMFCoord R)) x (EuclideanSpace.single j 1))
      (posPMFCoord R) (EuclideanSpace.single i 1) := rfl
@[simp, grind =] lemma divergenceMatrix_apply (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (R : PosPMF k) (i j : Fin (k - 1)) : divergenceMatrix hk D R i j = (1 / 2 : ℝ) * fderiv ℝ
      (fun x ↦ fderiv ℝ (fun y ↦ coordDivergence hk D y (posPMFCoord R)) x
        (EuclideanSpace.single j 1)) (posPMFCoord R) (EuclideanSpace.single i 1) := rfl
/-- For a simplex divergence `D`, the first coordinate derivative at `posPMFCoord R` vanishes. -/
theorem fderiv_coordDivergence_self_eq_zero {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) :
    fderiv ℝ (fun y ↦ coordDivergence hk D y (posPMFCoord R)) (posPMFCoord R) = 0 := by
  refine IsLocalMin.fderiv_eq_zero ?_
  filter_upwards [(isOpen_simplexChartDomain k).mem_nhds
    (posPMFCoord_mem_simplexChartDomain hk R)] with y hy
  rw [coordDivergence_posPMFCoord hk D R R, hD.self R, coordDivergence_of_mem hk D hy
    (posPMFCoord_mem_simplexChartDomain hk R), posPMFOfCoord_posPMFCoord hk R]
  exact hD.nonneg _ R
private lemma sndFDeriv_coordDivergence_apply {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) (v w : EuclideanSpace ℝ (Fin (k - 1))) :
    fderiv ℝ (fun x ↦ fderiv ℝ (fun y ↦ coordDivergence hk D y (posPMFCoord R)) x w)
      (posPMFCoord R) v = fderiv ℝ (fderiv ℝ (fun y ↦ coordDivergence hk D y (posPMFCoord R)))
        (posPMFCoord R) v w := by
  let g : EuclideanSpace ℝ (Fin (k - 1)) → ℝ := fun y ↦ coordDivergence hk D y (posPMFCoord R)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ g) (posPMFCoord R) :=
    ((hD.contDiffAt_left R (posPMFCoord_mem_simplexChartDomain hk R)).fderiv_right (m := 1)
      (by simp)).differentiableAt one_ne_zero
  let ev := ContinuousLinearMap.apply ℝ ℝ w; change fderiv ℝ (ev ∘ fderiv ℝ g) _ v = _
  rw [(ev.hasFDerivAt.comp _ hdiff.hasFDerivAt).fderiv]; rfl
/-- Symmetry (`IsHermitian`) of `divergenceMatrix hk D R`. -/
theorem isHermitian_divergenceMatrix {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) : (divergenceMatrix hk D R).IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, divergenceMatrix_apply]
  rw [sndFDeriv_coordDivergence_apply hD R, sndFDeriv_coordDivergence_apply hD R,
    ((hD.contDiffAt_left R (posPMFCoord_mem_simplexChartDomain hk R)).isSymmSndFDerivAt (by simp))
      (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)]
private lemma eq_of_isHermitian_of_forall_quadForm_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hq : ∀ v : EuclideanSpace ℝ ι, ⟪v, A.toEuclideanLin v⟫ = ⟪v, B.toEuclideanLin v⟫) :
    A = B := by
  have hbilin : ∀ (M : Matrix ι ι ℝ), M.IsHermitian → ∀ i j : ι, 2 * M i j =
      ⟪EuclideanSpace.single i 1 + EuclideanSpace.single j 1,
        M.toEuclideanLin (EuclideanSpace.single i 1 + EuclideanSpace.single j 1)⟫ -
      ⟪EuclideanSpace.single i 1, M.toEuclideanLin (EuclideanSpace.single i 1)⟫ -
      ⟪EuclideanSpace.single j 1, M.toEuclideanLin (EuclideanSpace.single j 1)⟫ := fun M hM i j ↦ by
    have hentry : ∀ a b : ι, ⟪EuclideanSpace.single a (1 : ℝ),
        M.toEuclideanLin (EuclideanSpace.single b (1 : ℝ))⟫ = M a b := fun a b ↦ by
      simp [PiLp.inner_apply, EuclideanSpace.single, PiLp.ofLp_single]
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, hentry, hentry, hentry, hentry,
      show M j i = M i j by simpa using congrFun (congrFun hM i) j]; ring
  ext i j; linarith [hbilin A hA i j, hbilin B hB i j, hq (EuclideanSpace.single i 1),
    hq (EuclideanSpace.single i 1 + EuclideanSpace.single j 1), hq (EuclideanSpace.single j 1)]
private lemma tendsto_div_sq_zero_of_hasDerivAt {ψ dψ : ℝ → ℝ} (hψ0 : ψ 0 = 0) (hdψ0 : dψ 0 = 0)
    (hev : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt ψ (dψ t) t) (hdψ : HasDerivAt dψ 0 0) :
    Tendsto (fun t : ℝ ↦ ψ t / t ^ 2) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.eventually_nhds_iff.mp hev
  rw [Metric.tendsto_nhds]; intro ε hε; obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ :=
    (Metric.tendsto_nhdsWithin_nhds.mp (hasDerivAt_iff_tendsto_slope.mp hdψ)) ε hε
  filter_upwards [Ioo_mem_nhdsGT (lt_min hδ₀_pos hδ₂_pos)] with t ht
  have ht_pos : 0 < t := ht.1; have ht_lt0 := lt_of_lt_of_le ht.2 (min_le_left _ _)
  have h_in0 : ∀ s ∈ Icc (0 : ℝ) t, dist s 0 < δ₀ := fun s hs ↦ by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]; exact lt_of_le_of_lt hs.2 ht_lt0
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_deriv_eq_slope ψ ht_pos
    (fun s hs ↦ (hδ₀ (h_in0 s hs)).continuousAt.continuousWithinAt)
    (fun s hs ↦ (hδ₀ (h_in0 s (Ioo_subset_Icc_self hs))).differentiableAt.differentiableWithinAt)
  rw [(hδ₀ (h_in0 c (Ioo_subset_Icc_self hc_mem))).deriv, hψ0, sub_zero, sub_zero] at hc_eq
  have hc_slope := hδ₂ hc_mem.1.ne' (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc_mem.1]; exact lt_trans hc_mem.2
      (lt_of_lt_of_le ht.2 (min_le_right _ _)))
  simp only [slope, vsub_eq_sub, hdψ0, sub_zero, smul_eq_mul, Real.dist_eq, ← div_eq_inv_mul]
    at hc_slope
  have hψ_t : ψ t = t * dψ c := by
    have hmul := congrArg (· * t) hc_eq; simp only [div_mul_cancel₀ _ ht_pos.ne'] at hmul; linarith
  rw [Real.dist_eq, sub_zero, show ψ t / t ^ 2 = (dψ c / c) * (c / t) by
    rw [hψ_t]; field_simp [ht_pos.ne', hc_mem.1.ne'], abs_mul, abs_of_pos (div_pos hc_mem.1 ht_pos)]
  exact ((mul_le_mul_of_nonneg_left ((div_lt_one ht_pos).mpr hc_mem.2).le
    (abs_nonneg _)).trans_eq (mul_one _)).trans_lt hc_slope
/-- Uniqueness of the quadratic Taylor matrix: if `G` satisfies the quadratic Taylor condition in
`IsSimplexDivergence` at `R`, then `divergenceMatrix hk D R = (1 / 2 : ℝ) • G`. -/
theorem divergenceMatrix_eq_half_smul {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k)
    {G : Matrix (Fin (k - 1)) (Fin (k - 1)) ℝ} (hG : G.PosDef)
    (h_taylor : (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk D (posPMFCoord R + ε) (posPMFCoord R) -
        (1 / 2 : ℝ) * ⟪ε, G.toEuclideanLin ε⟫) =O[𝓝 0] (fun ε ↦ ‖ε‖ ^ 3)) :
    divergenceMatrix hk D R = (1 / 2 : ℝ) • G := by
  have hsymmG : ((1 / 2 : ℝ) • G).IsHermitian := by
    ext i j; simp [show G j i = G i j by simpa using congrFun (congrFun hG.isHermitian i) j]
  refine eq_of_isHermitian_of_forall_quadForm_eq (isHermitian_divergenceMatrix hD R) hsymmG
    fun v ↦ ?_
  let g : EuclideanSpace ℝ (Fin (k - 1)) → ℝ := fun y ↦ coordDivergence hk D y (posPMFCoord R)
  let x₀ := posPMFCoord R; have hg := hD.contDiffAt_left R (posPMFCoord_mem_simplexChartDomain hk R)
  have hA_quad : fderiv ℝ (fderiv ℝ g) x₀ v v =
      2 * ⟪v, (divergenceMatrix hk D R).toEuclideanLin v⟫ := by
    have heval : ∀ i j : Fin (k - 1), fderiv ℝ (fderiv ℝ g) x₀
        (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = 2 * divergenceMatrix hk D R i j :=
      fun i j ↦ by rw [divergenceMatrix_apply, sndFDeriv_coordDivergence_apply hD R]; ring
    conv_lhs => rw [show v = ∑ i : Fin (k - 1), v i • EuclideanSpace.single i (1 : ℝ) by
      ext m; simp [EuclideanSpace.single, Pi.single_apply]]
    simp only [map_sum, map_smul, sum_apply, smul_apply, smul_eq_mul, heval, PiLp.inner_apply,
      RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show divergenceMatrix hk D R j i = divergenceMatrix hk D R i j by
      simpa using congrFun (congrFun (isHermitian_divergenceMatrix hD R) i) j]; ring
  let φ : ℝ → ℝ := fun t ↦ g (x₀ + t • v)
  have hlim_G : Tendsto (fun t : ℝ ↦ φ t / t ^ 2) (𝓝[>] 0)
      (𝓝 ((1 / 2 : ℝ) * ⟪v, G.toEuclideanLin v⟫)) := by
    have h_t3 : (fun t : ℝ ↦ φ t - (1 / 2 : ℝ) * (t ^ 2 * ⟪v, G.toEuclideanLin v⟫)) =O[𝓝[>] 0]
        (fun t : ℝ ↦ t ^ 3) :=
      ((h_taylor.comp_tendsto (((continuous_id.smul continuous_const).continuousAt.tendsto.mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)).trans_eq (by simp))).congr'
        (Eventually.of_forall fun t ↦ by
          simp [φ, g, x₀, map_smul, real_inner_smul_left, real_inner_smul_right]; ring)
        EventuallyEq.rfl).trans <| IsBigO.of_bound (‖v‖ ^ 3) <| by
          filter_upwards [self_mem_nhdsWithin] with t (_ : 0 < t)
          simp [norm_smul, mul_pow, mul_comm]
    have h_div : (fun t : ℝ ↦ φ t / t ^ 2 - (1 / 2 : ℝ) * ⟪v, G.toEuclideanLin v⟫) =O[𝓝[>] 0]
        (fun t : ℝ ↦ t) :=
      (h_t3.mul (isBigO_refl (fun t : ℝ ↦ (t ^ 2)⁻¹) (𝓝[>] 0))).congr'
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp [ht.ne'])
        (by filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t); field_simp [ht.ne'])
    simpa using ((tendsto_const_nhds (x := (1 / 2 : ℝ) * ⟪v, G.toEuclideanLin v⟫)).add
      (h_div.trans_tendsto continuousWithinAt_id.tendsto)).congr (fun t ↦ by ring)
  have hlim_A : Tendsto (fun t : ℝ ↦ φ t / t ^ 2) (𝓝[>] 0)
      (𝓝 ⟪v, (divergenceMatrix hk D R).toEuclideanLin v⟫) := by
    let qA := ⟪v, (divergenceMatrix hk D R).toEuclideanLin v⟫
    let ψ : ℝ → ℝ := fun t ↦ φ t - t ^ 2 * qA
    let dψ : ℝ → ℝ := fun t ↦ fderiv ℝ g (x₀ + t • v) v - 2 * t * qA
    have hline : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ x₀ + s • v) v t := fun t ↦ by
      simpa using ((hasDerivAt_id t).smul_const v).const_add x₀
    have hev_diff : ∀ᶠ t : ℝ in 𝓝 0, HasDerivAt ψ (dψ t) t := by
      obtain ⟨U, hU_nhds, hU_cd⟩ :=
        (hg.of_le (m := 1) (by simp)).contDiffOn (m := 1) le_rfl (by simp)
      obtain ⟨V, hVU, hV_open, hxV⟩ := mem_nhds_iff.mp hU_nhds
      have hnhds : ∀ᶠ y in 𝓝 x₀, DifferentiableAt ℝ g y := by
        filter_upwards [hV_open.mem_nhds hxV] with y hy
        exact ((hU_cd.mono hVU y hy).contDiffAt (hV_open.mem_nhds hy)).differentiableAt one_ne_zero
      filter_upwards [(by fun_prop : Continuous (fun s : ℝ ↦ x₀ + s • v)).continuousAt.eventually
        (by simpa using hnhds)] with t ht
      exact (show HasDerivAt φ (fderiv ℝ g (x₀ + t • v) v) t by
        simpa [Function.comp_def, φ] using ht.hasFDerivAt.comp_hasDerivAt t (hline t)).sub
        (by simpa [mul_assoc] using (hasDerivAt_pow 2 t).mul_const qA)
    have hdψ_deriv : HasDerivAt dψ 0 0 := by
      let ev := ContinuousLinearMap.apply ℝ ℝ v
      have hfg0 : DifferentiableAt ℝ (fderiv ℝ g) (x₀ + (0 : ℝ) • v) := by
        simpa using (hg.fderiv_right (m := 1) (by simp)).differentiableAt one_ne_zero
      have h1 : HasDerivAt (fun t : ℝ ↦ fderiv ℝ g (x₀ + t • v) v)
          (fderiv ℝ (fderiv ℝ g) x₀ v v) 0 := by simpa [Function.comp_def, ev] using
        (ev.hasFDerivAt.comp (x₀ + (0 : ℝ) • v) hfg0.hasFDerivAt).comp_hasDerivAt 0 (hline 0)
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * qA) (2 * qA) 0 := by
        simpa [mul_assoc] using ((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const qA
      have hsub := h1.sub h2; rwa [hA_quad, sub_self] at hsub
    have hadd := (tendsto_div_sq_zero_of_hasDerivAt (by simp [ψ, φ, g, x₀, hD.self R])
      (by dsimp [dψ]; rw [zero_smul, add_zero, fderiv_coordDivergence_self_eq_zero hD R]; simp)
      hev_diff hdψ_deriv).add (tendsto_const_nhds (x := qA))
    rw [zero_add] at hadd; refine hadd.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change (φ t - t ^ 2 * qA) / t ^ 2 + qA = φ t / t ^ 2; field_simp [ht.ne']; ring
  simpa [Matrix.toEuclideanLin, LinearMap.smul_apply, real_inner_smul_right] using
    tendsto_nhds_unique hlim_A hlim_G
/-- Positive definiteness of `divergenceMatrix hk D R` for any simplex divergence `D`. -/
theorem posDef_divergenceMatrix {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) : (divergenceMatrix hk D R).PosDef := by
  obtain ⟨G, hG_pd, hG_tay⟩ := hD.2.2.2.1 R; rw [divergenceMatrix_eq_half_smul hD R hG_pd hG_tay]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_
  · ext i j; simp [show G j i = G i j by simpa using congrFun (congrFun hG_pd.isHermitian i) j]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_pos (by norm_num) (hG_pd.dotProduct_mulVec_pos hx)
/-- Filter-asymptotic quadratic Taylor expansion `\eqref{eq:tayldivA}` in displacements. -/
theorem coordDivergence_sub_quadForm_isBigO_cube {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) :
    (fun ε : EuclideanSpace ℝ (Fin (k - 1)) ↦
      coordDivergence hk D (posPMFCoord R + ε) (posPMFCoord R) -
        ⟪ε, (divergenceMatrix hk D R).toEuclideanLin ε⟫) =O[𝓝 0] (fun ε ↦ ‖ε‖ ^ 3) := by
  obtain ⟨G, hG_pd, hG_tay⟩ := hD.2.2.2.1 R; rw [divergenceMatrix_eq_half_smul hD R hG_pd hG_tay]
  exact hG_tay.congr_left fun ε ↦ by simp [Matrix.toEuclideanLin, real_inner_smul_right]
/-- Filter-asymptotic quadratic Taylor expansion `\eqref{eq:tayldivA}` on `PosPMF k`. -/
theorem div_sub_quadForm_isBigO_cube {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) :
    (fun T : PosPMF k ↦ D T R - ⟪posPMFCoord T - posPMFCoord R,
        (divergenceMatrix hk D R).toEuclideanLin (posPMFCoord T - posPMFCoord R)⟫)
      =O[Filter.comap posPMFCoord (𝓝 (posPMFCoord R))]
    (fun T : PosPMF k ↦ ‖posPMFCoord T - posPMFCoord R‖ ^ 3) := by
  have hlim : Tendsto (fun T : PosPMF k ↦ posPMFCoord T - posPMFCoord R)
      (Filter.comap posPMFCoord (𝓝 (posPMFCoord R))) (𝓝 0) := by
    simpa using (tendsto_comap (f := posPMFCoord) (x := 𝓝 (posPMFCoord R))).sub
      (tendsto_const_nhds (x := posPMFCoord R))
  refine ((coordDivergence_sub_quadForm_isBigO_cube hD R).comp_tendsto hlim).congr'
    (Eventually.of_forall fun T ↦ by simp [add_sub_cancel, coordDivergence_posPMFCoord hk])
    EventuallyEq.rfl
/-- Quantitative ball form of `\eqref{eq:tayldivA}` on a coordinate ball around `R`. -/
theorem exists_div_sub_quadForm_le_cube {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) :
    ∃ δ > 0, ∃ M > 0, ∀ T : PosPMF k, ‖posPMFCoord T - posPMFCoord R‖ < δ →
      |D T R - ⟪posPMFCoord T - posPMFCoord R,
        (divergenceMatrix hk D R).toEuclideanLin (posPMFCoord T - posPMFCoord R)⟫| ≤
        M * ‖posPMFCoord T - posPMFCoord R‖ ^ 3 := by
  obtain ⟨C, hC_ev⟩ := (coordDivergence_sub_quadForm_isBigO_cube hD R).bound
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.eventually_nhds_iff.mp hC_ev
  refine ⟨δ, hδ_pos, max C 1, by positivity, fun T hT ↦ ?_⟩
  have hb := hδ (y := posPMFCoord T - posPMFCoord R) (by simpa [dist_zero_right] using hT)
  simp only [add_sub_cancel, coordDivergence_posPMFCoord hk, Real.norm_eq_abs, norm_pow,
    abs_norm] at hb
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))

/-! ### 2. Boundary `liminf` extension and sublevel-ball separation -/
/-- Boundary `liminf` extension of `D` (`2 ≤ k`) to arbitrary `T : PMF (Fin k)`, in `ℝ≥0∞`. -/
def divergenceExt (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (T : PMF (Fin k)) (R : PosPMF k) : ℝ≥0∞ :=
  Filter.liminf (fun x : EuclideanSpace ℝ (Fin (k - 1)) ↦
      ENNReal.ofReal (coordDivergence hk D x (posPMFCoord R)))
    (nhdsWithin (pmfCoord T) (simplexChartDomain k))
lemma divergenceExt_def (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (T : PMF (Fin k)) (R : PosPMF k) : divergenceExt hk D T R =
      Filter.liminf (fun x : EuclideanSpace ℝ (Fin (k - 1)) ↦
          ENNReal.ofReal (coordDivergence hk D x (posPMFCoord R)))
        (nhdsWithin (pmfCoord T) (simplexChartDomain k)) := rfl
/-- On interior distributions `P : PosPMF k`, `divergenceExt` equals `ENNReal.ofReal (D P R)`. -/
@[simp, grind =] theorem divergenceExt_posPMF {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (P R : PosPMF k) :
    divergenceExt hk D P.toPMF R = ENNReal.ofReal (D P R) := by
  have hx₀ := posPMFCoord_mem_simplexChartDomain hk P
  have hnhds : nhdsWithin (pmfCoord P.toPMF) (simplexChartDomain k) = 𝓝 (posPMFCoord P) :=
    nhdsWithin_eq_nhds.mpr ((isOpen_simplexChartDomain k).mem_nhds hx₀)
  rw [divergenceExt_def, hnhds]; simpa [Function.comp_def, coordDivergence_posPMFCoord hk] using
    (ENNReal.continuous_ofReal.continuousAt.comp
      (hD.contDiffAt_left R hx₀).continuousAt).tendsto.liminf_eq
private lemma tendsto_real_all_of_tendsto_posPMFCoord (hk : 1 ≤ k) {T : ℕ → PosPMF k}
    {T' : PMF (Fin k)} (hlim : Tendsto (fun n ↦ posPMFCoord (T n)) atTop (𝓝 (pmfCoord T')))
    (i : Fin k) : Tendsto (fun n ↦ (T n).real i) atTop (𝓝 (T' i).toReal) := by
  by_cases hi : i.val < k - 1
  · exact (PiLp.continuous_apply 2 _ ⟨i.val, hi⟩).continuousAt.tendsto.comp hlim
  · rw [show i = ⟨k - 1, by omega⟩ by ext; simp; omega]
    have h1 := (((continuous_const (y := (1 : ℝ))).sub
      (continuous_sum_coord (k - 1))).continuousAt.tendsto).comp hlim
    simp only [Pi.sub_apply, Function.comp_def] at h1
    rw [show (1 : ℝ) - ∑ j : Fin (k - 1), pmfCoord T' j = (T' ⟨k - 1, by omega⟩).toReal by
      linarith [sum_pmfCoord_add_last hk T']] at h1
    refine h1.congr fun n ↦ by
      change (1 : ℝ) - ∑ j : Fin (k - 1), posPMFCoord (T n) j = (T n).real ⟨k - 1, by omega⟩
      linarith [sum_posPMFCoord_add_last hk (T n)]
private lemma false_of_tendsto_div_zero_of_ne {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) {R : PosPMF k} {P : ℕ → PosPMF k}
    {y_star : EuclideanSpace ℝ (Fin (k - 1))} (h_cl : y_star ∈ closure (simplexChartDomain k))
    (h_lim : Tendsto (fun n ↦ posPMFCoord (P n)) atTop (𝓝 y_star))
    (hD_zero : Tendsto (fun n ↦ D (P n) R) atTop (𝓝 0)) (hne : y_star ≠ posPMFCoord R) : False := by
  by_cases hy_mem : y_star ∈ simplexChartDomain k
  · let Q' := posPMFOfCoord (Nat.le_of_succ_le hk) y_star hy_mem
    have hQ'_ne : Q' ≠ R := fun h ↦ hne <| by
      simpa [Q', posPMFCoord_posPMFOfCoord] using congrArg posPMFCoord h
    exact hQ'_ne ((hD.eq_zero_iff Q' R).mp (tendsto_nhds_unique (by
      simpa [Function.comp_def, coordDivergence_posPMFCoord hk, coordDivergence_of_mem hk D hy_mem
        (posPMFCoord_mem_simplexChartDomain hk R), posPMFOfCoord_posPMFCoord hk R, Q'] using
        ((hD.contDiffAt_left R hy_mem).continuousAt.tendsto.comp h_lim)) hD_zero))
  · have hy_set : y_star ∈ { y : EuclideanSpace ℝ (Fin (k - 1)) |
        (∀ i, 0 ≤ y i) ∧ ∑ i, y i ≤ 1 } := by rwa [← closure_simplexChartDomain_eq hk]
    let T' : PMF (Fin k) := pmfOfClosedCoord (Nat.le_of_succ_le hk) ⟨y_star, hy_set⟩
    have hT' : pmfCoord T' = y_star := pmfCoord_pmfOfClosedCoord (Nat.le_of_succ_le hk) ⟨_, hy_set⟩
    have hpos := hD.2.2.2.2 R P T' ((exists_apply_eq_zero_iff_pmfCoord_notMem
        (Nat.le_of_succ_le hk) T').mpr (by simpa [hT'] using hy_mem))
      (tendsto_real_all_of_tendsto_posPMFCoord (Nat.le_of_succ_le hk) (by simpa [hT'] using h_lim))
    have h0 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (D (P n) R)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp hD_zero
    rw [h0.liminf_eq] at hpos; exact lt_irrefl 0 hpos
/-- Uniform boundary positivity of `divergenceExt`: there exists `r_bdry > 0` bounding
`divergenceExt hk D T R` from below on every boundary distribution `T` (`∃ i, T i = 0`). -/
theorem exists_pos_le_divergenceExt_of_exists_eq_zero {hk : 2 ≤ k}
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) (R : PosPMF k) :
    ∃ r_bdry : ℝ, 0 < r_bdry ∧ ∀ T : PMF (Fin k), (∃ i : Fin k, T i = 0) →
      ENNReal.ofReal r_bdry ≤ divergenceExt hk D T R := by
  by_contra! hbad; have hex : ∀ m : ℕ, ∃ P : PosPMF k, ∃ y ∈ frontier (simplexChartDomain k),
      dist (posPMFCoord P) y < 1 / ((m : ℝ) + 1) ∧ D P R < 1 / ((m : ℝ) + 1) := fun m ↦ by
    have hm_pos : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨T, hT_bdry, hT_lt⟩ := hbad (1 / ((m : ℝ) + 1)) hm_pos
    have hy_cl := pmfCoord_mem_closure_simplexChartDomain hk T
    have hy_fr : pmfCoord T ∈ frontier (simplexChartDomain k) := by
      rw [frontier, (isOpen_simplexChartDomain k).interior_eq]
      exact ⟨hy_cl, (exists_apply_eq_zero_iff_pmfCoord_notMem (Nat.le_of_succ_le hk) T).mp hT_bdry⟩
    have hne := mem_closure_iff_nhdsWithin_neBot.mp hy_cl
    have hfreq : ∃ᶠ x in nhdsWithin (pmfCoord T) (simplexChartDomain k),
        ENNReal.ofReal (coordDivergence hk D x (posPMFCoord R)) <
          ENNReal.ofReal (1 / ((m : ℝ) + 1)) := by
      by_contra hnf; rw [Filter.not_frequently] at hnf
      exact not_le_of_gt hT_lt (le_liminf_of_le (isCoboundedUnder_ge_of_le _ fun _ ↦ le_top)
        (by filter_upwards [hnf] with x hx using not_lt.mp hx))
    have hev_mem : ∀ᶠ x in nhdsWithin (pmfCoord T) (simplexChartDomain k),
        x ∈ simplexChartDomain k ∧ dist x (pmfCoord T) < 1 / ((m : ℝ) + 1) := by
      filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Metric.ball_mem_nhds _ hm_pos)]
        with x hx1 hx2 using ⟨hx1, Metric.mem_ball.mp hx2⟩
    obtain ⟨x, hx_lt, hx_dom, hx_dist⟩ := (hfreq.and_eventually hev_mem).exists
    rw [coordDivergence_of_mem hk D hx_dom (posPMFCoord_mem_simplexChartDomain hk R),
      posPMFOfCoord_posPMFCoord hk R] at hx_lt
    exact ⟨posPMFOfCoord (Nat.le_of_succ_le hk) x hx_dom, pmfCoord T, hy_fr,
      by simpa [posPMFCoord_posPMFOfCoord] using hx_dist,
      (ENNReal.ofReal_lt_ofReal_iff hm_pos).mp hx_lt⟩
  choose Pseq yseq hy_fr hdist hD_lt using hex; obtain ⟨y_star, hy_star_fr, φ, hφ_mono, hφ_lim⟩ :=
    ((isCompact_closure_simplexChartDomain k).of_isClosed_subset isClosed_frontier
      frontier_subset_closure).tendsto_subseq hy_fr
  have h1div_φ : Tendsto (fun n : ℕ ↦ 1 / ((φ n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
  refine false_of_tendsto_div_zero_of_ne hD (frontier_subset_closure hy_star_fr) ?_
    (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1div_φ
      (fun _ ↦ hD.nonneg _ R) (fun n ↦ (hD_lt (φ n)).le)) (fun hyR ↦ hy_star_fr.2 <| by
      rw [(isOpen_simplexChartDomain k).interior_eq, hyR]
      exact posPMFCoord_mem_simplexChartDomain hk R)
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [h1div_φ.eventually (gt_mem_nhds (half_pos hε)),
    (Metric.tendsto_nhds.mp hφ_lim) (ε / 2) (half_pos hε)] with n hn1 hn2
  have h2 : dist (yseq (φ n)) y_star < ε / 2 := by simpa using hn2
  linarith [dist_triangle (posPMFCoord (Pseq (φ n))) (yseq (φ n)) y_star, hdist (φ n)]
/-- Below `r_bdry`, the extended sublevel ball contains only strictly positive distributions. -/
theorem sublevel_divergenceExt_eq_of_le_bdry {hk : 2 ≤ k}
    {D : PosPMF k → PosPMF k → ℝ} (hD : IsSimplexDivergence hk D) {R : PosPMF k}
    {r_bdry r : ℝ} (h_bdry : ∀ T : PMF (Fin k), (∃ i : Fin k, T i = 0) →
      ENNReal.ofReal r_bdry ≤ divergenceExt hk D T R) (hr : r ≤ r_bdry) :
    { T : PMF (Fin k) | divergenceExt hk D T R < ENNReal.ofReal r } =
      { T : PMF (Fin k) | ∃ P' : PosPMF k, P'.toPMF = T ∧ D P' R < r } := by
  ext T; simp only [Set.mem_ofPred_eq]; constructor
  · intro hlt; have hr_pos : 0 < r := by
      by_contra hr_le; push Not at hr_le; simp [ENNReal.ofReal_eq_zero.mpr hr_le] at hlt
    have hno_zero : ¬ ∃ i : Fin k, T i = 0 := fun hzero ↦
      not_le_of_gt (hlt.trans_le (ENNReal.ofReal_le_ofReal hr)) (h_bdry T hzero)
    push Not at hno_zero; let P' : PosPMF k := PosPMF.mk T hno_zero
    have hlt' : divergenceExt hk D P'.toPMF R < ENNReal.ofReal r := hlt
    rw [divergenceExt_posPMF hD P' R] at hlt'
    exact ⟨P', rfl, (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hlt'⟩
  · rintro ⟨P', rfl, hDlt⟩; rw [divergenceExt_posPMF hD P' R]
    exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt (hD.nonneg P' R) hDlt)).mpr hDlt

/-! ### 3. Fisher-invariant and locally invariant divergences -/
/-- Invariant divergence on `PosPMF k` (`2 ≤ k`): `divergenceMatrix hk D R = η • Σ_R` for a
global constant `η > 0`. -/
def IsInvariantDivergence (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) : Prop :=
  IsSimplexDivergence hk D ∧
    ∃ η : ℝ, 0 < η ∧ ∀ R : PosPMF k, divergenceMatrix hk D R = η • simplexFisherMatrix hk R
lemma isInvariantDivergence_iff (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) :
    IsInvariantDivergence hk D ↔ IsSimplexDivergence hk D ∧ ∃ η : ℝ, 0 < η ∧
      ∀ R : PosPMF k, divergenceMatrix hk D R = η • simplexFisherMatrix hk R := Iff.rfl
/-- Non-invariant divergence on `PosPMF k` (`2 ≤ k`): a simplex divergence that is not invariant. -/
def IsNonInvariantDivergence (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) : Prop :=
  IsSimplexDivergence hk D ∧ ¬ IsInvariantDivergence hk D
lemma isNonInvariantDivergence_iff (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) :
    IsNonInvariantDivergence hk D ↔
      IsSimplexDivergence hk D ∧ ¬ IsInvariantDivergence hk D := Iff.rfl
/-- Local Fisher proportionality of `divergenceMatrix hk D P` at a specific `P : PosPMF k`. -/
def IsLocallyInvariantAt (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ) (P : PosPMF k) : Prop :=
  ∃ η : ℝ, 0 < η ∧ divergenceMatrix hk D P = η • simplexFisherMatrix hk P
@[simp, grind =] theorem isLocallyInvariantAt_iff (hk : 2 ≤ k) (D : PosPMF k → PosPMF k → ℝ)
    (P : PosPMF k) : IsLocallyInvariantAt hk D P ↔
      ∃ η : ℝ, 0 < η ∧ divergenceMatrix hk D P = η • simplexFisherMatrix hk P := Iff.rfl
lemma IsInvariantDivergence.isLocallyInvariantAt {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsInvariantDivergence hk D) (P : PosPMF k) : IsLocallyInvariantAt hk D P := by
  obtain ⟨_, η, hη, hmat⟩ := hD; exact ⟨η, hη, hmat P⟩
/-- Quadratic Taylor expansion `\eqref{eq:tylpfd}` when `divergenceMatrix hk D R = η • Σ_R`. -/
theorem div_sub_fisherQuadForm_isBigO_cube {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) {η : ℝ}
    (hη : divergenceMatrix hk D R = η • simplexFisherMatrix hk R) :
    (fun T : PosPMF k ↦ D T R - η * ⟪posPMFCoord T - posPMFCoord R,
        (simplexFisherMatrix hk R).toEuclideanLin (posPMFCoord T - posPMFCoord R)⟫)
      =O[Filter.comap posPMFCoord (𝓝 (posPMFCoord R))]
    (fun T : PosPMF k ↦ ‖posPMFCoord T - posPMFCoord R‖ ^ 3) := by
  refine (div_sub_quadForm_isBigO_cube hD R).congr_left fun T ↦ ?_
  rw [hη]; simp [Matrix.toEuclideanLin, real_inner_smul_right]

/-! ### 4. Reverse-Pinsker coordinate bound (`pinskercon`) and KL Taylor expansion (`ctaylor`) -/
private lemma exists_pos_mul_norm_sq_le_quadForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : Matrix ι ι ℝ} (hA : A.PosDef) :
    ∃ c : ℝ, 0 < c ∧ ∀ v : EuclideanSpace ℝ ι, c * ‖v‖ ^ 2 ≤ ⟪v, A.toEuclideanLin v⟫ := by
  let q : EuclideanSpace ℝ ι → ℝ := fun v ↦ ⟪v, A.toEuclideanLin v⟫
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_sphere (0 : EuclideanSpace ℝ ι) 1).exists_isMinOn
    ⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp [PiLp.norm_single]⟩
    (show Continuous q from
      Continuous.inner continuous_id A.toEuclideanLin.continuous_of_finiteDimensional).continuousOn
  have hv₀_ne : v₀.ofLp ≠ 0 := fun h ↦ by
    have hnorm := mem_sphere_zero_iff_norm.mp hv₀_mem; simp [WithLp.ofLp_injective 2 h] at hnorm
  refine ⟨q v₀, by simpa [q, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    Matrix.toLpLin_apply, dotProduct, star_trivial, mul_comm] using hA.dotProduct_mulVec_pos hv₀_ne,
    fun v ↦ ?_⟩
  by_cases hv : v = 0; · subst hv; simp [q]
  · have hnv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hu_ge : q v₀ ≤ q ((‖v‖⁻¹) • v) := hv₀_min (by simp [norm_smul, hnv_pos.ne'])
    rw [show q ((‖v‖⁻¹) • v) = (‖v‖ ^ 2)⁻¹ * q v by
      simp only [q, map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp [hnv_pos.ne']] at hu_ge
    exact (mul_le_mul_of_nonneg_right hu_ge (sq_nonneg _)).trans_eq
      (by dsimp [q]; field_simp [hnv_pos.ne'])
/-- **Uniform sublevel-ball diameter bound**: for any simplex divergence `D` (`2 ≤ k`) and
reference `R : PosPMF k`, there exist `C, r₀ > 0` such that `D T R < r` (`0 < r < r₀`) implies
`‖posPMFCoord T - posPMFCoord R‖ ≤ C * √r`. -/
theorem exists_norm_sub_posPMFCoord_le_mul_sqrt {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) :
    ∃ C > 0, ∃ r₀ > 0, ∀ r ∈ Set.Ioo (0 : ℝ) r₀, ∀ T : PosPMF k,
      D T R < r → ‖posPMFCoord T - posPMFCoord R‖ ≤ C * Real.sqrt r := by
  have hne_idx : Nonempty (Fin (k - 1)) := ⟨⟨0, by omega⟩⟩
  obtain ⟨δ₁, hδ₁_pos, M, hM_pos, h_tay⟩ := exists_div_sub_quadForm_le_cube hD R
  obtain ⟨lam, hlam_pos, h_rr⟩ := exists_pos_mul_norm_sq_le_quadForm (posDef_divergenceMatrix hD R)
  let δ := min δ₁ (lam / (2 * M)); have hδ_pos : 0 < δ := lt_min hδ₁_pos (by positivity)
  have h_ball_lb : ∀ T : PosPMF k, ‖posPMFCoord T - posPMFCoord R‖ < δ →
      (lam / 2) * ‖posPMFCoord T - posPMFCoord R‖ ^ 2 ≤ D T R := fun T hT ↦ by
    have hM_mul : M * ‖posPMFCoord T - posPMFCoord R‖ ≤ lam / 2 :=
      (mul_le_mul_of_nonneg_left (lt_of_lt_of_le hT (min_le_right _ _)).le hM_pos.le).trans_eq
        (by field_simp [hM_pos.ne'])
    have hM3 : M * ‖posPMFCoord T - posPMFCoord R‖ ^ 3 ≤
        (lam / 2) * ‖posPMFCoord T - posPMFCoord R‖ ^ 2 :=
      (show M * ‖posPMFCoord T - posPMFCoord R‖ ^ 3 =
        (M * ‖posPMFCoord T - posPMFCoord R‖) * ‖posPMFCoord T - posPMFCoord R‖ ^ 2 by ring) ▸
        mul_le_mul_of_nonneg_right hM_mul (sq_nonneg _)
    linarith [(abs_sub_le_iff.mp (h_tay T (lt_of_lt_of_le hT (min_le_left _ _)))).2,
      h_rr (posPMFCoord T - posPMFCoord R)]
  have hex_r₀ : ∃ r₀ > 0, ∀ T : PosPMF k, δ ≤ ‖posPMFCoord T - posPMFCoord R‖ → r₀ ≤ D T R := by
    by_contra! hbad
    choose Pseq hδ_ge hD_lt using fun m : ℕ ↦ hbad (1 / ((m : ℝ) + 1)) (by positivity)
    obtain ⟨y_star, hy_cl, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closure_simplexChartDomain k).tendsto_subseq fun m ↦
        subset_closure (posPMFCoord_mem_simplexChartDomain hk (Pseq m))
    refine false_of_tendsto_div_zero_of_ne hD hy_cl hφ_lim
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
        (fun _ ↦ hD.nonneg _ R) (fun n ↦ (hD_lt (φ n)).le)) fun hyR ↦ by
      obtain ⟨n, hn⟩ := ((by simpa [hyR] using ((hφ_lim : Tendsto _ _ (𝓝 y_star)).sub
        (tendsto_const_nhds (x := posPMFCoord R))).norm : Tendsto (fun n ↦
          ‖posPMFCoord (Pseq (φ n)) - posPMFCoord R‖) atTop (𝓝 0)).eventually
        (gt_mem_nhds hδ_pos)).exists
      exact not_le_of_gt hn (hδ_ge (φ n))
  obtain ⟨r₀, hr₀_pos, hr₀_lb⟩ := hex_r₀
  refine ⟨Real.sqrt (2 / lam), Real.sqrt_pos.mpr (by positivity), r₀, hr₀_pos, fun r hr T hDT ↦ ?_⟩
  have hT_ball : ‖posPMFCoord T - posPMFCoord R‖ < δ := by
    by_contra hge; push Not at hge; linarith [hr₀_lb T hge, hr.2]
  have hsq_le : ‖posPMFCoord T - posPMFCoord R‖ ^ 2 ≤ (2 / lam) * r :=
    ((show ‖posPMFCoord T - posPMFCoord R‖ ^ 2 =
      (2 / lam) * ((lam / 2) * ‖posPMFCoord T - posPMFCoord R‖ ^ 2) by
        field_simp [hlam_pos.ne']).symm ▸
      mul_le_mul_of_nonneg_left (h_ball_lb T hT_ball) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hDT.le (by positivity))
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_mul (by positivity)]
  exact Real.sqrt_le_sqrt hsq_le
/-- **Lemma `pinskercon`** (`part1proof.tex:38`, `apdxB_pinsker.tex`): if `D (T n) R = O(b n)` for
a simplex divergence `D` and positive `b n → 0`, then
`‖posPMFCoord (T n) - posPMFCoord R‖ = O(√(b n))`. -/
theorem norm_sub_posPMFCoord_isBigO_sqrt {hk : 2 ≤ k} {D : PosPMF k → PosPMF k → ℝ}
    (hD : IsSimplexDivergence hk D) (R : PosPMF k) (T : ℕ → PosPMF k) (b : ℕ → ℝ)
    (hb_pos : ∀ n : ℕ, 0 < b n) (hb_lim : Tendsto b atTop (𝓝 0))
    (h_bigO : (fun n : ℕ ↦ D (T n) R) =O[atTop] b) :
    (fun n : ℕ ↦ ‖posPMFCoord (T n) - posPMFCoord R‖) =O[atTop] (fun n ↦ Real.sqrt (b n)) := by
  obtain ⟨C, _, r₀, hr₀_pos, hsub⟩ := exists_norm_sub_posPMFCoord_le_mul_sqrt hD R
  obtain ⟨M, hM_ev⟩ := h_bigO.bound; let M' := max M 1
  have hev_b : ∀ᶠ n in atTop, (M' + 1) * b n < r₀ :=
    (by simpa using (tendsto_const_nhds (x := M' + 1)).mul hb_lim :
      Tendsto (fun n ↦ (M' + 1) * b n) atTop (𝓝 0)).eventually (gt_mem_nhds hr₀_pos)
  refine IsBigO.of_bound (C * Real.sqrt (M' + 1)) ?_
  filter_upwards [hM_ev, hev_b] with n hn_bigO hn_small
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hD_le : D (T n) R ≤ M' * b n := by
    rw [Real.norm_of_nonneg (hD.nonneg _ R), Real.norm_of_nonneg (hb_pos n).le] at hn_bigO
    exact hn_bigO.trans (mul_le_mul_of_nonneg_right (le_max_left M 1) (hb_pos n).le)
  have hbound := hsub ((M' + 1) * b n) ⟨mul_pos (by positivity) (hb_pos n), hn_small⟩ (T n)
    (by nlinarith [hb_pos n])
  rwa [Real.sqrt_mul (by positivity), ← mul_assoc] at hbound
/-- **Mutual asymptotic equivalence of divergences** (`part1proof.tex:43-45`): for any two simplex
divergences `D₁, D₂` and positive `b n → 0`, `D₁ (T n) R = O(b n) ↔ D₂ (T n) R = O(b n)`. -/
theorem div_isBigO_iff_div_isBigO {hk : 2 ≤ k} {D₁ D₂ : PosPMF k → PosPMF k → ℝ}
    (hD₁ : IsSimplexDivergence hk D₁) (hD₂ : IsSimplexDivergence hk D₂) (R : PosPMF k)
    (T : ℕ → PosPMF k) (b : ℕ → ℝ) (hb_pos : ∀ n : ℕ, 0 < b n)
    (hb_lim : Tendsto b atTop (𝓝 0)) :
    (fun n ↦ D₁ (T n) R) =O[atTop] b ↔ (fun n ↦ D₂ (T n) R) =O[atTop] b := by
  have h_imp : ∀ {Da Db : PosPMF k → PosPMF k → ℝ}, IsSimplexDivergence hk Da →
      IsSimplexDivergence hk Db → (fun n ↦ Da (T n) R) =O[atTop] b →
      (fun n ↦ Db (T n) R) =O[atTop] b := by
    intro Da Db hDa hDb ha
    have hcoord := norm_sub_posPMFCoord_isBigO_sqrt hDa R T b hb_pos hb_lim ha
    have hcoord_lim : Tendsto (fun n ↦ posPMFCoord (T n)) atTop (𝓝 (posPMFCoord R)) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr (hcoord.trans_tendsto (by
        simpa [Function.comp_def] using Real.continuous_sqrt.continuousAt.tendsto.comp hb_lim))
    have htay :=
      (div_sub_quadForm_isBigO_cube hDb R).comp_tendsto (tendsto_comap_iff.mpr hcoord_lim)
    let A := Matrix.toEuclideanCLM (n := Fin (k - 1)) (𝕜 := ℝ) (divergenceMatrix hk Db R)
    have hsq : (fun n ↦ ‖posPMFCoord (T n) - posPMFCoord R‖ ^ 2) =O[atTop] b :=
      (hcoord.pow 2).congr' EventuallyEq.rfl
        (Eventually.of_forall fun n ↦ Real.sq_sqrt (hb_pos n).le)
    have hA_bound : (fun n ↦ ⟪posPMFCoord (T n) - posPMFCoord R,
        (divergenceMatrix hk Db R).toEuclideanLin (posPMFCoord (T n) - posPMFCoord R)⟫)
        =O[atTop] b := (IsBigO.of_norm_le fun n ↦ by
      rw [Real.norm_eq_abs]; exact (abs_real_inner_le_norm _ _).trans <|
        (mul_le_mul_of_nonneg_left (A.le_opNorm _) (norm_nonneg _)).trans_eq (by ring)).trans
      (hsq.const_mul_left ‖A‖)
    have hcube : (fun n ↦ ‖posPMFCoord (T n) - posPMFCoord R‖ ^ 3) =O[atTop] b :=
      (hcoord.pow 3).trans <| IsBigO.of_bound 1 <| by
        filter_upwards [hb_lim.eventually (gt_mem_nhds one_pos)] with n hn
        have hb0 := (hb_pos n).le; rw [Real.norm_of_nonneg (pow_nonneg (Real.sqrt_nonneg _) 3),
          Real.norm_of_nonneg hb0, one_mul, pow_succ, Real.sq_sqrt hb0]
        exact (mul_le_mul_of_nonneg_left
          (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith⟩) hb0).trans_eq (mul_one _)
    simpa using (htay.trans hcube).add hA_bound
  exact ⟨h_imp hD₁ hD₂, h_imp hD₂ hD₁⟩
private lemma abs_mul_log_div_sub_quad_le {ψ x p : ℝ} (hψ_pos : 0 < ψ) (hx : ψ / 2 ≤ x)
    (hp : ψ ≤ p) : |x * Real.log (x / p) - (x - p) - (x - p) ^ 2 / (2 * p)| ≤
      (1 / (6 * (ψ / 2) ^ 2)) * |x - p| ^ 3 := by
  have hp_pos : 0 < p := lt_of_lt_of_le hψ_pos hp
  have hx_pos : 0 < x := lt_of_lt_of_le (half_pos hψ_pos) hx
  rcases eq_or_ne p x with rfl | hpx; · simp [div_self hp_pos.ne']
  let g : ℝ → ℝ := fun t ↦ t * Real.log (t / p) - (t - p) - (t - p) ^ 2 / (2 * p)
  have hsub_ioi : uIcc p x ⊆ Ioi 0 := (Icc_subset_Ioi_iff inf_le_sup).mpr (lt_min hp_pos hx_pos)
  have hlog_d : ∀ t ∈ Ioi 0, HasDerivAt (fun s : ℝ ↦ Real.log (s / p)) (1 / t) t := fun t ht ↦
    (((hasDerivAt_id t).div_const p).log (div_pos ht hp_pos).ne').congr_deriv
      (by change (1 / p) / (t / p) = 1 / t; field_simp [ht.ne', hp_pos.ne'])
  have hg_d1 : ∀ t ∈ Ioi 0, HasDerivAt g (Real.log (t / p) - (t - p) / p) t := fun t ht ↦ by
    refine (((hasDerivAt_id t).mul (hlog_d t ht) |>.sub ((hasDerivAt_id t).sub_const p)).sub
      (by simpa using (((hasDerivAt_id t).sub_const p).pow 2).div_const (2 * p))).congr_deriv ?_
    change 1 * Real.log (t / p) + t * (1 / t) - 1 - 2 * (t - p) / (2 * p) =
      Real.log (t / p) - (t - p) / p; field_simp [ht.ne', hp_pos.ne']; ring
  have hg_d2 : ∀ t ∈ Ioi 0,
      HasDerivAt (fun s : ℝ ↦ Real.log (s / p) - (s - p) / p) (1 / t - 1 / p) t := fun t ht ↦
    (hlog_d t ht).sub (((hasDerivAt_id t).sub_const p).div_const p)
  have hg_cd : ContDiffOn ℝ 3 g (Ioi 0) :=
    ((contDiffOn_id.mul ((contDiffOn_id.div_const p).log fun t (ht : 0 < t) ↦
      (div_pos ht hp_pos).ne')).sub (contDiffOn_id.sub contDiffOn_const)).sub
      (((contDiffOn_id.sub contDiffOn_const).pow 2).div_const (2 * p))
  obtain ⟨ξ, hξ_mem, hξ_eq⟩ :=
    taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hpx (hg_cd.mono hsub_ioi)
  have hu := uniqueDiffOn_uIcc hpx; have h_eq1 : EqOn (iteratedDerivWithin 1 g (uIcc p x))
      (fun s ↦ Real.log (s / p) - (s - p) / p) (uIcc p x) := fun s hs ↦ by
    rw [iteratedDerivWithin_one]
    exact (hg_d1 s (hsub_ioi hs)).hasDerivWithinAt.derivWithin (hu s hs)
  have hd1 : iteratedDerivWithin 1 g (uIcc p x) p = 0 := by
    rw [h_eq1 left_mem_uIcc]; simp [div_self hp_pos.ne']
  have hd2 : iteratedDerivWithin 2 g (uIcc p x) p = 0 := by
    rw [iteratedDerivWithin_succ, derivWithin_congr h_eq1 (h_eq1 left_mem_uIcc),
      (hg_d2 p hp_pos).hasDerivWithinAt.derivWithin (hu p left_mem_uIcc)]; simp
  have hξ_ioi : ξ ∈ Ioi 0 := hsub_ioi (Ioo_subset_Icc_self hξ_mem)
  have hξ_deriv3 : iteratedDeriv 3 g ξ = -1 / ξ ^ 2 := by
    have h2_ev : deriv (deriv g) =ᶠ[𝓝 ξ] fun t ↦ 1 / t - 1 / p := by
      filter_upwards [isOpen_Ioi.mem_nhds hξ_ioi] with t ht
      rw [(Filter.eventuallyEq_iff_exists_mem.mpr ⟨Ioi 0, isOpen_Ioi.mem_nhds ht,
        fun s hs ↦ (hg_d1 s hs).deriv⟩).deriv_eq]; exact (hg_d2 t ht).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one, h2_ev.deriv_eq]
    exact (by simpa [one_div, neg_div] using ((hasDerivAt_id ξ).inv hξ_ioi.ne').sub_const (1 / p) :
      HasDerivAt (fun s : ℝ ↦ 1 / s - 1 / p) (-1 / ξ ^ 2) ξ).deriv
  rw [show taylorWithinEval g 2 (uIcc p x) p x = 0 by
    simp [taylor_within_apply, hd1, hd2, g, div_self hp_pos.ne'], sub_zero, hξ_deriv3] at hξ_eq
  rw [show x * Real.log (x / p) - (x - p) - (x - p) ^ 2 / (2 * p) = g x from rfl, hξ_eq,
    abs_div, abs_mul, abs_div, abs_neg, abs_one, abs_pow, abs_pow, abs_of_pos hξ_ioi,
    show |((Nat.factorial (2 + 1) : ℕ) : ℝ)| = 6 by norm_num]
  have hinv_le : (1 / ξ ^ 2) ≤ 1 / (ψ / 2) ^ 2 := one_div_le_one_div_of_le
    (sq_pos_of_pos (half_pos hψ_pos)) (pow_le_pow_left₀ (half_pos hψ_pos).le
      (le_trans (le_min (by linarith) hx) (Ioo_subset_Icc_self hξ_mem).1) 2)
  exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hinv_le (by positivity))
    (by norm_num)).trans_eq (by ring)
/-- **Quantitative local second-order KL Taylor bound (`Lemma \ref{ctaylor}`, ball form)**:
for `2 ≤ k` and `P Q : PosPMF k`, there exist `δ > 0` and `C > 0` such that whenever
`‖posPMFCoord T - posPMFCoord P‖ < δ`,
$|D_{\mathrm{KL}}(T \Vert Q) - (D_{\mathrm{KL}}(P \Vert Q) + \ell(T)
  + \frac{1}{2} d_{\chi^2}(T, P))| \le C \|T - P\|_2^3$. -/
theorem exists_klSimplex_sub_taylor_le_cube (hk : 2 ≤ k) (P Q : PosPMF k) :
    ∃ δ > 0, ∃ C > 0, ∀ T : PosPMF k, ‖posPMFCoord T - posPMFCoord P‖ < δ →
      |klSimplex T Q - (klSimplex P Q + klLinearApprox P Q T + (1 / 2 : ℝ) * chiSqSimplex T P)| ≤
        C * ‖posPMFCoord T - posPMFCoord P‖ ^ 3 := by
  have hk1 : 1 ≤ k := Nat.le_of_succ_le hk
  have hk1_ge : (1 : ℝ) ≤ (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  let ψ := P.minProb hk1; have hψ_pos : 0 < ψ := P.minProb_pos hk1
  let δ : ℝ := ψ / (2 * ((k : ℝ) - 1))
  let C_rem : ℝ := (k : ℝ) * (1 / (6 * (ψ / 2) ^ 2)) * ((k : ℝ) - 1) ^ 3
  refine ⟨δ, div_pos hψ_pos (by positivity), max C_rem 1, by positivity, fun T hT ↦ ?_⟩
  have hcoord_diff : ∀ j : Fin (k - 1), |posPMFCoord T j - posPMFCoord P j| < δ := fun j ↦ by
    have hj := PiLp.norm_apply_le (posPMFCoord T - posPMFCoord P) j
    rw [Real.norm_eq_abs, PiLp.sub_apply] at hj; exact hj.trans_lt hT
  have hT_lb : ∀ i : Fin k, ψ / 2 ≤ T.real i := fun i ↦ by
    have hPi := P.minProb_le_real hk1 i; by_cases hi : i.val < k - 1
    · have h1 := (abs_lt.mp (hcoord_diff ⟨i.val, hi⟩)).1; have hδ_le : δ ≤ ψ / 2 := by
        dsimp [δ]; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith
      change T.real i - P.real i > -δ at h1; linarith
    · rw [show i = ⟨k - 1, by omega⟩ by ext; simp; omega]
      have hsum_abs : |T.real ⟨k - 1, by omega⟩ - P.real ⟨k - 1, by omega⟩| ≤ ψ / 2 := by
        rw [posPMF_last_sub_eq hk1 T P, abs_neg]; refine (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum fun j _ ↦ (hcoord_diff j).le).trans_eq ?_
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
        dsimp [δ]; field_simp [show (k : ℝ) - 1 ≠ 0 by linarith]
      linarith [(abs_le.mp hsum_abs).1, P.minProb_le_real hk1 ⟨k - 1, by omega⟩]
  have hdecomp : klSimplex T Q -
      (klSimplex P Q + klLinearApprox P Q T + (1 / 2 : ℝ) * chiSqSimplex T P) =
      ∑ i : Fin k, (T.real i * Real.log (T.real i / P.real i) - (T.real i - P.real i) -
        (T.real i - P.real i) ^ 2 / (2 * P.real i)) := by
    simp only [klSimplex_def, klLinearApprox_def, chiSqSimplex_def, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    rw [← add_zero (∑ i : Fin k, (T.real i * Real.log (T.real i / P.real i) -
      (T.real i - P.real i) - (T.real i - P.real i) ^ 2 / (2 * P.real i))),
      ← (show ∑ i : Fin k, (T.real i - P.real i) = 0 by
        rw [Finset.sum_sub_distrib, T.sum_real_eq_one, P.sum_real_eq_one, sub_self]),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [show Real.log (T.real i / Q.real i) =
        Real.log (T.real i / P.real i) + Real.log (P.real i / Q.real i) by
      rw [← Real.log_mul (div_pos (T.real_pos i) (P.real_pos i)).ne'
        (div_pos (P.real_pos i) (Q.real_pos i)).ne']; congr 1; field_simp [P.real_ne_zero i]]; ring
  have hnorm_atom : ∀ i : Fin k, |T.real i - P.real i| ≤
      ((k : ℝ) - 1) * ‖posPMFCoord T - posPMFCoord P‖ := fun i ↦ by
    by_cases hi : i.val < k - 1
    · have hj := PiLp.norm_apply_le (posPMFCoord T - posPMFCoord P) ⟨i.val, hi⟩
      rw [Real.norm_eq_abs, PiLp.sub_apply] at hj
      exact hj.trans (le_mul_of_one_le_left (norm_nonneg _) hk1_ge)
    · rw [show i = ⟨k - 1, by omega⟩ by ext; simp; omega, posPMF_last_sub_eq hk1 T P, abs_neg]
      refine (Finset.abs_sum_le_sum_abs _ _).trans <| (Finset.sum_le_sum fun j _ ↦ by
        simpa [Real.norm_eq_abs, PiLp.sub_apply] using
          PiLp.norm_apply_le (posPMFCoord T - posPMFCoord P) j).trans_eq ?_
      rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_sub (by omega), Nat.cast_one]
  rw [hdecomp]; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ i : Fin k, |T.real i * Real.log (T.real i / P.real i) - (T.real i - P.real i) -
        (T.real i - P.real i) ^ 2 / (2 * P.real i)|
      ≤ ∑ i : Fin k, (1 / (6 * (ψ / 2) ^ 2)) * |T.real i - P.real i| ^ 3 := Finset.sum_le_sum
        fun i _ ↦ abs_mul_log_div_sub_quad_le hψ_pos (hT_lb i) (P.minProb_le_real hk1 i)
    _ ≤ ∑ _i : Fin k, (1 / (6 * (ψ / 2) ^ 2)) *
          (((k : ℝ) - 1) * ‖posPMFCoord T - posPMFCoord P‖) ^ 3 := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hnorm_atom i) 3) (by positivity)
    _ = C_rem * ‖posPMFCoord T - posPMFCoord P‖ ^ 3 := by
        simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, C_rem]; ring
    _ ≤ max C_rem 1 * ‖posPMFCoord T - posPMFCoord P‖ ^ 3 :=
        mul_le_mul_of_nonneg_right (le_max_left C_rem 1) (by positivity)
/-- **Lemma `ctaylor`** (`part1proof.tex:85`, `apdxC_kldiv.tex`, asymptotic filter form):
for `2 ≤ k` and `P Q : PosPMF k`,
$D_{\mathrm{KL}}(T \Vert Q) = D_{\mathrm{KL}}(P \Vert Q) + \ell(T) + \frac{1}{2} d_{\chi^2}(T, P)
+ O(\|\mathbf{T} - \mathbf{P}\|_2^3)$ as `posPMFCoord T → posPMFCoord P`. -/
theorem klSimplex_sub_taylor_isBigO_cube (hk : 2 ≤ k) (P Q : PosPMF k) :
    (fun T : PosPMF k ↦ klSimplex T Q -
        (klSimplex P Q + klLinearApprox P Q T + (1 / 2 : ℝ) * chiSqSimplex T P))
      =O[Filter.comap posPMFCoord (𝓝 (posPMFCoord P))]
    (fun T : PosPMF k ↦ ‖posPMFCoord T - posPMFCoord P‖ ^ 3) := by
  obtain ⟨δ, hδ_pos, C, _, hball⟩ := exists_klSimplex_sub_taylor_le_cube hk P Q
  refine IsBigO.of_bound C ?_
  filter_upwards [Filter.mem_comap.mpr ⟨_, Metric.ball_mem_nhds _ hδ_pos, fun _ hx ↦ hx⟩] with T hT
  simpa [Real.norm_eq_abs, norm_pow] using
    hball T (by simpa [Metric.mem_ball, dist_eq_norm] using hT)

end Papers.arxiv_2403_03537
