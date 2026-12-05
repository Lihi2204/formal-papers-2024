module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaja Gruntkowska, Alexander Tyurin, Peter
   Richtárik, "Improving the Worst-Case Bidirectional Communication Complexity for Nonconvex
   Distributed Optimization under Function Similarity", arXiv:2402.06412,
   https://arxiv.org/abs/2402.06412. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2402_06412/README.md.
-/

public import Papers.arxiv_2402_06412.Defs
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Functional `(L_A, L_B)` Inequality and Hessian Similarity Bounds

This module establishes characterizations, sufficient conditions, Hessian-similarity bounds,
quadratic specializations, and sharpness counterexamples for the functional `(L_A, L_B)`
gradient-difference inequality on `EuclideanSpace ℝ (Fin d)` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2402_06412.functionalInequality_one_iff`,
  `Papers.arxiv_2402_06412.functionalInequality_one_iff_avgObj` — equivalence between the
  single-worker (`n = 1`) functional `(L_A, L_B)` inequality and `√(L_A^2 + L_B^2)`-smoothness.
* `Papers.arxiv_2402_06412.FunctionalInequality.to_zero_right`,
  `Papers.arxiv_2402_06412.FunctionalInequality.isSmooth_avgObj` — consolidation of `(L_A, L_B)`
  into `(√(L_A^2 + L_B^2), 0)` and deduced smoothness of `avgObj f`.
* `Papers.arxiv_2402_06412.theorem_a_b_max`, `Papers.arxiv_2402_06412.lemma_lalblmax` —
  validity of `FunctionalInequality (maxSmooth Li) 0 f` and existence of `(L_A, L_B)` with
  `L_A^2 + L_B^2 ≤ maxSmooth Li ^ 2` under worker-wise smoothness.
* `Papers.arxiv_2402_06412.theorem_a_b_quad_shift`,
  `Papers.arxiv_2402_06412.theorem_a_b_quad` — validity of `FunctionalInequality 0 ‖A‖ f` for
  quadratic objectives sharing symmetric Hessian matrix `A`.
* `Papers.arxiv_2402_06412.IsSmooth.norm_fderiv_gradient_le`,
  `Papers.arxiv_2402_06412.hessianSimConst`,
  `Papers.arxiv_2402_06412.norm_hessian_sub_avg_le_add_avg` — Hessian operator-norm bound and
  worst-case Hessian heterogeneity constants `D_i`.
* `Papers.arxiv_2402_06412.theorem_a_b_hess`,
  `Papers.arxiv_2402_06412.theorem_a_b_hess_of_le_add_avg`,
  `Papers.arxiv_2402_06412.theorem_a_b_hess_tight` — Hessian-based `(L_A, L_B)` bounds via the
  fundamental theorem of calculus along worker line segments.
* `Papers.arxiv_2402_06412.theorem_gen_quad`,
  `Papers.arxiv_2402_06412.scalar_identity_quad_norms_and_trace`,
  `Papers.arxiv_2402_06412.theorem_gen_quad_smul_one` — non-homogeneous quadratic specialization
  and scalar-identity matrix norm vs. trace comparison.
* `Papers.arxiv_2402_06412.unitQuad_functionalInequality_counterexample`,
  `Papers.arxiv_2402_06412.exists_functionalInequality_add_sq_gt_maxSmooth_sq`,
  `Papers.arxiv_2402_06412.unitQuad_hessianPair_gt_maxSmooth_sq` — genuine smooth quadratic
  witnesses showing that unconstrained `(L_A, L_B)` pairs (including the canonical Hessian pair
  `(0, √2)`) need not satisfy `L_A^2 + L_B^2 ≤ maxSmooth Li ^ 2`.

## Source correspondence

* `arXiv:2402.06412` (`neurips_2024.tex`): `\label{ass:functional}`, `\label{theorem:gen_quad}`.

## Formalization notes

* `\label{lemma:lalblmax}` guarantees the existence of some pair `(L_A, L_B)` satisfying
  `\label{ass:functional}` with `L_A^2 + L_B^2 ≤ L_{\max}^2` (namely `(L_{\max}, 0)`), rather than
  bounding arbitrary valid pairs `(L_A, L_B)`: on the two-worker unit quadratic family
  `f_i(x) = (1 / 2) ‖x‖^2` (`n = 2`, `d = 1`, `L_i = 1`, `L_{\max} = 1`),
  `FunctionalInequality 0 LB f` holds for every `LB ≥ 1`
  (`exists_functionalInequality_add_sq_gt_maxSmooth_sq`), and even the canonical Hessian/quadratic
  pair `(L_A, L_B) = (0, √2)` from `\label{theorem:a_b_hess}` and `\label{theorem:gen_quad}` has
  `L_A^2 + L_B^2 = 2 > 1 = L_{\max}^2` while satisfying `L_B ≤ √2 * L_{\max}`
  (`unitQuad_hessianPair_gt_maxSmooth_sq`).
-/

public section

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace Matrix

namespace Papers.arxiv_2402_06412

/-! ### 1. Single-worker (`n = 1`) reduction and `L_B = 0` consolidation -/

/-- For a single worker (`n = 1`), the vector average `avgVec v` equals `v 0`. -/
theorem avgVec_fin_one {d : ℕ} (v : Fin 1 → EuclideanSpace ℝ (Fin d)) :
    avgVec v = v 0 := by
  simp

/-- For a single worker (`n = 1`), the empirical objective `avgObj f` equals `f 0`. -/
theorem avgObj_fin_one {d : ℕ} (f : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ) :
    avgObj f = f 0 := by
  ext x; simp

/-- For a single worker (`n = 1`), `maxSmooth Li` equals `Li 0`. -/
@[simp]
theorem maxSmooth_fin_one (Li : Fin 1 → ℝ) : maxSmooth Li = Li 0 :=
  le_antisymm ((maxSmooth_le_iff Nat.one_pos).mpr fun i ↦ by rw [Fin.eq_zero i])
    (le_maxSmooth Li 0)

/-- Any pair `(LA, LB)` satisfying `FunctionalInequality LA LB f` can be consolidated into
`(√(LA^2 + LB^2), 0)` by bounding `‖avgVec u‖^2` via Jensen's inequality. -/
theorem FunctionalInequality.to_zero_right {n d : ℕ} {LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : FunctionalInequality LA LB f) :
    FunctionalInequality (Real.sqrt (LA ^ 2 + LB ^ 2)) 0 f := by
  refine functionalInequality_iff.mpr
    ⟨Real.sqrt_nonneg _, le_rfl, hf.differentiable, fun x u ↦ ?_⟩
  have hsum_nn : 0 ≤ LA ^ 2 + LB ^ 2 := by positivity
  calc
    ‖avgVec (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x)‖ ^ 2
      ≤ LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) + LB ^ 2 * ‖avgVec u‖ ^ 2 :=
        hf.norm_avgVec_gradient_sub_sq_le x u
    _ ≤ LA ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) +
          LB ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (norm_avgVec_sq_le u) (sq_nonneg LB))
    _ = (Real.sqrt (LA ^ 2 + LB ^ 2)) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) +
          0 ^ 2 * ‖avgVec u‖ ^ 2 := by rw [Real.sq_sqrt hsum_nn]; ring

/-- Under `FunctionalInequality LA LB f`, the averaged objective `avgObj f` is
`√(LA^2 + LB^2)`-smooth. -/
theorem FunctionalInequality.isSmooth_avgObj {n d : ℕ} {LA LB : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : FunctionalInequality LA LB f) :
    IsSmooth (Real.sqrt (LA ^ 2 + LB ^ 2)) (avgObj f) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hzero : avgObj f = quadObj 0 0 0 := by ext z; simp [avgObj_apply, quadObj_apply]
    have h0 := isSmooth_quadObj (Matrix.isSymm_zero (n := Fin d) (α := ℝ)) 0 0
    rw [hzero]; rw [map_zero, norm_zero] at h0
    exact h0.mono (Real.sqrt_nonneg _)
  · refine isSmooth_iff.mpr
      ⟨Real.sqrt_nonneg _, differentiable_avgObj hf.differentiable, fun x y ↦ ?_⟩
    rw [gradient_avgObj hf.differentiable x, gradient_avgObj hf.differentiable y, ← avgVec_sub]
    have hstep := hf.to_zero_right.norm_avgVec_gradient_sub_sq_le y (fun _ ↦ x - y)
    simp only [add_sub_cancel] at hstep
    rw [zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero] at hstep
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hconst : (n : ℝ)⁻¹ * ∑ _ : Fin n, ‖x - y‖ ^ 2 = ‖x - y‖ ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        inv_mul_cancel_left₀ hn']
    rw [hconst] at hstep
    have hrhs_nn : 0 ≤ Real.sqrt (LA ^ 2 + LB ^ 2) * ‖x - y‖ :=
      mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt (by simpa [mul_pow] using hstep)

/-- For a single worker (`n = 1`) and nonnegative `LA, LB`, `FunctionalInequality LA LB f` is
equivalent to `√(LA^2 + LB^2)`-smoothness of `f 0`. -/
theorem functionalInequality_one_iff {d : ℕ} {LA LB : ℝ}
    {f : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ} (hLA : 0 ≤ LA) (hLB : 0 ≤ LB) :
    FunctionalInequality LA LB f ↔ IsSmooth (Real.sqrt (LA ^ 2 + LB ^ 2)) (f 0) := by
  constructor
  · intro hf; simpa [avgObj_fin_one] using hf.isSmooth_avgObj
  · intro hs
    refine functionalInequality_iff.mpr
      ⟨hLA, hLB, fun i ↦ Fin.eq_zero i ▸ hs.differentiable, fun x u ↦ ?_⟩
    simp only [avgVec_fin_one, Nat.cast_one, inv_one, one_mul, Fin.sum_univ_one]
    have hlip := hs.norm_gradient_sub_le (x + u 0) x
    rw [add_sub_cancel_left] at hlip
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have hsum_nn : 0 ≤ LA ^ 2 + LB ^ 2 := by positivity
    calc
      ‖gradient (f 0) (x + u 0) - gradient (f 0) x‖ ^ 2
        ≤ (Real.sqrt (LA ^ 2 + LB ^ 2)) ^ 2 * ‖u 0‖ ^ 2 := by simpa [mul_pow] using hsq
      _ = LA ^ 2 * ‖u 0‖ ^ 2 + LB ^ 2 * ‖u 0‖ ^ 2 := by rw [Real.sq_sqrt hsum_nn, add_mul]

/-- Single-worker (`n = 1`) equivalence between `FunctionalInequality LA LB f` and
`√(LA^2 + LB^2)`-smoothness of the empirical objective `avgObj f`. -/
theorem functionalInequality_one_iff_avgObj {d : ℕ} {LA LB : ℝ}
    {f : Fin 1 → EuclideanSpace ℝ (Fin d) → ℝ} (hLA : 0 ≤ LA) (hLB : 0 ≤ LB) :
    FunctionalInequality LA LB f ↔ IsSmooth (Real.sqrt (LA ^ 2 + LB ^ 2)) (avgObj f) := by
  rw [avgObj_fin_one, functionalInequality_one_iff hLA hLB]

/-! ### 2. Local smoothness and homogeneous quadratics -/

/-- Worker-wise `Li`-smoothness implies the functional `(L_A, L_B)` inequality with
`L_A = maxSmooth Li` and `L_B = 0`. -/
theorem theorem_a_b_max {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalSmooth Li f) :
    FunctionalInequality (maxSmooth Li) 0 f := by
  refine functionalInequality_iff.mpr
    ⟨hf.maxSmooth_nonneg, le_rfl, hf.differentiable, fun x u ↦ ?_⟩
  have hterm : ∀ i : Fin n,
      ‖gradient (f i) (x + u i) - gradient (f i) x‖ ^ 2 ≤ maxSmooth Li ^ 2 * ‖u i‖ ^ 2 := by
    intro i
    have hlip := hf.norm_gradient_sub_le i (x + u i) x
    rw [add_sub_cancel_left] at hlip
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hlip 2
    have h2 := pow_le_pow_left₀ (hf.nonneg i) (le_maxSmooth Li i) 2
    exact (mul_pow (Li i) ‖u i‖ 2 ▸ h1).trans (mul_le_mul_of_nonneg_right h2 (sq_nonneg _))
  calc
    ‖avgVec (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x)‖ ^ 2
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) (x + u i) - gradient (f i) x‖ ^ 2 :=
        norm_avgVec_sq_le _
    _ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, maxSmooth Li ^ 2 * ‖u i‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
          (inv_nonneg.mpr (Nat.cast_nonneg n))
    _ = maxSmooth Li ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) + 0 ^ 2 * ‖avgVec u‖ ^ 2 := by
        rw [← Finset.mul_sum]; ring

/-- Under worker-wise `Li`-smoothness, there exist constants `LA, LB` satisfying
`FunctionalInequality LA LB f` and `LA^2 + LB^2 ≤ maxSmooth Li ^ 2`. -/
theorem lemma_lalblmax {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hf : IsLocalSmooth Li f) :
    ∃ LA LB : ℝ, FunctionalInequality LA LB f ∧ LA ^ 2 + LB ^ 2 ≤ maxSmooth Li ^ 2 :=
  ⟨maxSmooth Li, 0, theorem_a_b_max hf, by simp⟩

/-- Quadratic worker objectives sharing a symmetric Hessian matrix `A` (with arbitrary worker
linear and constant terms `b i`, `c i`) satisfy `FunctionalInequality 0 ‖A‖ f`, where `‖A‖` is
the Euclidean operator norm `‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖`. -/
theorem theorem_a_b_quad_shift {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {b : Fin n → EuclideanSpace ℝ (Fin d)} {c : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : A.IsSymm) (hf : ∀ i, f i = quadObj A (b i) (c i)) :
    FunctionalInequality 0 ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ f := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  refine functionalInequality_iff.mpr
    ⟨le_rfl, norm_nonneg L, fun i ↦ hf i ▸ differentiable_quadObj hA (b i) (c i), fun x u ↦ ?_⟩
  have hdiff : (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x) = fun i ↦ L (u i) := by
    ext i j
    rw [hf i, gradient_quadObj hA (b i) (c i) (x + u i), gradient_quadObj hA (b i) (c i) x,
      add_sub_add_right_eq_sub, ← map_sub, add_sub_cancel_left]
  have havg : avgVec (fun i ↦ L (u i)) = L (avgVec u) := by
    rw [avgVec_apply, avgVec_apply, map_smul, map_sum]
  rw [hdiff, havg]
  have hop := pow_le_pow_left₀ (norm_nonneg _) (L.le_opNorm (avgVec u)) 2
  calc
    ‖L (avgVec u)‖ ^ 2 ≤ ‖L‖ ^ 2 * ‖avgVec u‖ ^ 2 := by simpa [mul_pow] using hop
    _ = 0 ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) + ‖L‖ ^ 2 * ‖avgVec u‖ ^ 2 := by ring

/-- Homogeneous quadratic worker objectives `f i = quadObj A b c` with symmetric matrix `A`
satisfy `FunctionalInequality 0 ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ f`. -/
theorem theorem_a_b_quad {n d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d)} {c : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : A.IsSymm) (hf : ∀ i, f i = quadObj A b c) :
    FunctionalInequality 0 ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A‖ f :=
  theorem_a_b_quad_shift hA (b := fun _ ↦ b) (c := fun _ ↦ c) hf

/-! ### 3. Hessian similarity bounds and general `C^2` objectives -/

private lemma norm_fderiv_gradient_le_of_differentiableAt {d : ℕ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsSmooth L g) {z : EuclideanSpace ℝ (Fin d)}
    (hd : DifferentiableAt ℝ (gradient g) z) :
    ‖fderiv ℝ (gradient g) z‖ ≤ L := by
  refine ContinuousLinearMap.opNorm_le_bound _ hg.nonneg fun v ↦ ?_
  have hline : HasDerivAt (fun s : ℝ ↦ z + s • v) v 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const v |>.const_add z
  have hcomp : HasDerivAt (fun s : ℝ ↦ gradient g (z + s • v))
      (fderiv ℝ (gradient g) z v) 0 := by
    have hz : z + (0 : ℝ) • v = z := by simp
    have hd0 : HasFDerivAt (gradient g) (fderiv ℝ (gradient g) z) (z + (0 : ℝ) • v) :=
      hz.symm ▸ hd.hasFDerivAt
    exact hd0.comp_hasDerivAt 0 hline
  have htend : Filter.Tendsto
      (fun t : ℝ ↦ ‖t⁻¹ • (gradient g (z + t • v) - gradient g z)‖)
      (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds ‖fderiv ℝ (gradient g) z v‖) := by
    have hslope := hcomp.tendsto_slope_zero
    simpa [zero_add] using hslope.norm
  refine le_of_tendsto htend (Filter.eventually_of_mem self_mem_nhdsWithin fun t ht ↦ ?_)
  have ht_ne : t ≠ 0 := ht
  rw [norm_smul, Real.norm_eq_abs, abs_inv]
  have hlip := hg.norm_gradient_sub_le (z + t • v) z
  rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
  calc
    |t|⁻¹ * ‖gradient g (z + t • v) - gradient g z‖
      ≤ |t|⁻¹ * (L * (|t| * ‖v‖)) :=
        mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr (abs_nonneg t))
    _ = L * ‖v‖ := by
        have habs : |t| ≠ 0 := abs_ne_zero.mpr ht_ne
        field_simp [habs]

/-- For a twice continuously differentiable `L`-smooth function `g` on `ℝ^d`, the operator norm
of its Hessian `fderiv ℝ (gradient g) z` is bounded by `L` at every `z`. -/
theorem IsSmooth.norm_fderiv_gradient_le {d : ℕ} {L : ℝ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : IsSmooth L g) (hC2 : ContDiff ℝ 2 g)
    (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient g) z‖ ≤ L :=
  norm_fderiv_gradient_le_of_differentiableAt hg
    (((hC2.gradient_right (m := 1) le_rfl).differentiable one_ne_zero) z)

/-- Worst-case Hessian heterogeneity constant
`sup_{z_1, ..., z_n} ‖∇^2 f_i(z_i) - (1 / n) ∑_j ∇^2 f_j(z_j)‖` for worker `i`. -/
noncomputable def hessianSimConst {n d : ℕ}
    (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) : ℝ :=
  sSup (Set.range fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
    ‖fderiv ℝ (gradient (f i)) (z i) -
      (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖)

/-- Unapplied defining equation for `hessianSimConst`. -/
theorem hessianSimConst_def {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) :
    hessianSimConst f = fun i ↦
      sSup (Set.range fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖fderiv ℝ (gradient (f i)) (z i) -
          (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖) := by
  ext i; rfl

@[simp]
theorem hessianSimConst_apply {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ) (i : Fin n) :
    hessianSimConst f i =
      sSup (Set.range fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
        ‖fderiv ℝ (gradient (f i)) (z i) -
          (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖) := by
  unfold hessianSimConst; rfl

/-- Indexed-supremum (`⨆`) representation of `hessianSimConst`. -/
theorem hessianSimConst_eq_iSup {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin n) :
    hessianSimConst f i =
      ⨆ z : Fin n → EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (gradient (f i)) (z i) -
          (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖ := by
  rw [hessianSimConst_apply, sSup_range]

/-- `hessianSimConst f i` is always nonnegative. -/
theorem hessianSimConst_nonneg {n d : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (i : Fin n) : 0 ≤ hessianSimConst f i := by
  rw [hessianSimConst_apply]
  refine Real.sSup_nonneg ?_
  rintro _ ⟨z, rfl⟩
  exact norm_nonneg _

/-- Under worker-wise `C^2` regularity and `Li`-smoothness, the Hessian deviation from the empirical
mean Hessian at any tuple `z` is at most `Li i + (n : ℝ)⁻¹ * ∑ j, Li j`. -/
theorem norm_hessian_sub_avg_le_add_avg {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hC2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf : IsLocalSmooth Li f) (i : Fin n) (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient (f i)) (z i) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖ ≤
      Li i + (n : ℝ)⁻¹ * ∑ j : Fin n, Li j := by
  have hi : ‖fderiv ℝ (gradient (f i)) (z i)‖ ≤ Li i :=
    (isLocalSmooth_iff.mp hf i).norm_fderiv_gradient_le (hC2 i) (z i)
  have havg : ‖(n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖ ≤
      (n : ℝ)⁻¹ * ∑ j : Fin n, Li j := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
      (isLocalSmooth_iff.mp hf j).norm_fderiv_gradient_le (hC2 j) (z j))
  exact (norm_sub_le _ _).trans (add_le_add hi havg)

/-- Under worker-wise `C^2` regularity and `Li`-smoothness, the range of Hessian-deviation norms
defining `hessianSimConst f i` is bounded above. -/
theorem bddAbove_range_norm_hessian_sub_avg {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hC2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf : IsLocalSmooth Li f) (i : Fin n) :
    BddAbove (Set.range fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (gradient (f i)) (z i) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖) := by
  refine ⟨Li i + (n : ℝ)⁻¹ * ∑ j : Fin n, Li j, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact norm_hessian_sub_avg_le_add_avg hC2 hf i z

/-- Under worker-wise `C^2` regularity and `Li`-smoothness, every tuple `z` satisfies the
Hessian-deviation bound with constant `hessianSimConst f i`. -/
theorem norm_hessian_sub_avg_le_hessianSimConst {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hC2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf : IsLocalSmooth Li f) (i : Fin n) (z : Fin n → EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (gradient (f i)) (z i) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖ ≤
      hessianSimConst f i := by
  rw [hessianSimConst_apply]
  exact le_csSup (bddAbove_range_norm_hessian_sub_avg hC2 hf i) ⟨z, rfl⟩

/-- Least-upper-bound characterization of `hessianSimConst f i` under worker-wise `C^2` regularity
and `Li`-smoothness. -/
theorem hessianSimConst_le_iff {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hC2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf : IsLocalSmooth Li f) (i : Fin n) {B : ℝ} :
    hessianSimConst f i ≤ B ↔
      ∀ z : Fin n → EuclideanSpace ℝ (Fin d),
        ‖fderiv ℝ (gradient (f i)) (z i) -
          (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖ ≤ B := by
  rw [hessianSimConst_apply, csSup_le_iff (bddAbove_range_norm_hessian_sub_avg hC2 hf i)
    (Set.range_nonempty _)]
  constructor
  · intro h z
    exact h _ ⟨z, rfl⟩
  · rintro h _ ⟨z, rfl⟩
    exact h z

/-- Under worker-wise `C^2` regularity and `Li`-smoothness, `hessianSimConst f i` is bounded above
by `Li i + (n : ℝ)⁻¹ * ∑ j, Li j`. -/
theorem hessianSimConst_le_add_avg {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hC2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf : IsLocalSmooth Li f) (i : Fin n) :
    hessianSimConst f i ≤ Li i + (n : ℝ)⁻¹ * ∑ j : Fin n, Li j :=
  (hessianSimConst_le_iff hC2 hf i).mpr (norm_hessian_sub_avg_le_add_avg hC2 hf i)

/-- Whenever `D i ≤ Li i + (n : ℝ)⁻¹ * ∑ j, Li j` for nonnegative `Li`, one has
`maxSmooth D ≤ 2 * maxSmooth Li` and `√2 * maxSmooth D ≤ 2 * √2 * maxSmooth Li`. -/
theorem maxSmooth_le_two_mul_of_le_add_avg {n : ℕ} {Li D : Fin n → ℝ}
    (hLi : ∀ i, 0 ≤ Li i)
    (hD : ∀ i, D i ≤ Li i + (n : ℝ)⁻¹ * ∑ j : Fin n, Li j) :
    maxSmooth D ≤ 2 * maxSmooth Li ∧
      Real.sqrt 2 * maxSmooth D ≤ 2 * Real.sqrt 2 * maxSmooth Li := by
  have hmax : maxSmooth D ≤ 2 * maxSmooth Li := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [maxSmooth_def]
    · refine (maxSmooth_le_iff hn).mpr fun i ↦ ?_
      have havg := avg_le_maxSmooth hLi
      have hi := le_maxSmooth Li i
      linarith [hD i]
  refine ⟨hmax, ?_⟩
  have hs2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  calc
    Real.sqrt 2 * maxSmooth D ≤ Real.sqrt 2 * (2 * maxSmooth Li) :=
      mul_le_mul_of_nonneg_left hmax hs2
    _ = 2 * Real.sqrt 2 * maxSmooth Li := by ring

/-- Under worker-wise `C^2` regularity and `Li`-smoothness, `maxSmooth (hessianSimConst f)` is at
most `2 * maxSmooth Li` and `√2 * maxSmooth (hessianSimConst f) ≤ 2 * √2 * maxSmooth Li`. -/
theorem maxSmooth_hessianSimConst_le {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hC2 : ∀ i, ContDiff ℝ 2 (f i))
    (hf : IsLocalSmooth Li f) :
    maxSmooth (hessianSimConst f) ≤ 2 * maxSmooth Li ∧
      Real.sqrt 2 * maxSmooth (hessianSimConst f) ≤ 2 * Real.sqrt 2 * maxSmooth Li :=
  maxSmooth_le_two_mul_of_le_add_avg hf.nonneg (hessianSimConst_le_add_avg hC2 hf)

private lemma gradient_sub_eq_intervalIntegral_fderiv {d : ℕ}
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hC2 : ContDiff ℝ 2 g)
    (x u : EuclideanSpace ℝ (Fin d)) :
    gradient g (x + u) - gradient g x =
      ∫ t in (0 : ℝ)..1, fderiv ℝ (gradient g) (x + t • u) u := by
  have hg1 : ContDiff ℝ 1 (gradient g) := hC2.gradient_right (m := 1) le_rfl
  have hdiff : Differentiable ℝ (gradient g) := hg1.differentiable one_ne_zero
  have hcont_fderiv : Continuous (fderiv ℝ (gradient g)) := hg1.continuous_fderiv one_ne_zero
  have hderiv : ∀ t ∈ uIcc (0 : ℝ) 1,
      HasDerivAt (fun s : ℝ ↦ gradient g (x + s • u))
        (fderiv ℝ (gradient g) (x + t • u) u) t := by
    intro t _
    have hline : HasDerivAt (fun s : ℝ ↦ x + s • u) u t := by
      simpa using ((hasDerivAt_id t).smul_const u).const_add x
    exact (hdiff (x + t • u)).hasFDerivAt.comp_hasDerivAt t hline
  have hcont : Continuous (fun t : ℝ ↦ fderiv ℝ (gradient g) (x + t • u) u) := by
    have hmap : Continuous (fun t : ℝ ↦ fderiv ℝ (gradient g) (x + t • u)) :=
      hcont_fderiv.comp (continuous_const.add (continuous_id.smul continuous_const))
    exact (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) u).continuous.comp hmap
  have hint : IntervalIntegrable
      (fun t : ℝ ↦ fderiv ℝ (gradient g) (x + t • u) u) volume 0 1 :=
    hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  simpa [one_smul, zero_smul, add_zero] using hftc.symm

/-- Hessian-similarity bound for the functional `(L_A, L_B)` inequality: if every `f i` is twice
continuously differentiable and `Li`-smooth, and `D i ≥ 0` bounds
`‖∇^2 f_i(z_i) - (1 / n) ∑_j ∇^2 f_j(z_j)‖` uniformly over `z_1, ..., z_n ∈ ℝ^d`, then
`FunctionalInequality (√2 * maxSmooth D) (√2 * ((n : ℝ)⁻¹ * ∑ i, Li i)) f` holds. -/
theorem theorem_a_b_hess {n d : ℕ} {Li D : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hC2 : ∀ i, ContDiff ℝ 2 (f i)) (hf : IsLocalSmooth Li f) (hD₀ : ∀ i, 0 ≤ D i)
    (hD : ∀ (i : Fin n) (z : Fin n → EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (gradient (f i)) (z i) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖ ≤ D i) :
    FunctionalInequality (Real.sqrt 2 * maxSmooth D)
      (Real.sqrt 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, Li i)) f := by
  have hLA_nn : 0 ≤ Real.sqrt 2 * maxSmooth D :=
    mul_nonneg (Real.sqrt_nonneg 2) (maxSmooth_nonneg hD₀)
  have hLavg_nn : 0 ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, Li i :=
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hf.nonneg i)
  have hLB_nn : 0 ≤ Real.sqrt 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, Li i) :=
    mul_nonneg (Real.sqrt_nonneg 2) hLavg_nn
  refine functionalInequality_iff.mpr ⟨hLA_nn, hLB_nn, hf.differentiable, fun x u ↦ ?_⟩
  let H : Fin n → ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun i t ↦ fderiv ℝ (gradient (f i)) (x + t • u i)
  let Havg : ℝ → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
    fun t ↦ (n : ℝ)⁻¹ • ∑ j : Fin n, H j t
  have hcontH : ∀ i, Continuous (H i) := fun i ↦
    ((hC2 i).gradient_right (m := 1) le_rfl |>.continuous_fderiv one_ne_zero).comp
      (continuous_const.add (continuous_id.smul continuous_const))
  have hcontHavg : Continuous Havg := by
    dsimp [Havg]
    fun_prop
  let v : Fin n → EuclideanSpace ℝ (Fin d) :=
    fun i ↦ ∫ t in (0 : ℝ)..1, (H i t - Havg t) (u i)
  let w : EuclideanSpace ℝ (Fin d) :=
    ∫ t in (0 : ℝ)..1, Havg t (avgVec u)
  have hint_diff : ∀ i, IntervalIntegrable
      (fun t : ℝ ↦ (H i t - Havg t) (u i)) volume 0 1 := fun i ↦
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (u i)).continuous.comp
      ((hcontH i).sub hcontHavg)).intervalIntegrable 0 1
  have hint_avg_i : ∀ i, IntervalIntegrable
      (fun t : ℝ ↦ Havg t (u i)) volume 0 1 := fun i ↦
    ((ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) (u i)).continuous.comp
      hcontHavg).intervalIntegrable 0 1
  have hgrad_split : ∀ i : Fin n,
      gradient (f i) (x + u i) - gradient (f i) x =
        v i + ∫ t in (0 : ℝ)..1, Havg t (u i) := by
    intro i
    have hpt : (fun t : ℝ ↦ fderiv ℝ (gradient (f i)) (x + t • u i) (u i)) =
        fun t : ℝ ↦ (H i t - Havg t) (u i) + Havg t (u i) := by
      ext t j
      simp [H]
    rw [gradient_sub_eq_intervalIntegral_fderiv (hC2 i) x (u i), hpt,
      intervalIntegral.integral_add (hint_diff i) (hint_avg_i i)]
  have havg_w : avgVec (fun i ↦ ∫ t in (0 : ℝ)..1, Havg t (u i)) = w := by
    rw [avgVec_apply, ← intervalIntegral.integral_finsetSum fun i _ ↦ hint_avg_i i,
      ← intervalIntegral.integral_smul]
    congr 1; ext t j
    rw [← map_sum (Havg t) u Finset.univ, ← map_smul (Havg t), ← avgVec_apply]
  have hdecomp : avgVec (fun i ↦ gradient (f i) (x + u i) - gradient (f i) x) =
      avgVec v + w := by
    simp_rw [hgrad_split]
    rw [avgVec_add, havg_w]
  have hv_norm : ∀ i : Fin n, ‖v i‖ ≤ D i * ‖u i‖ := by
    intro i
    have hb : ∀ t ∈ uIoc (0 : ℝ) 1, ‖(H i t - Havg t) (u i)‖ ≤ D i * ‖u i‖ := by
      intro t _
      calc
        ‖(H i t - Havg t) (u i)‖ ≤ ‖H i t - Havg t‖ * ‖u i‖ :=
          (H i t - Havg t).le_opNorm (u i)
        _ ≤ D i * ‖u i‖ :=
          mul_le_mul_of_nonneg_right (hD i (fun j ↦ x + t • u j)) (norm_nonneg _)
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa only [sub_zero, abs_one, mul_one] using h1
  have hw_norm : ‖w‖ ≤ ((n : ℝ)⁻¹ * ∑ j : Fin n, Li j) * ‖avgVec u‖ := by
    have hb : ∀ t ∈ uIoc (0 : ℝ) 1,
        ‖Havg t (avgVec u)‖ ≤ ((n : ℝ)⁻¹ * ∑ j : Fin n, Li j) * ‖avgVec u‖ := by
      intro t _
      have hHavg_le : ‖Havg t‖ ≤ (n : ℝ)⁻¹ * ∑ j : Fin n, Li j := by
        dsimp [Havg]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
        refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg n))
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          (isLocalSmooth_iff.mp hf j).norm_fderiv_gradient_le (hC2 j) (x + t • u j))
      exact (Havg t).le_opNorm (avgVec u) |>.trans
        (mul_le_mul_of_nonneg_right hHavg_le (norm_nonneg _))
    have h1 := intervalIntegral.norm_integral_le_of_norm_le_const hb
    simpa only [sub_zero, abs_one, mul_one] using h1
  have hyoung : ‖avgVec v + w‖ ^ 2 ≤ 2 * ‖avgVec v‖ ^ 2 + 2 * ‖w‖ ^ 2 := by
    simpa [one_add_one_eq_two] using norm_add_sq_le_one_add_mul zero_lt_one (avgVec v) w
  have hv_sum : (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2 ≤
      maxSmooth D ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) := by
    have hterm : ∀ i : Fin n, ‖v i‖ ^ 2 ≤ maxSmooth D ^ 2 * ‖u i‖ ^ 2 := by
      intro i
      have h1 : ‖v i‖ ^ 2 ≤ (D i * ‖u i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hv_norm i) 2
      have h2 : (D i) ^ 2 ≤ maxSmooth D ^ 2 :=
        pow_le_pow_left₀ (hD₀ i) (le_maxSmooth D i) 2
      calc
        ‖v i‖ ^ 2 ≤ (D i) ^ 2 * ‖u i‖ ^ 2 := by simpa [mul_pow] using h1
        _ ≤ maxSmooth D ^ 2 * ‖u i‖ ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    calc
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, maxSmooth D ^ 2 * ‖u i‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hterm i)
            (inv_nonneg.mpr (Nat.cast_nonneg n))
      _ = maxSmooth D ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) := by
          rw [← Finset.mul_sum]; ring
  have hw_sq : ‖w‖ ^ 2 ≤ ((n : ℝ)⁻¹ * ∑ i : Fin n, Li i) ^ 2 * ‖avgVec u‖ ^ 2 := by
    simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) hw_norm 2
  rw [hdecomp]
  have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    ‖avgVec v + w‖ ^ 2 ≤ 2 * ‖avgVec v‖ ^ 2 + 2 * ‖w‖ ^ 2 := hyoung
    _ ≤ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖v i‖ ^ 2) + 2 * ‖w‖ ^ 2 :=
        add_le_add (mul_le_mul_of_nonneg_left (norm_avgVec_sq_le v) (by norm_num)) le_rfl
    _ ≤ 2 * (maxSmooth D ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2)) +
          2 * (((n : ℝ)⁻¹ * ∑ i : Fin n, Li i) ^ 2 * ‖avgVec u‖ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_left hv_sum (by norm_num))
          (mul_le_mul_of_nonneg_left hw_sq (by norm_num))
    _ = (Real.sqrt 2 * maxSmooth D) ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖u i‖ ^ 2) +
          (Real.sqrt 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, Li i)) ^ 2 * ‖avgVec u‖ ^ 2 := by
        simp only [mul_pow, hs2]
        ring

/-- Combined Hessian-similarity bound when `D i ≤ Li i + (n : ℝ)⁻¹ * ∑ j, Li j`, yielding both
`FunctionalInequality (√2 * maxSmooth D) (√2 * ((n : ℝ)⁻¹ * ∑ i, Li i)) f` and
`√2 * maxSmooth D ≤ 2 * √2 * maxSmooth Li`. -/
theorem theorem_a_b_hess_of_le_add_avg {n d : ℕ} {Li D : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hC2 : ∀ i, ContDiff ℝ 2 (f i)) (hf : IsLocalSmooth Li f) (hD₀ : ∀ i, 0 ≤ D i)
    (hD : ∀ (i : Fin n) (z : Fin n → EuclideanSpace ℝ (Fin d)),
      ‖fderiv ℝ (gradient (f i)) (z i) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖ ≤ D i)
    (hD_le : ∀ i, D i ≤ Li i + (n : ℝ)⁻¹ * ∑ j : Fin n, Li j) :
    FunctionalInequality (Real.sqrt 2 * maxSmooth D)
        (Real.sqrt 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, Li i)) f ∧
      Real.sqrt 2 * maxSmooth D ≤ 2 * Real.sqrt 2 * maxSmooth Li :=
  ⟨theorem_a_b_hess hC2 hf hD₀ hD, (maxSmooth_le_two_mul_of_le_add_avg hf.nonneg hD_le).2⟩

/-- Tight Hessian-similarity specialization using `D = hessianSimConst f`: under worker-wise `C^2`
regularity and `Li`-smoothness, `FunctionalInequality` holds unconditionally with
`L_A = √2 * maxSmooth (hessianSimConst f) ≤ 2 * √2 * maxSmooth Li` and
`L_B = √2 * ((n : ℝ)⁻¹ * ∑ i, Li i)`. -/
theorem theorem_a_b_hess_tight {n d : ℕ} {Li : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hC2 : ∀ i, ContDiff ℝ 2 (f i)) (hf : IsLocalSmooth Li f) :
    FunctionalInequality (Real.sqrt 2 * maxSmooth (hessianSimConst f))
        (Real.sqrt 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, Li i)) f ∧
      Real.sqrt 2 * maxSmooth (hessianSimConst f) ≤ 2 * Real.sqrt 2 * maxSmooth Li :=
  theorem_a_b_hess_of_le_add_avg hC2 hf (hessianSimConst_nonneg f)
    (norm_hessian_sub_avg_le_hessianSimConst hC2 hf)
    (hessianSimConst_le_add_avg hC2 hf)

/-! ### 4. Non-homogeneous quadratics and scalar-identity comparison -/

/-- Exact Hessian heterogeneity constant for non-homogeneous quadratic worker objectives
`f i = quadObj (A i) (b i) (c i)` with symmetric `A i` and mean `A_avg = (n : ℝ)⁻¹ • ∑ i, A i`. -/
theorem hessianSimConst_quadObj {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {A_avg : Matrix (Fin d) (Fin d) ℝ} {b : Fin n → EuclideanSpace ℝ (Fin d)} {c : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hA_avg : A_avg = (n : ℝ)⁻¹ • ∑ i : Fin n, A i)
    (hf : ∀ i, f i = quadObj (A i) (b i) (c i)) (i : Fin n) :
    hessianSimConst f i = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i - A_avg)‖ := by
  have hconst : ∀ z : Fin n → EuclideanSpace ℝ (Fin d),
      ‖fderiv ℝ (gradient (f i)) (z i) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖ =
        ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i - A_avg)‖ := by
    intro z
    have hpt : ∀ j : Fin n, fderiv ℝ (gradient (f j)) (z j) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) := fun j ↦ by
      rw [hf j, fderiv_gradient_quadObj (hA j) (b j) (c j) (z j)]
    simp_rw [hpt]
    rw [hA_avg, map_sub, map_smul, map_sum]
  rw [hessianSimConst_apply]
  have hrange : (Set.range fun z : Fin n → EuclideanSpace ℝ (Fin d) ↦
      ‖fderiv ℝ (gradient (f i)) (z i) -
        (n : ℝ)⁻¹ • ∑ j : Fin n, fderiv ℝ (gradient (f j)) (z j)‖) =
      {‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i - A_avg)‖} := by
    ext r
    simp [hconst]
  rw [hrange, csSup_singleton]

/-- Non-homogeneous quadratic worker objectives `f i = quadObj (A i) (b i) (c i)` with symmetric
matrices `A i` and average matrix `A_avg = (n : ℝ)⁻¹ • ∑ i, A i` satisfy
`FunctionalInequality (√2 * maxSmooth (fun i ↦ ‖A i - A_avg‖))`
`(√2 * ((n : ℝ)⁻¹ * ∑ i, ‖A i‖)) f`. -/
theorem theorem_gen_quad {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {A_avg : Matrix (Fin d) (Fin d) ℝ} {b : Fin n → EuclideanSpace ℝ (Fin d)} {c : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hA_avg : A_avg = (n : ℝ)⁻¹ • ∑ i : Fin n, A i)
    (hf : ∀ i, f i = quadObj (A i) (b i) (c i)) :
    FunctionalInequality
      (Real.sqrt 2 * maxSmooth (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i - A_avg)‖))
      (Real.sqrt 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i)‖)) f := by
  have hC2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ hf i ▸ contDiff_quadObj (A i) (b i) (c i)
  have hsm : IsLocalSmooth (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i)‖) f :=
    isLocalSmooth_iff.mpr fun i ↦ hf i ▸ isSmooth_quadObj (hA i) (b i) (c i)
  refine theorem_a_b_hess hC2 hsm (fun _ ↦ norm_nonneg _) fun i z ↦ ?_
  have hpt : ∀ j : Fin n, fderiv ℝ (gradient (f j)) (z j) =
      Matrix.toEuclideanCLM (𝕜 := ℝ) (A j) := fun j ↦ by
    rw [hf j, fderiv_gradient_quadObj (hA j) (b j) (c j) (z j)]
  simp_rw [hpt]
  rw [hA_avg, map_sub, map_smul, map_sum]

/-- The empirical average of quadratic worker objectives `quadObj (A i) (b i) (c i)` equals
`quadObj A_avg (avgVec b) ((n : ℝ)⁻¹ * ∑ i, c i)`. -/
theorem avgObj_quadObj {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {A_avg : Matrix (Fin d) (Fin d) ℝ} {b : Fin n → EuclideanSpace ℝ (Fin d)} {c : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA_avg : A_avg = (n : ℝ)⁻¹ • ∑ i : Fin n, A i)
    (hf : ∀ i, f i = quadObj (A i) (b i) (c i)) :
    avgObj f = quadObj A_avg (avgVec b) ((n : ℝ)⁻¹ * ∑ i : Fin n, c i) := by
  ext x
  rw [avgObj_apply, quadObj_apply, hA_avg, avgVec_apply]
  simp_rw [hf, quadObj_apply]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, map_smul, map_sum,
    FunLike.coe_smul, FunLike.coe_sum, Pi.smul_apply,
    Finset.sum_apply, real_inner_smul_right, inner_sum, real_inner_smul_left, sum_inner]
  ring

/-- For symmetric matrices `A i` with empirical average `A_avg`, the averaged objective `avgObj f`
of `f i = quadObj (A i) (b i) (c i)` is `‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_avg‖`-smooth. -/
theorem isSmooth_avgObj_quadObj {n d : ℕ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {A_avg : Matrix (Fin d) (Fin d) ℝ} {b : Fin n → EuclideanSpace ℝ (Fin d)} {c : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hA : ∀ i, (A i).IsSymm) (hA_avg : A_avg = (n : ℝ)⁻¹ • ∑ i : Fin n, A i)
    (hf : ∀ i, f i = quadObj (A i) (b i) (c i)) :
    IsSmooth ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_avg‖ (avgObj f) := by
  rw [avgObj_quadObj hA_avg hf]
  have hA_symm : A_avg.IsSymm := by
    rw [hA_avg]
    ext p q
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ (hA i).apply p q
  exact isSmooth_quadObj hA_symm (avgVec b) ((n : ℝ)⁻¹ * ∑ i : Fin n, c i)

/-- In positive dimension `0 < d`, the Euclidean operator norm of
`c • (1 : Matrix (Fin d) (Fin d) ℝ)` equals `|c|`. -/
theorem norm_toEuclideanCLM_smul_one {d : ℕ} (hd : 0 < d) (c : ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (c • (1 : Matrix (Fin d) (Fin d) ℝ))‖ = |c| := by
  let i0 : Fin d := ⟨0, hd⟩
  have hnt : Nontrivial (EuclideanSpace ℝ (Fin d)) := by
    refine ⟨⟨0, EuclideanSpace.single i0 (1 : ℝ), fun h ↦ ?_⟩⟩
    have h0 : (EuclideanSpace.single i0 (1 : ℝ)) i0 = 0 := by
      rw [← h]; rfl
    simp at h0
  rw [map_smul, map_one, norm_smul, norm_one, Real.norm_eq_abs, mul_one]

/-- Scalar-identity quadratic regime `A i = Li i • 1` (`0 < d`, `0 ≤ Li i`): operator norms satisfy
`‖A i - A_avg‖ = |Li i - L_avg|` and `‖A_avg‖ = L_avg` (`= |L_avg|`), while the trace of `A_avg`
scales linearly with dimension as `d * L_avg`. -/
theorem scalar_identity_quad_norms_and_trace {n d : ℕ} (hd : 0 < d)
    {Li : Fin n → ℝ} {L_avg : ℝ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {A_avg : Matrix (Fin d) (Fin d) ℝ}
    (hLi : ∀ i, 0 ≤ Li i) (hA : ∀ i, A i = Li i • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hL_avg : L_avg = (n : ℝ)⁻¹ * ∑ i : Fin n, Li i)
    (hA_avg : A_avg = (n : ℝ)⁻¹ • ∑ i : Fin n, A i) :
    (∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i - A_avg)‖ = |Li i - L_avg|) ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_avg‖ = |L_avg| ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) A_avg‖ = L_avg ∧
      A_avg.trace = (d : ℝ) * L_avg := by
  have hA_avg_eq : A_avg = L_avg • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hA_avg, hL_avg]
    simp_rw [hA, ← Finset.sum_smul, smul_smul]
  have hL_nn : 0 ≤ L_avg := by
    rw [hL_avg]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ hLi i)
  refine ⟨fun i ↦ ?_, ?_, ?_, ?_⟩
  · rw [hA i, hA_avg_eq, ← sub_smul, norm_toEuclideanCLM_smul_one hd]
  · rw [hA_avg_eq, norm_toEuclideanCLM_smul_one hd]
  · rw [hA_avg_eq, norm_toEuclideanCLM_smul_one hd, abs_of_nonneg hL_nn]
  · rw [hA_avg_eq, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- Specialization of `theorem_gen_quad` to scalar-identity quadratics `A i = Li i • 1` (`0 < d`,
`0 ≤ Li i`), yielding `L_A = √2 * maxSmooth (fun i ↦ |Li i - L_avg|)` and `L_B = √2 * L_avg`. -/
theorem theorem_gen_quad_smul_one {n d : ℕ} (hd : 0 < d)
    {Li : Fin n → ℝ} {L_avg : ℝ} {A : Fin n → Matrix (Fin d) (Fin d) ℝ}
    {A_avg : Matrix (Fin d) (Fin d) ℝ} {b : Fin n → EuclideanSpace ℝ (Fin d)} {c : Fin n → ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    (hLi : ∀ i, 0 ≤ Li i) (hA : ∀ i, A i = Li i • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hL_avg : L_avg = (n : ℝ)⁻¹ * ∑ i : Fin n, Li i)
    (hA_avg : A_avg = (n : ℝ)⁻¹ • ∑ i : Fin n, A i)
    (hf : ∀ i, f i = quadObj (A i) (b i) (c i)) :
    FunctionalInequality
      (Real.sqrt 2 * maxSmooth (fun i ↦ |Li i - L_avg|))
      (Real.sqrt 2 * L_avg) f := by
  have hsymm : ∀ i, (A i).IsSymm := fun i ↦ by
    rw [hA i]
    exact Matrix.isSymm_one.smul (Li i)
  have hgen := theorem_gen_quad hsymm hA_avg hf
  obtain ⟨hdiff_norm, _, _, _⟩ :=
    scalar_identity_quad_norms_and_trace hd hLi hA hL_avg hA_avg
  have hAi_norm : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i)‖ = Li i := fun i ↦ by
    rw [hA i, norm_toEuclideanCLM_smul_one hd, abs_of_nonneg (hLi i)]
  have hfun : (fun i ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (A i - A_avg)‖) =
      fun i ↦ |Li i - L_avg| := funext hdiff_norm
  rw [hfun] at hgen
  simpa [hAi_norm, ← hL_avg] using hgen

/-! ### 5. Sharpness counterexamples on unconstrained `L_B` vs. `L_A^2 + L_B^2 ≤ L_{\max}^2` -/

/-- On the two-worker unit quadratic family `f i = quadObj 1 0 0` (`n = 2`, `d = 1`, `Li = 1`),
all standing smoothness, lower-bound, and Polyak–Łojasiewicz assumptions hold with
`maxSmooth Li = 1`, yet `FunctionalInequality 0 LB f` holds for every `LB ≥ 1` while
`(0 : ℝ)^2 + LB^2 ≤ maxSmooth Li ^ 2` fails for every `LB > 1`. -/
theorem unitQuad_functionalInequality_counterexample :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ quadObj 1 0 0
    let Li : Fin 2 → ℝ := fun _ ↦ 1
    IsLocalSmooth Li f ∧
      IsSmooth 1 (avgObj f) ∧
      IsBoundedBelowBy 0 (avgObj f) ∧
      SatisfiesPLMin 1 (avgObj f) ∧
      maxSmooth Li = 1 ∧
      (∀ LB : ℝ, 1 ≤ LB → FunctionalInequality 0 LB f) ∧
      (∀ LB : ℝ, 1 < LB → ¬ ((0 : ℝ) ^ 2 + LB ^ 2 ≤ maxSmooth Li ^ 2)) := by
  intro f Li
  have hnorm1 : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)‖ = 1 := by
    simpa only [one_smul, abs_one] using norm_toEuclideanCLM_smul_one Nat.one_pos (1 : ℝ)
  have hquad_eq : ∀ x : EuclideanSpace ℝ (Fin 1), quadObj 1 0 0 x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := by
    intro x
    rw [quadObj_apply, map_one, one_apply_eq_self, real_inner_self_eq_norm_sq,
      inner_zero_left, add_zero, add_zero]
  have havg_eq : avgObj f = quadObj 1 0 0 := by
    ext x
    simp [f, avgObj_apply]
  have hloc : IsLocalSmooth Li f := by
    refine isLocalSmooth_iff.mpr fun i ↦ ?_
    simpa [f, Li, hnorm1] using isSmooth_quadObj (Matrix.isSymm_one (n := Fin 1) (α := ℝ)) 0 0
  have hsm_avg : IsSmooth 1 (avgObj f) := by
    rw [havg_eq]
    simpa [hnorm1] using isSmooth_quadObj (Matrix.isSymm_one (n := Fin 1) (α := ℝ)) 0 0
  have hlow : IsBoundedBelowBy 0 (avgObj f) := by
    refine isBoundedBelowBy_iff.mpr fun x ↦ ?_
    rw [havg_eq, hquad_eq]
    positivity
  have hpl : SatisfiesPLMin 1 (avgObj f) := by
    refine satisfiesPLMin_iff.mpr ⟨zero_lt_one, fun x ↦ ⟨0, ?_, ?_⟩⟩
    · intro y _
      change avgObj f 0 ≤ avgObj f y
      rw [havg_eq, hquad_eq, hquad_eq, norm_zero]
      nlinarith [sq_nonneg ‖y‖]
    · rw [havg_eq, gradient_quadObj Matrix.isSymm_one 0 0 x, map_one,
        one_apply_eq_self, add_zero, hquad_eq, hquad_eq, norm_zero]
      linarith
  have hmax : maxSmooth Li = 1 :=
    le_antisymm ((maxSmooth_le_iff (by decide : 0 < 2)).mpr fun _ ↦ le_rfl) (le_maxSmooth Li 0)
  have hfi : ∀ LB : ℝ, 1 ≤ LB → FunctionalInequality 0 LB f := by
    intro LB hLB
    have hbase := theorem_a_b_quad (f := f) Matrix.isSymm_one (b := 0) (c := 0) (fun _ ↦ rfl)
    rw [hnorm1] at hbase
    exact hbase.mono le_rfl hLB
  refine ⟨hloc, hsm_avg, hlow, hpl, hmax, hfi, fun LB hLB hle ↦ ?_⟩
  rw [hmax] at hle
  nlinarith

/-- Existential witness that `IsLocalSmooth Li f` and all standing global smoothness, lower-bound,
and Polyak–Łojasiewicz assumptions do not force `LA^2 + LB^2 ≤ maxSmooth Li ^ 2` for every valid
`FunctionalInequality LA LB f` pair. -/
theorem exists_functionalInequality_add_sq_gt_maxSmooth_sq :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (Li : Fin 2 → ℝ),
      IsLocalSmooth Li f ∧
        IsSmooth 1 (avgObj f) ∧
        IsBoundedBelowBy 0 (avgObj f) ∧
        SatisfiesPLMin 1 (avgObj f) ∧
        maxSmooth Li = 1 ∧
        (∀ LB : ℝ, 1 ≤ LB → FunctionalInequality 0 LB f) ∧
        (∀ LB : ℝ, 1 < LB → ¬ ((0 : ℝ) ^ 2 + LB ^ 2 ≤ maxSmooth Li ^ 2)) :=
  ⟨fun _ ↦ quadObj 1 0 0, fun _ ↦ 1, unitQuad_functionalInequality_counterexample⟩

/-- Even for the canonical Hessian-similarity pair `(LA, LB) = (0, √2)` produced by
`theorem_a_b_hess_tight` and `theorem_gen_quad` on the two-worker unit quadratic family
`f i = quadObj 1 0 0` (`n = 2`, `d = 1`, `Li = 1`), one has `LB ≤ √2 * maxSmooth Li` yet
`LA^2 + LB^2 = 2 > 1 = maxSmooth Li ^ 2`. -/
theorem unitQuad_hessianPair_gt_maxSmooth_sq :
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ quadObj 1 0 0
    let Li : Fin 2 → ℝ := fun _ ↦ 1
    let LA : ℝ := Real.sqrt 2 * maxSmooth (hessianSimConst f)
    let LB : ℝ := Real.sqrt 2 * ((2 : ℝ)⁻¹ * ∑ i : Fin 2, Li i)
    LA = 0 ∧
      LB = Real.sqrt 2 ∧
      FunctionalInequality LA LB f ∧
      LB ≤ Real.sqrt 2 * maxSmooth Li ∧
      LA ^ 2 + LB ^ 2 = 2 ∧
      ¬ (LA ^ 2 + LB ^ 2 ≤ maxSmooth Li ^ 2) := by
  intro f Li LA LB
  obtain ⟨hloc, _, _, _, hmax, _, _⟩ := unitQuad_functionalInequality_counterexample
  have hC2 : ∀ i : Fin 2, ContDiff ℝ 2 (f i) := fun _ ↦ contDiff_quadObj 1 0 0
  have hA_avg : (1 : Matrix (Fin 1) (Fin 1) ℝ) =
      (2 : ℝ)⁻¹ • ∑ _ : Fin 2, (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
      smul_smul]
    norm_num
  have hhess0 : hessianSimConst f = fun _ ↦ 0 := by
    ext i
    rw [hessianSimConst_quadObj (fun _ ↦ Matrix.isSymm_one) hA_avg (fun _ ↦ rfl) i,
      sub_self, map_zero, norm_zero]
  have hLA : LA = 0 := by
    have hm0 : maxSmooth (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 :=
      le_antisymm ((maxSmooth_le_iff (by decide : 0 < 2)).mpr fun _ ↦ le_rfl)
        (le_maxSmooth (fun _ : Fin 2 ↦ (0 : ℝ)) 0)
    simp [LA, hhess0, hm0]
  have hLB : LB = Real.sqrt 2 := by dsimp [LB, Li]; norm_num
  have hfi : FunctionalInequality LA LB f := (theorem_a_b_hess_tight hC2 hloc).1
  have hsq : LA ^ 2 + LB ^ 2 = 2 := by
    rw [hLA, hLB, zero_pow (by norm_num : 2 ≠ 0), zero_add, Real.sq_sqrt (by norm_num)]
  refine ⟨hLA, hLB, hfi, ?_, hsq, ?_⟩
  · rw [hLB, hmax, mul_one]
  · rw [hsq, hmax]; norm_num

end Papers.arxiv_2402_06412
