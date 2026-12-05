module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sommariva, M. Vianello, "Random sampling
   and polynomial-free interpolation by Generalized MultiQuadrics", arXiv:2404.10117,
   https://arxiv.org/abs/2404.10117. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Analytic.ZeroSet
public import Papers.arxiv_2404_10117.BranchPoint
public import Papers.arxiv_2404_10117.Kernel

import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
# Real Analyticity, Complex Ray Extension, and Nonvanishing of GMQ Determinants

This module bridges the real algebraic identities of `Papers.arxiv_2404_10117.Kernel` and the
one-dimensional complex branch-point contradictions of `Papers.arxiv_2404_10117.BranchPoint` to
prove that the augmented generalized multiquadric (GMQ) determinant
`z ↦ (gmqAugMatrix k ε β x z).det` is real-analytic on `EuclideanSpace ℝ (Fin d)`, cannot vanish
identically on any nonempty open set `Ω ⊆ EuclideanSpace ℝ (Fin d)` when the base nodes `x` are
injective with `(gmqMatrix k ε β x).det ≠ 0`, and therefore has a singular locus of Lebesgue
measure zero inside `Ω`.

## Main declarations

* **Real analyticity (`Set.univ`)**:
  * `Papers.arxiv_2404_10117.gmqKernel_analyticOnNhd`: real analyticity of
    `z ↦ gmqKernel k ε β z y` on `EuclideanSpace ℝ (Fin d)`.
  * `Papers.arxiv_2404_10117.gmqFunA_analyticOnNhd`: real analyticity of
    `Papers.arxiv_2404_10117.gmqFunA k ε β x`.
  * `Papers.arxiv_2404_10117.det_gmqAugMatrix_analyticOnNhd`: real analyticity of
    `z ↦ (gmqAugMatrix k ε β x z).det`.
* **Complex ray extensions along `c + z • u`**:
  * `Papers.arxiv_2404_10117.gmqRaySqComplex`, `Papers.arxiv_2404_10117.gmqRaySqComplex_def`,
    `Papers.arxiv_2404_10117.gmqRaySqComplex_ofReal`.
  * `Papers.arxiv_2404_10117.gmqRayPolyComplex`, `Papers.arxiv_2404_10117.gmqRayPolyComplex_def`,
    `Papers.arxiv_2404_10117.gmqRayPolyComplex_ofReal`.
  * `Papers.arxiv_2404_10117.gmqRayKernelComplex`,
    `Papers.arxiv_2404_10117.gmqRayKernelComplex_def`,
    `Papers.arxiv_2404_10117.gmqRayKernelComplex_ofReal`.
  * `Papers.arxiv_2404_10117.gmqRayFunAComplex`, `Papers.arxiv_2404_10117.gmqRayFunAComplex_def`,
    `Papers.arxiv_2404_10117.gmqRayFunAComplex_ofReal`.
  * `Papers.arxiv_2404_10117.gmqRayFunBComplex`, `Papers.arxiv_2404_10117.gmqRayFunBComplex_def`,
    `Papers.arxiv_2404_10117.gmqRayFunBComplex_ofReal`.
  * `Papers.arxiv_2404_10117.gmqRayDetComplex`, `Papers.arxiv_2404_10117.gmqRayDetComplex_def`,
    `Papers.arxiv_2404_10117.gmqRayDetComplex_ofReal`.
* **Slit-plane avoidance and main geometric-analytic theorems**:
  * `Papers.arxiv_2404_10117.gmqRayPolyComplex_mem_slitPlane_of_Icc`: slit-plane avoidance along
    the ray segment `[0, 1] * gmqBranchPoint k ε` whenever `v ≠ 0` and `0 ≤ ⟪u, v⟫_ℝ`.
  * `Papers.arxiv_2404_10117.gmqFunA_exists_ne_zero`: non-identically-zero property of
    `Papers.arxiv_2404_10117.gmqFunA k ε β x` whenever `1 ≤ m`, `x` is injective, and
    `(gmqMatrix k ε β x).det ≠ 0`.
  * `Papers.arxiv_2404_10117.gmqAugMatrix_det_not_identically_zero`: existence of `z ∈ Ω` with
    `(gmqAugMatrix k ε β x z).det ≠ 0` on any nonempty open `Ω`.
  * `Papers.arxiv_2404_10117.volume_setOf_gmqAugMatrix_det_eq_zero`: Lebesgue measure zero of
    `{z ∈ Ω | (gmqAugMatrix k ε β x z).det = 0}` via `AnalyticOnNhd.measure_setOf_eq_zero`.

## Source correspondence

`main.tex`, Section 2 (`lines 92–225`):
* Real analyticity of $f(\mathbf{x}) = \det(A(\mathbf{x}))$ (`lines 122–123`):
  `Papers.arxiv_2404_10117.gmqKernel_analyticOnNhd`,
  `Papers.arxiv_2404_10117.gmqFunA_analyticOnNhd`,
  `Papers.arxiv_2404_10117.det_gmqAugMatrix_analyticOnNhd`.
* Complex ray extension $\mathbf{x}(z) = \mathbf{c} + z\mathbf{u}$ (`lines 125–150`):
  `Papers.arxiv_2404_10117.gmqRaySqComplex`, `Papers.arxiv_2404_10117.gmqRayPolyComplex`,
  `Papers.arxiv_2404_10117.gmqRayKernelComplex`, `Papers.arxiv_2404_10117.gmqRayFunAComplex`,
  `Papers.arxiv_2404_10117.gmqRayFunBComplex`, `Papers.arxiv_2404_10117.gmqRayDetComplex`.
* Slit-plane avoidance along the branch-point segment (`lines 156–188`):
  `Papers.arxiv_2404_10117.gmqRayPolyComplex_mem_slitPlane_of_Icc`.
* Non-vanishing of $f$ on $\Omega$ and null measure of its zero set (`lines 189–225`):
  `Papers.arxiv_2404_10117.gmqFunA_exists_ne_zero`,
  `Papers.arxiv_2404_10117.gmqAugMatrix_det_not_identically_zero`,
  `Papers.arxiv_2404_10117.volume_setOf_gmqAugMatrix_det_eq_zero`.
-/

public section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2404_10117

/-! ### Helper lemmas for identity principles and bordered matrices -/

private lemma eq_zero_of_analyticOnNhd_univ_of_open {d : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hU_open : IsOpen U) (hU_ne : U.Nonempty)
    (hU_zero : ∀ z ∈ U, f z = 0) :
    ∀ z : EuclideanSpace ℝ (Fin d), f z = 0 := by
  obtain ⟨w, hw⟩ := hU_ne
  have hev : f =ᶠ[𝓝 w] 0 := by
    filter_upwards [hU_open.mem_nhds hw] with z hz
    exact hU_zero z hz
  intro z
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    convex_univ.isPreconnected (Set.mem_univ w) hev (Set.mem_univ z)

private lemma eqOn_zero_of_preconnected_of_ofReal_zero
    {f : ℂ → ℂ} {U : Set ℂ} (hf : AnalyticOnNhd ℂ f U) (hU : IsPreconnected U)
    (h0 : (0 : ℂ) ∈ U) (hreal : ∀ t : ℝ, f (t : ℂ) = 0) :
    Set.EqOn f 0 U := by
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), f z = 0 := by
    have htend : Tendsto Complex.ofReal (𝓝[≠] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds)
        (Filter.Eventually.mono self_mem_nhdsWithin fun t ht ↦
          Complex.ofReal_ne_zero.mpr ht)
    exact htend.frequently (Frequently.of_forall hreal)
  have hev : f =ᶠ[𝓝 (0 : ℂ)] 0 :=
    (hf 0 h0).frequently_zero_iff_eventually_zero.mp hfreq
  exact hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU h0 hev

private lemma gmqCoeffA_ne_zero_of_det_ne_zero {E : Type*} [SeminormedAddCommGroup E]
    {m k : ℕ} (hm : 1 ≤ m) (ε β : ℝ) (x : Fin (m + 1) → E)
    (hdet : (gmqMatrix k ε β x).det ≠ 0) :
    gmqCoeffA k ε β x ≠ 0 := by
  by_cases hM : (gmqMatrix k ε β (Fin.init x)).det ≠ 0
  · exact gmqCoeffA_ne_zero hm k ε β x hM
  push Not at hM
  intro hcoeff
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  let M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ := gmqMatrix k ε β (Fin.init x)
  let u : Fin (n + 1) → ℝ := fun i ↦ gmqKernel k ε β (x i.castSucc) (x (Fin.last (n + 1)))
  have hadj_u : M.adjugate *ᵥ u = 0 := by
    ext j
    have hj : gmqCoeffA k ε β x j = 0 := congrFun hcoeff j
    rw [gmqCoeffA_def] at hj
    exact (mul_eq_zero.mp hj).resolve_left two_ne_zero
  have hcol_det : ∀ l : Fin (n + 1), (M.updateCol l u).det = 0 := fun l ↦ by
    rw [← Matrix.cramer_apply, Matrix.cramer_eq_adjugate_mulVec, hadj_u, Pi.zero_apply]
  apply hdet
  rw [Matrix.det_succ_row (gmqMatrix k ε β x) (Fin.last (n + 1)), Fin.sum_univ_castSucc]
  have hlast :
      ((gmqMatrix k ε β x).submatrix (Fin.last (n + 1)).succAbove
        (Fin.last (n + 1)).succAbove).det = 0 := by
    have hsub :
        (gmqMatrix k ε β x).submatrix (Fin.last (n + 1)).succAbove
          (Fin.last (n + 1)).succAbove = M := by
      ext i j
      simp only [Matrix.submatrix_apply, Fin.succAbove_last, gmqMatrix_apply, M, Fin.init]
    rw [hsub]
    exact hM
  have hterm : ∀ l : Fin (n + 1),
      ((gmqMatrix k ε β x).submatrix (Fin.last (n + 1)).succAbove
        l.castSucc.succAbove).det = 0 := by
    intro l
    let f : Fin (n + 1) → Fin (n + 1) := Fin.lastCases l l.succAbove
    have hf_inj : Function.Injective f := by
      intro a b hab
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b =>
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact False.elim (Fin.succAbove_ne l b hab.symm)
      | cast a =>
        induction b using Fin.lastCases with
        | last =>
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
          exact False.elim (Fin.succAbove_ne l a hab)
        | cast b =>
          simp only [f, Fin.lastCases_castSucc] at hab
          rw [Fin.succAbove_right_injective hab]
    let e : Equiv.Perm (Fin (n + 1)) :=
      Equiv.ofBijective f ((Finite.injective_iff_bijective).mp hf_inj)
    have hsub :
        ((gmqMatrix k ε β x).submatrix (Fin.last (n + 1)).succAbove l.castSucc.succAbove)ᵀ =
          ((M.updateCol l u)ᵀ).submatrix e id := by
      ext c i
      simp only [Matrix.transpose_apply, Matrix.submatrix_apply, id_eq, Fin.succAbove_last]
      induction c using Fin.lastCases with
      | last =>
        have hlast_c : l.castSucc.succAbove (Fin.last n) = Fin.last (n + 1) := by
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr l.is_le)]
          rfl
        have he_last : e (Fin.last n) = l := by simp [e, f]
        rw [hlast_c, he_last, gmqMatrix_apply, Matrix.updateCol_self]
      | cast c =>
        have hcast_c : l.castSucc.succAbove c.castSucc = (l.succAbove c).castSucc := by
          by_cases hc : c.castSucc < l
          · have h1 := Fin.succAbove_of_castSucc_lt l.castSucc c.castSucc
              (Fin.castSucc_lt_castSucc_iff.mpr hc)
            have h2 := Fin.succAbove_of_castSucc_lt l c hc
            rw [h1, h2]
          · have hle : l ≤ c.castSucc := le_of_not_gt hc
            have h1 := Fin.succAbove_of_le_castSucc l.castSucc c.castSucc
              (Fin.castSucc_le_castSucc_iff.mpr hle)
            have h2 := Fin.succAbove_of_le_castSucc l c hle
            rw [h1, h2]
            rfl
        have he_cast : e c.castSucc = l.succAbove c := by simp [e, f]
        rw [hcast_c, he_cast, gmqMatrix_apply, Matrix.updateCol_ne (Fin.succAbove_ne l c)]
        simp only [M, gmqMatrix_apply, Fin.init]
    rw [← Matrix.det_transpose, hsub, Matrix.det_permute, Matrix.det_transpose, hcol_det l,
      mul_zero]
  rw [hlast, mul_zero, add_zero]
  exact Finset.sum_eq_zero fun l _ ↦ by rw [hterm l, mul_zero]

private lemma inner_sub_pos_of_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {a b : E} (hne : a ≠ b) (hnorm : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2) :
    0 < ⟪a, a - b⟫_ℝ := by
  have hsq : 0 < ‖a - b‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  have hid : 2 * ⟪a, a - b⟫_ℝ = ‖a - b‖ ^ 2 + (‖a‖ ^ 2 - ‖b‖ ^ 2) := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, norm_sub_sq_real]
    ring
  linarith

private lemma ne_zero_of_norm_sq_le {E : Type*} [NormedAddCommGroup E]
    {a b : E} (hne : b ≠ a) (hle : ‖b‖ ^ 2 ≤ ‖a‖ ^ 2) : a ≠ 0 := by
  intro ha0
  have hpos : 0 < ‖b - a‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hne)
  rw [ha0, sub_zero] at hpos
  rw [ha0, norm_zero, zero_pow two_ne_zero] at hle
  linarith

private lemma exists_extreme_perm {d m : ℕ} (hm : 1 ≤ m)
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hx : Function.Injective x) :
    ∃ e : Equiv.Perm (Fin (m + 1)),
      x (e (Fin.last m)) ≠ 0 ∧
        ∀ j : Fin m, 0 < ⟪x (e (Fin.last m)), x (e (Fin.last m)) - x (e j.castSucc)⟫_ℝ := by
  obtain ⟨i₀, _, hi₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (m + 1)))
    (fun i ↦ ‖x i‖ ^ 2) Finset.univ_nonempty
  let e : Equiv.Perm (Fin (m + 1)) := Equiv.swap i₀ (Fin.last m)
  refine ⟨e, ?_, ?_⟩
  · have hlast : e (Fin.last m) = i₀ := Equiv.swap_apply_right i₀ (Fin.last m)
    rw [hlast]
    let j₀ : Fin m := ⟨0, hm⟩
    have hne : e j₀.castSucc ≠ i₀ := by
      rw [← hlast]
      exact e.injective.ne (Fin.castSucc_lt_last j₀).ne
    exact ne_zero_of_norm_sq_le (hx.ne hne) (hi₀_max _ (Finset.mem_univ _))
  · intro j
    have hne : x (e (Fin.last m)) ≠ x (e j.castSucc) :=
      (hx.comp e.injective).ne (Fin.castSucc_lt_last j).ne'
    have hlast : e (Fin.last m) = i₀ := Equiv.swap_apply_right i₀ (Fin.last m)
    have hle : ‖x (e j.castSucc)‖ ^ 2 ≤ ‖x (e (Fin.last m))‖ ^ 2 := by
      rw [hlast]
      exact hi₀_max (e j.castSucc) (Finset.mem_univ _)
    exact inner_sub_pos_of_norm_sq_le hne hle

/-! ### Real analyticity of GMQ kernels and augmented determinants -/

/-- The GMQ kernel `z ↦ gmqKernel k ε β z y` is real-analytic on all of
`EuclideanSpace ℝ (Fin d)`. -/
theorem gmqKernel_analyticOnNhd {d : ℕ} (k : ℕ) (ε β : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ gmqKernel k ε β z y) Set.univ := by
  let p : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ 1 + ε ^ (2 * k) * (∑ i : Fin d, (z i - y i) ^ 2) ^ k
  have hp_pos : ∀ z : EuclideanSpace ℝ (Fin d), 0 < p z := fun z ↦ by
    have hpow : 0 ≤ ε ^ (2 * k) := by
      rw [mul_comm 2 k, pow_mul]
      exact sq_nonneg (ε ^ k)
    have hsum_nn : 0 ≤ (∑ i : Fin d, (z i - y i) ^ 2) ^ k :=
      pow_nonneg (Finset.sum_nonneg fun i _ ↦ sq_nonneg _) k
    dsimp only [p]
    linarith [mul_nonneg hpow hsum_nn]
  have hp_eq :
      (fun z : EuclideanSpace ℝ (Fin d) ↦ gmqKernel k ε β z y) =
        fun z ↦ Real.exp (Real.log (p z) * β) := by
    ext z
    rw [gmqKernel_eq_sq_pow, EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin d, ‖(z - y).ofLp i‖ ^ 2) = ∑ i : Fin d, (z i - y i) ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
    rw [hsum, Real.rpow_def_of_pos (hp_pos z)]
  rw [hp_eq]
  intro z _
  have hp_an : AnalyticAt ℝ p z := by
    refine analyticAt_const.add
      (analyticAt_const.mul ((Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_).pow k))
    have hcoord : AnalyticAt ℝ (fun w : EuclideanSpace ℝ (Fin d) ↦ w i - y i) z :=
      ((EuclideanSpace.proj i : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).analyticAt z).sub
        analyticAt_const
    exact hcoord.pow 2
  have hlog_id : AnalyticAt ℝ Real.log (p z) := AnalyticAt.log analyticAt_id (hp_pos z)
  have hlog : AnalyticAt ℝ (fun w ↦ Real.log (p w)) z := hlog_id.comp hp_an
  exact (hlog.mul analyticAt_const).rexp'

/-- The linear-coefficient function `Papers.arxiv_2404_10117.gmqFunA k ε β x` is real-analytic
on all of `EuclideanSpace ℝ (Fin d)`. -/
theorem gmqFunA_analyticOnNhd {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (gmqFunA k ε β x) Set.univ := by
  have heq : gmqFunA k ε β x =
      fun z ↦ ∑ j : Fin m, gmqCoeffA k ε β x j * gmqKernel k ε β z (x j.castSucc) := by
    ext z
    rw [gmqFunA_def]
  rw [heq]
  intro z _
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  exact analyticAt_const.mul (gmqKernel_analyticOnNhd k ε β (x j.castSucc) z (Set.mem_univ z))

/-- The augmented GMQ determinant `z ↦ (gmqAugMatrix k ε β x z).det` is real-analytic on all of
`EuclideanSpace ℝ (Fin d)`. -/
theorem det_gmqAugMatrix_analyticOnNhd {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun z : EuclideanSpace ℝ (Fin d) ↦ (gmqAugMatrix k ε β x z).det)
      Set.univ := by
  have heq :
      (fun z : EuclideanSpace ℝ (Fin d) ↦ (gmqAugMatrix k ε β x z).det) =
        fun z ↦ ∑ σ : Equiv.Perm (Fin (m + 2)),
          ((Equiv.Perm.sign σ : ℤ) : ℝ) *
            ∏ i : Fin (m + 2), gmqKernel k ε β
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x z (σ i))
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x z i) := by
    ext z
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [gmqAugMatrix_def, gmqMatrix_apply]
  rw [heq]
  intro z _
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
  refine analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_)
  induction σ i using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last =>
      have hconst :
          (fun w : EuclideanSpace ℝ (Fin d) ↦
            gmqKernel k ε β
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x w (Fin.last (m + 1)))
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x w (Fin.last (m + 1)))) =
            fun _ ↦ gmqPhi k ε β 0 := by
        ext w
        rw [Fin.snoc_last, gmqKernel_def, sub_self, norm_zero]
      rw [hconst]
      exact analyticAt_const
    | cast j =>
      have hleft :
          (fun w : EuclideanSpace ℝ (Fin d) ↦
            gmqKernel k ε β
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x w (Fin.last (m + 1)))
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x w j.castSucc)) =
            fun w ↦ gmqKernel k ε β w (x j) := by
        ext w
        rw [Fin.snoc_last, Fin.snoc_castSucc]
      rw [hleft]
      exact gmqKernel_analyticOnNhd k ε β (x j) z (Set.mem_univ z)
  | cast a =>
    induction i using Fin.lastCases with
    | last =>
      have hright :
          (fun w : EuclideanSpace ℝ (Fin d) ↦
            gmqKernel k ε β
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x w a.castSucc)
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x w (Fin.last (m + 1)))) =
            fun w ↦ gmqKernel k ε β w (x a) := by
        ext w
        rw [Fin.snoc_last, Fin.snoc_castSucc, gmqKernel_symm]
      rw [hright]
      exact gmqKernel_analyticOnNhd k ε β (x a) z (Set.mem_univ z)
    | cast b =>
      have hconst :
          (fun w : EuclideanSpace ℝ (Fin d) ↦
            gmqKernel k ε β
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x w a.castSucc)
              (Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x w b.castSucc)) =
            fun _ ↦ gmqKernel k ε β (x a) (x b) := by
        ext w
        rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
      rw [hconst]
      exact analyticAt_const

/-! ### Complex ray extensions along `c + z • u` -/

/-- Complexified squared norm `z ^ 2 + 2 * z * ⟪u, v⟫_ℝ + ‖v‖ ^ 2` extending
`t ↦ ‖v + t • u‖ ^ 2` for unit `u`. -/
noncomputable def gmqRaySqComplex {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  z ^ 2 + 2 * z * (⟪u, v⟫_ℝ : ℂ) + ((‖v‖ ^ 2 : ℝ) : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqRaySqComplex`. -/
theorem gmqRaySqComplex_def {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    gmqRaySqComplex u v z = z ^ 2 + 2 * z * (⟪u, v⟫_ℝ : ℂ) + ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rfl

/-- Along real `t : ℝ`, `Papers.arxiv_2404_10117.gmqRaySqComplex u v (t : ℂ)` equals
`‖v + t • u‖ ^ 2` whenever `‖u‖ = 1`. -/
theorem gmqRaySqComplex_ofReal {d : ℕ} {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1)
    (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    gmqRaySqComplex u v (t : ℂ) = ((‖v + t • u‖ ^ 2 : ℝ) : ℂ) := by
  rw [gmqRaySqComplex_def, norm_add_sq_real, inner_smul_right, real_inner_comm, norm_smul,
    Real.norm_eq_abs, mul_pow, sq_abs, hu, one_pow, mul_one]
  push_cast
  ring

/-- Complexified polynomial `1 + ε ^ (2 * k) * (gmqRaySqComplex u v z) ^ k` extending
`t ↦ 1 + ε ^ (2 * k) * (‖v + t • u‖ ^ 2) ^ k`. -/
noncomputable def gmqRayPolyComplex {d : ℕ} (k : ℕ) (ε : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  1 + ((ε : ℂ) ^ (2 * k)) * (gmqRaySqComplex u v z) ^ k

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqRayPolyComplex`. -/
theorem gmqRayPolyComplex_def {d : ℕ} (k : ℕ) (ε : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    gmqRayPolyComplex k ε u v z =
      1 + ((ε : ℂ) ^ (2 * k)) * (gmqRaySqComplex u v z) ^ k := by
  rfl

/-- Along real `t : ℝ`, `Papers.arxiv_2404_10117.gmqRayPolyComplex k ε u v (t : ℂ)` equals
`1 + ε ^ (2 * k) * (‖v + t • u‖ ^ 2) ^ k` whenever `‖u‖ = 1`. -/
theorem gmqRayPolyComplex_ofReal {d : ℕ} (k : ℕ) (ε : ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    gmqRayPolyComplex k ε u v (t : ℂ) =
      ((1 + ε ^ (2 * k) * (‖v + t • u‖ ^ 2) ^ k : ℝ) : ℂ) := by
  rw [gmqRayPolyComplex_def, gmqRaySqComplex_ofReal hu]
  push_cast
  rfl

/-- Complexified GMQ kernel `(gmqRayPolyComplex k ε u v z) ^ (β : ℂ)` along a ray. -/
noncomputable def gmqRayKernelComplex {d : ℕ} (k : ℕ) (ε β : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (z : ℂ) : ℂ :=
  (gmqRayPolyComplex k ε u v z) ^ (β : ℂ)

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqRayKernelComplex`. -/
theorem gmqRayKernelComplex_def {d : ℕ} (k : ℕ) (ε β : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    gmqRayKernelComplex k ε β u v z = (gmqRayPolyComplex k ε u v z) ^ (β : ℂ) := by
  rfl

/-- Along real `t : ℝ`, `Papers.arxiv_2404_10117.gmqRayKernelComplex k ε β u (c - y) (t : ℂ)`
matches `gmqKernel k ε β (c + t • u) y` whenever `‖u‖ = 1`. -/
theorem gmqRayKernelComplex_ofReal {d : ℕ} (k : ℕ) (ε β : ℝ) {u : EuclideanSpace ℝ (Fin d)}
    (hu : ‖u‖ = 1) (c y : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    gmqRayKernelComplex k ε β u (c - y) (t : ℂ) =
      ((gmqKernel k ε β (c + t • u) y : ℝ) : ℂ) := by
  have hsub : (c - y) + t • u = (c + t • u) - y := by abel
  have hnonneg : 0 ≤ 1 + ε ^ (2 * k) * (‖(c + t • u) - y‖ ^ 2) ^ k := by
    have hpow : 0 ≤ ε ^ (2 * k) := by
      rw [mul_comm 2 k, pow_mul]
      exact sq_nonneg (ε ^ k)
    have hsq : 0 ≤ (‖(c + t • u) - y‖ ^ 2) ^ k := pow_nonneg (sq_nonneg _) k
    linarith [mul_nonneg hpow hsq]
  rw [gmqRayKernelComplex_def, gmqRayPolyComplex_ofReal k ε hu, hsub,
    ← Complex.ofReal_cpow hnonneg β, gmqKernel_eq_sq_pow]

/-- Complexified linear coefficient `a(c + z • u)` extending `Papers.arxiv_2404_10117.gmqFunA`. -/
noncomputable def gmqRayFunAComplex {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d))
    (z : ℂ) : ℂ :=
  ∑ j : Fin m, (gmqCoeffA k ε β x j : ℂ) * gmqRayKernelComplex k ε β u (c - x j.castSucc) z

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqRayFunAComplex`. -/
theorem gmqRayFunAComplex_def {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d))
    (z : ℂ) :
    gmqRayFunAComplex k ε β x c u z =
      ∑ j : Fin m,
        (gmqCoeffA k ε β x j : ℂ) * gmqRayKernelComplex k ε β u (c - x j.castSucc) z := by
  rfl

/-- Along real `t : ℝ`, `Papers.arxiv_2404_10117.gmqRayFunAComplex k ε β x c u (t : ℂ)` matches
`gmqFunA k ε β x (c + t • u)` whenever `‖u‖ = 1`. -/
theorem gmqRayFunAComplex_ofReal {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (t : ℝ) :
    gmqRayFunAComplex k ε β x c u (t : ℂ) = ((gmqFunA k ε β x (c + t • u) : ℝ) : ℂ) := by
  rw [gmqRayFunAComplex_def, gmqFunA_def, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_mul, gmqRayKernelComplex_ofReal k ε β hu]

/-- Complexified trailing term `b(c + z • u)` extending `Papers.arxiv_2404_10117.gmqFunB`. -/
noncomputable def gmqRayFunBComplex {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d))
    (z : ℂ) : ℂ :=
  (gmqBlockMatrix
    ((gmqMatrix k ε β (Fin.init x)).map (fun r : ℝ ↦ (r : ℂ)))
    (fun i ↦ (gmqKernel k ε β (x i.castSucc) (x (Fin.last m)) : ℂ))
    (fun i ↦ gmqRayKernelComplex k ε β u (c - x i.castSucc) z) 0).det

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqRayFunBComplex`. -/
theorem gmqRayFunBComplex_def {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d))
    (z : ℂ) :
    gmqRayFunBComplex k ε β x c u z =
      (gmqBlockMatrix
        ((gmqMatrix k ε β (Fin.init x)).map (fun r : ℝ ↦ (r : ℂ)))
        (fun i ↦ (gmqKernel k ε β (x i.castSucc) (x (Fin.last m)) : ℂ))
        (fun i ↦ gmqRayKernelComplex k ε β u (c - x i.castSucc) z) 0).det := by
  rfl

/-- Along real `t : ℝ`, `Papers.arxiv_2404_10117.gmqRayFunBComplex k ε β x c u (t : ℂ)` matches
`gmqFunB k ε β x (c + t • u)` whenever `‖u‖ = 1`. -/
theorem gmqRayFunBComplex_ofReal {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (t : ℝ) :
    gmqRayFunBComplex k ε β x c u (t : ℂ) = ((gmqFunB k ε β x (c + t • u) : ℝ) : ℂ) := by
  rw [gmqRayFunBComplex_def, gmqFunB_def]
  change _ = Complex.ofRealHom _
  rw [RingHom.map_det Complex.ofRealHom]
  congr 1
  ext i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Complex.ofRealHom_eq_coe]
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last => simp
    | cast j =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j => simp [gmqRayKernelComplex_ofReal k ε β hu]
  | cast i =>
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => simp
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j => simp
    | cast i =>
      induction j using Fin.lastCases with
      | last => simp [gmqRayKernelComplex_ofReal k ε β hu]
      | cast j =>
        induction j using Fin.lastCases with
        | last => simp
        | cast j => simp

/-- Complexified quadratic determinant expansion along `c + z • u` extending
`(gmqAugMatrix k ε β x (c + t • u)).det`. -/
noncomputable def gmqRayDetComplex {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d))
    (z : ℂ) : ℂ :=
  -((gmqMatrix k ε β (Fin.init x)).det : ℂ) *
      gmqRayKernelComplex k ε β u (c - x (Fin.last m)) z ^ 2 +
    gmqRayFunAComplex k ε β x c u z * gmqRayKernelComplex k ε β u (c - x (Fin.last m)) z +
    gmqRayFunBComplex k ε β x c u z

/-- Definitional unfolding of `Papers.arxiv_2404_10117.gmqRayDetComplex`. -/
theorem gmqRayDetComplex_def {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d))
    (z : ℂ) :
    gmqRayDetComplex k ε β x c u z =
      -((gmqMatrix k ε β (Fin.init x)).det : ℂ) *
          gmqRayKernelComplex k ε β u (c - x (Fin.last m)) z ^ 2 +
        gmqRayFunAComplex k ε β x c u z * gmqRayKernelComplex k ε β u (c - x (Fin.last m)) z +
        gmqRayFunBComplex k ε β x c u z := by
  rfl

/-- Along real `t : ℝ`, `Papers.arxiv_2404_10117.gmqRayDetComplex k ε β x c u (t : ℂ)` matches
`(gmqAugMatrix k ε β x (c + t • u)).det` whenever `1 ≤ k` and `‖u‖ = 1`. -/
theorem gmqRayDetComplex_ofReal {d m k : ℕ} (hk : 1 ≤ k) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (t : ℝ) :
    gmqRayDetComplex k ε β x c u (t : ℂ) =
      (((gmqAugMatrix k ε β x (c + t • u)).det : ℝ) : ℂ) := by
  rw [gmqRayDetComplex_def, det_gmqAugMatrix_eq hk, gmqRayFunAComplex_ofReal k ε β x c hu,
    gmqRayFunBComplex_ofReal k ε β x c hu, gmqRayKernelComplex_ofReal k ε β hu]
  push_cast
  ring

/-! ### Complex analyticity of ray extensions and slit-plane avoidance -/

private lemma gmqRayPolyComplex_analyticAt {d : ℕ} (k : ℕ) (ε : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    AnalyticAt ℂ (gmqRayPolyComplex k ε u v) z := by
  have heq : gmqRayPolyComplex k ε u v =
      fun w ↦ 1 + ((ε : ℂ) ^ (2 * k)) *
        (w ^ 2 + 2 * w * (⟪u, v⟫_ℝ : ℂ) + ((‖v‖ ^ 2 : ℝ) : ℂ)) ^ k := by
    ext w
    rw [gmqRayPolyComplex_def, gmqRaySqComplex_def]
  rw [heq]
  exact analyticAt_const.add
    (analyticAt_const.mul
      ((((analyticAt_id.pow 2).add
        ((analyticAt_const.mul analyticAt_id).mul analyticAt_const)).add
        analyticAt_const).pow k))

private lemma gmqRayPolyComplex_continuous {d : ℕ} (k : ℕ) (ε : ℝ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    Continuous (gmqRayPolyComplex k ε u v) :=
  continuous_iff_continuousAt.mpr fun z ↦ (gmqRayPolyComplex_analyticAt k ε u v z).continuousAt

private lemma gmqRayKernelComplex_analyticAt {d : ℕ} (k : ℕ) (ε β : ℝ)
    {u v : EuclideanSpace ℝ (Fin d)} {z : ℂ}
    (hz : gmqRayPolyComplex k ε u v z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (gmqRayKernelComplex k ε β u v) z := by
  have heq : gmqRayKernelComplex k ε β u v =
      fun w ↦ (gmqRayPolyComplex k ε u v w) ^ (β : ℂ) := by
    ext w
    rw [gmqRayKernelComplex_def]
  rw [heq]
  exact (gmqRayPolyComplex_analyticAt k ε u v z).cpow analyticAt_const hz

private lemma gmqRayFunAComplex_analyticAt {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d)) {z : ℂ}
    (hz : ∀ j : Fin m, gmqRayPolyComplex k ε u (c - x j.castSucc) z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (gmqRayFunAComplex k ε β x c u) z := by
  have heq : gmqRayFunAComplex k ε β x c u =
      fun w ↦ ∑ j : Fin m,
        (gmqCoeffA k ε β x j : ℂ) * gmqRayKernelComplex k ε β u (c - x j.castSucc) w := by
    ext w
    rw [gmqRayFunAComplex_def]
  rw [heq]
  refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
  exact analyticAt_const.mul (gmqRayKernelComplex_analyticAt k ε β (hz j))

private lemma gmqRayFunBComplex_analyticAt {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d)) {z : ℂ}
    (hz : ∀ j : Fin m, gmqRayPolyComplex k ε u (c - x j.castSucc) z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (gmqRayFunBComplex k ε β x c u) z := by
  let M : Matrix (Fin m) (Fin m) ℂ :=
    (gmqMatrix k ε β (Fin.init x)).map (fun r : ℝ ↦ (r : ℂ))
  let u₀ : Fin m → ℂ := fun i ↦ (gmqKernel k ε β (x i.castSucc) (x (Fin.last m)) : ℂ)
  have heq : gmqRayFunBComplex k ε β x c u =
      fun w ↦ ∑ σ : Equiv.Perm (Fin (m + 2)),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          ∏ i : Fin (m + 2),
            gmqBlockMatrix M u₀
              (fun j ↦ gmqRayKernelComplex k ε β u (c - x j.castSucc) w) 0 (σ i) i := by
    ext w
    rw [gmqRayFunBComplex_def, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    simp only [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [heq]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ ?_
  refine analyticAt_const.mul (Finset.analyticAt_fun_prod Finset.univ fun i _ ↦ ?_)
  induction σ i using Fin.lastCases with
  | last =>
    induction i using Fin.lastCases with
    | last => simp [analyticAt_const]
    | cast i =>
      induction i using Fin.lastCases with
      | last => simp [analyticAt_const]
      | cast j => simpa using gmqRayKernelComplex_analyticAt k ε β (hz j)
  | cast r =>
    induction r using Fin.lastCases with
    | last =>
      induction i using Fin.lastCases with
      | last => simp [analyticAt_const]
      | cast i =>
        induction i using Fin.lastCases with
        | last => simp [analyticAt_const]
        | cast j => simp [analyticAt_const]
    | cast a =>
      induction i using Fin.lastCases with
      | last => simpa using gmqRayKernelComplex_analyticAt k ε β (hz a)
      | cast i =>
        induction i using Fin.lastCases with
        | last => simp [analyticAt_const]
        | cast b => simp [analyticAt_const]

private lemma gmqRayDetComplex_analyticAt {d m : ℕ} (k : ℕ) (ε β : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d)) {z : ℂ}
    (hz : ∀ j : Fin m, gmqRayPolyComplex k ε u (c - x j.castSucc) z ∈ Complex.slitPlane)
    (hlast : gmqRayPolyComplex k ε u (c - x (Fin.last m)) z ∈ Complex.slitPlane) :
    AnalyticAt ℂ (gmqRayDetComplex k ε β x c u) z := by
  have heq : gmqRayDetComplex k ε β x c u =
      fun w ↦ -((gmqMatrix k ε β (Fin.init x)).det : ℂ) *
          gmqRayKernelComplex k ε β u (c - x (Fin.last m)) w ^ 2 +
        gmqRayFunAComplex k ε β x c u w * gmqRayKernelComplex k ε β u (c - x (Fin.last m)) w +
        gmqRayFunBComplex k ε β x c u w := by
    ext w
    rw [gmqRayDetComplex_def]
  rw [heq]
  have hk_last := gmqRayKernelComplex_analyticAt k ε β hlast
  exact ((analyticAt_const.mul (hk_last.pow 2)).add
    ((gmqRayFunAComplex_analyticAt k ε β x c u hz).mul hk_last)).add
    (gmqRayFunBComplex_analyticAt k ε β x c u hz)

private lemma gmqRayPolyComplex_zero_sub {d : ℕ} (k : ℕ) (ε : ℝ)
    (u c : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    gmqRayPolyComplex k ε u (c - c) z = 1 + ((ε : ℂ) * z) ^ (2 * k) := by
  rw [gmqRayPolyComplex_def, gmqRaySqComplex_def, sub_self, inner_zero_right, norm_zero]
  simp only [Complex.ofReal_zero, mul_zero, add_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow]
  rw [← pow_mul, ← mul_pow]

private lemma gmqRayKernelComplex_zero_sub {d : ℕ} (k : ℕ) (ε β : ℝ)
    (u c : EuclideanSpace ℝ (Fin d)) (z : ℂ) :
    gmqRayKernelComplex k ε β u (c - c) z = (1 + ((ε : ℂ) * z) ^ (2 * k)) ^ (β : ℂ) := by
  rw [gmqRayKernelComplex_def, gmqRayPolyComplex_zero_sub]

private lemma one_add_ray_pow_mem_slitPlane_two_le {k : ℕ} (hk2 : 1 < k) {a r y : ℝ}
    (ha : 0 ≤ a) (hr : 0 < r) (hy_pos : 0 < y) :
    let ω : ℂ := Complex.exp (Complex.I * Real.pi / (2 * (k : ℂ)))
    let w : ℂ := ((y ^ 2 : ℝ) : ℂ) * ω ^ 2 + ((2 * y * a : ℝ) : ℂ) * ω + ((r ^ 2 : ℝ) : ℂ)
    1 + w ^ k ∈ Complex.slitPlane := by
  intro ω w
  let θ : ℝ := Real.pi / (2 * (k : ℝ))
  have hk_pos : (0 : ℝ) < k := by exact_mod_cast (lt_trans Nat.zero_lt_one hk2)
  have hk_ge2 : (2 : ℝ) ≤ k := by exact_mod_cast hk2
  have hθ_pos : 0 < θ := by positivity
  have hθ_lt_pi : θ < Real.pi := by
    dsimp only [θ]
    exact div_lt_self Real.pi_pos (by linarith)
  have h2θ_pos : 0 < 2 * θ := by positivity
  have h2θ_eq : 2 * θ = Real.pi / (k : ℝ) := by
    dsimp only [θ]
    ring
  have h2θ_lt_pi : 2 * θ < Real.pi := by
    rw [h2θ_eq]
    exact div_lt_self Real.pi_pos (by linarith)
  have hsin1 : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
  have hsin2 : 0 < Real.sin (2 * θ) := Real.sin_pos_of_pos_of_lt_pi h2θ_pos h2θ_lt_pi
  have hω_exp : ω = Complex.exp ((θ : ℂ) * Complex.I) := by
    dsimp only [ω, θ]
    congr 1
    push_cast
    ring
  have hω_sq_exp : ω ^ 2 = Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by
    rw [hω_exp, ← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hw_im : 0 < w.im := by
    have him : w.im = y ^ 2 * Real.sin (2 * θ) + 2 * y * a * Real.sin θ := by
      dsimp only [w]
      rw [hω_sq_exp, hω_exp, Complex.exp_mul_I, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, zero_add]
    rw [him]
    have hterm1 : 0 < y ^ 2 * Real.sin (2 * θ) := mul_pos (sq_pos_of_pos hy_pos) hsin2
    have hterm2 : 0 ≤ 2 * y * a * Real.sin θ :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hy_pos.le) ha) hsin1.le
    linarith
  have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_im
  have harg_pos : 0 < w.arg := by
    refine lt_of_le_of_ne (Complex.arg_nonneg_iff.mpr hw_im.le) fun heq ↦ ?_
    have him0 := (Complex.arg_eq_zero_iff.mp heq.symm).2
    linarith
  have harg_lt_pi : w.arg < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi w) fun heq ↦ ?_
    have him0 := (Complex.arg_eq_pi_iff.mp heq).2
    linarith
  let rot : ℂ := Complex.exp (-((2 * θ : ℝ) : ℂ) * Complex.I)
  have hrot_im_neg : (w * rot).im < 0 := by
    have h1 : ω ^ 2 * rot = 1 := by
      rw [hω_sq_exp]
      dsimp only [rot]
      rw [← Complex.exp_add]
      convert Complex.exp_zero using 2
      ring
    have h2 : ω * rot = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) := by
      rw [hω_exp]
      dsimp only [rot]
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hrot_eq : rot = Complex.exp (((-(2 * θ) : ℝ) : ℂ) * Complex.I) := by
      dsimp only [rot]
      congr 1
      push_cast
      ring
    have hprod :
        w * rot = ((y ^ 2 : ℝ) : ℂ) + ((2 * y * a : ℝ) : ℂ) * (ω * rot) +
          ((r ^ 2 : ℝ) : ℂ) * rot := by
      dsimp only [w]
      calc
        (((y ^ 2 : ℝ) : ℂ) * ω ^ 2 + ((2 * y * a : ℝ) : ℂ) * ω + ((r ^ 2 : ℝ) : ℂ)) * rot
            = ((y ^ 2 : ℝ) : ℂ) * (ω ^ 2 * rot) + ((2 * y * a : ℝ) : ℂ) * (ω * rot) +
                ((r ^ 2 : ℝ) : ℂ) * rot := by ring
        _ = ((y ^ 2 : ℝ) : ℂ) + ((2 * y * a : ℝ) : ℂ) * (ω * rot) +
              ((r ^ 2 : ℝ) : ℂ) * rot := by rw [h1, mul_one]
    rw [hprod, h2, hrot_eq, Complex.exp_mul_I, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Real.sin_neg, mul_zero, add_zero, zero_mul, mul_one,
      zero_add]
    have hterm1 : 0 ≤ 2 * y * a * Real.sin θ :=
      mul_nonneg (mul_nonneg (mul_nonneg two_pos.le hy_pos.le) ha) hsin1.le
    have hterm2 : 0 < r ^ 2 * Real.sin (2 * θ) := mul_pos (sq_pos_of_pos hr) hsin2
    linarith
  have harg_rot :
      w * rot = (‖w‖ : ℂ) * Complex.exp (((w.arg - 2 * θ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    dsimp only [rot]
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  have hsin_neg : Real.sin (w.arg - 2 * θ) < 0 := by
    have him : (w * rot).im = ‖w‖ * Real.sin (w.arg - 2 * θ) := by
      rw [harg_rot, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
        Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, zero_add]
    rw [him] at hrot_im_neg
    exact neg_of_mul_neg_right hrot_im_neg (norm_nonneg w)
  have harg_lt : w.arg < 2 * θ := by
    by_contra hnot
    have hge : 2 * θ ≤ w.arg := le_of_not_gt hnot
    have hnonneg : 0 ≤ w.arg - 2 * θ := sub_nonneg.mpr hge
    have hle_pi : w.arg - 2 * θ ≤ Real.pi := by linarith
    exact hsin_neg.not_ge (Real.sin_nonneg_of_nonneg_of_le_pi hnonneg hle_pi)
  have hk_arg_pos : 0 < (k : ℝ) * w.arg := mul_pos hk_pos harg_pos
  have hk_arg_lt_pi : (k : ℝ) * w.arg < Real.pi := by
    have hmul := mul_lt_mul_of_pos_left harg_lt hk_pos
    rw [h2θ_eq, mul_div_cancel₀ _ hk_pos.ne'] at hmul
    exact hmul
  have hwk :
      w ^ k = ((‖w‖ ^ k : ℝ) : ℂ) *
        Complex.exp ((((k : ℝ) * w.arg : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    rw [mul_pow, Complex.ofReal_pow, ← Complex.exp_nat_mul]
    congr 2
    push_cast
    ring
  have him_pos : 0 < (1 + w ^ k).im := by
    rw [Complex.add_im, Complex.one_im, zero_add, hwk, Complex.exp_mul_I,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.add_im,
      Complex.I_re, Complex.I_im, mul_zero, add_zero, zero_mul, mul_one, zero_add]
    exact mul_pos (pow_pos (norm_pos_iff.mpr hw_ne) k)
      (Real.sin_pos_of_pos_of_lt_pi hk_arg_pos hk_arg_lt_pi)
  exact Complex.mem_slitPlane_iff.mpr (.inr him_pos.ne')

/-- Along the segment `[0, 1] * gmqBranchPoint k ε`, the complexified radial polynomial
`gmqRayPolyComplex k ε u v` avoids the branch cut `(-∞, 0]` whenever `1 ≤ k`, `0 < ε`,
`v ≠ 0`, and `0 ≤ ⟪u, v⟫_ℝ`. -/
theorem gmqRayPolyComplex_mem_slitPlane_of_Icc {d k : ℕ} {ε : ℝ}
    {u v : EuclideanSpace ℝ (Fin d)} {y : ℝ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hv : v ≠ 0) (huv : 0 ≤ ⟪u, v⟫_ℝ)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    gmqRayPolyComplex k ε u v ((y : ℂ) * gmqBranchPoint k ε) ∈ Complex.slitPlane := by
  let ω : ℂ := Complex.exp (Complex.I * Real.pi / (2 * (k : ℂ)))
  let w : ℂ := ((ε : ℂ) ^ 2) * gmqRaySqComplex u v ((y : ℂ) * gmqBranchPoint k ε)
  have hpoly : gmqRayPolyComplex k ε u v ((y : ℂ) * gmqBranchPoint k ε) = 1 + w ^ k := by
    rw [gmqRayPolyComplex_def, pow_mul, ← mul_pow]
  have hεz : (ε : ℂ) * gmqBranchPoint k ε = ω := by
    rw [gmqBranchPoint_def, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hε.ne',
      Complex.ofReal_one, one_mul]
  let a : ℝ := ε * ⟪u, v⟫_ℝ
  let r : ℝ := ε * ‖v‖
  have ha : 0 ≤ a := mul_nonneg hε.le huv
  have hr : 0 < r := mul_pos hε (norm_pos_iff.mpr hv)
  have hy2 : (y : ℂ) ^ 2 = ((y ^ 2 : ℝ) : ℂ) := by push_cast; rfl
  have h2ya : (2 : ℂ) * (y : ℂ) * (a : ℂ) = ((2 * y * a : ℝ) : ℂ) := by push_cast; rfl
  have hw_eq :
      w = ((y ^ 2 : ℝ) : ℂ) * ω ^ 2 + ((2 * y * a : ℝ) : ℂ) * ω + ((r ^ 2 : ℝ) : ℂ) := by
    dsimp only [w]
    rw [gmqRaySqComplex_def]
    have h1 : (ε : ℂ) ^ 2 * ((y : ℂ) * gmqBranchPoint k ε) ^ 2 = ((y ^ 2 : ℝ) : ℂ) * ω ^ 2 := by
      rw [← hy2, ← hεz]
      ring
    have h2 :
        (ε : ℂ) ^ 2 * (2 * ((y : ℂ) * gmqBranchPoint k ε) * (⟪u, v⟫_ℝ : ℂ)) =
          ((2 * y * a : ℝ) : ℂ) * ω := by
      rw [← h2ya, ← hεz]
      dsimp only [a]
      push_cast
      ring
    have h3 : (ε : ℂ) ^ 2 * ((‖v‖ ^ 2 : ℝ) : ℂ) = ((r ^ 2 : ℝ) : ℂ) := by
      dsimp only [r]
      push_cast
      ring
    rw [mul_add, mul_add, h1, h2, h3]
  rw [hpoly]
  rcases eq_or_lt_of_le hk with rfl | hk2
  · have hω : ω = Complex.I := by
      dsimp only [ω]
      rw [Nat.cast_one, mul_one, mul_comm Complex.I _, mul_div_right_comm]
      exact Complex.exp_pi_div_two_mul_I
    have hw1 :
        w = -((y ^ 2 : ℝ) : ℂ) + ((2 * y * a : ℝ) : ℂ) * Complex.I + ((r ^ 2 : ℝ) : ℂ) := by
      rw [hw_eq, hω, Complex.I_sq]
      ring
    have hre : 0 < (1 + w ^ 1).re := by
      rw [pow_one, hw1]
      simp only [Complex.add_re, Complex.one_re, Complex.neg_re, Complex.ofReal_re,
        Complex.mul_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero]
      have hy_sq : y ^ 2 ≤ 1 := by nlinarith [hy.1, hy.2]
      have hsq_r : 0 < r ^ 2 := sq_pos_of_pos hr
      linarith
    exact Complex.mem_slitPlane_iff.mpr (.inl hre)
  · rcases eq_or_lt_of_le hy.1 with rfl | hy_pos
    · have hw0 : w = ((r ^ 2 : ℝ) : ℂ) := by
        rw [hw_eq]
        simp
      have hre : 0 < (1 + w ^ k).re := by
        rw [hw0, ← Complex.ofReal_pow]
        simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
        have hpos_pow : 0 < (r ^ 2) ^ k := pow_pos (sq_pos_of_pos hr) k
        linarith
      exact Complex.mem_slitPlane_iff.mpr (.inl hre)
    · rw [hw_eq]
      exact one_add_ray_pow_mem_slitPlane_two_le hk2 ha hr hy_pos

private lemma gmqRayPolyComplex_ofReal_mem_slitPlane {d : ℕ} (k : ℕ) (ε : ℝ)
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (v : EuclideanSpace ℝ (Fin d)) (t : ℝ) :
    gmqRayPolyComplex k ε u v (t : ℂ) ∈ Complex.slitPlane := by
  rw [gmqRayPolyComplex_ofReal k ε hu v t]
  refine Complex.mem_slitPlane_iff.mpr (.inl ?_)
  rw [Complex.ofReal_re]
  have hpow : 0 ≤ ε ^ (2 * k) := by
    rw [mul_comm 2 k, pow_mul]
    exact sq_nonneg (ε ^ k)
  linarith [mul_nonneg hpow (pow_nonneg (sq_nonneg ‖v + t • u‖) k)]

private lemma one_add_pow_ofReal_mem_slitPlane (k : ℕ) (ε t : ℝ) :
    1 + ((ε : ℂ) * (t : ℂ)) ^ (2 * k) ∈ Complex.slitPlane := by
  refine Complex.mem_slitPlane_iff.mpr (.inl ?_)
  have heq : 1 + ((ε : ℂ) * (t : ℂ)) ^ (2 * k) = ((1 + (ε * t) ^ (2 * k) : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [heq, Complex.ofReal_re]
  have hpow : 0 ≤ (ε * t) ^ (2 * k) := by
    rw [mul_comm 2 k, pow_mul]
    exact sq_nonneg ((ε * t) ^ k)
  linarith

private def raySlitBase {d m : ℕ} (k : ℕ) (ε : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d))
    (T : Finset (Fin m)) : Set ℂ :=
  {z : ℂ | ∀ j ∈ T, gmqRayPolyComplex k ε u (c - x j.castSucc) z ∈ Complex.slitPlane}

private def raySlitBase₀ {d m : ℕ} (k : ℕ) (ε : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c u : EuclideanSpace ℝ (Fin d))
    (T : Finset (Fin m)) : Set ℂ :=
  raySlitBase k ε x c u T ∩ {z : ℂ | 1 + ((ε : ℂ) * z) ^ (2 * k) ∈ Complex.slitPlane}

private lemma isPreconnected_ofReal_range :
    IsPreconnected (Complex.ofReal '' Set.univ) :=
  isPreconnected_univ.image Complex.ofReal Complex.continuous_ofReal.continuousOn

private lemma ofReal_subset_raySlitBase {d m : ℕ} (k : ℕ) (ε : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (T : Finset (Fin m)) :
    Complex.ofReal '' Set.univ ⊆ connectedComponentIn (raySlitBase k ε x c u T) 0 := by
  refine isPreconnected_ofReal_range.subset_connectedComponentIn
    ⟨0, Set.mem_univ 0, Complex.ofReal_zero⟩ ?_
  rintro _ ⟨t, _, rfl⟩ j _
  exact gmqRayPolyComplex_ofReal_mem_slitPlane k ε hu (c - x j.castSucc) t

private lemma ofReal_subset_raySlitBase₀ {d m : ℕ} (k : ℕ) (ε : ℝ)
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin d))
    {u : EuclideanSpace ℝ (Fin d)} (hu : ‖u‖ = 1) (T : Finset (Fin m)) :
    Complex.ofReal '' Set.univ ⊆ connectedComponentIn (raySlitBase₀ k ε x c u T) 0 := by
  refine isPreconnected_ofReal_range.subset_connectedComponentIn
    ⟨0, Set.mem_univ 0, Complex.ofReal_zero⟩ ?_
  rintro _ ⟨t, _, rfl⟩
  exact ⟨fun j _ ↦ gmqRayPolyComplex_ofReal_mem_slitPlane k ε hu (c - x j.castSucc) t,
    one_add_pow_ofReal_mem_slitPlane k ε t⟩

private lemma branchRay_Icc_subset_raySlitBase {d m k : ℕ} {ε : ℝ}
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {c u : EuclideanSpace ℝ (Fin d)}
    {T : Finset (Fin m)} (hk : 1 ≤ k) (hε : 0 < ε)
    (hdiff : ∀ j ∈ T, c - x j.castSucc ≠ 0)
    (hinner : ∀ j ∈ T, 0 ≤ ⟪u, c - x j.castSucc⟫_ℝ) :
    (fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε) '' Set.Icc (0 : ℝ) 1 ⊆
      connectedComponentIn (raySlitBase k ε x c u T) 0 := by
  have hcont : Continuous fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε :=
    Complex.continuous_ofReal.mul continuous_const
  have hconn :
      IsPreconnected ((fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε) '' Set.Icc (0 : ℝ) 1) :=
    (convex_Icc (0 : ℝ) 1).isPreconnected.image _ hcont.continuousOn
  refine hconn.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_le_one⟩, by simp⟩ ?_
  rintro _ ⟨y, hy, rfl⟩ j hj
  exact gmqRayPolyComplex_mem_slitPlane_of_Icc hk hε (hdiff j hj) (hinner j hj) hy

private lemma branchRay_Ico_subset_raySlitBase₀ {d m k : ℕ} {ε : ℝ}
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} {c u : EuclideanSpace ℝ (Fin d)}
    {T : Finset (Fin m)} (hk : 1 ≤ k) (hε : 0 < ε)
    (hdiff : ∀ j ∈ T, c - x j.castSucc ≠ 0)
    (hinner : ∀ j ∈ T, 0 ≤ ⟪u, c - x j.castSucc⟫_ℝ) :
    (fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε) '' Set.Ico (0 : ℝ) 1 ⊆
      connectedComponentIn (raySlitBase₀ k ε x c u T) 0 := by
  have hcont : Continuous fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε :=
    Complex.continuous_ofReal.mul continuous_const
  have hconn :
      IsPreconnected ((fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε) '' Set.Ico (0 : ℝ) 1) :=
    (convex_Ico (0 : ℝ) 1).isPreconnected.image _ hcont.continuousOn
  refine hconn.subset_connectedComponentIn ⟨0, ⟨le_rfl, zero_lt_one⟩, by simp⟩ ?_
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨fun j hj ↦ gmqRayPolyComplex_mem_slitPlane_of_Icc hk hε (hdiff j hj) (hinner j hj)
    ⟨hy.1, hy.2.le⟩, ?_⟩
  dsimp only [Set.mem_ofPred_eq]
  rw [gmqBranchPoint_ray_pow hk hε y]
  refine Complex.mem_slitPlane_iff.mpr (.inl ?_)
  rw [Complex.ofReal_re]
  exact sub_pos.mpr (pow_lt_one₀ hy.1 hy.2 (by omega))

private lemma Ioo_zero_one_mem_nhdsLT : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[<] (1 : ℝ) :=
  Filter.inter_mem (mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)) self_mem_nhdsWithin

private lemma ne_nat_add_of_pos_of_ne_nat {β : ℝ} (hβ_pos : 0 < β)
    (hβ_notNat : ∀ n : ℕ, β ≠ (n : ℝ)) (s ν : ℕ) : (s : ℝ) + β ≠ (ν : ℝ) := by
  intro heq
  have hnat : s < ν := (Nat.cast_lt (α := ℝ)).mp (by linarith)
  have hβ : β = ((ν - s : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnat.le]
    linarith
  exact hβ_notNat (ν - s) hβ

/-! ### Nonvanishing of `gmqFunA` and `det (gmqAugMatrix)` -/

/-- Whenever `1 ≤ k`, `0 < ε`, `β ∉ ℕ`, `1 ≤ m`, `x` is injective, and
`(gmqMatrix k ε β x).det ≠ 0`, the linear-coefficient function
`Papers.arxiv_2404_10117.gmqFunA k ε β x` does not vanish identically on
`EuclideanSpace ℝ (Fin d)`. -/
theorem gmqFunA_exists_ne_zero {d m k : ℕ} {ε β : ℝ}
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hk : 1 ≤ k) (hε : 0 < ε) (hβ_notNat : ∀ n : ℕ, β ≠ (n : ℝ))
    (hm : 1 ≤ m) (hx_inj : Function.Injective x) (hdet : (gmqMatrix k ε β x).det ≠ 0) :
    ∃ z : EuclideanSpace ℝ (Fin d), gmqFunA k ε β x z ≠ 0 := by
  classical
  let S : Finset (Fin m) := Finset.univ.filter fun j ↦ gmqCoeffA k ε β x j ≠ 0
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hcoeff : gmqCoeffA k ε β x = 0 := by
      ext j
      by_contra hj
      have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
      rw [hS_empty] at hj_mem
      exact Finset.notMem_empty j hj_mem
    exact gmqCoeffA_ne_zero_of_det_ne_zero hm ε β x hdet hcoeff
  obtain ⟨j₀, hj₀S, hj₀_max⟩ := S.exists_max_image (fun j : Fin m ↦ ‖x j.castSucc‖ ^ 2) hS_ne
  have hj₀_coeff : gmqCoeffA k ε β x j₀ ≠ 0 := (Finset.mem_filter.mp hj₀S).2
  by_cases hcard : S.card ≤ 1
  · refine ⟨0, ?_⟩
    have hS_sub : S = {j₀} := Finset.card_le_one.mp hcard |> fun hsub ↦
      Finset.eq_singleton_iff_unique_mem.mpr ⟨hj₀S, fun j hj ↦ hsub j hj j₀ hj₀S⟩
    have hother : ∀ j : Fin m, j ≠ j₀ → gmqCoeffA k ε β x j = 0 := fun j hj ↦ by
      by_contra hc
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hc⟩
      rw [hS_sub, Finset.mem_singleton] at hjS
      exact hj hjS
    rw [gmqFunA_def, Finset.sum_eq_single j₀
      (fun j _ hj ↦ by rw [hother j hj, zero_mul]) (fun hj ↦ False.elim (hj (Finset.mem_univ j₀)))]
    exact mul_ne_zero hj₀_coeff (gmqKernel_pos k ε β 0 (x j₀.castSucc)).ne'
  · push Not at hcard
    obtain ⟨j₁, hj₁S, j₂, hj₂S, hj₁₂⟩ := Finset.one_lt_card.mp hcard
    have hex : ∃ j₁ ∈ S, j₁ ≠ j₀ := by
      by_cases h1 : j₁ = j₀
      · subst h1; exact ⟨j₂, hj₂S, hj₁₂.symm⟩
      · exact ⟨j₁, hj₁S, h1⟩
    obtain ⟨j₁, hj₁S, hj₁_ne⟩ := hex
    let c : EuclideanSpace ℝ (Fin d) := x j₀.castSucc
    have hc_ne : c ≠ 0 :=
      ne_zero_of_norm_sq_le (hx_inj.ne (Fin.castSucc_inj.ne.mpr hj₁_ne)) (hj₀_max j₁ hj₁S)
    let u : EuclideanSpace ℝ (Fin d) := ‖c‖⁻¹ • c
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hc_ne
    have hdiff_ne : ∀ j ∈ S.erase j₀, c - x j.castSucc ≠ 0 := fun j hj ↦
      sub_ne_zero.mpr (hx_inj.ne (Fin.castSucc_inj.ne.mpr (Finset.ne_of_mem_erase hj).symm))
    have hdiff_inner : ∀ j ∈ S.erase j₀, 0 ≤ ⟪u, c - x j.castSucc⟫_ℝ := fun j hj ↦ by
      have hjS : j ∈ S := Finset.mem_of_mem_erase hj
      have hne : c ≠ x j.castSucc :=
        hx_inj.ne (Fin.castSucc_inj.ne.mpr (Finset.ne_of_mem_erase hj).symm)
      have hpos_c := inner_sub_pos_of_norm_sq_le hne (hj₀_max j hjS)
      rw [inner_smul_left, RCLike.conj_to_real]
      exact (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hc_ne)) hpos_c).le
    by_contra hzero
    push Not at hzero
    let U : Set ℂ := connectedComponentIn (raySlitBase k ε x c u (S.erase j₀)) 0
    let U₀ : Set ℂ := connectedComponentIn (raySlitBase₀ k ε x c u (S.erase j₀)) 0
    have hU₀_conn : IsPreconnected U₀ := isPreconnected_connectedComponentIn
    have h0_U₀ : (0 : ℂ) ∈ U₀ := by
      simpa using ofReal_subset_raySlitBase₀ k ε x c hu (S.erase j₀) ⟨0, Set.mem_univ 0, rfl⟩
    have hIcc_U : (fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε) '' Set.Icc (0 : ℝ) 1 ⊆ U :=
      branchRay_Icc_subset_raySlitBase hk hε hdiff_ne hdiff_inner
    have hIco_U₀ : (fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε) '' Set.Ico (0 : ℝ) 1 ⊆ U₀ :=
      branchRay_Ico_subset_raySlitBase₀ hk hε hdiff_ne hdiff_inner
    let g : ℂ → ℂ := fun z ↦
      ∑ j ∈ S.erase j₀,
        (gmqCoeffA k ε β x j : ℂ) * gmqRayKernelComplex k ε β u (c - x j.castSucc) z
    let F : ℂ → ℂ := fun z ↦
      (gmqCoeffA k ε β x j₀ : ℂ) * (1 + ((ε : ℂ) * z) ^ (2 * k)) ^ (β : ℂ) + g z
    have hg_an : AnalyticOnNhd ℂ g U := fun z hz ↦ by
      have hzS : z ∈ raySlitBase k ε x c u (S.erase j₀) := connectedComponentIn_subset _ _ hz
      refine Finset.analyticAt_fun_sum (S.erase j₀) fun j hj ↦ ?_
      exact analyticAt_const.mul (gmqRayKernelComplex_analyticAt k ε β (hzS j hj))
    have hF_an : AnalyticOnNhd ℂ F U₀ := fun z hz ↦ by
      have hzS : z ∈ raySlitBase₀ k ε x c u (S.erase j₀) := connectedComponentIn_subset _ _ hz
      have hlead : AnalyticAt ℂ (fun w : ℂ ↦
          (gmqCoeffA k ε β x j₀ : ℂ) * (1 + ((ε : ℂ) * w) ^ (2 * k)) ^ (β : ℂ)) z :=
        analyticAt_const.mul
          ((analyticAt_const.add ((analyticAt_const.mul analyticAt_id).pow (2 * k))).cpow
            analyticAt_const hzS.2)
      have hzU : z ∈ U := connectedComponentIn_mono 0 Set.inter_subset_left hz
      exact hlead.add (hg_an z hzU)
    have hF_real : ∀ t : ℝ, F (t : ℂ) = 0 := fun t ↦ by
      have hj₀_term :
          (1 + ((ε : ℂ) * (t : ℂ)) ^ (2 * k)) ^ (β : ℂ) =
            ((gmqKernel k ε β (c + t • u) (x j₀.castSucc) : ℝ) : ℂ) := by
        rw [← gmqRayKernelComplex_zero_sub k ε β u c (t : ℂ)]
        exact gmqRayKernelComplex_ofReal k ε β hu c (x j₀.castSucc) t
      have hsum_F : F (t : ℂ) = ((gmqFunA k ε β x (c + t • u) : ℝ) : ℂ) := by
        dsimp only [F, g]
        rw [hj₀_term, gmqFunA_def, Complex.ofReal_sum]
        have hfilter :
            ∑ j : Fin m,
              ((gmqCoeffA k ε β x j * gmqKernel k ε β (c + t • u) (x j.castSucc) : ℝ) : ℂ) =
            ∑ j ∈ S,
              ((gmqCoeffA k ε β x j * gmqKernel k ε β (c + t • u) (x j.castSucc) : ℝ) : ℂ) := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj_not ↦ ?_
          have hc0 : gmqCoeffA k ε β x j = 0 := by
            by_contra hne
            exact hj_not (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩)
          simp [hc0]
        rw [hfilter, ← Finset.add_sum_erase S _ hj₀S]
        simp only [Complex.ofReal_mul]
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [gmqRayKernelComplex_ofReal k ε β hu]
      rw [hsum_F, hzero (c + t • u), Complex.ofReal_zero]
    have hF_zero : Set.EqOn F 0 U₀ :=
      eqOn_zero_of_preconnected_of_ofReal_zero hF_an hU₀_conn h0_U₀ hF_real
    have hbp_U : gmqBranchPoint k ε ∈ U := hIcc_U ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have hg_bp : AnalyticAt ℂ g (gmqBranchPoint k ε) := hg_an _ hbp_U
    have hray : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ),
        (gmqCoeffA k ε β x j₀ : ℂ) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) +
          g ((y : ℂ) * gmqBranchPoint k ε) = 0 := by
      filter_upwards [Ioo_zero_one_mem_nhdsLT] with y hy
      have hy_U₀ : (y : ℂ) * gmqBranchPoint k ε ∈ U₀ := hIco_U₀ ⟨y, ⟨hy.1.le, hy.2⟩, rfl⟩
      have hFy := hF_zero hy_U₀
      dsimp only [F, Pi.zero_apply] at hFy
      rwa [gmqBranchPoint_ray_pow hk hε y] at hFy
    exact false_of_analytic_linear_gmqBranchPoint_ray hk hε hβ_notNat
      (Complex.ofReal_ne_zero.mpr hj₀_coeff) hg_bp hray

private lemma false_of_analytic_ray_quadratic {k : ℕ} {ε β : ℝ}
    (hk : 1 ≤ k) (hε : 0 < ε) (hβ_pos : 0 < β) (hβ_notNat : ∀ n : ℕ, β ≠ (n : ℝ))
    {a_ℂ b_ℂ : ℂ → ℂ} (ha_bp : AnalyticAt ℂ a_ℂ (gmqBranchPoint k ε))
    (hb_bp : AnalyticAt ℂ b_ℂ (gmqBranchPoint k ε))
    (ha_ord : analyticOrderAt a_ℂ (gmqBranchPoint k ε) ≠ ⊤) (d₀ : ℂ)
    (hray_D : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ),
      -d₀ * (((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)) ^ 2 +
        a_ℂ ((y : ℂ) * gmqBranchPoint k ε) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) +
        b_ℂ ((y : ℂ) * gmqBranchPoint k ε) = 0) :
    False := by
  by_cases hd₀ : d₀ = 0
  · have hray_lin : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ),
        a_ℂ ((y : ℂ) * gmqBranchPoint k ε) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) +
          b_ℂ ((y : ℂ) * gmqBranchPoint k ε) = 0 := by
      filter_upwards [hray_D] with y hy
      simpa [hd₀] using hy
    obtain ⟨s, hs⟩ := ENat.ne_top_iff_exists.mp ha_ord
    obtain ⟨cₐ, hcₐ, ha_lim⟩ :=
      tendsto_analyticAt_div_one_sub_pow ha_bp (gmqBranchPoint_ne_zero k hε) hs.symm
    let T₁ : ℝ → ℂ :=
      fun y ↦ a_ℂ ((y : ℂ) * gmqBranchPoint k ε) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)
    have hT₁_lim : Filter.Tendsto
        (fun y : ℝ ↦ T₁ y / (((1 - y : ℝ) ^ ((s : ℝ) + β) : ℝ) : ℂ))
        (𝓝[<] (1 : ℝ)) (𝓝 (cₐ * (((2 * (k : ℝ)) ^ β : ℝ) : ℂ))) := by
      have hev :
          (fun y : ℝ ↦ T₁ y / (((1 - y : ℝ) ^ ((s : ℝ) + β) : ℝ) : ℂ)) =ᶠ[𝓝[<] (1 : ℝ)]
            fun y : ℝ ↦
              (a_ℂ ((y : ℂ) * gmqBranchPoint k ε) / (((1 - y : ℝ) ^ s : ℝ) : ℂ)) *
                ((((1 - y ^ (2 * k) : ℝ) ^ β : ℝ) : ℂ) / (((1 - y : ℝ) ^ β : ℝ) : ℂ)) := by
        filter_upwards [Ioo_zero_one_mem_nhdsLT] with y hy
        have h1y : 0 < 1 - y := sub_pos.mpr hy.2
        have h1yk : 0 < 1 - y ^ (2 * k) := sub_pos.mpr (pow_lt_one₀ hy.1.le hy.2 (by omega))
        dsimp only [T₁]
        rw [← Complex.ofReal_cpow h1yk.le β, Real.rpow_add h1y, Real.rpow_natCast,
          Complex.ofReal_mul, div_mul_div_comm]
      exact (ha_lim.mul (tendsto_one_sub_pow_cpow_div hk β)).congr' hev.symm
    have hc₁ : cₐ * (((2 * (k : ℝ)) ^ β : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero hcₐ (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos (by positivity) β).ne')
    by_cases hb_top : analyticOrderAt b_ℂ (gmqBranchPoint k ε) = ⊤
    · have hb_zero : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ), b_ℂ ((y : ℂ) * gmqBranchPoint k ε) = 0 := by
        have hcont : Filter.Tendsto (fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε)
            (𝓝[<] (1 : ℝ)) (𝓝 (gmqBranchPoint k ε)) := by
          have hc : Continuous fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε :=
            Complex.continuous_ofReal.mul continuous_const
          simpa using (hc.tendsto (1 : ℝ)).mono_left nhdsWithin_le_nhds
        exact hcont.eventually (analyticOrderAt_eq_top.mp hb_top)
      have hT₁_zero : Filter.Tendsto
          (fun y : ℝ ↦ T₁ y / (((1 - y : ℝ) ^ ((s : ℝ) + β) : ℝ) : ℂ))
          (𝓝[<] (1 : ℝ)) (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hray_lin, hb_zero] with y hy hby
        have hT : T₁ y = 0 := by simpa [T₁, hby] using hy
        rw [hT, zero_div]
      exact hc₁ (tendsto_nhds_unique hT₁_lim hT₁_zero)
    · obtain ⟨ν, hν⟩ := ENat.ne_top_iff_exists.mp hb_top
      obtain ⟨cb, hcb, hb_lim⟩ :=
        tendsto_analyticAt_div_one_sub_pow hb_bp (gmqBranchPoint_ne_zero k hε) hν.symm
      have hb_rpow_lim : Filter.Tendsto
          (fun y : ℝ ↦
            b_ℂ ((y : ℂ) * gmqBranchPoint k ε) / (((1 - y : ℝ) ^ (ν : ℝ) : ℝ) : ℂ))
          (𝓝[<] (1 : ℝ)) (𝓝 cb) := by
        simpa only [Real.rpow_natCast] using hb_lim
      exact false_of_two_terms_rpow_asymp hray_lin hT₁_lim hb_rpow_lim hc₁ hcb
        (ne_nat_add_of_pos_of_ne_nat hβ_pos hβ_notNat s ν)
  · refine false_of_analytic_gmqBranchPoint_ray_sq hk hε hβ_pos hβ_notNat hd₀ ha_bp hb_bp
      ha_ord ?_
    filter_upwards [hray_D] with y hy
    linear_combination -hy

/-- For `1 ≤ d`, `1 ≤ k`, `0 < ε`, `0 < β` with `β ∉ ℕ`, any nonempty open set
`Ω ⊆ EuclideanSpace ℝ (Fin d)`, and injective `x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)`
with `(gmqMatrix k ε β x).det ≠ 0`, the augmented GMQ determinant `(gmqAugMatrix k ε β x z).det`
does not vanish identically on `Ω`. -/
theorem gmqAugMatrix_det_not_identically_zero {d m k : ℕ} {ε β : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hε : 0 < ε) (hβ_pos : 0 < β)
    (hβ_notNat : ∀ n : ℕ, β ≠ (n : ℝ)) (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hx_inj : Function.Injective x) (hdet : (gmqMatrix k ε β x).det ≠ 0) :
    ∃ z ∈ Ω, (gmqAugMatrix k ε β x z).det ≠ 0 := by
  by_contra hΩ_zero
  push Not at hΩ_zero
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · let e₀ : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
    let z₀ : EuclideanSpace ℝ (Fin d) := x 0 + e₀
    have he₀_ne : e₀ ≠ 0 := by
      intro h0
      have h0' : e₀ ⟨0, hd⟩ = 0 := by simp [h0]
      simp [e₀] at h0'
    let x₂ : Fin 2 → EuclideanSpace ℝ (Fin d) :=
      Fin.snoc (α := fun _ ↦ EuclideanSpace ℝ (Fin d)) x z₀
    have hxy : x₂ 0 ≠ x₂ 1 := by
      have h0 : x₂ 0 = x 0 := by simp [x₂]
      have h1 : x₂ 1 = z₀ := by
        dsimp only [x₂]
        rw [show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
      rw [h0, h1]
      intro heq
      exact he₀_ne (by simpa [z₀] using heq.symm)
    have hlt : (gmqAugMatrix k ε β x z₀).det < 0 := by
      rw [gmqAugMatrix_def]
      exact det_gmqMatrix_two_lt_zero hk hε hβ_pos hxy
    have hzero_all := eq_zero_of_analyticOnNhd_univ_of_open
      (det_gmqAugMatrix_analyticOnNhd k ε β x) hΩ_open hΩ_ne hΩ_zero z₀
    exact hlt.ne hzero_all
  · obtain ⟨e, _, hx'_inner⟩ := exists_extreme_perm hm hx_inj
    let x' : Fin (m + 1) → EuclideanSpace ℝ (Fin d) := x ∘ e
    have hx'_inj : Function.Injective x' := hx_inj.comp e.injective
    have hdet' : (gmqMatrix k ε β x').det ≠ 0 := by rwa [det_gmqMatrix_reindex]
    have hΩ_zero' : ∀ z ∈ Ω, (gmqAugMatrix k ε β x' z).det = 0 := fun z hz ↦ by
      rw [det_gmqAugMatrix_reindex]
      exact hΩ_zero z hz
    have hall_zero : ∀ z : EuclideanSpace ℝ (Fin d), (gmqAugMatrix k ε β x' z).det = 0 :=
      eq_zero_of_analyticOnNhd_univ_of_open
        (det_gmqAugMatrix_analyticOnNhd k ε β x') hΩ_open hΩ_ne hΩ_zero'
    obtain ⟨z₁, hz₁⟩ := gmqFunA_exists_ne_zero hk hε hβ_notNat hm hx'_inj hdet'
    let c : EuclideanSpace ℝ (Fin d) := x' (Fin.last m)
    let gFunA : EuclideanSpace ℝ (Fin d) → ℝ := fun v ↦ gmqFunA k ε β x' (c + v)
    have hgFunA_an : AnalyticOnNhd ℝ gFunA Set.univ := fun v _ ↦
      (gmqFunA_analyticOnNhd k ε β x' (c + v) (Set.mem_univ _)).comp
        (analyticAt_const.add analyticAt_id)
    let 𝒰 : Set (EuclideanSpace ℝ (Fin d)) :=
      {v | ∀ j : Fin m, 0 < ⟪v, c - x' j.castSucc⟫_ℝ}
    have h𝒰_open : IsOpen 𝒰 := by
      have heq : 𝒰 = ⋂ j : Fin m, (fun v ↦ ⟪v, c - x' j.castSucc⟫_ℝ) ⁻¹' Set.Ioi 0 := by
        ext v
        simp [𝒰]
      rw [heq]
      exact isOpen_iInter_of_finite fun j ↦
        isOpen_Ioi.preimage (continuous_id.inner continuous_const)
    have hv₁_ex : ∃ v₁ ∈ 𝒰, gFunA v₁ ≠ 0 := by
      by_contra hno
      push Not at hno
      have hg0 := eq_zero_of_analyticOnNhd_univ_of_open hgFunA_an h𝒰_open ⟨c, hx'_inner⟩ hno
        (z₁ - c)
      dsimp only [gFunA] at hg0
      rw [add_sub_cancel] at hg0
      exact hz₁ hg0
    obtain ⟨v₁, hv₁_mem, hv₁_ne⟩ := hv₁_ex
    have hv₁_nonzero : v₁ ≠ 0 := by
      intro hv0
      have hj0 : 0 < ⟪(0 : EuclideanSpace ℝ (Fin d)), c - x' (⟨0, hm⟩ : Fin m).castSucc⟫_ℝ := by
        simpa [hv0] using hv₁_mem ⟨0, hm⟩
      simp at hj0
    let t₁ : ℝ := ‖v₁‖
    let u : EuclideanSpace ℝ (Fin d) := ‖v₁‖⁻¹ • v₁
    have hu : ‖u‖ = 1 := norm_smul_inv_norm hv₁_nonzero
    have htu : t₁ • u = v₁ := smul_inv_smul₀ (norm_pos_iff.mpr hv₁_nonzero).ne' v₁
    have ha_t₁ : gmqFunA k ε β x' (c + t₁ • u) ≠ 0 := by simpa [gFunA, htu] using hv₁_ne
    have hdiff_ne : ∀ j ∈ (Finset.univ : Finset (Fin m)), c - x' j.castSucc ≠ 0 := fun j _ ↦
      sub_ne_zero.mpr (hx'_inj.ne (Fin.castSucc_lt_last j).ne')
    have hdiff_inner : ∀ j ∈ (Finset.univ : Finset (Fin m)), 0 ≤ ⟪u, c - x' j.castSucc⟫_ℝ :=
      fun j _ ↦ by
        rw [inner_smul_left, RCLike.conj_to_real]
        exact (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hv₁_nonzero)) (hv₁_mem j)).le
    let U : Set ℂ := connectedComponentIn (raySlitBase k ε x' c u Finset.univ) 0
    let U₀ : Set ℂ := connectedComponentIn (raySlitBase₀ k ε x' c u Finset.univ) 0
    have hU_conn : IsPreconnected U := isPreconnected_connectedComponentIn
    have hU₀_conn : IsPreconnected U₀ := isPreconnected_connectedComponentIn
    have hreal_U : Complex.ofReal '' Set.univ ⊆ U :=
      ofReal_subset_raySlitBase k ε x' c hu Finset.univ
    have hreal_U₀ : Complex.ofReal '' Set.univ ⊆ U₀ :=
      ofReal_subset_raySlitBase₀ k ε x' c hu Finset.univ
    have h0_U₀ : (0 : ℂ) ∈ U₀ := by simpa using hreal_U₀ ⟨0, Set.mem_univ 0, rfl⟩
    have hIcc_U : (fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε) '' Set.Icc (0 : ℝ) 1 ⊆ U :=
      branchRay_Icc_subset_raySlitBase hk hε hdiff_ne hdiff_inner
    have hIco_U₀ : (fun y : ℝ ↦ (y : ℂ) * gmqBranchPoint k ε) '' Set.Ico (0 : ℝ) 1 ⊆ U₀ :=
      branchRay_Ico_subset_raySlitBase₀ hk hε hdiff_ne hdiff_inner
    let a_ℂ : ℂ → ℂ := gmqRayFunAComplex k ε β x' c u
    let b_ℂ : ℂ → ℂ := gmqRayFunBComplex k ε β x' c u
    let D_ℂ : ℂ → ℂ := gmqRayDetComplex k ε β x' c u
    have ha_an : AnalyticOnNhd ℂ a_ℂ U := fun z hz ↦
      gmqRayFunAComplex_analyticAt k ε β x' c u
        (fun j ↦ connectedComponentIn_subset _ _ hz j (Finset.mem_univ j))
    have hb_an : AnalyticOnNhd ℂ b_ℂ U := fun z hz ↦
      gmqRayFunBComplex_analyticAt k ε β x' c u
        (fun j ↦ connectedComponentIn_subset _ _ hz j (Finset.mem_univ j))
    have hD_an : AnalyticOnNhd ℂ D_ℂ U₀ := fun z hz ↦ by
      have hzS : z ∈ raySlitBase₀ k ε x' c u Finset.univ := connectedComponentIn_subset _ _ hz
      have hlast : gmqRayPolyComplex k ε u (c - x' (Fin.last m)) z ∈ Complex.slitPlane := by
        change gmqRayPolyComplex k ε u (c - c) z ∈ Complex.slitPlane
        rw [gmqRayPolyComplex_zero_sub]
        exact hzS.2
      exact gmqRayDetComplex_analyticAt k ε β x' c u
        (fun j ↦ hzS.1 j (Finset.mem_univ j)) hlast
    have hbp_U : gmqBranchPoint k ε ∈ U := hIcc_U ⟨1, ⟨zero_le_one, le_rfl⟩, by simp⟩
    have ha_bp : AnalyticAt ℂ a_ℂ (gmqBranchPoint k ε) := ha_an _ hbp_U
    have hb_bp : AnalyticAt ℂ b_ℂ (gmqBranchPoint k ε) := hb_an _ hbp_U
    have ha_ord : analyticOrderAt a_ℂ (gmqBranchPoint k ε) ≠ ⊤ := by
      intro htop
      have hev : a_ℂ =ᶠ[𝓝 (gmqBranchPoint k ε)] 0 := analyticOrderAt_eq_top.mp htop
      have ht₁_U : (t₁ : ℂ) ∈ U := hreal_U ⟨t₁, Set.mem_univ t₁, rfl⟩
      have ha0 : a_ℂ (t₁ : ℂ) = 0 :=
        ha_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero hU_conn hbp_U hev ht₁_U
      have ha_real : a_ℂ (t₁ : ℂ) = ((gmqFunA k ε β x' (c + t₁ • u) : ℝ) : ℂ) :=
        gmqRayFunAComplex_ofReal k ε β x' c hu t₁
      rw [ha_real] at ha0
      exact ha_t₁ (Complex.ofReal_eq_zero.mp ha0)
    have hD_real : ∀ t : ℝ, D_ℂ (t : ℂ) = 0 := fun t ↦ by
      dsimp only [D_ℂ]
      rw [gmqRayDetComplex_ofReal hk ε β x' c hu t, hall_zero, Complex.ofReal_zero]
    have hD_zero : Set.EqOn D_ℂ 0 U₀ :=
      eqOn_zero_of_preconnected_of_ofReal_zero hD_an hU₀_conn h0_U₀ hD_real
    let d₀ : ℂ := ((gmqMatrix k ε β (Fin.init x')).det : ℂ)
    have hray_D : ∀ᶠ y : ℝ in 𝓝[<] (1 : ℝ),
        -d₀ * (((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ)) ^ 2 +
          a_ℂ ((y : ℂ) * gmqBranchPoint k ε) * ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) +
          b_ℂ ((y : ℂ) * gmqBranchPoint k ε) = 0 := by
      filter_upwards [Ioo_zero_one_mem_nhdsLT] with y hy
      have hy_U₀ : (y : ℂ) * gmqBranchPoint k ε ∈ U₀ := hIco_U₀ ⟨y, ⟨hy.1.le, hy.2⟩, rfl⟩
      have hDy := hD_zero hy_U₀
      dsimp only [D_ℂ, Pi.zero_apply] at hDy
      rw [gmqRayDetComplex_def] at hDy
      have hlast_val :
          gmqRayKernelComplex k ε β u (c - x' (Fin.last m)) ((y : ℂ) * gmqBranchPoint k ε) =
            ((1 - y ^ (2 * k) : ℝ) : ℂ) ^ (β : ℂ) := by
        change gmqRayKernelComplex k ε β u (c - c) ((y : ℂ) * gmqBranchPoint k ε) = _
        rw [gmqRayKernelComplex_zero_sub, gmqBranchPoint_ray_pow hk hε y]
      simpa [d₀, a_ℂ, b_ℂ, hlast_val] using hDy
    exact false_of_analytic_ray_quadratic hk hε hβ_pos hβ_notNat ha_bp hb_bp ha_ord d₀ hray_D

/-- Whenever `1 ≤ d`, `1 ≤ k`, `0 < ε`, `0 < β` with `β ∉ ℕ`, `Ω ⊆ EuclideanSpace ℝ (Fin d)` is
open and preconnected, and `x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)` is injective with
`(gmqMatrix k ε β x).det ≠ 0`, the singular locus `{z ∈ Ω | (gmqAugMatrix k ε β x z).det = 0}`
has Lebesgue measure zero. -/
theorem volume_setOf_gmqAugMatrix_det_eq_zero {d m k : ℕ} {ε β : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)}
    (hd : 1 ≤ d) (hk : 1 ≤ k) (hε : 0 < ε) (hβ_pos : 0 < β)
    (hβ_notNat : ∀ n : ℕ, β ≠ (n : ℝ)) (hΩ_open : IsOpen Ω) (hΩ_conn : IsPreconnected Ω)
    (hx_inj : Function.Injective x) (hdet : (gmqMatrix k ε β x).det ≠ 0) :
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin d)))
      {z ∈ Ω | (gmqAugMatrix k ε β x z).det = 0} = 0 := by
  rcases Ω.eq_empty_or_nonempty with rfl | hΩ_ne
  · simp
  · exact ((det_gmqAugMatrix_analyticOnNhd k ε β x).mono (Set.subset_univ Ω)).measure_setOf_eq_zero
      hΩ_conn (gmqAugMatrix_det_not_identically_zero hd hk hε hβ_pos hβ_notNat hΩ_open hΩ_ne
        hx_inj hdet)

end Papers.arxiv_2404_10117
