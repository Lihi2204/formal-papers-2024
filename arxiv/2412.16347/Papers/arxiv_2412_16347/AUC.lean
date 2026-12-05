module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Riccardo Morandin, Dorothea Hinsen,
   "Dissipative energy functionals of passive linear time-varying systems", arXiv:2412.16347,
   https://arxiv.org/abs/2412.16347. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.BoundedVariation
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.DerivIntegrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Topology.EMetricSpace.VariationOnFromTo
public import TauCeti.Analysis.SpecialFunctions.CantorFunction
public import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Papers.arxiv_2412_16347.Defs

/-!
# Bounded Variation, Lebesgue Splitting, and Real AUC Functions

This module formalizes Section 2.2 and the scalar part of Section 2.3 of Riccardo Morandin and
Dorothea Hinsen, *Dissipative energy functionals of passive linear time-varying systems*
(`arXiv:2412.16347`), using only standard Lean axioms:

* Entrywise characterization of bounded variation for complex matrix functions
  (`boundedVariationOn_matrix_iff_entries`),
* The embeddings `W^{1,1} ⊆ BV ⊆ L^∞` (`W11_subset_BV`, `BV_subset_Linfty`),
* Differentiability a.e., `L¹`-integrability of the derivative, and unique Lebesgue splitting
  `f = f_a + f_s` for real-valued, matrix-valued, and Hermitian-matrix-valued BV functions
  (`bv_lebesgue_splitting_real`, `bv_lebesgue_splitting_real_unique`,
  `bv_lebesgue_splitting_matrix`, `bv_lebesgue_splitting_hermitian`),
* Full four-way equivalence of Definition 2.2 for real-valued absolutely upper semicontinuous
  functions (`realAUC_tfae`),
* The scalar Cantor and reverse Cantor examples from Example 2.6
  (`cantor_mem_BV_not_AUC`, `reverseCantor_mem_AUC_not_W11`).
-/

public section

noncomputable section

namespace Papers.arxiv_2412_16347

open Filter Matrix MeasureTheory Set Topology intervalIntegral
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder ENNReal

/-! ### Entrywise norms and bounded variation for complex matrices (§2.2) -/

/-- Spectral norm of a rank-one basis matrix `Matrix.single i j 1` is at most `1`. -/
private theorem l2_opNorm_single_one_le {m n : ℕ} (i : Fin m) (j : Fin n) :
    ‖(Matrix.single i j (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ)‖ ≤ 1 := by
  have hsq :
      ‖(Matrix.single i j (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ)‖ *
        ‖(Matrix.single i j (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ)‖ ≤ 1 := by
    rw [← Matrix.l2_opNorm_conjTranspose_mul_self]
    have hmul :
        (Matrix.single i j (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ)ᴴ *
          Matrix.single i j (1 : ℂ) = Matrix.diagonal (Pi.single j (1 : ℂ)) := by
      ext a b
      rw [Matrix.mul_apply, Matrix.diagonal_apply]
      rw [Finset.sum_eq_single i]
      · simp only [Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply, Pi.single_apply]
        by_cases ha : j = a <;> by_cases hb : j = b
        · subst ha; subst hb; simp
        · subst ha; simp [hb]
        · subst hb; simp [ha, Ne.symm ha]
        · simp [ha, hb, Ne.symm ha]
      · intro k _ hki
        simp [Matrix.conjTranspose_apply, Matrix.single, Ne.symm hki]
      · intro hi; exact (hi (Finset.mem_univ i)).elim
    rw [hmul, Matrix.l2_opNorm_diagonal, pi_norm_le_iff_of_nonneg zero_le_one]
    intro k
    by_cases hk : k = j <;> simp [hk]
  nlinarith [norm_nonneg (Matrix.single i j (1 : ℂ) : Matrix (Fin m) (Fin n) ℂ)]

/-- Decomposition of a matrix as a finite sum of scalar multiples of standard basis matrices. -/
private theorem matrix_eq_sum_single {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    A = ∑ i : Fin m, ∑ j : Fin n, A i j • Matrix.single i j (1 : ℂ) := by
  ext a b
  rw [Matrix.sum_apply, Finset.sum_eq_single a]
  · rw [Matrix.sum_apply, Finset.sum_eq_single b]
    · simp [Matrix.single]
    · intro j _ hjb; simp [Matrix.single, hjb]
    · intro hb; exact (hb (Finset.mem_univ b)).elim
  · intro i _ hia
    rw [Matrix.sum_apply]
    exact Finset.sum_eq_zero fun j _ => by simp [Matrix.single, hia]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- The spectral norm of a complex matrix is bounded above by the `ℓ¹` sum of entry moduli. -/
theorem l2_opNorm_le_sum_norm_apply {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ ≤ ∑ i : Fin m, ∑ j : Fin n, ‖A i j‖ := by
  conv_lhs => rw [matrix_eq_sum_single A]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_smul]
  exact mul_le_of_le_one_right (norm_nonneg _) (l2_opNorm_single_one_le i j)

/-- Entrywise characterization of bounded variation for complex-valued functions:
`f : ℝ → ℂ` has bounded variation on `s` iff its real and imaginary parts do. -/
theorem boundedVariationOn_complex_iff {f : ℝ → ℂ} {s : Set ℝ} :
    BoundedVariationOn f s ↔
      BoundedVariationOn (fun t => (f t).re) s ∧ BoundedVariationOn (fun t => (f t).im) s := by
  constructor
  · intro hf
    have hre : LipschitzWith 1 (fun z : ℂ => z.re) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_re_le_norm (x - y)
    have him : LipschitzWith 1 (fun z : ℂ => z.im) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        simpa [Real.dist_eq, Complex.dist_eq] using Complex.abs_im_le_norm (x - y)
    exact ⟨hre.comp_boundedVariationOn hf, him.comp_boundedVariationOn hf⟩
  · rintro ⟨hre, him⟩
    change eVariationOn f s ≠ ⊤
    have hle : eVariationOn f s ≤
        eVariationOn (fun t => (f t).re) s + eVariationOn (fun t => (f t).im) s := by
      refine iSup_le fun ⟨n, u, hu, hus⟩ => ?_
      have hterm : ∀ k ∈ Finset.range n,
          edist (f (u (k + 1))) (f (u k)) ≤
            edist (f (u (k + 1))).re (f (u k)).re + edist (f (u (k + 1))).im (f (u k)).im := by
        intro k _
        rw [edist_dist, edist_dist, edist_dist, ← ENNReal.ofReal_add dist_nonneg dist_nonneg]
        apply ENNReal.ofReal_le_ofReal
        rw [Complex.dist_eq, Real.dist_eq, Real.dist_eq]
        simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im
          (f (u (k + 1)) - f (u k))
      calc
        ∑ k ∈ Finset.range n, edist (f (u (k + 1))) (f (u k))
          ≤ ∑ k ∈ Finset.range n,
              (edist (f (u (k + 1))).re (f (u k)).re +
                edist (f (u (k + 1))).im (f (u k)).im) :=
            Finset.sum_le_sum hterm
        _ = (∑ k ∈ Finset.range n, edist (f (u (k + 1))).re (f (u k)).re) +
              ∑ k ∈ Finset.range n, edist (f (u (k + 1))).im (f (u k)).im :=
            Finset.sum_add_distrib
        _ ≤ eVariationOn (fun t => (f t).re) s + eVariationOn (fun t => (f t).im) s :=
            add_le_add (eVariationOn.sum_le (f := fun t => (f t).re) hu hus)
              (eVariationOn.sum_le (f := fun t => (f t).im) hu hus)
    exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hre, him⟩) hle

/-- Entrywise characterization of bounded variation for complex matrix functions (§2.2). -/
theorem boundedVariationOn_matrix_iff_entries {m n : ℕ}
    {F : ℝ → Matrix (Fin m) (Fin n) ℂ} {s : Set ℝ} :
    BoundedVariationOn F s ↔ ∀ i j, BoundedVariationOn (fun t => F t i j) s := by
  constructor
  · intro hF i j
    have hlip : LipschitzWith 1 (fun A : Matrix (Fin m) (Fin n) ℂ => A i j) :=
      LipschitzWith.of_dist_le_mul fun A B => by
        simpa [dist_eq_norm] using Matrix.norm_apply_le_l2_opNorm (A - B) i j
    exact hlip.comp_boundedVariationOn hF
  · intro hF
    change eVariationOn F s ≠ ⊤
    have hle : eVariationOn F s ≤
        ∑ i : Fin m, ∑ j : Fin n, eVariationOn (fun t => F t i j) s := by
      refine iSup_le fun ⟨N, u, hu, hus⟩ => ?_
      have hterm : ∀ k ∈ Finset.range N,
          edist (F (u (k + 1))) (F (u k)) ≤
            ∑ i : Fin m, ∑ j : Fin n, edist (F (u (k + 1)) i j) (F (u k) i j) := by
        intro k _
        rw [edist_dist]
        let d : Fin m → Fin n → ℝ := fun i j => dist (F (u (k + 1)) i j) (F (u k) i j)
        have hd_nn : ∀ i j, 0 ≤ d i j := fun _ _ => dist_nonneg
        have hstep : dist (F (u (k + 1))) (F (u k)) ≤ ∑ i : Fin m, ∑ j : Fin n, d i j := by
          simpa [dist_eq_norm, d] using l2_opNorm_le_sum_norm_apply (F (u (k + 1)) - F (u k))
        calc
          ENNReal.ofReal (dist (F (u (k + 1))) (F (u k)))
            ≤ ENNReal.ofReal (∑ i : Fin m, ∑ j : Fin n, d i j) := ENNReal.ofReal_le_ofReal hstep
          _ = ∑ i : Fin m, ENNReal.ofReal (∑ j : Fin n, d i j) :=
              ENNReal.ofReal_sum_of_nonneg fun i _ => Finset.sum_nonneg fun j _ => hd_nn i j
          _ = ∑ i : Fin m, ∑ j : Fin n, edist (F (u (k + 1)) i j) (F (u k) i j) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [ENNReal.ofReal_sum_of_nonneg fun j _ => hd_nn i j]
              exact Finset.sum_congr rfl fun j _ => (edist_dist _ _).symm
      calc
        ∑ k ∈ Finset.range N, edist (F (u (k + 1))) (F (u k))
          ≤ ∑ k ∈ Finset.range N,
              ∑ i : Fin m, ∑ j : Fin n, edist (F (u (k + 1)) i j) (F (u k) i j) :=
            Finset.sum_le_sum hterm
        _ = ∑ i : Fin m, ∑ j : Fin n,
              ∑ k ∈ Finset.range N, edist (F (u (k + 1)) i j) (F (u k) i j) := by
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ ≤ ∑ i : Fin m, ∑ j : Fin n, eVariationOn (fun t => F t i j) s :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
              eVariationOn.sum_le (f := fun t => F t i j) hu hus
    refine ne_top_of_le_ne_top ?_ hle
    exact ENNReal.sum_ne_top.mpr fun i _ => ENNReal.sum_ne_top.mpr fun j _ => hF i j

/-! ### Embeddings `W^{1,1} ⊆ BV ⊆ L^∞` (§2.2 Remark) -/

/-- Every absolutely continuous function on `[t₀, t₁]` has bounded variation on `[t₀, t₁]`. -/
theorem W11_subset_BV {E : Type*} [SeminormedAddCommGroup E] {F : ℝ → E} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hF : AbsolutelyContinuousOnInterval F t₀ t₁) :
    BoundedVariationOn F (Icc t₀ t₁) := by
  have hbv : BoundedVariationOn F (uIcc t₀ t₁) := hF.boundedVariationOn
  rwa [uIcc_of_le h] at hbv

/-- A function of bounded variation on `[t₀, t₁]` is uniformly bounded on `[t₀, t₁]`. -/
theorem bv_exists_norm_le_on_Icc {E : Type*} [SeminormedAddCommGroup E]
    {F : ℝ → E} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (hF : BoundedVariationOn F (Icc t₀ t₁)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc t₀ t₁, ‖F t‖ ≤ C := by
  refine ⟨‖F t₀‖ + (eVariationOn F (Icc t₀ t₁)).toReal,
    add_nonneg (norm_nonneg _) ENNReal.toReal_nonneg, fun t ht => ?_⟩
  have hdist : dist (F t) (F t₀) ≤ (eVariationOn F (Icc t₀ t₁)).toReal := by
    have hle := eVariationOn.edist_le F ht ⟨le_rfl, h⟩
    rw [edist_dist] at hle
    exact (ENNReal.ofReal_le_iff_le_toReal hF).mp hle
  rw [dist_eq_norm] at hdist
  have htri : ‖F t‖ ≤ ‖F t - F t₀‖ + ‖F t₀‖ := by
    simpa [sub_add_cancel] using norm_add_le (F t - F t₀) (F t₀)
  linarith

/-- Every function of bounded variation on `[t₀, t₁]` belongs to `L^∞([t₀, t₁])`. -/
theorem BV_subset_Linfty {E : Type*} [NormedAddCommGroup E] [SecondCountableTopology E]
    {F : ℝ → E} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (hF : BoundedVariationOn F (Icc t₀ t₁)) :
    MemLp F ⊤ (volume.restrict (Icc t₀ t₁)) := by
  let proj : ℝ → ℝ := fun t => max t₀ (min t₁ t)
  have hproj_mono : MonotoneOn proj univ := fun x _ y _ hxy =>
    max_le_max_left t₀ (min_le_min_left t₁ hxy)
  have hproj_img : proj '' univ = Icc t₀ t₁ := by
    ext x
    simp only [mem_image, mem_univ, true_and, mem_Icc, proj]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨le_max_left _ _, max_le h (min_le_left _ _)⟩
    · rintro ⟨hx₀, hx₁⟩
      exact ⟨x, by rw [min_eq_right hx₁, max_eq_right hx₀]⟩
  have hbv_ext : BoundedVariationOn (F ∘ proj) univ := by
    change eVariationOn (F ∘ proj) univ ≠ ⊤
    rw [eVariationOn.comp_eq_of_monotoneOn F proj hproj_mono, hproj_img]
    exact hF
  have hmem : MemLp (F ∘ proj) ⊤ (volume.restrict (Icc t₀ t₁)) := hbv_ext.memLp_top
  refine hmem.ae_eq ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  simp only [Function.comp_apply, proj, min_eq_right ht.2, max_eq_right ht.1]

/-! ### Lebesgue splitting of real-valued and matrix-valued BV functions (§2.2 Remark) -/

/-- Helper: almost every point of `Icc t₀ t₁` lies in the open interval `Ioo t₀ t₁`. -/
private theorem ae_mem_Ioo_of_Icc (t₀ t₁ : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), t ∈ Ioo t₀ t₁ := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hnull : volume ({t₀, t₁} : Set ℝ) = 0 := (Set.toFinite _).measure_zero volume
  have hae : ∀ᵐ t ∂volume, t ∉ ({t₀, t₁} : Set ℝ) := by
    rw [ae_iff]
    rw [show {a : ℝ | ¬ a ∉ ({t₀, t₁} : Set ℝ)} = ({t₀, t₁} : Set ℝ) by
      ext x; exact not_not]
    exact hnull
  filter_upwards [hae] with t ht hmem
  refine ⟨lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_⟩
  · intro heq; exact ht (Or.inl heq.symm)
  · intro heq; exact ht (Or.inr heq)

/-- A BV function into a finite-dimensional real normed space is differentiable a.e. on
`[t₀, t₁]`. -/
theorem bv_ae_differentiableAt_Icc {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {F : ℝ → E} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hF : BoundedVariationOn F (Icc t₀ t₁)) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ F t := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hF' : BoundedVariationOn F (uIcc t₀ t₁) := by rwa [uIcc_of_le h]
  filter_upwards [hF'.ae_differentiableAt_of_mem_uIcc] with t ht hmem
  exact ht (by rwa [uIcc_of_le h])

/-- The derivative of a real-valued BV function on `[t₀, t₁]` is `L¹`-integrable on `[t₀, t₁]`. -/
theorem bv_integrableOn_deriv_Icc {f : ℝ → ℝ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hf : BoundedVariationOn f (Icc t₀ t₁)) :
    IntegrableOn (deriv f) (Icc t₀ t₁) volume := by
  have hf' : BoundedVariationOn f (uIcc t₀ t₁) := by rwa [uIcc_of_le h]
  exact (intervalIntegrable_iff_integrableOn_Icc_of_le h).mp hf'.intervalIntegrable_deriv

/-- Lebesgue splitting of a real-valued BV function `f` on `[t₀, t₁]` into its absolutely
continuous part `f_a(t) = ∫_{t₀}^t f'(s) ds` and singular part `f_s = f - f_a`. -/
theorem bv_lebesgue_splitting_real {f : ℝ → ℝ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hf : BoundedVariationOn f (Icc t₀ t₁)) :
    let f_a : ℝ → ℝ := fun t => ∫ s in t₀..t, deriv f s
    let f_s : ℝ → ℝ := fun t => f t - f_a t
    AbsolutelyContinuousOnInterval f_a t₀ t₁ ∧
      f_a t₀ = 0 ∧
      (∀ t, f t = f_a t + f_s t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ f t) ∧
      IntegrableOn (deriv f) (Icc t₀ t₁) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), deriv f_s t = 0) := by
  intro f_a f_s
  have hdiff : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ f t :=
    bv_ae_differentiableAt_Icc h hf
  have hint : IntegrableOn (deriv f) (Icc t₀ t₁) volume := bv_integrableOn_deriv_Icc h hf
  have hint_iv : IntervalIntegrable (deriv f) volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hint
  have hac : AbsolutelyContinuousOnInterval f_a t₀ t₁ :=
    hint_iv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
  have h0 : f_a t₀ = 0 := intervalIntegral.integral_same
  have hderiv_fa : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt f_a (deriv f t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hint_iv.ae_hasDerivAt_integral] with t ht hmem
    exact ht (by rwa [uIcc_of_le h]) t₀ left_mem_uIcc
  have hderiv_fs : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), deriv f_s t = 0 := by
    filter_upwards [hdiff, hderiv_fa] with t hdt hda
    have hsub : HasDerivAt f_s (deriv f t - deriv f t) t := hdt.hasDerivAt.sub hda
    rw [sub_self] at hsub
    exact hsub.deriv
  exact ⟨hac, h0, fun t => by simp [f_s], hdiff, hint, hderiv_fs⟩

/-- Uniqueness of the Lebesgue splitting `f = g_a + g_s` on `[t₀, t₁]`. -/
theorem bv_lebesgue_splitting_real_unique {f g_a g_s : ℝ → ℝ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hf : BoundedVariationOn f (Icc t₀ t₁))
    (hsplit : ∀ t ∈ Icc t₀ t₁, f t = g_a t + g_s t)
    (hga_ac : AbsolutelyContinuousOnInterval g_a t₀ t₁)
    (hga_0 : g_a t₀ = 0)
    (hgs_deriv : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), deriv g_s t = 0) :
    ∀ t ∈ Icc t₀ t₁,
      g_a t = ∫ s in t₀..t, deriv f s ∧ g_s t = f t - ∫ s in t₀..t, deriv f s := by
  have hdiff_f := bv_ae_differentiableAt_Icc h hf
  have hdiff_ga := bv_ae_differentiableAt_Icc h (W11_subset_BV h hga_ac)
  have hderiv_eq : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), deriv g_a t = deriv f t := by
    filter_upwards [hdiff_f, hdiff_ga, hgs_deriv, ae_mem_Ioo_of_Icc t₀ t₁] with
      t hdf hdga hdgs ht_open
    have hev : g_s =ᶠ[𝓝 t] fun s => f s - g_a s := by
      filter_upwards [isOpen_Ioo.mem_nhds ht_open] with s hs
      linarith [hsplit s (Ioo_subset_Icc_self hs)]
    have hd_gs : HasDerivAt g_s (deriv f t - deriv g_a t) t :=
      (hdf.hasDerivAt.sub hdga.hasDerivAt).congr_of_eventuallyEq hev
    linarith [hd_gs.deriv.symm.trans hdgs]
  intro t ht
  have hga_sub : ∫ s in t₀..t, deriv g_a s = g_a t - g_a t₀ := by
    have hmono : uIcc t₀ t ⊆ uIcc t₀ t₁ := by
      rw [uIcc_of_le ht.1, uIcc_of_le h]; exact Icc_subset_Icc_right ht.2
    exact (hga_ac.mono hmono).integral_deriv_eq_sub
  have hint_eq : ∫ s in t₀..t, deriv g_a s = ∫ s in t₀..t, deriv f s := by
    refine intervalIntegral.integral_congr_ae ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv_eq
    filter_upwards [hderiv_eq] with s hs hsu
    rw [uIoc_of_le ht.1] at hsu
    exact hs ⟨hsu.1.le, hsu.2.trans ht.2⟩
  have hga_eq : g_a t = ∫ s in t₀..t, deriv f s := by
    rw [← hint_eq, hga_sub, hga_0, sub_zero]
  exact ⟨hga_eq, by linarith [hsplit t ht]⟩

/-- Continuous `ℝ`-linear map extracting the `(i, j)` entry of a matrix. -/
private def entryCLM {m n : ℕ} (i : Fin m) (j : Fin n) :
    Matrix (Fin m) (Fin n) ℂ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => A i j
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Continuous `ℝ`-linear map taking the conjugate transpose of a square complex matrix. -/
def conjTransposeCLM (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →L[ℝ] Matrix (Fin n) (Fin n) ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Aᴴ
      map_add' := fun A B => Matrix.conjTranspose_add A B
      map_smul' := fun r A => by
        ext i j
        simp [Matrix.conjTranspose_apply] }

@[simp]
theorem conjTransposeCLM_apply {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    conjTransposeCLM n A = Aᴴ := by rfl

/-- Finite-sum helper for `IntegrableOn`. -/
private theorem integrableOn_finset_sum' {ι E : Type*} [NormedAddCommGroup E]
    {s : Finset ι} {f : ι → ℝ → E} {A : Set ℝ}
    (hf : ∀ i ∈ s, IntegrableOn (f i) A volume) :
    IntegrableOn (fun t => ∑ i ∈ s, f i t) A volume := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hadd : (fun t => ∑ i ∈ insert a s, f i t) =
        fun t => f a t + ∑ i ∈ s, f i t := by
      ext t; exact Finset.sum_insert ha
    rw [hadd]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- The derivative of a complex-matrix-valued BV function on `[t₀, t₁]` is `L¹`-integrable. -/
theorem bv_integrableOn_deriv_matrix {m n : ℕ}
    {F : ℝ → Matrix (Fin m) (Fin n) ℂ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hF : BoundedVariationOn F (Icc t₀ t₁)) :
    IntegrableOn (deriv F) (Icc t₀ t₁) volume := by
  have hdiff := bv_ae_differentiableAt_Icc h hF
  have hentry := boundedVariationOn_matrix_iff_entries.mp hF
  have hint_re : ∀ i j, IntegrableOn (deriv fun t => (F t i j).re) (Icc t₀ t₁) volume := fun i j =>
    bv_integrableOn_deriv_Icc h (boundedVariationOn_complex_iff.mp (hentry i j)).1
  have hint_im : ∀ i j, IntegrableOn (deriv fun t => (F t i j).im) (Icc t₀ t₁) volume := fun i j =>
    bv_integrableOn_deriv_Icc h (boundedVariationOn_complex_iff.mp (hentry i j)).2
  let G : ℝ → Matrix (Fin m) (Fin n) ℂ := fun t =>
    ∑ i : Fin m, ∑ j : Fin n,
      (Complex.ofReal (deriv (fun s => (F s i j).re) t) +
        Complex.I * Complex.ofReal (deriv (fun s => (F s i j).im) t)) • Matrix.single i j (1 : ℂ)
  have hG_int : IntegrableOn G (Icc t₀ t₁) volume := by
    refine integrableOn_finset_sum' fun i _ => integrableOn_finset_sum' fun j _ => ?_
    have hre_c : IntegrableOn (fun t => Complex.ofReal (deriv (fun s => (F s i j).re) t))
        (Icc t₀ t₁) volume :=
      Complex.ofRealCLM.integrable_comp (hint_re i j)
    have him_c : IntegrableOn
        (fun t => Complex.I * Complex.ofReal (deriv (fun s => (F s i j).im) t))
        (Icc t₀ t₁) volume :=
      (Complex.ofRealCLM.integrable_comp (hint_im i j)).const_mul Complex.I
    exact (hre_c.add him_c).smul_const (Matrix.single i j (1 : ℂ))
  refine hG_int.congr_fun_ae ?_
  filter_upwards [hdiff] with t hdt
  symm
  rw [matrix_eq_sum_single (deriv F t)]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  have hd_entry : HasDerivAt (fun s => F s i j) (deriv F t i j) t :=
    (entryCLM i j).hasFDerivAt.comp_hasDerivAt t hdt.hasDerivAt
  have hd_re : deriv (fun s => (F s i j).re) t = (deriv F t i j).re :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd_entry).deriv
  have hd_im : deriv (fun s => (F s i j).im) t = (deriv F t i j).im :=
    (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd_entry).deriv
  rw [hd_re, hd_im]
  simpa [mul_comm] using (Complex.re_add_im (deriv F t i j)).symm

/-- Lebesgue splitting of a complex matrix BV function on `[t₀, t₁]`. -/
theorem bv_lebesgue_splitting_matrix {m n : ℕ}
    {F : ℝ → Matrix (Fin m) (Fin n) ℂ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hF : BoundedVariationOn F (Icc t₀ t₁)) :
    let F_a : ℝ → Matrix (Fin m) (Fin n) ℂ := fun t => ∫ s in t₀..t, deriv F s
    let F_s : ℝ → Matrix (Fin m) (Fin n) ℂ := fun t => F t - F_a t
    AbsolutelyContinuousOnInterval F_a t₀ t₁ ∧
      F_a t₀ = 0 ∧
      (∀ t, F t = F_a t + F_s t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ F t) ∧
      IntegrableOn (deriv F) (Icc t₀ t₁) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), deriv F_s t = 0) := by
  intro F_a F_s
  have hdiff := bv_ae_differentiableAt_Icc h hF
  have hint := bv_integrableOn_deriv_matrix h hF
  have hint_iv : IntervalIntegrable (deriv F) volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hint
  have hac : AbsolutelyContinuousOnInterval F_a t₀ t₁ :=
    hint_iv.absolutelyContinuousOnInterval_intervalIntegral' left_mem_uIcc
  have h0 : F_a t₀ = 0 := intervalIntegral.integral_same
  have hderiv_Fa : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), HasDerivAt F_a (deriv F t) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hint_iv.ae_hasDerivAt_integral] with t ht hmem
    exact ht (by rwa [uIcc_of_le h]) t₀ left_mem_uIcc
  have hderiv_Fs : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), deriv F_s t = 0 := by
    filter_upwards [hdiff, hderiv_Fa] with t hdt hda
    have hsub : HasDerivAt F_s (deriv F t - deriv F t) t := hdt.hasDerivAt.sub hda
    rw [sub_self] at hsub
    exact hsub.deriv
  exact ⟨hac, h0, fun t => by simp [F_s], hdiff, hint, hderiv_Fs⟩

/-- The derivative of a pointwise Hermitian matrix function is Hermitian at every interior point
where it is differentiable. -/
theorem isHermitian_deriv_of_mem_Ioo {n : ℕ} {Q : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {t₀ t₁ t : ℝ} (hQ : ∀ s ∈ Icc t₀ t₁, (Q s).IsHermitian)
    (ht : t ∈ Ioo t₀ t₁) (hd : DifferentiableAt ℝ Q t) :
    (deriv Q t).IsHermitian := by
  have hd_conj : HasDerivAt (fun s => (Q s)ᴴ) (deriv Q t)ᴴ t :=
    (conjTransposeCLM n).hasFDerivAt.comp_hasDerivAt t hd.hasDerivAt
  have hev : (fun s => (Q s)ᴴ) =ᶠ[𝓝 t] Q := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
    exact hQ s (Ioo_subset_Icc_self hs)
  exact (hd_conj.congr_of_eventuallyEq hev.symm).unique hd.hasDerivAt

/-- Interval integral of an a.e. Hermitian matrix function is Hermitian. -/
theorem isHermitian_intervalIntegral {n : ℕ} {G : ℝ → Matrix (Fin n) (Fin n) ℂ}
    {r s : ℝ} (hint : IntervalIntegrable G volume r s)
    (hH : ∀ᵐ t ∂volume, t ∈ uIoc r s → (G t).IsHermitian) :
    (∫ t in r..s, G t).IsHermitian := by
  change (∫ t in r..s, G t)ᴴ = ∫ t in r..s, G t
  rw [← conjTransposeCLM_apply, ← (conjTransposeCLM n).intervalIntegral_comp_comm hint]
  refine intervalIntegral.integral_congr_ae ?_
  filter_upwards [hH] with t ht hmem
  exact ht hmem

/-- Lebesgue splitting of a pointwise Hermitian matrix BV function on `[t₀, t₁]`:
the derivative is Hermitian a.e., and both `Q_a` and `Q_s` are pointwise Hermitian on `[t₀, t₁]`. -/
theorem bv_lebesgue_splitting_hermitian {n : ℕ}
    {Q : ℝ → Matrix (Fin n) (Fin n) ℂ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hH : ∀ t ∈ Icc t₀ t₁, (Q t).IsHermitian)
    (hQ : BoundedVariationOn Q (Icc t₀ t₁)) :
    let Q_a : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => ∫ s in t₀..t, deriv Q s
    let Q_s : ℝ → Matrix (Fin n) (Fin n) ℂ := fun t => Q t - Q_a t
    AbsolutelyContinuousOnInterval Q_a t₀ t₁ ∧
      Q_a t₀ = 0 ∧
      (∀ t, Q t = Q_a t + Q_s t) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ Q t) ∧
      IntegrableOn (deriv Q) (Icc t₀ t₁) volume ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), (deriv Q t).IsHermitian) ∧
      (∀ t ∈ Icc t₀ t₁, (Q_a t).IsHermitian) ∧
      (∀ t ∈ Icc t₀ t₁, (Q_s t).IsHermitian) ∧
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), deriv Q_s t = 0) := by
  intro Q_a Q_s
  obtain ⟨hac, h0, hsum, hdiff, hint, hderiv_Qs⟩ := bv_lebesgue_splitting_matrix h hQ
  have hderiv_H : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), (deriv Q t).IsHermitian := by
    filter_upwards [hdiff, ae_mem_Ioo_of_Icc t₀ t₁] with t hd ht_open
    exact isHermitian_deriv_of_mem_Ioo hH ht_open hd
  have hint_iv : IntervalIntegrable (deriv Q) volume t₀ t₁ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hint
  have hQa_H : ∀ t ∈ Icc t₀ t₁, (Q_a t).IsHermitian := by
    intro t ht
    refine isHermitian_intervalIntegral (hint_iv.mono_set (by
      rw [uIcc_of_le ht.1, uIcc_of_le h]; exact Icc_subset_Icc_right ht.2)) ?_
    rw [ae_restrict_iff' measurableSet_Icc] at hderiv_H
    filter_upwards [hderiv_H] with s hs hmem
    rw [uIoc_of_le ht.1] at hmem
    exact hs ⟨hmem.1.le, hmem.2.trans ht.2⟩
  exact ⟨hac, h0, hsum, hdiff, hint, hderiv_H, hQa_H,
    fun t ht => (hH t ht).sub (hQa_H t ht), hderiv_Qs⟩

/-! ### Definition 2.2: Real-valued AUC equivalence (`realAUC_tfae`) -/

/-- Helper: transitivity for ordered non-overlapping intervals `r k < s k ≤ r (k + 1)`. -/
private theorem ordered_interval_le {K : ℕ} {r s : Fin K → ℝ}
    (hlt : ∀ k, r k < s k) (hord : ∀ k : Fin K, ∀ hk : k.1 + 1 < K, s k ≤ r ⟨k.1 + 1, hk⟩)
    {a b : Fin K} (hab : a < b) : s a ≤ r b := by
  have hab' : a.1 < b.1 := hab
  have hstep : ∀ d : ℕ, (hd : a.1 + 1 + d < K) → s a ≤ r ⟨a.1 + 1 + d, hd⟩ := by
    intro d
    induction d with
    | zero => intro hd; exact hord a hd
    | succ d ih =>
      intro hd
      have hd0 : a.1 + 1 + d < K := by omega
      have h1 := ih hd0
      have h2 := hlt ⟨a.1 + 1 + d, hd0⟩
      have h3 : s ⟨a.1 + 1 + d, hd0⟩ ≤ r ⟨a.1 + 1 + (d + 1), hd⟩ :=
        hord ⟨a.1 + 1 + d, hd0⟩ hd
      linarith
  have hdiff : b = ⟨a.1 + 1 + (b.1 - a.1 - 1), by omega⟩ := Fin.ext (by dsimp; omega)
  rw [hdiff]
  exact hstep (b.1 - a.1 - 1) (by omega)

/-- Helper: positive-increment sum bound from Definition 2.2(a) over a single monotone partition. -/
private theorem sum_posPart_lt_of_aucA {f : ℝ → ℝ} {t₀ t₁ ε δ : ℝ}
    (hA : ∀ (K : ℕ) (r s : Fin K → ℝ),
      (∀ k, r k ∈ Icc t₀ t₁ ∧ s k ∈ Icc t₀ t₁ ∧ r k < s k) →
      (∀ k : Fin K, ∀ h : k.1 + 1 < K, s k ≤ r ⟨k.1 + 1, h⟩) →
      (∑ k, (s k - r k)) < δ → (∑ k, (f (s k) - f (r k))) < ε)
    {n : ℕ} {u : ℕ → ℝ} (hu : Monotone u) (hus : ∀ i, u i ∈ Icc t₀ t₁)
    (hlen : u n - u 0 < δ) :
    ∑ i ∈ Finset.range n, max (f (u (i + 1)) - f (u i)) 0 < ε := by
  let S : Finset ℕ := (Finset.range n).filter fun i => 0 < f (u (i + 1)) - f (u i)
  have hsum_eq :
      ∑ i ∈ Finset.range n, max (f (u (i + 1)) - f (u i)) 0 =
        ∑ i ∈ S, (f (u (i + 1)) - f (u i)) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with hpos
    · exact max_eq_left hpos.le
    · exact max_eq_right (not_lt.mp hpos)
  rw [hsum_eq]
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  let r : Fin S.card → ℝ := fun k => u (e k)
  let s : Fin S.card → ℝ := fun k => u (e k + 1)
  have he_mem : ∀ k, e k ∈ S := fun k => S.orderEmbOfFin_mem rfl k
  have hrs_mem : ∀ k, r k ∈ Icc t₀ t₁ ∧ s k ∈ Icc t₀ t₁ ∧ r k < s k := by
    intro k
    have hpos : 0 < f (s k) - f (r k) := (Finset.mem_filter.mp (he_mem k)).2
    have hle : r k ≤ s k := hu (Nat.le_succ _)
    have hne : r k ≠ s k := fun heq => by rw [heq, sub_self] at hpos; exact lt_irrefl _ hpos
    exact ⟨hus _, hus _, lt_of_le_of_ne hle hne⟩
  have hord : ∀ k : Fin S.card, ∀ hk : k.1 + 1 < S.card, s k ≤ r ⟨k.1 + 1, hk⟩ := fun k hk =>
    hu (e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1)))
  have hsum_len : ∑ k : Fin S.card, (s k - r k) < δ := by
    have h1 : ∑ k : Fin S.card, (s k - r k) = ∑ i ∈ S, (u (i + 1) - u i) := by
      refine Finset.sum_bij (fun k _ => e k) (fun k _ => he_mem k)
        (fun _ _ _ _ h => e.injective h) ?_ (fun _ _ => rfl)
      intro i hi
      have hi' : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
      obtain ⟨k, rfl⟩ := hi'
      exact ⟨k, Finset.mem_univ k, rfl⟩
    rw [h1]
    have h2 : ∑ i ∈ S, (u (i + 1) - u i) ≤ ∑ i ∈ Finset.range n, (u (i + 1) - u i) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
        sub_nonneg.mpr (hu (Nat.le_succ i))
    linarith [Finset.sum_range_sub u n]
  have h2 : ∑ i ∈ S, (f (u (i + 1)) - f (u i)) = ∑ k : Fin S.card, (f (s k) - f (r k)) := by
    symm
    refine Finset.sum_bij (fun k _ => e k) (fun k _ => he_mem k)
      (fun _ _ _ _ h => e.injective h) ?_ (fun _ _ => rfl)
    intro i hi
    have hi' : i ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hi
    obtain ⟨k, rfl⟩ := hi'
    exact ⟨k, Finset.mem_univ k, rfl⟩
  rw [h2]
  exact hA S.card r s hrs_mem hord hsum_len

/-- Helper: Definition 2.2(a) implies `BoundedVariationOn f (Icc t₀ t₁)`. -/
private theorem boundedVariationOn_of_aucA {f : ℝ → ℝ} {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    (hA : ∀ ε > 0, ∃ δ > 0, ∀ (K : ℕ) (r s : Fin K → ℝ),
      (∀ k, r k ∈ Icc t₀ t₁ ∧ s k ∈ Icc t₀ t₁ ∧ r k < s k) →
      (∀ k : Fin K, ∀ hk : k.1 + 1 < K, s k ≤ r ⟨k.1 + 1, hk⟩) →
      (∑ k, (s k - r k)) < δ → (∑ k, (f (s k) - f (r k))) < ε) :
    BoundedVariationOn f (Icc t₀ t₁) := by
  obtain ⟨δ, hδ, hA1⟩ := hA 1 zero_lt_one
  have hsmall : ∀ a b : ℝ, a ∈ Icc t₀ t₁ → b ∈ Icc t₀ t₁ → a ≤ b → b - a < δ →
      BoundedVariationOn f (Icc a b) := by
    intro a b ha hb hab hlen
    change eVariationOn f (Icc a b) ≠ ⊤
    have hinc : ∀ x y : ℝ, x ∈ Icc a b → y ∈ Icc a b → x ≤ y → f y - f x < 1 := by
      intro x y hx hy hxy
      rcases hxy.eq_or_lt with rfl | hlt
      · simp
      · simpa using hA1 1 (fun _ => x) (fun _ => y)
          (fun _ => ⟨⟨ha.1.trans hx.1, hx.2.trans hb.2⟩,
            ⟨ha.1.trans hy.1, hy.2.trans hb.2⟩, hlt⟩)
          (fun k hk => by omega)
          (by simp; linarith [hx.1, hy.2])
    have hle : eVariationOn f (Icc a b) ≤ ENNReal.ofReal (4 + f a - f b) := by
      refine iSup_le fun ⟨n, u, hu, hus⟩ => ?_
      have hus' : ∀ i, u i ∈ Icc t₀ t₁ := fun i =>
        ⟨ha.1.trans (hus i).1, (hus i).2.trans hb.2⟩
      have hpos := sum_posPart_lt_of_aucA (n := n) hA1 hu hus' (by linarith [(hus 0).1, (hus n).2])
      have hreal : ∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)| ≤ 4 + f a - f b := by
        have hstep : ∀ i ∈ Finset.range n,
            |f (u (i + 1)) - f (u i)| =
              2 * max (f (u (i + 1)) - f (u i)) 0 - (f (u (i + 1)) - f (u i)) := by
          intro i _
          rcases le_total 0 (f (u (i + 1)) - f (u i)) with hge | hle'
          · rw [abs_of_nonneg hge, max_eq_left hge]; ring
          · rw [abs_of_nonpos hle', max_eq_right hle']; ring
        rw [Finset.sum_congr rfl hstep, Finset.sum_sub_distrib, ← Finset.mul_sum,
          Finset.sum_range_sub (fun i => f (u i)) n]
        linarith [hinc a (u 0) ⟨le_rfl, hab⟩ (hus 0) (hus 0).1,
          hinc (u n) b (hus n) ⟨hab, le_rfl⟩ (hus n).2]
      calc
        ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
          = ENNReal.ofReal (∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)|) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
            exact Finset.sum_congr rfl fun i _ => by rw [edist_dist, Real.dist_eq]
        _ ≤ ENNReal.ofReal (4 + f a - f b) := ENNReal.ofReal_le_ofReal hreal
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top hle
  obtain ⟨N, hN⟩ := exists_nat_gt ((t₁ - t₀) / δ)
  let M : ℕ := N + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by positivity
  let I : ℕ → ℝ := fun k => t₀ + (k : ℝ) * ((t₁ - t₀) / (M : ℝ))
  have hI_mono : Monotone I := fun a b hab => by
    simp only [I]
    have hstep : 0 ≤ (t₁ - t₀) / (M : ℝ) := div_nonneg (sub_nonneg.mpr h) hMpos.le
    gcongr
  have hI0 : I 0 = t₀ := by simp [I]
  have hIM : I M = t₁ := by
    simp only [I]
    have hMne : (M : ℝ) ≠ 0 := ne_of_gt hMpos
    field_simp [hMne]; ring
  change eVariationOn f (Icc t₀ t₁) ≠ ⊤
  rw [← hI0, ← hIM, ← eVariationOn.sum' f hI_mono]
  refine ENNReal.sum_ne_top.mpr fun k hk => ?_
  have hk_lt : k < M := Finset.mem_range.mp hk
  have hk0 : I k ∈ Icc t₀ t₁ := by
    rw [← hI0, ← hIM]; exact ⟨hI_mono (Nat.zero_le k), hI_mono hk_lt.le⟩
  have hk1 : I (k + 1) ∈ Icc t₀ t₁ := by
    rw [← hI0, ← hIM]; exact ⟨hI_mono (Nat.zero_le _), hI_mono (Nat.succ_le_of_lt hk_lt)⟩
  have hlen : I (k + 1) - I k < δ := by
    have hdiff : I (k + 1) - I k = (t₁ - t₀) / (M : ℝ) := by
      simp only [I, Nat.cast_add, Nat.cast_one]; ring
    rw [hdiff, div_lt_iff₀ hMpos]
    have h1 : t₁ - t₀ < δ * (N : ℝ) := by rwa [div_lt_iff₀ hδ, mul_comm] at hN
    have h2 : (N : ℝ) < (M : ℝ) := by simp only [M, Nat.cast_add, Nat.cast_one]; linarith
    nlinarith
  exact hsmall (I k) (I (k + 1)) hk0 hk1 (hI_mono (Nat.le_succ k)) hlen

/-- Helper: given a finite family of pairwise-disjoint `uIoc` intervals inside `[t₀, t₁]`,
sort the nontrivial ones into strictly ordered intervals `r_0 < s_0 ≤ r_1 < s_1 ≤ ...`
preserving total length and monotone increments. -/
private theorem exists_sorted_of_mem_disjWithin {t₀ t₁ : ℝ} (h : t₀ ≤ t₁)
    {E : ℕ × (ℕ → ℝ × ℝ)} (hE : E ∈ AbsolutelyContinuousOnInterval.disjWithin t₀ t₁) :
    ∃ (K : ℕ) (r s : Fin K → ℝ),
      (∀ k, r k ∈ Icc t₀ t₁ ∧ s k ∈ Icc t₀ t₁ ∧ r k < s k) ∧
      (∀ k : Fin K, ∀ hk : k.1 + 1 < K, s k ≤ r ⟨k.1 + 1, hk⟩) ∧
      (∑ k : Fin K, (s k - r k) = ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2) ∧
      ∀ p : ℝ → ℝ, MonotoneOn p (Icc t₀ t₁) →
        ∑ k : Fin K, (p (s k) - p (r k)) =
          ∑ i ∈ Finset.range E.1, dist (p (E.2 i).1) (p (E.2 i).2) := by
  let a : ℕ → ℝ := fun i => min (E.2 i).1 (E.2 i).2
  let b : ℕ → ℝ := fun i => max (E.2 i).1 (E.2 i).2
  let S : Finset ℕ := (Finset.range E.1).filter fun i => a i < b i
  have ha_mem : ∀ i ∈ Finset.range E.1, a i ∈ Icc t₀ t₁ := fun i hi => by
    have h1 := hE.1 i hi; rw [uIcc_of_le h] at h1
    exact ⟨le_min h1.1.1 h1.2.1, min_le_of_left_le h1.1.2⟩
  have hb_mem : ∀ i ∈ Finset.range E.1, b i ∈ Icc t₀ t₁ := fun i hi => by
    have h1 := hE.1 i hi; rw [uIcc_of_le h] at h1
    exact ⟨le_max_of_le_left h1.1.1, max_le h1.1.2 h1.2.2⟩
  have hdisj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i := by
    intro i hi j hj hij
    have hpd : Disjoint (Ioc (a i) (b i)) (Ioc (a j) (b j)) := by
      simpa [uIoc, a, b] using hE.2 (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hj).1 hij
    by_contra hnot
    push Not at hnot
    have hmin_gt : max (a i) (a j) < min (b i) (b j) := by
      rw [max_lt_iff, lt_min_iff, lt_min_iff]
      exact ⟨⟨(Finset.mem_filter.mp hi).2, hnot.2⟩, ⟨hnot.1, (Finset.mem_filter.mp hj).2⟩⟩
    exact Set.disjoint_left.mp hpd
      ⟨(le_max_left _ _).trans_lt hmin_gt, min_le_left _ _⟩
      ⟨(le_max_right _ _).trans_lt hmin_gt, min_le_right _ _⟩
  have ha_inj : Set.InjOn a S := fun i hi j hj heq => by
    by_contra hij
    rcases hdisj i hi j hj hij with h1 | h1
    · linarith [(Finset.mem_filter.mp hi).2]
    · linarith [(Finset.mem_filter.mp hj).2]
  let A : Finset ℝ := S.image a
  let e : Fin A.card ↪o ℝ := A.orderEmbOfFin rfl
  choose idx hidx_mem hidx_eq using fun k : Fin A.card =>
    Finset.mem_image.mp (A.orderEmbOfFin_mem rfl k)
  have hsum_eq : ∀ g : ℕ → ℝ, ∑ k : Fin A.card, g (idx k) = ∑ i ∈ S, g i := fun g => by
    refine Finset.sum_bij (fun k _ => idx k) (fun k _ => hidx_mem k)
      (fun k₁ _ k₂ _ h12 => e.injective (by rw [← hidx_eq k₁, ← hidx_eq k₂, h12])) ?_
      (fun _ _ => rfl)
    intro i hi
    have hai' : a i ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem a hi
    obtain ⟨k, hk⟩ := hai'
    exact ⟨k, Finset.mem_univ k, ha_inj (hidx_mem k) hi (by rw [hidx_eq k, hk])⟩
  have heq_of_not_lt : ∀ i, ¬ a i < b i → (E.2 i).1 = (E.2 i).2 := fun i hlt => by
    have hab : a i = b i := le_antisymm min_le_max (not_lt.mp hlt)
    simp only [a, b] at hab
    rcases le_total (E.2 i).1 (E.2 i).2 with h1 | h1
    · rwa [min_eq_left h1, max_eq_right h1] at hab
    · rw [min_eq_right h1, max_eq_left h1] at hab; exact hab.symm
  refine ⟨A.card, fun k => a (idx k), fun k => b (idx k), ?_, ?_, ?_, ?_⟩
  · intro k
    have hm := hidx_mem k
    exact ⟨ha_mem _ (Finset.mem_filter.mp hm).1, hb_mem _ (Finset.mem_filter.mp hm).1,
      (Finset.mem_filter.mp hm).2⟩
  · intro k hk
    have hlt : a (idx k) < a (idx ⟨k.1 + 1, hk⟩) := by
      rw [hidx_eq k, hidx_eq ⟨k.1 + 1, hk⟩]
      exact e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self k.1))
    have hne : idx k ≠ idx ⟨k.1 + 1, hk⟩ := fun heq => by rw [heq] at hlt; exact lt_irrefl _ hlt
    rcases hdisj _ (hidx_mem k) _ (hidx_mem ⟨k.1 + 1, hk⟩) hne with h1 | h1
    · exact h1
    · linarith [(Finset.mem_filter.mp (hidx_mem ⟨k.1 + 1, hk⟩)).2]
  · rw [hsum_eq (fun i => b i - a i), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hlt : a i < b i
    · simp only [hlt, ↓reduceIte, a, b, Real.dist_eq, max_sub_min_eq_abs']
    · simp [hlt, heq_of_not_lt i hlt]
  · intro p hp
    rw [hsum_eq (fun i => p (b i) - p (a i)), Finset.sum_filter]
    refine Finset.sum_congr rfl fun i hi => ?_
    by_cases hlt : a i < b i
    · simp only [hlt, ↓reduceIte]
      have hpa : p (a i) ≤ p (b i) := hp (ha_mem i hi) (hb_mem i hi) hlt.le
      rw [Real.dist_eq]
      rcases le_total (E.2 i).1 (E.2 i).2 with h1 | h1
      · have ha1 : a i = (E.2 i).1 := min_eq_left h1
        have hb1 : b i = (E.2 i).2 := max_eq_right h1
        rw [ha1, hb1] at hpa ⊢
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpa)]
      · have ha1 : a i = (E.2 i).2 := min_eq_right h1
        have hb1 : b i = (E.2 i).1 := max_eq_left h1
        rw [ha1, hb1] at hpa ⊢
        rw [abs_of_nonneg (sub_nonneg.mpr hpa)]
    · simp [hlt, heq_of_not_lt i hlt]

/-- Helper: positive-variation sum across `K` non-overlapping intervals `[r_k, s_k]` is bounded by
`2 * ε` whenever `(a)` holds with `(ε, δ)` and `∑ (s_k - r_k) < δ`. -/
private theorem sum_variation_add_inc_le_of_aucA {f : ℝ → ℝ} {t₀ t₁ ε δ : ℝ}
    (hf : BoundedVariationOn f (Icc t₀ t₁))
    (hA : ∀ (K : ℕ) (r s : Fin K → ℝ),
      (∀ k, r k ∈ Icc t₀ t₁ ∧ s k ∈ Icc t₀ t₁ ∧ r k < s k) →
      (∀ k : Fin K, ∀ hk : k.1 + 1 < K, s k ≤ r ⟨k.1 + 1, hk⟩) →
      (∑ k, (s k - r k)) < δ → (∑ k, (f (s k) - f (r k))) < ε)
    {K : ℕ} {r s : Fin K → ℝ}
    (hrs : ∀ k, r k ∈ Icc t₀ t₁ ∧ s k ∈ Icc t₀ t₁ ∧ r k < s k)
    (hord : ∀ k : Fin K, ∀ hk : k.1 + 1 < K, s k ≤ r ⟨k.1 + 1, hk⟩)
    (hlen : ∑ k, (s k - r k) < δ) :
    ∑ k : Fin K, ((eVariationOn f (Icc (r k) (s k))).toReal + (f (s k) - f (r k))) ≤ 2 * ε := by
  by_cases hK : K = 0
  · subst hK
    have h0 := hA 0 Fin.elim0 Fin.elim0 (fun k => k.elim0) (fun k => k.elim0) (by simpa using hlen)
    simp at h0 ⊢; linarith
  have hKpos : (0 : ℝ) < (K : ℝ) := by positivity
  refine le_of_forall_pos_le_add fun η hη => ?_
  have happrox : ∀ k : Fin K, ∃ (m : ℕ) (v : ℕ → ℝ),
      Monotone v ∧ (∀ i, v i ∈ Icc (r k) (s k)) ∧ v 0 = r k ∧ v m = s k ∧
      (eVariationOn f (Icc (r k) (s k))).toReal - η / K ≤
        ∑ i ∈ Finset.range m, |f (v (i + 1)) - f (v i)| := by
    intro k
    have hfin : eVariationOn f (Icc (r k) (s k)) ≠ ⊤ :=
      hf.mono (Icc_subset_Icc (hrs k).1.1 (hrs k).2.1.2)
    by_cases hzero : (eVariationOn f (Icc (r k) (s k))).toReal = 0
    · refine ⟨1, fun i => if i = 0 then r k else s k, ?_, ?_, rfl, rfl, ?_⟩
      · intro a b hab
        by_cases ha : a = 0 <;> by_cases hb : b = 0
        · simp [ha, hb]
        · simp [ha, hb, (hrs k).2.2.le]
        · omega
        · simp [ha, hb]
      · intro i
        by_cases hi : i = 0
        · simp [hi, (hrs k).2.2.le]
        · simp [hi, (hrs k).2.2.le]
      · rw [hzero, zero_sub]
        have hpos : 0 < η / K := div_pos hη hKpos
        have hnn : 0 ≤ ∑ i ∈ Finset.range 1,
            |f ((if i + 1 = 0 then r k else s k)) - f ((if i = 0 then r k else s k))| :=
          Finset.sum_nonneg fun _ _ => abs_nonneg _
        linarith
    · have hpos_var : 0 < (eVariationOn f (Icc (r k) (s k))).toReal :=
        lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hzero)
      have hlt_v : ENNReal.ofReal ((eVariationOn f (Icc (r k) (s k))).toReal - η / K) <
          eVariationOn f (Icc (r k) (s k)) := by
        calc
          ENNReal.ofReal ((eVariationOn f (Icc (r k) (s k))).toReal - η / K)
            < ENNReal.ofReal (eVariationOn f (Icc (r k) (s k))).toReal :=
              (ENNReal.ofReal_lt_ofReal_iff hpos_var).mpr (sub_lt_self _ (div_pos hη hKpos))
          _ = eVariationOn f (Icc (r k) (s k)) := ENNReal.ofReal_toReal hfin
      obtain ⟨⟨n, ⟨u, hu, hus⟩⟩, hlt_u⟩ := lt_iSup_iff.mp hlt_v
      -- Prepend `r k` and append `s k` so endpoints match
      let v : ℕ → ℝ := fun i => if i = 0 then r k else if i ≤ n + 1 then u (i - 1) else s k
      have hv_mono : Monotone v := by
        intro a b hab
        dsimp only [v]
        split_ifs with h1 h2 h3 h4 h5 h6
        · exact le_rfl
        · exact (hus _).1
        · exact (hrs k).2.2.le
        · omega
        · exact hu (by omega)
        · exact (hus _).2
        · omega
        · omega
        · exact le_rfl
      have hv_mem : ∀ i, v i ∈ Icc (r k) (s k) := by
        intro i; dsimp only [v]
        split_ifs with h1 h2
        · exact ⟨le_rfl, (hrs k).2.2.le⟩
        · exact hus _
        · exact ⟨(hrs k).2.2.le, le_rfl⟩
      have hsum_u_le : ∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)| ≤
          ∑ i ∈ Finset.range (n + 2), |f (v (i + 1)) - f (v i)| := by
        have hsplit : ∑ i ∈ Finset.range (n + 2), |f (v (i + 1)) - f (v i)| =
            |f (v 1) - f (v 0)| +
              (∑ i ∈ Finset.range n, |f (v (i + 2)) - f (v (i + 1))|) +
              |f (v (n + 2)) - f (v (n + 1))| := by
          rw [Finset.sum_range_succ, Finset.sum_range_succ']
          ring
        have hmid : ∑ i ∈ Finset.range n, |f (v (i + 2)) - f (v (i + 1))| =
            ∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)| := by
          refine Finset.sum_congr rfl fun i hi => ?_
          have hi_lt : i < n := Finset.mem_range.mp hi
          have hv1 : v (i + 1) = u i := by simp [v, show i + 1 ≤ n + 1 by omega]
          have hv2 : v (i + 2) = u (i + 1) := by simp [v, show i + 2 ≤ n + 1 by omega]
          rw [hv1, hv2]
        rw [hsplit, hmid]
        linarith [abs_nonneg (f (v 1) - f (v 0)), abs_nonneg (f (v (n + 2)) - f (v (n + 1)))]
      have hlt_real : (eVariationOn f (Icc (r k) (s k))).toReal - η / K ≤
          ∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)| := by
        have hsum_eq : ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i)) =
            ENNReal.ofReal (∑ i ∈ Finset.range n, |f (u (i + 1)) - f (u i)|) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ => abs_nonneg _]
          exact Finset.sum_congr rfl fun i _ => by rw [edist_dist, Real.dist_eq]
        rw [hsum_eq] at hlt_u
        by_cases hneg : (eVariationOn f (Icc (r k) (s k))).toReal - η / K ≤ 0
        · exact hneg.trans (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        · exact ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg (le_of_not_ge hneg)).mp hlt_u).le
      refine ⟨n + 2, v, hv_mono, hv_mem, rfl, by simp [v], hlt_real.trans hsum_u_le⟩
  choose m v hv_mono hv_mem hv0 hvm hv_approx using happrox
  -- Combine all positive-increment subintervals across `k : Fin K` via `code (k, i) = k * M + i`
  let M : ℕ := (Finset.univ.sup m) + 1
  have hMpos : 0 < M := Nat.succ_pos _
  have hm_lt : ∀ k : Fin K, m k < M := fun k =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ k))
  let S : Finset ℕ := Finset.univ.biUnion fun k : Fin K =>
    ((Finset.range (m k)).filter fun i => 0 < f (v k (i + 1)) - f (v k i)).image
      (fun i => M * k.1 + i)
  let e : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  have he_mem : ∀ j, e j ∈ S := fun j => S.orderEmbOfFin_mem rfl j
  have hdiv_lt : ∀ c ∈ S, c / M < K := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨k, _, hck⟩
    rcases Finset.mem_image.mp hck with ⟨i, hi, rfl⟩
    have hi_M : i < M := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans (hm_lt k)
    rw [Nat.mul_add_div hMpos, Nat.div_eq_of_lt hi_M, add_zero]
    exact k.2
  have hdecode : ∀ c (hc : c ∈ S),
      c % M < m ⟨c / M, hdiv_lt c hc⟩ ∧
      0 < f (v ⟨c / M, hdiv_lt c hc⟩ (c % M + 1)) - f (v ⟨c / M, hdiv_lt c hc⟩ (c % M)) := by
    intro c hc
    rcases Finset.mem_biUnion.mp hc with ⟨k, _, hck⟩
    rcases Finset.mem_image.mp hck with ⟨i, hi, rfl⟩
    have hi_r : i < m k := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
    have hi_pos : 0 < f (v k (i + 1)) - f (v k i) := (Finset.mem_filter.mp hi).2
    have hi_M : i < M := hi_r.trans (hm_lt k)
    have hdiv : (M * k.1 + i) / M = k.1 := by
      rw [Nat.mul_add_div hMpos, Nat.div_eq_of_lt hi_M, add_zero]
    have hmod : (M * k.1 + i) % M = i := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi_M]
    refine ⟨?_, ?_⟩
    · simp only [hdiv, hmod, Fin.eta]; exact hi_r
    · simp only [hdiv, hmod, Fin.eta]; exact hi_pos
  let kOf : Fin S.card → Fin K := fun j => ⟨e j / M, hdiv_lt _ (he_mem j)⟩
  let iOf : Fin S.card → ℕ := fun j => e j % M
  let r' : Fin S.card → ℝ := fun j => v (kOf j) (iOf j)
  let s' : Fin S.card → ℝ := fun j => v (kOf j) (iOf j + 1)
  have hrs' : ∀ j, r' j ∈ Icc t₀ t₁ ∧ s' j ∈ Icc t₀ t₁ ∧ r' j < s' j := by
    intro j
    have hpos : 0 < f (s' j) - f (r' j) := (hdecode _ (he_mem j)).2
    have hm1 := hv_mem (kOf j) (iOf j)
    have hm2 := hv_mem (kOf j) (iOf j + 1)
    have hle : r' j ≤ s' j := hv_mono (kOf j) (Nat.le_succ _)
    have hne : r' j ≠ s' j := fun heq => by rw [heq, sub_self] at hpos; exact lt_irrefl _ hpos
    exact ⟨⟨(hrs (kOf j)).1.1.trans hm1.1, hm1.2.trans (hrs (kOf j)).2.1.2⟩,
      ⟨(hrs (kOf j)).1.1.trans hm2.1, hm2.2.trans (hrs (kOf j)).2.1.2⟩, lt_of_le_of_ne hle hne⟩
  have hord' : ∀ j : Fin S.card, ∀ hj : j.1 + 1 < S.card, s' j ≤ r' ⟨j.1 + 1, hj⟩ := by
    intro j hj
    have hlt : e j < e ⟨j.1 + 1, hj⟩ := e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self j.1))
    have hdiv_le : e j / M ≤ e ⟨j.1 + 1, hj⟩ / M := Nat.div_le_div_right hlt.le
    rcases hdiv_le.eq_or_lt with hdeq | hdlt
    · have hk_eq : kOf j = kOf ⟨j.1 + 1, hj⟩ := Fin.ext hdeq
      have hmod_lt : iOf j < iOf ⟨j.1 + 1, hj⟩ := by
        have h1 := Nat.div_add_mod (e j) M
        have h2 := Nat.div_add_mod (e ⟨j.1 + 1, hj⟩) M
        rw [hdeq] at h1
        dsimp only [iOf]; omega
      simp only [s', r', hk_eq]
      exact hv_mono _ hmod_lt
    · have h1 : s' j ≤ s (kOf j) := (hv_mem (kOf j) (iOf j + 1)).2
      have h2 : s (kOf j) ≤ r (kOf ⟨j.1 + 1, hj⟩) :=
        ordered_interval_le (fun k => (hrs k).2.2) hord (Fin.mk_lt_mk.mpr hdlt)
      have h3 : r (kOf ⟨j.1 + 1, hj⟩) ≤ r' ⟨j.1 + 1, hj⟩ := (hv_mem _ _).1
      linarith
  have hS_sum : ∀ g : Fin K → ℕ → ℝ,
      ∑ j : Fin S.card, g (kOf j) (iOf j) =
        ∑ k : Fin K, ∑ i ∈ (Finset.range (m k)).filter
          (fun i => 0 < f (v k (i + 1)) - f (v k i)), g k i := by
    intro g
    have hdisj_bi : Set.PairwiseDisjoint (↑(Finset.univ : Finset (Fin K)) : Set (Fin K))
        (fun k : Fin K =>
          ((Finset.range (m k)).filter fun i => 0 < f (v k (i + 1)) - f (v k i)).image
            (fun i => M * k.1 + i)) := by
      intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro c hc₁ hc₂
      rcases Finset.mem_image.mp hc₁ with ⟨i₁, hi₁, rfl⟩
      rcases Finset.mem_image.mp hc₂ with ⟨i₂, hi₂, heq⟩
      have hi₁_M : i₁ < M := (Finset.mem_range.mp (Finset.mem_filter.mp hi₁).1).trans (hm_lt k₁)
      have hi₂_M : i₂ < M := (Finset.mem_range.mp (Finset.mem_filter.mp hi₂).1).trans (hm_lt k₂)
      have hdiv : (M * k₁.1 + i₁) / M = (M * k₂.1 + i₂) / M := congrArg (· / M) heq.symm
      rw [Nat.mul_add_div hMpos, Nat.div_eq_of_lt hi₁_M, add_zero,
        Nat.mul_add_div hMpos, Nat.div_eq_of_lt hi₂_M, add_zero] at hdiv
      exact hne (Fin.ext hdiv)
    have h1 : ∑ j : Fin S.card, g (kOf j) (iOf j) =
        ∑ c ∈ S, (if h : c / M < K then g ⟨c / M, h⟩ (c % M) else 0) := by
      refine Finset.sum_bij (fun j _ => e j) (fun j _ => he_mem j)
        (fun _ _ _ _ h => e.injective h) ?_ ?_
      · intro c hc
        have hc' : c ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hc
        obtain ⟨j, rfl⟩ := hc'
        exact ⟨j, Finset.mem_univ j, rfl⟩
      · intro j _
        have hlt : e j / M < K := hdiv_lt _ (he_mem j)
        simp only [hlt, ↓reduceDIte, kOf, iOf]
    rw [h1, Finset.sum_biUnion hdisj_bi]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun i hi => ?_
      have hi_M : i < M := (Finset.mem_range.mp (Finset.mem_filter.mp hi).1).trans (hm_lt k)
      have hdiv : (M * k.1 + i) / M = k.1 := by
        rw [Nat.mul_add_div hMpos, Nat.div_eq_of_lt hi_M, add_zero]
      have hmod : (M * k.1 + i) % M = i := by
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi_M]
      simp [hdiv, hmod, k.2]
    · intro i₁ _ i₂ _ heq; dsimp only at heq; omega
  have hlen' : ∑ j : Fin S.card, (s' j - r' j) < δ := by
    have h1 := hS_sum (fun k i => v k (i + 1) - v k i)
    simp only [s', r'] at h1 ⊢
    rw [h1]
    have h2 : ∑ k : Fin K, ∑ i ∈ (Finset.range (m k)).filter
        (fun i => 0 < f (v k (i + 1)) - f (v k i)), (v k (i + 1) - v k i) ≤
        ∑ k : Fin K, (s k - r k) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hle_k : ∑ i ∈ (Finset.range (m k)).filter
          (fun i => 0 < f (v k (i + 1)) - f (v k i)), (v k (i + 1) - v k i) ≤
          ∑ i ∈ Finset.range (m k), (v k (i + 1) - v k i) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          sub_nonneg.mpr (hv_mono k (Nat.le_succ i))
      rw [Finset.sum_range_sub (v k) (m k), hvm k, hv0 k] at hle_k
      exact hle_k
    linarith
  have hpos_sum_lt :
      ∑ k : Fin K, ∑ i ∈ Finset.range (m k), max (f (v k (i + 1)) - f (v k i)) 0 < ε := by
    have heq_pos : ∀ k : Fin K,
        ∑ i ∈ Finset.range (m k), max (f (v k (i + 1)) - f (v k i)) 0 =
          ∑ i ∈ (Finset.range (m k)).filter
            (fun i => 0 < f (v k (i + 1)) - f (v k i)), (f (v k (i + 1)) - f (v k i)) := by
      intro k
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hpos : 0 < f (v k (i + 1)) - f (v k i)
      · simp [hpos, max_eq_left hpos.le]
      · simp [hpos, max_eq_right (not_lt.mp hpos)]
    simp_rw [heq_pos]
    rw [← hS_sum (fun k i => f (v k (i + 1)) - f (v k i))]
    exact hA S.card r' s' hrs' hord' hlen'
  have hbound : ∑ k : Fin K,
      ((∑ i ∈ Finset.range (m k), |f (v k (i + 1)) - f (v k i)|) + (f (s k) - f (r k))) <
      2 * ε := by
    have hstep : ∀ k : Fin K,
        (∑ i ∈ Finset.range (m k), |f (v k (i + 1)) - f (v k i)|) + (f (s k) - f (r k)) =
          2 * ∑ i ∈ Finset.range (m k), max (f (v k (i + 1)) - f (v k i)) 0 := by
      intro k
      rw [← hv0 k, ← hvm k, ← Finset.sum_range_sub (fun i => f (v k i)) (m k),
        ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (f (v k (i + 1)) - f (v k i)) with hge | hle'
      · rw [abs_of_nonneg hge, max_eq_left hge]; ring
      · rw [abs_of_nonpos hle', max_eq_right hle']; ring
    simp_rw [hstep, ← Finset.mul_sum]
    linarith
  have hsum_approx :
      ∑ k : Fin K, ((eVariationOn f (Icc (r k) (s k))).toReal + (f (s k) - f (r k))) - η ≤
        ∑ k : Fin K,
          ((∑ i ∈ Finset.range (m k), |f (v k (i + 1)) - f (v k i)|) + (f (s k) - f (r k))) := by
    have hK_cancel : ∑ _k : Fin K, (η / (K : ℝ)) = η := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt hKpos]
    rw [← hK_cancel, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    linarith [hv_approx k]
  linarith

/-- Definition 2.2: Equivalence of the four characterizations of real-valued absolutely upper
semicontinuous functions on `[t₀, t₁]`. -/
theorem realAUC_tfae {t₀ t₁ : ℝ} (h : t₀ ≤ t₁) (f : ℝ → ℝ) :
    List.TFAE [
      ∀ ε > 0, ∃ δ > 0, ∀ (K : ℕ) (r s : Fin K → ℝ),
        (∀ k, r k ∈ Icc t₀ t₁ ∧ s k ∈ Icc t₀ t₁ ∧ r k < s k) →
        (∀ k : Fin K, ∀ hk : k.1 + 1 < K, s k ≤ r ⟨k.1 + 1, hk⟩) →
        (∑ k, (s k - r k)) < δ → (∑ k, (f (s k) - f (r k))) < ε,
      IsRealAUC t₀ t₁ f,
      (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ f t) ∧
        IntegrableOn (deriv f) (Icc t₀ t₁) volume ∧
        ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → f s - f r ≤ ∫ t in r..s, deriv f t,
      BoundedVariationOn f (Icc t₀ t₁) ∧
        AntitoneOn (fun t => f t - ∫ s in t₀..t, deriv f s) (Icc t₀ t₁)
    ] := by
  tfae_have 4 → 3 := by
    rintro ⟨hf_bv, hfs_anti⟩
    have hdiff := bv_ae_differentiableAt_Icc h hf_bv
    have hint := bv_integrableOn_deriv_Icc h hf_bv
    have hint_iv : IntervalIntegrable (deriv f) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hint
    refine ⟨hdiff, hint, fun r hr s hs hrs => ?_⟩
    have hanti : f s - ∫ u in t₀..s, deriv f u ≤ f r - ∫ u in t₀..r, deriv f u :=
      hfs_anti hr hs hrs
    have hsplit : (∫ u in t₀..r, deriv f u) + (∫ u in r..s, deriv f u) =
        ∫ u in t₀..s, deriv f u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hint_iv.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le h]; exact Icc_subset_Icc_right hr.2))
        (hint_iv.mono_set (by rw [uIcc_of_le hrs, uIcc_of_le h]; exact Icc_subset_Icc hr.1 hs.2))
    linarith
  tfae_have 3 → 2 := by
    rintro ⟨_, hint, hle⟩
    rw [isRealAUC_iff]
    exact ⟨deriv f, hint, hle⟩
  tfae_have 2 → 1 := by
    intro hauc ε hε
    rw [isRealAUC_iff] at hauc
    obtain ⟨g, hg_int, hle⟩ := hauc
    have hg_iv : IntervalIntegrable g volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr hg_int
    let G : ℝ → ℝ := fun t => ∫ u in t₀..t, g u
    have hG_ac : AbsolutelyContinuousOnInterval G t₀ t₁ :=
      hg_iv.absolutelyContinuousOnInterval_intervalIntegral left_mem_uIcc
    obtain ⟨δ, hδ, hG_ed⟩ := (absolutelyContinuousOnInterval_iff G t₀ t₁).mp hG_ac ε hε
    refine ⟨δ, hδ, fun K r s hrs hord hlen => ?_⟩
    let E : ℕ × (ℕ → ℝ × ℝ) :=
      (K, fun i => if hi : i < K then (r ⟨i, hi⟩, s ⟨i, hi⟩) else (t₀, t₀))
    have hE_disj : E ∈ AbsolutelyContinuousOnInterval.disjWithin t₀ t₁ := by
      refine ⟨fun i hi => ?_, ?_⟩
      · have hi' : i < K := Finset.mem_range.mp hi
        simp only [E, hi', ↓reduceDIte, uIcc_of_le h]
        exact ⟨(hrs ⟨i, hi'⟩).1, (hrs ⟨i, hi'⟩).2.1⟩
      · intro i hi j hj hij
        have hi' : i < K := Finset.mem_range.mp hi
        have hj' : j < K := Finset.mem_range.mp hj
        change Disjoint (uIoc (E.2 i).1 (E.2 i).2) (uIoc (E.2 j).1 (E.2 j).2)
        simp only [E, hi', hj', ↓reduceDIte]
        rw [uIoc_of_le (hrs ⟨i, hi'⟩).2.2.le, uIoc_of_le (hrs ⟨j, hj'⟩).2.2.le, Set.disjoint_left]
        intro x hxi hxj
        rcases lt_or_gt_of_ne hij with hlt | hgt
        · have h1 := ordered_interval_le (fun k => (hrs k).2.2) hord
            (a := ⟨i, hi'⟩) (b := ⟨j, hj'⟩) (Fin.mk_lt_mk.mpr hlt)
          linarith [hxi.2, hxj.1, h1]
        · have h1 := ordered_interval_le (fun k => (hrs k).2.2) hord
            (a := ⟨j, hj'⟩) (b := ⟨i, hi'⟩) (Fin.mk_lt_mk.mpr hgt)
          linarith [hxj.2, hxi.1, h1]
    have hE_len : ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 = ∑ k : Fin K, (s k - r k) := by
      rw [show E.1 = K from rfl, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [E, k.2, ↓reduceDIte, Real.dist_eq, Fin.eta]
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hrs k).2.2.le)]
    have hG_lt := hG_ed E hE_disj (hE_len.symm ▸ hlen)
    have hG_sum : ∑ k : Fin K, (G (s k) - G (r k)) ≤
        ∑ i ∈ Finset.range E.1, dist (G (E.2 i).1) (G (E.2 i).2) := by
      rw [show E.1 = K from rfl, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_le_sum fun k _ => ?_
      simp only [E, k.2, ↓reduceDIte, Real.dist_eq, Fin.eta]
      rw [abs_sub_comm]
      exact le_abs_self _
    have hf_le_G : ∑ k : Fin K, (f (s k) - f (r k)) ≤ ∑ k : Fin K, (G (s k) - G (r k)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have h1 := hle (r k) (hrs k).1 (s k) (hrs k).2.1 (hrs k).2.2.le
      have h2 : G (s k) - G (r k) = ∫ u in r k..s k, g u := by
        have hsplit : (∫ u in t₀..r k, g u) + (∫ u in r k..s k, g u) = ∫ u in t₀..s k, g u :=
          intervalIntegral.integral_add_adjacent_intervals
            (hg_iv.mono_set (by
              rw [uIcc_of_le (hrs k).1.1, uIcc_of_le h]; exact Icc_subset_Icc_right (hrs k).1.2))
            (hg_iv.mono_set (by
              rw [uIcc_of_le (hrs k).2.2.le, uIcc_of_le h]
              exact Icc_subset_Icc (hrs k).1.1 (hrs k).2.1.2))
        linarith
      linarith
    linarith
  tfae_have 1 → 4 := by
    intro hA
    have hbv : BoundedVariationOn f (Icc t₀ t₁) := boundedVariationOn_of_aucA h hA
    refine ⟨hbv, ?_⟩
    let V : ℝ → ℝ := fun t => (eVariationOn f (Icc t₀ t)).toReal
    let p : ℝ → ℝ := fun t => (V t + f t) / 2
    let q : ℝ → ℝ := fun t => (V t - f t) / 2
    have hV_sub : ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s →
        V s - V r = (eVariationOn f (Icc r s)).toReal := by
      intro r hr s hs hrs
      have hadd : eVariationOn f (Icc t₀ r) + eVariationOn f (Icc r s) =
          eVariationOn f (Icc t₀ s) := by
        have h1 := eVariationOn.Icc_add_Icc f (s := univ) hr.1 hrs (mem_univ r)
        simpa [univ_inter] using h1
      have hfin1 : eVariationOn f (Icc t₀ r) ≠ ⊤ := hbv.mono (Icc_subset_Icc_right hr.2)
      have hfin2 : eVariationOn f (Icc r s) ≠ ⊤ := hbv.mono (Icc_subset_Icc hr.1 hs.2)
      have hto : V s = V r + (eVariationOn f (Icc r s)).toReal := by
        dsimp only [V]
        rw [← hadd, ENNReal.toReal_add hfin1 hfin2]
      linarith
    have hdist_le : ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → |f s - f r| ≤ V s - V r := by
      intro r hr s hs hrs
      rw [hV_sub r hr s hs hrs]
      have hle := eVariationOn.edist_le f (s := Icc r s) ⟨le_rfl, hrs⟩ ⟨hrs, le_rfl⟩
      rw [edist_dist, Real.dist_eq, abs_sub_comm] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal (hbv.mono (Icc_subset_Icc hr.1 hs.2))).mp hle
    have hp_mono : MonotoneOn p (Icc t₀ t₁) := fun r hr s hs hrs => by
      have h1 := (abs_le.mp (hdist_le r hr s hs hrs)).1
      dsimp only [p]; linarith
    have hq_mono : MonotoneOn q (Icc t₀ t₁) := fun r hr s hs hrs => by
      have h1 := (abs_le.mp (hdist_le r hr s hs hrs)).2
      dsimp only [q]; linarith
    have hp_ac : AbsolutelyContinuousOnInterval p t₀ t₁ := by
      rw [absolutelyContinuousOnInterval_iff]
      intro ε hε
      obtain ⟨δ, hδ, hA_half⟩ := hA (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun E hE hElen => ?_⟩
      obtain ⟨K, r, s, hrs, hord, hlen_eq, hp_eq⟩ := exists_sorted_of_mem_disjWithin h hE
      rw [← hp_eq p hp_mono]
      have hsum_le := sum_variation_add_inc_le_of_aucA hbv hA_half hrs hord (hlen_eq.symm ▸ hElen)
      have hp_sum : ∑ k : Fin K, (p (s k) - p (r k)) =
          (1 / 2 : ℝ) * ∑ k : Fin K,
            ((eVariationOn f (Icc (r k) (s k))).toReal + (f (s k) - f (r k))) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hV := hV_sub (r k) (hrs k).1 (s k) (hrs k).2.1 (hrs k).2.2.le
        dsimp only [p]; linarith
      rw [hp_sum]
      linarith
    have hp_diff := bv_ae_differentiableAt_Icc h (W11_subset_BV h hp_ac)
    have hq_bv : BoundedVariationOn q (Icc t₀ t₁) := by
      have hq_bdd : ∀ t ∈ Icc t₀ t₁, |q t| ≤ max |q t₀| |q t₁| := fun t ht =>
        abs_le.mpr ⟨(neg_le_neg (le_max_left _ _)).trans ((neg_abs_le (q t₀)).trans
          (hq_mono ⟨le_rfl, h⟩ ht ht.1)), (hq_mono ht ⟨h, le_rfl⟩ ht.2).trans
          ((le_abs_self (q t₁)).trans (le_max_right _ _))⟩
      exact hq_mono.boundedVariationOn hq_bdd
    have hq_diff := bv_ae_differentiableAt_Icc h hq_bv
    have hp_int : IntervalIntegrable (deriv p) volume t₀ t₁ := hp_ac.intervalIntegrable_deriv
    have hq_int : IntervalIntegrable (deriv q) volume t₀ t₁ :=
      (by rwa [uIcc_of_le h] : MonotoneOn q (uIcc t₀ t₁)).intervalIntegrable_deriv
    have hf_int : IntervalIntegrable (deriv f) volume t₀ t₁ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le h).mpr (bv_integrableOn_deriv_Icc h hbv)
    have hderiv_sub : ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), deriv f t = deriv p t - deriv q t := by
      filter_upwards [hp_diff, hq_diff] with t hdp hdq
      have hfeq : f = fun s => p s - q s := by ext s; dsimp only [p, q]; ring
      rw [hfeq]
      exact (hdp.hasDerivAt.sub hdq.hasDerivAt).deriv
    intro r hr s hs hrs
    have hp_sub : ∫ u in r..s, deriv p u = p s - p r := by
      have hmono : uIcc r s ⊆ uIcc t₀ t₁ := by
        rw [uIcc_of_le hrs, uIcc_of_le h]; exact Icc_subset_Icc hr.1 hs.2
      exact (hp_ac.mono hmono).integral_deriv_eq_sub
    have hq_sub : ∫ u in r..s, deriv q u ≤ q s - q r := by
      have hq_rs : MonotoneOn q (uIcc r s) := by
        rw [uIcc_of_le hrs]; exact hq_mono.mono (Icc_subset_Icc hr.1 hs.2)
      have hmem := hq_rs.intervalIntegral_deriv_mem_uIcc
      rw [uIcc_of_le (sub_nonneg.mpr (hq_mono hr hs hrs))] at hmem
      exact hmem.2
    have hsub_int : ∫ u in r..s, deriv f u =
        (∫ u in r..s, deriv p u) - (∫ u in r..s, deriv q u) := by
      have hmono : uIcc r s ⊆ uIcc t₀ t₁ := by
        rw [uIcc_of_le hrs, uIcc_of_le h]; exact Icc_subset_Icc hr.1 hs.2
      rw [← intervalIntegral.integral_sub (hp_int.mono_set hmono) (hq_int.mono_set hmono)]
      refine intervalIntegral.integral_congr_ae ?_
      rw [ae_restrict_iff' measurableSet_Icc] at hderiv_sub
      filter_upwards [hderiv_sub] with u hu hmem
      rw [uIoc_of_le hrs] at hmem
      exact hu ⟨hr.1.trans hmem.1.le, hmem.2.trans hs.2⟩
    have hf_le_int : f s - f r ≤ ∫ u in r..s, deriv f u := by
      have h1 : f s - f r = (p s - p r) - (q s - q r) := by dsimp only [p, q]; ring
      linarith
    have hsplit : (∫ u in t₀..r, deriv f u) + (∫ u in r..s, deriv f u) =
        ∫ u in t₀..s, deriv f u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hf_int.mono_set (by rw [uIcc_of_le hr.1, uIcc_of_le h]; exact Icc_subset_Icc_right hr.2))
        (hf_int.mono_set (by rw [uIcc_of_le hrs, uIcc_of_le h]; exact Icc_subset_Icc hr.1 hs.2))
    linarith
  tfae_finish

/-- Convenience projections from `IsRealAUC` via `realAUC_tfae`. -/
theorem IsRealAUC.boundedVariationOn {t₀ t₁ : ℝ} {f : ℝ → ℝ} (h : t₀ ≤ t₁)
    (hf : IsRealAUC t₀ t₁ f) : BoundedVariationOn f (Icc t₀ t₁) := by
  have h4 : BoundedVariationOn f (Icc t₀ t₁) ∧
      AntitoneOn (fun t => f t - ∫ s in t₀..t, deriv f s) (Icc t₀ t₁) :=
    ((realAUC_tfae h f).out 2 4).mp hf
  exact h4.1

theorem IsRealAUC.antitoneOn_singularPart {t₀ t₁ : ℝ} {f : ℝ → ℝ} (h : t₀ ≤ t₁)
    (hf : IsRealAUC t₀ t₁ f) :
    AntitoneOn (fun t => f t - ∫ s in t₀..t, deriv f s) (Icc t₀ t₁) := by
  have h4 : BoundedVariationOn f (Icc t₀ t₁) ∧
      AntitoneOn (fun t => f t - ∫ s in t₀..t, deriv f s) (Icc t₀ t₁) :=
    ((realAUC_tfae h f).out 2 4).mp hf
  exact h4.2

theorem IsRealAUC.ae_differentiableAt {t₀ t₁ : ℝ} {f : ℝ → ℝ} (h : t₀ ≤ t₁)
    (hf : IsRealAUC t₀ t₁ f) :
    ∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ f t := by
  have h3 : (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ f t) ∧
      IntegrableOn (deriv f) (Icc t₀ t₁) volume ∧
      ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → f s - f r ≤ ∫ t in r..s, deriv f t :=
    ((realAUC_tfae h f).out 2 3).mp hf
  exact h3.1

theorem IsRealAUC.integrableOn_deriv {t₀ t₁ : ℝ} {f : ℝ → ℝ} (h : t₀ ≤ t₁)
    (hf : IsRealAUC t₀ t₁ f) :
    IntegrableOn (deriv f) (Icc t₀ t₁) volume := by
  have h3 : (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ f t) ∧
      IntegrableOn (deriv f) (Icc t₀ t₁) volume ∧
      ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → f s - f r ≤ ∫ t in r..s, deriv f t :=
    ((realAUC_tfae h f).out 2 3).mp hf
  exact h3.2.1

theorem IsRealAUC.sub_le_integral_deriv {t₀ t₁ : ℝ} {f : ℝ → ℝ} (h : t₀ ≤ t₁)
    (hf : IsRealAUC t₀ t₁ f) {r s : ℝ} (hr : r ∈ Icc t₀ t₁) (hs : s ∈ Icc t₀ t₁) (hrs : r ≤ s) :
    f s - f r ≤ ∫ t in r..s, deriv f t := by
  have h3 : (∀ᵐ t ∂volume.restrict (Icc t₀ t₁), DifferentiableAt ℝ f t) ∧
      IntegrableOn (deriv f) (Icc t₀ t₁) volume ∧
      ∀ r ∈ Icc t₀ t₁, ∀ s ∈ Icc t₀ t₁, r ≤ s → f s - f r ≤ ∫ t in r..s, deriv f t :=
    ((realAUC_tfae h f).out 2 3).mp hf
  exact h3.2.2 r hr s hs hrs

/-! ### Example 2.6 (scalar): Cantor and reverse Cantor functions -/

/-- The reverse Cantor function `t ↦ c(1 - t)` on `[0, 1]` (Example 2.6). -/
def reverseCantor (t : ℝ) : ℝ := TauCeti.cantorFunction (1 - t)

theorem reverseCantor_def :
    reverseCantor = fun t => TauCeti.cantorFunction (1 - t) := by rfl

@[simp]
theorem reverseCantor_apply (t : ℝ) :
    reverseCantor t = TauCeti.cantorFunction (1 - t) := by rfl

/-- Example 2.6 (part 1): The Cantor function belongs to `BV([0, 1], ℝ) \ AUC([0, 1], ℝ)`. -/
theorem cantor_mem_BV_not_AUC :
    BoundedVariationOn TauCeti.cantorFunction (Icc (0 : ℝ) 1) ∧
      ¬ IsRealAUC 0 1 TauCeti.cantorFunction := by
  refine ⟨TauCeti.boundedVariationOn_cantorFunction.mono (subset_univ _), fun hauc => ?_⟩
  have hle := hauc.sub_le_integral_deriv (by norm_num) (left_mem_Icc.mpr (by norm_num))
    (right_mem_Icc.mpr (by norm_num)) (by norm_num)
  have hderiv_zero : ∫ t in (0 : ℝ)..1, deriv TauCeti.cantorFunction t = 0 := by
    have hae : ∀ᵐ t ∂volume, deriv TauCeti.cantorFunction t = 0 :=
      TauCeti.ae_hasDerivAt_cantorFunction.mono fun t ht => ht.deriv
    calc
      ∫ t in (0 : ℝ)..1, deriv TauCeti.cantorFunction t
        = ∫ _t in (0 : ℝ)..1, (0 : ℝ) :=
          intervalIntegral.integral_congr_ae (hae.mono fun t ht _ => ht)
      _ = 0 := by simp
  rw [TauCeti.cantorFunction_one, TauCeti.cantorFunction_zero, hderiv_zero] at hle
  linarith

/-- Example 2.6 (part 2): The reverse Cantor function belongs to
`AUC([0, 1], ℝ) \ W^{1,1}([0, 1], ℝ)`. -/
theorem reverseCantor_mem_AUC_not_W11 :
    IsRealAUC 0 1 reverseCantor ∧ ¬ AbsolutelyContinuousOnInterval reverseCantor 0 1 := by
  constructor
  · rw [isRealAUC_iff]
    refine ⟨fun _ => 0, integrableOn_zero, fun r _ s _ hrs => ?_⟩
    simp only [intervalIntegral.integral_zero, reverseCantor_apply]
    have hanti : TauCeti.cantorFunction (1 - s) ≤ TauCeti.cantorFunction (1 - r) :=
      TauCeti.monotone_cantorFunction (by linarith)
    linarith
  · intro hac
    have hcantor_ac : AbsolutelyContinuousOnInterval TauCeti.cantorFunction 0 1 := by
      rw [absolutelyContinuousOnInterval_iff]
      intro ε hε
      obtain ⟨δ, hδ, hrc⟩ := (absolutelyContinuousOnInterval_iff reverseCantor 0 1).mp hac ε hε
      refine ⟨δ, hδ, fun E hE hElen => ?_⟩
      let E' : ℕ × (ℕ → ℝ × ℝ) := (E.1, fun i => (1 - (E.2 i).1, 1 - (E.2 i).2))
      have hE'_disj : E' ∈ AbsolutelyContinuousOnInterval.disjWithin 0 1 := by
        refine ⟨fun i hi => ?_, ?_⟩
        · have h1 := hE.1 i hi
          rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at h1 ⊢
          exact ⟨⟨by linarith [h1.1.2], by linarith [h1.1.1]⟩,
            ⟨by linarith [h1.2.2], by linarith [h1.2.1]⟩⟩
        · intro i hi j hj hij
          have hpd : Disjoint (uIoc (E.2 i).1 (E.2 i).2) (uIoc (E.2 j).1 (E.2 j).2) :=
            hE.2 hi hj hij
          change Disjoint (uIoc (E'.2 i).1 (E'.2 i).2) (uIoc (E'.2 j).1 (E'.2 j).2)
          rw [Set.disjoint_left] at hpd ⊢
          intro x hxi hxj
          simp only [E', uIoc, mem_Ioc] at hxi hxj
          have hmin_eq : ∀ a b : ℝ, min (1 - a) (1 - b) = 1 - max a b := fun a b => by
            rcases le_total a b with hab | hab
            · rw [max_eq_right hab, min_eq_right (by linarith)]
            · rw [max_eq_left hab, min_eq_left (by linarith)]
          have hmax_eq : ∀ a b : ℝ, max (1 - a) (1 - b) = 1 - min a b := fun a b => by
            rcases le_total a b with hab | hab
            · rw [min_eq_left hab, max_eq_left (by linarith)]
            · rw [min_eq_right hab, max_eq_right (by linarith)]
          rw [hmin_eq, hmax_eq] at hxi hxj
          let y := (max (min (E.2 i).1 (E.2 i).2) (min (E.2 j).1 (E.2 j).2) +
            min (max (E.2 i).1 (E.2 i).2) (max (E.2 j).1 (E.2 j).2)) / 2
          have hy_lt : max (min (E.2 i).1 (E.2 i).2) (min (E.2 j).1 (E.2 j).2) <
              min (max (E.2 i).1 (E.2 i).2) (max (E.2 j).1 (E.2 j).2) := by
            rw [max_lt_iff, lt_min_iff, lt_min_iff]
            exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
          exact hpd (show y ∈ uIoc (E.2 i).1 (E.2 i).2 by
            rw [uIoc, mem_Ioc]
            dsimp only [y]
            exact ⟨by linarith [le_max_left (min (E.2 i).1 (E.2 i).2) (min (E.2 j).1 (E.2 j).2)],
              by linarith [min_le_left (max (E.2 i).1 (E.2 i).2) (max (E.2 j).1 (E.2 j).2)]⟩)
            (show y ∈ uIoc (E.2 j).1 (E.2 j).2 by
              rw [uIoc, mem_Ioc]
              dsimp only [y]
              exact ⟨by linarith [le_max_right (min (E.2 i).1 (E.2 i).2) (min (E.2 j).1 (E.2 j).2)],
                by linarith [min_le_right (max (E.2 i).1 (E.2 i).2) (max (E.2 j).1 (E.2 j).2)]⟩)
      have hE'_len : ∑ i ∈ Finset.range E'.1, dist (E'.2 i).1 (E'.2 i).2 =
          ∑ i ∈ Finset.range E.1, dist (E.2 i).1 (E.2 i).2 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [E', Real.dist_eq]
        have hsub : 1 - (E.2 i).1 - (1 - (E.2 i).2) = -((E.2 i).1 - (E.2 i).2) := by ring
        rw [hsub, abs_neg]
      have hres := hrc E' hE'_disj (hE'_len.symm ▸ hElen)
      have hsum_eq : ∑ i ∈ Finset.range E.1, dist (TauCeti.cantorFunction (E.2 i).1)
          (TauCeti.cantorFunction (E.2 i).2) =
          ∑ i ∈ Finset.range E'.1, dist (reverseCantor (E'.2 i).1) (reverseCantor (E'.2 i).2) :=
        Finset.sum_congr rfl fun i _ => by simp [E', reverseCantor_apply]
      rw [hsum_eq]
      exact hres
    exact TauCeti.not_absolutelyContinuousOnInterval_cantorFunction hcantor_ac

end Papers.arxiv_2412_16347
