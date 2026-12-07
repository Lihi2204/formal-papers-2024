module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_16319.Caratheodory.FeatureSpace
public import Papers.arxiv_2405_16319.Defs
public import Papers.arxiv_2405_16319.DirectPassage.GradedLex

import Papers.arxiv_2405_16319.DirectPassage.Projections
import Papers.arxiv_2405_16319.NecessaryConditions

import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.Analysis.Matrix.PosSemidef.Basic
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Rescaling and Matrix-Valued Polynomial Multipliers for Complete Pick Pairs

Positive constant rescaling of diagonal holomorphic pairs, curve-limit monomial defect positivity,
coefficient dominance `kc a ≤ M * ℓc (a + b)`, and boundedness of matrix-valued polynomial
multipliers on `H_k ⊗ ℂ^J → H_ℓ ⊗ ℂ^J` for Section 5.4
(`arXiv:2405.16319v3`), proved under standard Lean axioms.

## Source correspondence
Cites `The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`:
* Proposition 5.17 (autopolyn) (lines 1956–1976):
  `posSemidef_monomial_defect_of_isCompletePickPair`,
  `posSemidef_inv_coeff_monomial_defect_of_normalized`,
  `monomial_coeff_le_of_isCompletePickPair`, `monomialShiftAdjoint`, `polyMultAdjoint`,
  `exists_posSemidef_polynomial_matrixMultiplier`,
  `exists_polynomial_multCLM_of_isCompletePickPair`,
  `exists_monomial_multCLM_norm_eq_of_normalized`,
  `opNorm_monomial_multCLM_eq_norm_of_normalized`.

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319

open Complex Filter Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder Submodule

/-! ### 1. Positive Constant Rescaling of Diagonal Holomorphic Pairs -/

section NormalizationRescaling
variable {g : ℕ}

private lemma posSemidef_const_mul {ι : Type*} {M : Matrix ι ι ℂ} {r : ℝ} (hr : 0 ≤ r)
    (hM : M.PosSemidef) : Matrix.PosSemidef fun i j ↦ (r : ℂ) * M i j :=
  RKHS.posSemidef_mul' (TauCeti.posSemidef_of_inner_eq (Φ₀ := fun _ : ι ↦ (Real.sqrt r : ℂ))
    fun _ _ ↦ by rw [RCLike.inner_apply, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt hr]) hM

/-- Normalizing a diagonal holomorphic kernel `k` by `(kc 0)⁻¹` yields a normalized diagonal
holomorphic kernel on `Ω`. -/
theorem IsDiagHolomorphicKernelOn.normalize {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) :
    IsNormalizedDiagHolomorphicKernelOn Ω (fun z w ↦ ((kc 0)⁻¹ : ℂ) * k z w)
      (fun a ↦ (kc 0)⁻¹ * kc a) := by
  refine isNormalizedDiagHolomorphicKernelOn_iff.mpr
    ⟨isDiagHolomorphicKernelOn_iff_diagConvDomain.mpr ⟨hk.isOpen, hk.isPreconnected, hk.zero_mem,
      fun a ↦ mul_pos (inv_pos.mpr (hk.coeff_pos 0)) (hk.coeff_pos a), fun x hx ↦ ?_,
      fun z hz w hw ↦ ?_⟩, inv_mul_cancel₀ (hk.coeff_pos 0).ne'⟩
  · obtain ⟨r, hr, hb⟩ :=
      Complex.diagConvDomain_eq_setOf_exists_ball_summable kc ▸ hk.subset_diagConvDomain hx
    rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable]
    exact ⟨r, hr, fun y hy ↦ ((hb y hy).mul_left |(kc 0)⁻¹|).congr fun _ ↦ by
      rw [abs_mul, mul_assoc]⟩
  · rw [hk.eq_diagSeriesKernel hz hw, Complex.diagSeriesKernel_def, Complex.diagSeriesKernel_def,
      ← tsum_mul_left]; exact tsum_congr fun _ ↦ by push_cast; ring

/-- Normalizing a complete Pick pair `(k, ℓ)` of diagonal holomorphic kernels on `Ω` preserves
`IsCompletePickPair`. -/
theorem isCompletePickPair_normalize {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)) :
    IsCompletePickPair (fun z w : Ω ↦ ((kc 0)⁻¹ : ℂ) * k z.1 w.1)
      (fun z w : Ω ↦ ((ℓc 0)⁻¹ : ℂ) * ℓ z.1 w.1) := by
  rcases isCompletePickPair_iff.mp hcp with ⟨_, _, hcp_int⟩
  refine isCompletePickPair_iff.mpr ⟨hk.normalize.isDiagHolomorphicKernelOn.posSemidef,
    hℓ.normalize.isDiagHolomorphicKernelOn.posSemidef, fun n N z W hP ↦ ?_⟩
  have hk0 := hk.coeff_pos 0; have hℓ0 := hℓ.coeff_pos 0
  have hk0c : (kc 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk0.ne'
  have hℓ0c : (ℓc 0 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℓ0.ne'
  let s : ℝ := Real.sqrt (ℓc 0 / kc 0)
  have hss : s * s = ℓc 0 / kc 0 := Real.mul_self_sqrt (div_nonneg hℓ0.le hk0.le)
  have hmul {M₁ M₂ : Matrix (Fin N) (Fin N) ℂ} (r : ℝ) :
      ((r : ℂ) • M₁) * ((r : ℂ) • M₂)ᴴ = ((r * r : ℝ) : ℂ) • (M₁ * M₂ᴴ) := by
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]; push_cast; rfl
  obtain ⟨Φ₀, hΦ₀_psd, hΦ₀_int⟩ := hcp_int n N z _ <| (show pickMatrix (fun x y : Ω ↦ k x.1 y.1)
      (fun x y : Ω ↦ ℓ x.1 y.1) z (fun i ↦ (s : ℂ) • W i) = fun p q ↦ (ℓc 0 : ℂ) * pickMatrix
        (fun x y : Ω ↦ ((kc 0)⁻¹ : ℂ) * k x.1 y.1)
        (fun x y : Ω ↦ ((ℓc 0)⁻¹ : ℂ) * ℓ x.1 y.1) z W p q by
      ext ⟨i, a⟩ ⟨j, b⟩; simp only [pickMatrix_apply, hmul, Matrix.smul_apply, smul_eq_mul, hss]
      push_cast; field_simp [hk0c, hℓ0c]) ▸ posSemidef_const_mul hℓ0.le hP
  refine ⟨fun x ↦ ((s⁻¹ : ℝ) : ℂ) • Φ₀ x, ?_, fun i ↦ by dsimp only; rw [hΦ₀_int i, smul_smul,
    ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (div_pos hℓ0 hk0)).ne',
    Complex.ofReal_one, one_smul]⟩
  exact (show matrixMultiplierDefect (fun x y : Ω ↦ ((kc 0)⁻¹ : ℂ) * k x.1 y.1)
      (fun x y : Ω ↦ ((ℓc 0)⁻¹ : ℂ) * ℓ x.1 y.1) (fun x ↦ ((s⁻¹ : ℝ) : ℂ) • Φ₀ x) =
      fun p q ↦ ((ℓc 0)⁻¹ : ℝ) * matrixMultiplierDefect
        (fun x y : Ω ↦ k x.1 y.1) (fun x y : Ω ↦ ℓ x.1 y.1) Φ₀ p q by
    ext ⟨x, a⟩ ⟨y, b⟩; simp only [matrixMultiplierDefect_apply, hmul, Matrix.smul_apply,
      smul_eq_mul, ← mul_inv, hss, inv_div]; push_cast; field_simp [hk0c, hℓ0c]) ▸
    posSemidef_const_mul (inv_nonneg.mpr hℓ0.le) hΦ₀_psd

end NormalizationRescaling

/-! ### 2. Curve Limit, Monomial Defect Positivity, and Coefficient Dominance -/

section MonomialDefectPositivity
variable {g : ℕ}

private lemma posSemidef_of_tendsto_pointwise {X κ : Type*} {l : Filter κ} [l.NeBot]
    {K : κ → X → X → ℂ} {L : X → X → ℂ} (hK : ∀ t, Matrix.PosSemidef (K t))
    (hlim : ∀ x y, Tendsto (fun t ↦ K t x y) l (𝓝 (L x y))) : Matrix.PosSemidef L := by
  have hh : (Matrix.of L).IsHermitian := by
    ext x y; exact tendsto_nhds_unique ((Complex.conjCLE.continuous.tendsto _).comp (hlim y x))
      ((hlim x y).congr fun t ↦ ((hK t).isHermitian.apply x y).symm)
  refine TauCeti.posSemidef_of_support_posSemidef _ hh fun c ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hh.submatrix Subtype.val) fun v ↦ ?_
  have hq : Tendsto (fun t ↦ star v ⬝ᵥ ((Matrix.of (K t)).submatrix Subtype.val
      Subtype.val).mulVec v) l (𝓝 (star v ⬝ᵥ ((Matrix.of L).submatrix Subtype.val
      Subtype.val).mulVec v)) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Matrix.of_apply, Finset.mul_sum]
    exact tendsto_finsetSum _ fun _ _ ↦ tendsto_finsetSum _ fun _ _ ↦
      tendsto_const_nhds.mul ((hlim _ _).mul tendsto_const_nhds)
  have hnn (t : κ) := RCLike.nonneg_iff.mp
    ((Matrix.posSemidef_iff_dotProduct_mulVec.mp ((hK t).submatrix Subtype.val)).2 v)
  exact RCLike.nonneg_iff.mpr ⟨ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp hq)
    (Eventually.of_forall fun t ↦ (hnn t).1), tendsto_nhds_unique
    (Complex.continuous_im.continuousAt.tendsto.comp hq)
    (tendsto_const_nhds.congr fun t ↦ (hnn t).2.symm)⟩

private lemma mem_diagConvDomain_of_nonneg_le {c₁ c₂ : (Fin g → ℕ) → ℝ} (h1 : ∀ a, 0 ≤ c₁ a)
    (hle : ∀ a, c₁ a ≤ c₂ a) {z : Fin g → ℂ} (hz : z ∈ Complex.diagConvDomain c₂) :
    z ∈ Complex.diagConvDomain c₁ := by
  rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable] at hz ⊢; obtain ⟨r, hr, hb⟩ := hz
  exact ⟨r, hr, fun y hy ↦ (hb y hy).of_nonneg_of_le (fun _ ↦ by positivity) fun a ↦
    mul_le_mul_of_nonneg_right (by rw [abs_of_nonneg (h1 a)]; exact (hle a).trans (le_abs_self _))
      (by positivity)⟩

private lemma hasSum_shift_mul {α : Type*} [CommSemiring α] [TopologicalSpace α]
    [IsTopologicalSemiring α] (b : Fin g → ℕ) (w : Fin g → α) (F : (Fin g → ℕ) → α) {s : α}
    (hs : HasSum (fun a : Fin g → ℕ ↦ F a * ∏ j : Fin g, w j ^ a j) s) :
    HasSum (fun c : Fin g → ℕ ↦ (if b ≤ c then F (c - b) else 0) * ∏ j : Fin g, w j ^ c j)
      ((∏ j : Fin g, w j ^ b j) * s) := by
  refine (Function.Injective.hasSum_iff (fun _ _ h ↦ funext fun j ↦
      Nat.add_right_cancel (congrFun h j) : Function.Injective (· + b)) fun c hc ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ (hc ⟨c - b, funext fun j ↦ Nat.sub_add_cancel (h j)⟩).elim,
      zero_mul]).mp ?_
  rw [show (fun c ↦ (if b ≤ c then F (c - b) else 0) * ∏ j, w j ^ c j) ∘ (· + b) =
      fun a ↦ (∏ j : Fin g, w j ^ b j) * (F a * ∏ j : Fin g, w j ^ a j) from funext fun a ↦ by
    have hpr : ∏ j, w j ^ (a + b) j = (∏ j, w j ^ b j) * ∏ j, w j ^ a j := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Pi.add_apply, add_comm, pow_add]
    simp only [Function.comp_apply, show b ≤ a + b from fun _ ↦ Nat.le_add_left _ _, ↓reduceIte,
      show a + b - b = a from funext fun _ ↦ Nat.add_sub_cancel _ _, hpr]; ring]
  exact hs.mul_left _

private lemma tendsto_inv_pow_mul_tsum {c : (Fin g → ℕ) → ℝ} (hc : ∀ u, 0 ≤ c u) {R : ℝ}
    (hR0 : 0 < R) {d : ℕ} {e : (Fin g → ℕ) → ℕ} (bp : Fin g → ℕ)
    (he : ∀ u, u ≠ bp → c u ≠ 0 → d < e u) (hsum : Summable fun u ↦ c u * R ^ e u)
    {term : ℝ → (Fin g → ℕ) → ℂ} {L : ℂ}
    (hterm : ∀ t ∈ Set.Ioo 0 R, Summable (term t) ∧ term t bp = L ∧
      ∀ u ≠ bp, ‖term t u‖ = (t ^ d)⁻¹ * (c u * t ^ e u)) :
    Tendsto (fun t : ℝ ↦ ∑' u, term t u) (𝓝[Set.Ioi 0] 0) (𝓝 L) := by
  classical
  let c' (u) : ℝ := if u = bp then 0 else c u
  have hsum' : Summable fun u ↦ c' u * R ^ e u := hsum.of_nonneg_of_le
    (fun u ↦ by dsimp [c']; split_ifs; · simp
                · exact mul_nonneg (hc u) (pow_nonneg hR0.le _))
    fun u ↦ by dsimp [c']; split_ifs <;> [simpa using mul_nonneg (hc u) (pow_nonneg hR0.le _); rfl]
  let M : ℝ := (R ^ d)⁻¹ * ∑' u, c' u * R ^ e u
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ (by
    simpa [zero_div, zero_mul] using (((continuousAt_id (x := (0 : ℝ))).div_const R).mul_const
      M).tendsto.mono_left nhdsWithin_le_nhds)
  filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hR0)] with t ht0 htR
  obtain ⟨hsm, hbp, hnorm⟩ := hterm t ⟨ht0, htR⟩
  have hsm_if : Summable fun u ↦ if u = bp then (0 : ℂ) else term t u :=
    (hsm.sub (hasSum_ite_eq bp (term t bp)).summable).congr fun u ↦ by split_ifs with h <;> simp [h]
  have hle (u) :
      ‖if u = bp then (0 : ℂ) else term t u‖ ≤ (t / R) * (R ^ d)⁻¹ * (c' u * R ^ e u) := by
    by_cases hub : u = bp; · simp [c', hub]
    simp only [c', hub, ↓reduceIte, hnorm u hub]; by_cases hcu : c u = 0; · simp [hcu]
    have hdu := he u hub hcu
    have hp (x : ℝ) (hx : x ≠ 0) : (x ^ d)⁻¹ * x ^ e u = x ^ (e u - d) := by
      conv_lhs => rw [← Nat.add_sub_of_le hdu.le, pow_add]
      rw [inv_mul_cancel_left₀ (pow_ne_zero d hx)]
    rw [mul_left_comm, hp t ht0.ne', ← div_mul_cancel₀ (t ^ (e u - d)) (pow_ne_zero _ hR0.ne'),
      ← div_pow, ← hp R hR0.ne']
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_of_le_one
      (div_nonneg ht0.le hR0.le) ((div_le_one hR0).mpr htR.le) (Nat.sub_pos_of_lt hdu).ne')
      (by positivity)) (hc u)).trans_eq (by ring)
  rw [show (∑' u, term t u) - L = ∑' u, if u = bp then 0 else term t u by
    rw [← hbp, ← (hsm.hasSum.sub (hasSum_ite_eq bp (term t bp))).tsum_eq]
    exact tsum_congr fun u ↦ by split_ifs with h <;> simp [h]]
  exact (norm_tsum_le_tsum_norm hsm_if.norm).trans ((hsm_if.norm.tsum_le_tsum hle
    (hsum'.mul_left ((t / R) * (R ^ d)⁻¹))).trans_eq
    (by simp only [M, ← tsum_mul_left]; exact tsum_congr fun _ ↦ by ring))

private lemma tendsto_diagSeriesKernel_curve [NeZero g] {fc : (Fin g → ℕ) → ℝ}
    (hfc_nn : ∀ u, 0 ≤ fc u) {R : ℝ} (hR0 : 0 < R) (hR1 : R < 1)
    (hRD : (fun _ : Fin g ↦ (R : ℂ)) ∈ Complex.diagConvDomain fc)
    {p : ℕ} (hfc_zero : ∀ u, (gradedLexEnum g).symm u < p → fc u = 0)
    {r : Fin g → ℕ} (hr_pos : ∀ j, 0 < r j)
    (hord : ∀ j, p < j →
      ∑ i : Fin g, gradedLexEnum g p i * r i < ∑ i : Fin g, gradedLexEnum g j i * r i) :
    let bp := gradedLexEnum g p; let dp := ∑ i : Fin g, bp i * r i
    let v : ℝ → (Fin g → ℂ) := fun t j ↦ (t : ℂ) ^ r j
    (∀ z ∈ Complex.diagConvDomain fc, Tendsto (fun t : ℝ ↦
        ((t ^ dp : ℝ) : ℂ)⁻¹ * Complex.diagSeriesKernel fc z (v t))
      (𝓝[Set.Ioi 0] 0) (𝓝 ((fc bp : ℂ) * ∏ j : Fin g, z j ^ bp j))) ∧
    Tendsto (fun t : ℝ ↦ ((t ^ (2 * dp) : ℝ) : ℂ)⁻¹ * Complex.diagSeriesKernel fc (v t) (v t))
      (𝓝[Set.Ioi 0] 0) (𝓝 (fc bp : ℂ)) := by
  intro bp dp v
  have hvn {t : ℝ} (ht0 : 0 ≤ t) (j : Fin g) : ‖v t j‖ = t ^ r j := by
    simp [v, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]
  have hvD {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) : v t ∈ Complex.diagConvDomain fc :=
    Complex.isCompleteReinhardt_iff.mp (Complex.isCompleteReinhardt_diagConvDomain fc) hRD fun j ↦
      by rw [hvn ht0 j, Complex.norm_real, Real.norm_of_nonneg hR0.le]
         exact (pow_le_of_le_one ht0 (htR.trans hR1.le) (hr_pos j).ne').trans htR
  have hvRD := hvD hR0.le le_rfl
  have hpv (t : ℝ) (u : Fin g → ℕ) :
      ∏ j : Fin g, starRingEnd ℂ (v t j) ^ u j = ((t ^ (∑ j : Fin g, u j * r j) : ℝ) : ℂ) := by
    push_cast; rw [← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl fun j _ ↦ by
      dsimp only [v]; rw [map_pow, Complex.conj_ofReal, ← pow_mul, mul_comm]
  have hpvv (t : ℝ) (u : Fin g → ℕ) : ∏ j : Fin g, (v t j * starRingEnd ℂ (v t j)) ^ u j =
      ((t ^ (2 * ∑ j : Fin g, u j * r j) : ℝ) : ℂ) := by
    push_cast; rw [Finset.mul_sum, ← Finset.prod_pow_eq_pow_sum]; exact Finset.prod_congr rfl
      fun j _ ↦ by dsimp only [v]; rw [map_pow, Complex.conj_ofReal, ← pow_add, ← two_mul]; ring
  have hord_u {u : Fin g → ℕ} (hub : u ≠ bp) (hfu : fc u ≠ 0) : dp < ∑ j, u j * r j := by
    rcases lt_trichotomy ((gradedLexEnum g).symm u) p with hlt | heq | hgt
    · exact (hfu (hfc_zero u hlt)).elim
    · exact (hub (by rw [← (gradedLexEnum g).apply_symm_apply u, heq])).elim
    · simpa only [(gradedLexEnum g).apply_symm_apply] using hord _ hgt
  refine ⟨fun z hzD ↦ ?_, ?_⟩
  · have hmaj : Summable fun u ↦ (fc u * ∏ j : Fin g, ‖z j‖ ^ u j) * R ^ (∑ j, u j * r j) :=
      (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hzD hvRD).norm.congr fun u ↦ by
        simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfc_nn u), norm_prod,
          norm_pow, Complex.norm_conj, hvn hR0.le, mul_pow, Finset.prod_mul_distrib, ← pow_mul,
          mul_comm (r _), Finset.prod_pow_eq_pow_sum, mul_assoc]
    refine (tendsto_inv_pow_mul_tsum (fun u ↦ mul_nonneg (hfc_nn u) (by positivity)) hR0 bp
      (fun u hub hcu ↦ hord_u hub fun h0 ↦ hcu (by simp [h0])) hmaj
      (term := fun t u ↦ ((t ^ dp : ℝ) : ℂ)⁻¹ *
        ((fc u : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (v t j)) ^ u j))
      (L := (fc bp : ℂ) * ∏ j : Fin g, z j ^ bp j) fun t ⟨ht0, htR⟩ ↦
        ⟨(Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hzD
            (hvD ht0.le htR.le)).mul_left _,
         by simp_rw [mul_pow, Finset.prod_mul_distrib, hpv t bp]
            change ((t ^ dp : ℝ) : ℂ)⁻¹ * (_ * ((∏ j, z j ^ bp j) * ((t ^ dp : ℝ) : ℂ))) = _
            field_simp [Complex.ofReal_ne_zero.mpr (pow_ne_zero dp ht0.ne')],
         fun u _ ↦ by
            simp_rw [mul_pow, Finset.prod_mul_distrib, hpv t u, norm_mul, norm_inv,
              Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht0.le _),
              Real.norm_of_nonneg (hfc_nn u), norm_prod, norm_pow]; ring⟩).congr
      fun t ↦ by rw [Complex.diagSeriesKernel_def, ← tsum_mul_left]
  · have hmaj := (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain hvRD hvRD).norm.congr
      fun u ↦ by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hfc_nn u), hpvv R u,
        Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hR0.le _)]
    refine (tendsto_inv_pow_mul_tsum hfc_nn hR0 bp
      (fun u hub hcu ↦ Nat.mul_lt_mul_of_pos_left (hord_u hub hcu) two_pos) hmaj
      (term := fun t u ↦ ((t ^ (2 * dp) : ℝ) : ℂ)⁻¹ *
        ((fc u : ℂ) * ∏ j : Fin g, (v t j * starRingEnd ℂ (v t j)) ^ u j))
      (L := (fc bp : ℂ)) fun t ⟨ht0, htR⟩ ↦
        ⟨(Complex.summable_diagSeriesKernel_of_mem_diagConvDomain (hvD ht0.le htR.le)
            (hvD ht0.le htR.le)).mul_left _,
         by rw [hpvv t bp]
            change ((t ^ (2 * dp) : ℝ) : ℂ)⁻¹ * (_ * ((t ^ (2 * dp) : ℝ) : ℂ)) = _
            field_simp [Complex.ofReal_ne_zero.mpr (pow_ne_zero _ ht0.ne')],
         fun u _ ↦ by
            rw [hpvv t u, norm_mul, norm_inv, norm_mul, Complex.norm_real, Complex.norm_real,
              Complex.norm_real, Real.norm_of_nonneg (pow_nonneg ht0.le _),
              Real.norm_of_nonneg (hfc_nn u), Real.norm_of_nonneg (pow_nonneg ht0.le _)]⟩).congr
      fun t ↦ by rw [Complex.diagSeriesKernel_def, ← tsum_mul_left]

private lemma posSemidef_monomial_defect_normalized {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc)
    (hℓ : IsNormalizedDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    (b : Fin g → ℕ) :
    Matrix.PosSemidef fun z w : Ω ↦ ((ℓc b)⁻¹ : ℂ) * ℓ z.1 w.1 -
      (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1 := by
  have hkd := hk.isDiagHolomorphicKernelOn; have hℓd := hℓ.isDiagHolomorphicKernelOn
  by_cases hb0 : b = 0
  · subst hb0; obtain ⟨gK, hgK_psd, hgK_eq⟩ :=
      exists_posSemidef_mul_of_isCompletePickPair hcp fun x ↦ (hkd.diag_pos x.2).2
    let z₀ : Ω := ⟨0, hkd.zero_mem⟩
    have hg0 (z w : Ω) (h : z = z₀ ∨ w = z₀) : gK z w = 1 := by
      have eq := hgK_eq z w; rcases h with rfl | rfl <;>
        [rwa [hk.eval_zero_left w.2, hℓ.eval_zero_left w.2, one_mul, eq_comm] at eq;
         rwa [hk.eval_zero_right z.2, hℓ.eval_zero_right z.2, one_mul, eq_comm] at eq]
    exact (show (fun z w : Ω ↦ ((ℓc 0)⁻¹ : ℂ) * ℓ z.1 w.1 -
        (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ (0 : Fin g → ℕ) j) * k z.1 w.1) =
        fun z w : Ω ↦ schurKernel gK z₀ z w * k z.1 w.1 by
      ext z w; simp only [Pi.zero_apply, pow_zero, Finset.prod_const_one, one_mul,
        hℓ.coeff_zero, inv_one, Complex.ofReal_one, schurKernel_apply, hg0 z z₀ (.inr rfl),
        hg0 z₀ w (.inl rfl), hg0 z₀ z₀ (.inl rfl), div_one, sub_mul, hgK_eq, mul_comm (gK z w)]) ▸
      RKHS.posSemidef_mul' (RKHS.posSemidef_schurKernel hgK_psd (z₀ := z₀)
        (by rw [hg0 z₀ z₀ (.inl rfl)]; exact one_ne_zero)) hkd.posSemidef
  · have : NeZero g := ⟨fun hg0 ↦ hb0 (by subst hg0; exact Subsingleton.elim b 0)⟩
    let p := (gradedLexEnum g).symm b
    have hp_pos : 0 < p := Nat.pos_of_ne_zero fun hp0 ↦ hb0 <| by
      have h := congrArg (gradedLexEnum g) hp0
      rwa [(gradedLexEnum g).apply_symm_apply, gradedLexEnum_zero] at h
    let n := p - 1; have hbn : gradedLexEnum g (n + 1) = b := by
      rw [show n + 1 = p from Nat.sub_add_cancel hp_pos]; exact (gradedLexEnum g).apply_symm_apply b
    let r := expWeights g b; have hr_pos := expWeights_pos g b
    let ℓt (a : Fin g → ℕ) : ℝ := if a ∈ gradedLexInitial g n then 0 else ℓc a
    have hℓt_nn (a) : 0 ≤ ℓt a := by
      dsimp [ℓt]; split_ifs <;> [exact le_rfl; exact (hℓd.coeff_pos a).le]
    have hℓt_le (a) : ℓt a ≤ ℓc a := by
      dsimp [ℓt]; split_ifs <;> [exact (hℓd.coeff_pos a).le; exact le_rfl]
    obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.mp hkd.isOpen 0 hkd.zero_mem
    let R : ℝ := min (r₀ / 2) (1 / 2)
    have hR0 : 0 < R := lt_min (half_pos hr₀) (by norm_num)
    have hR1 : R < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
    let v : ℝ → (Fin g → ℂ) := fun t j ↦ (t : ℂ) ^ r j
    have hvΩ {t : ℝ} (ht0 : 0 ≤ t) (htR : t ≤ R) : v t ∈ Ω := hball <| by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr₀]; intro j
      rw [show ‖v t j‖ = t ^ r j by simp [v, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht0]]
      exact ((pow_le_of_le_one ht0 (htR.trans hR1.le) (hr_pos j).ne').trans htR).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hr₀))
    have hR_mem : (fun _ : Fin g ↦ (R : ℂ)) ∈ Ω := hball <| by
      rw [mem_ball_zero_iff, pi_norm_lt_iff hr₀]; intro _
      rw [Complex.norm_real, Real.norm_of_nonneg hR0.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hr₀)
    have hk_ne := ne_zero_of_isCompletePickPair_of_holomorphic hkd.isOpen hkd.isPreconnected
      hkd.isHolomorphicKernelOn hℓd.isHolomorphicKernelOn
      ⟨0, hℓd.zero_mem, 0, hℓd.zero_mem, (hℓd.diag_pos hℓd.zero_mem).2⟩ hcp
    let G : Ω → Ω → ℂ := fun z w ↦ gradedLexTailKernel ℓc n z.1 w.1 / k z.1 w.1
    let dp : ℕ := ∑ i : Fin g, b i * r i
    let v_t (t : ℝ) : Ω :=
      if ht : t ∈ Set.Ioc 0 R then ⟨v t, hvΩ ht.1.le ht.2⟩ else ⟨0, hkd.zero_mem⟩
    have hv_t {t : ℝ} (ht : t ∈ Set.Ioc 0 R) : v_t t = ⟨v t, hvΩ ht.1.le ht.2⟩ := by
      dsimp only [v_t]; rw [dite_eq_left_of_eq_true (eq_true ht)]
    let K_t (t : ℝ) : (Ω ⊕ Unit) → (Ω ⊕ Unit) → ℂ :=
      rescaleKernel (Sum.elim (fun _ : Ω ↦ (1 : ℂ)) (fun _ : Unit ↦ ((t ^ dp : ℝ) : ℂ)⁻¹))
        (fun x y ↦ G (Sum.elim id (fun _ ↦ v_t t) x) (Sum.elim id (fun _ ↦ v_t t) y))
    have hK_psd (t : ℝ) : Matrix.PosSemidef (K_t t) := RKHS.posSemidef_rescaleKernel _
      ((posSemidef_tailDiagKernel_div_of_isCompletePickPair hk hℓ hcp n).submatrix _)
    have hℓt_lim := tendsto_diagSeriesKernel_curve hℓt_nn hR0 hR1
      (mem_diagConvDomain_of_nonneg_le hℓt_nn hℓt_le (hℓd.subset_diagConvDomain hR_mem))
      (fun u hu ↦ ite_eq_left_iff.mpr fun h ↦
        (h (mem_gradedLexInitial_iff.mpr (Nat.lt_succ_iff.mp hu))).elim) hr_pos
      (fun j hj ↦ weighted_sum_lt_of_gradedLexLt (hbn ▸ le_rfl) (gradedLexEnum_lt_iff.mp hj))
    have hkc_lim := tendsto_diagSeriesKernel_curve (fun a ↦ (hkd.coeff_pos a).le) hR0 hR1
      (hkd.subset_diagConvDomain hR_mem) (fun _ h ↦ (Nat.not_lt_zero _ h).elim) hr_pos
      (fun j hj ↦ weighted_sum_lt_of_gradedLexLt (by simp) (gradedLexEnum_lt_iff.mp hj))
    have hℓt_b : ℓt b = ℓc b := ite_eq_right_iff.mpr fun h ↦
      (gradedLexEnum_succ_notMem_gradedLexInitial g n (hbn.symm ▸ h)).elim
    have hev_vt : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] 0, t ∈ Set.Ioc 0 R := eventually_and.mpr
      ⟨self_mem_nhdsWithin, Eventually.mono (nhdsWithin_le_nhds (Iio_mem_nhds hR0)) fun _ h ↦ h.le⟩
    let L_lim : (Ω ⊕ Unit) → (Ω ⊕ Unit) → ℂ := Sum.elim
      (fun z ↦ Sum.elim (fun w ↦ G z w) (fun _ ↦ (ℓc b : ℂ) * ∏ j : Fin g, z.1 j ^ b j))
      (fun _ ↦ Sum.elim (fun w ↦ (ℓc b : ℂ) * ∏ j : Fin g, starRingEnd ℂ (w.1 j) ^ b j)
        (fun _ ↦ (ℓc b : ℂ)))
    have hlim_lr (z : Ω) : Tendsto (fun t ↦ K_t t (Sum.inl z) (Sum.inr ()))
        (𝓝[Set.Ioi (0 : ℝ)] 0) (𝓝 (L_lim (Sum.inl z) (Sum.inr ()))) := by
      have h1 : Tendsto (fun t : ℝ ↦ ((t ^ dp : ℝ) : ℂ)⁻¹ * gradedLexTailKernel ℓc n z.1 (v t))
          (𝓝[Set.Ioi 0] 0) (𝓝 ((ℓc b : ℂ) * ∏ j : Fin g, z.1 j ^ b j)) := by
        simpa only [dp, hbn, hℓt_b, gradedLexTailKernel_def] using hℓt_lim.1 z.1
          (mem_diagConvDomain_of_nonneg_le hℓt_nn hℓt_le (hℓd.subset_diagConvDomain z.2))
      have h2 : Tendsto (fun t : ℝ ↦ k z.1 (v t)) (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
        have h0 := hkc_lim.1 z.1 (hkd.subset_diagConvDomain z.2)
        simp only [gradedLexEnum_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, pow_zero,
          Complex.ofReal_one, inv_one, one_mul, hk.coeff_zero, Finset.prod_const_one, mul_one]
          at h0
        exact h0.congr' (hev_vt.mono fun t ht ↦
          (hkd.eq_diagSeriesKernel z.2 (hvΩ ht.1.le ht.2)).symm)
      simpa only [L_lim, Sum.elim_inl, Sum.elim_inr, div_one] using
        (h1.div h2 one_ne_zero).congr' (hev_vt.mono fun t ht ↦ by
          simp only [Pi.div_apply, K_t, rescaleKernel_apply, Sum.elim_inl, Sum.elim_inr, id_eq,
            hv_t ht, one_mul, map_inv₀, Complex.conj_ofReal, G, div_eq_mul_inv]; ring)
    have : (𝓝[Set.Ioi (0 : ℝ)] 0).NeBot := nhdsWithin_Ioi_neBot le_rfl
    have hL_psd : Matrix.PosSemidef L_lim := by
      refine posSemidef_of_tendsto_pointwise (l := 𝓝[Set.Ioi (0 : ℝ)] 0) hK_psd fun x y ↦ ?_
      rcases x with z | ⟨⟩ <;> rcases y with w | ⟨⟩
      · exact tendsto_const_nhds.congr fun t ↦ by simp [K_t, L_lim]
      · exact hlim_lr z
      · simpa only [L_lim, Sum.elim_inl, Sum.elim_inr, Complex.star_def, map_mul, map_prod,
          map_pow, Complex.conj_ofReal] using ((continuous_star.tendsto _).comp
          (hlim_lr w)).congr fun t ↦ (hK_psd t).isHermitian.apply (Sum.inr ()) (Sum.inl w)
      · have hℓ2 : Tendsto (fun t : ℝ ↦ ((t ^ (2 * dp) : ℝ) : ℂ)⁻¹ *
            gradedLexTailKernel ℓc n (v t) (v t)) (𝓝[Set.Ioi 0] 0) (𝓝 (ℓc b : ℂ)) := by
          simpa only [dp, hbn, hℓt_b, gradedLexTailKernel_def] using hℓt_lim.2
        have hk2 : Tendsto (fun t : ℝ ↦ k (v t) (v t)) (𝓝[Set.Ioi 0] 0) (𝓝 1) := by
          have h0 := hkc_lim.2
          simp only [gradedLexEnum_zero, Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero,
            pow_zero, Complex.ofReal_one, inv_one, one_mul, hk.coeff_zero] at h0
          exact h0.congr' (hev_vt.mono fun t ht ↦
            (hkd.eq_diagSeriesKernel (hvΩ ht.1.le ht.2) (hvΩ ht.1.le ht.2)).symm)
        simpa only [L_lim, Sum.elim_inr, div_one] using (hℓ2.div hk2 one_ne_zero).congr'
          (hev_vt.mono fun t ht ↦ by
            simp only [Pi.div_apply, K_t, rescaleKernel_apply, Sum.elim_inr, hv_t ht, G, map_inv₀,
              Complex.conj_ofReal, div_eq_mul_inv, two_mul, pow_add, Complex.ofReal_mul, mul_inv]
            ring)
    have htail_sub : Matrix.PosSemidef fun z w : Ω ↦ gradedLexTailKernel ℓc n z.1 w.1 -
        (ℓc b : ℂ) * (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1 := by
      have hschur := (RKHS.posSemidef_schurKernel hL_psd (z₀ := Sum.inr ())
        (by simp [L_lim, (hℓd.coeff_pos b).ne'])).submatrix Sum.inl
      have hℓb : (ℓc b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hℓd.coeff_pos b).ne'
      rw [show (fun z w : Ω ↦ gradedLexTailKernel ℓc n z.1 w.1 -
          (ℓc b : ℂ) * (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1) =
          fun z w : Ω ↦ schurKernel L_lim (Sum.inr ()) (Sum.inl z) (Sum.inl w) * k z.1 w.1 by
        ext z w; simp only [schurKernel_apply, L_lim, Sum.elim_inl, Sum.elim_inr, sub_mul, G,
          div_mul_cancel₀ _ (hk_ne z.1 z.2 w.1 w.2)]; congr 1
        simp_rw [mul_pow, Finset.prod_mul_distrib]; field_simp [hℓb]]
      exact RKHS.posSemidef_mul' hschur hkd.posSemidef
    have hhead : Matrix.PosSemidef fun z w : Ω ↦ ℓ z.1 w.1 - gradedLexTailKernel ℓc n z.1 w.1 := by
      rw [show (fun z w : Ω ↦ ℓ z.1 w.1 - gradedLexTailKernel ℓc n z.1 w.1) =
          ∑ a ∈ gradedLexInitial g n, fun z w : Ω ↦
            (ℓc a : ℂ) * ∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ a j by
        ext z w; simp only [Finset.sum_apply]; have hs1 := hℓd.hasSum z.2 w.2
        have hs2 : Summable fun a ↦ (ℓt a : ℂ) * ∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ a j
            := hs1.summable.norm.of_norm_bounded fun a ↦ by
              dsimp [ℓt]; split_ifs
              · simp only [Complex.ofReal_zero, zero_mul, norm_zero]; exact norm_nonneg _
              · exact le_rfl
        rw [gradedLexTailKernel_def, Complex.diagSeriesKernel_def, ← (hs1.sub hs2.hasSum).tsum_eq,
          tsum_eq_sum (s := gradedLexInitial g n) fun a ha ↦ by
            dsimp [ℓt]; rw [ite_eq_right_iff.mpr fun h ↦ (ha h).elim]; simp]
        exact Finset.sum_congr rfl fun a ha ↦ by
          dsimp [ℓt]; rw [ite_eq_left_iff.mpr fun h ↦ (h ha).elim]; simp]
      refine Finset.sum_induction _ (fun K : Matrix Ω Ω ℂ ↦ K.PosSemidef)
        (fun _ _ h₁ h₂ ↦ h₁.add h₂) Matrix.PosSemidef.zero fun a _ ↦ ?_
      exact (show (fun z w : Ω ↦ (ℓc a : ℂ) * ∏ j, (z.1 j * starRingEnd ℂ (w.1 j)) ^ a j) =
          fun z w : Ω ↦ (ℓc a : ℂ) * (star (∏ j, starRingEnd ℂ (z.1 j) ^ a j) *
            ∏ j, starRingEnd ℂ (w.1 j) ^ a j) by
        ext z w; congr 1; rw [star_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun j _ ↦ by
          rw [star_pow, Complex.star_def, starRingEnd_self_apply, mul_pow]) ▸
        posSemidef_const_mul (hℓd.coeff_pos a).le (TauCeti.posSemidef_rankOne _)
    rw [show (fun z w : Ω ↦ ((ℓc b)⁻¹ : ℂ) * ℓ z.1 w.1 -
        (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1) = fun z w : Ω ↦
        (((ℓc b)⁻¹ : ℝ) : ℂ) * ((ℓ z.1 w.1 - gradedLexTailKernel ℓc n z.1 w.1) +
          (gradedLexTailKernel ℓc n z.1 w.1 -
            (ℓc b : ℂ) * (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1)) by
      ext z w; rw [sub_add_sub_cancel, mul_sub, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, inv_mul_cancel₀ (hℓd.coeff_pos b).ne', Complex.ofReal_one, one_mul]]
    exact posSemidef_const_mul (inv_nonneg.mpr (hℓd.coeff_pos b).le) (hhead.add htail_sub)

/-- Exact monomial defect positivity for normalized `k`: if `(k, ℓ)` is a complete Pick pair of
diagonal holomorphic kernels on `Ω` with `k` normalized (`kc 0 = 1`), then for every multi-index
`b : Fin g → ℕ`, `(ℓc b)⁻¹ * ℓ(z, w) - (z conj w)^b * k(z, w)` is positive semidefinite on `Ω`. -/
theorem posSemidef_inv_coeff_monomial_defect_of_normalized {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    (b : Fin g → ℕ) :
    Matrix.PosSemidef fun z w : Ω ↦ ((ℓc b)⁻¹ : ℂ) * ℓ z.1 w.1 -
      (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1 := by
  have hcp' : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1)
      (fun z w : Ω ↦ ((ℓc 0)⁻¹ : ℂ) * ℓ z.1 w.1) := by
    simpa only [hk.coeff_zero, inv_one, Complex.ofReal_one, one_mul] using
      isCompletePickPair_normalize hk.isDiagHolomorphicKernelOn hℓ hcp
  have hpsd := posSemidef_monomial_defect_normalized hk hℓ.normalize hcp' b
  rw [show (fun z w : Ω ↦ ((ℓc b)⁻¹ : ℂ) * ℓ z.1 w.1 -
      (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1) =
      fun z w : Ω ↦ (((ℓc 0)⁻¹ * ℓc b : ℝ) : ℂ)⁻¹ * (((ℓc 0)⁻¹ : ℂ) * ℓ z.1 w.1) -
        (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1 by
    ext z w; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr (hℓ.coeff_pos 0).ne',
      Complex.ofReal_ne_zero.mpr (hℓ.coeff_pos b).ne']]
  exact hpsd

/-- Monomial defect positivity: for any complete Pick pair `(k, ℓ)` of
diagonal holomorphic kernels on `Ω` and any multi-index `b : Fin g → ℕ`, there exists `M > 0`
such that `(M * ℓ(z, w) - (z conj w)^b * k(z, w))` is positive semidefinite on `Ω`. -/
theorem posSemidef_monomial_defect_of_isCompletePickPair {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    (b : Fin g → ℕ) : ∃ M : ℝ, 0 < M ∧ Matrix.PosSemidef fun z w : Ω ↦ (M : ℂ) * ℓ z.1 w.1 -
      (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1 := by
  have hpsd₀ := posSemidef_monomial_defect_normalized hk.normalize hℓ.normalize
    (isCompletePickPair_normalize hk hℓ hcp) b
  refine ⟨kc 0 / ℓc b, div_pos (hk.coeff_pos 0) (hℓ.coeff_pos b), ?_⟩
  rw [show (fun z w : Ω ↦ ((kc 0 / ℓc b : ℝ) : ℂ) * ℓ z.1 w.1 -
      (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1) =
      fun z w : Ω ↦ (kc 0 : ℂ) * ((((ℓc 0)⁻¹ * ℓc b : ℝ) : ℂ)⁻¹ *
        (((ℓc 0)⁻¹ : ℂ) * ℓ z.1 w.1) - (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) *
          (((kc 0)⁻¹ : ℂ) * k z.1 w.1)) by
    ext z w; push_cast; field_simp [Complex.ofReal_ne_zero.mpr (hk.coeff_pos 0).ne',
      Complex.ofReal_ne_zero.mpr (hℓ.coeff_pos 0).ne',
      Complex.ofReal_ne_zero.mpr (hℓ.coeff_pos b).ne']]
  exact posSemidef_const_mul (hk.coeff_pos 0).le hpsd₀

/-- Coefficient dominance for complete Pick pairs: for every `b : Fin g → ℕ`,
there exists `M > 0` such that `kc a ≤ M * ℓc (a + b)` for all `a : Fin g → ℕ`. -/
theorem monomial_coeff_le_of_isCompletePickPair {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    (b : Fin g → ℕ) : ∃ M : ℝ, 0 < M ∧ ∀ a : Fin g → ℕ, kc a ≤ M * ℓc (a + b) := by
  classical
  obtain ⟨M, hM, hpsd⟩ := posSemidef_monomial_defect_of_isCompletePickPair hk hℓ hcp b
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hk.isOpen 0 hk.zero_mem
  let fc : (Fin g → ℕ) → ℝ := fun c ↦ M * ℓc c - if b ≤ c then kc (c - b) else 0
  have hfc_sub : ball (0 : Fin g → ℂ) r ⊆ Complex.diagConvDomain fc := fun x hx ↦ by
    rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable]
    obtain ⟨r₁, hr₁, hb₁⟩ := Complex.diagConvDomain_eq_setOf_exists_ball_summable ℓc ▸
      hℓ.subset_diagConvDomain (hball hx)
    obtain ⟨r₂, hr₂, hb₂⟩ := Complex.diagConvDomain_eq_setOf_exists_ball_summable kc ▸
      hk.subset_diagConvDomain (hball hx)
    refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun y hy ↦ ?_⟩
    have hsm1 : Summable fun c ↦ M * ℓc c * ∏ j : Fin g, ‖y j‖ ^ (2 * c j) :=
      ((hb₁ y (mem_ball.mpr ((mem_ball.mp hy).trans_le (min_le_left _ _)))).mul_left M).congr
        fun c ↦ by rw [abs_of_pos (hℓ.coeff_pos c), mul_assoc]
    have hsm2 : Summable fun c : Fin g → ℕ ↦
        (if b ≤ c then |kc (c - b)| else 0) * ∏ j : Fin g, ‖y j‖ ^ (2 * c j) :=
      (hasSum_shift_mul b (fun j ↦ ‖y j‖ ^ 2) (fun a ↦ |kc a|)
        ((hb₂ y (mem_ball.mpr ((mem_ball.mp hy).trans_le (min_le_right _ _)))).congr
          fun a ↦ by simp_rw [pow_mul]).hasSum).summable.congr fun c ↦ by simp_rw [← pow_mul]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun c ↦ ?_) (hsm1.add hsm2)
    refine (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_))
      (by positivity)).trans_eq (add_mul _ _ _)
    · rw [abs_of_nonneg (mul_nonneg hM.le (hℓ.coeff_pos c).le)]
    · split_ifs <;> simp
  have hker_psd : Matrix.PosSemidef fun z w : ball (0 : Fin g → ℂ) r ↦
      Complex.diagSeriesKernel fc z.1 w.1 :=
    (funext fun z ↦ funext fun w ↦ by
      have h2 := hasSum_shift_mul b (fun j ↦ z.1 j * starRingEnd ℂ (w.1 j)) (fun a ↦ (kc a : ℂ))
        (hk.hasSum (hball z.2) (hball w.2))
      rw [Complex.diagSeriesKernel_def, (((hℓ.hasSum (hball z.2) (hball w.2)).mul_left (M : ℂ)).sub
        h2).congr_fun (fun c ↦ by dsimp [fc]; by_cases hbc : b ≤ c <;> simp [hbc] <;> ring)
        |>.tsum_eq] :
      (fun z w : ball (0 : Fin g → ℂ) r ↦ Complex.diagSeriesKernel fc z.1 w.1) = _) ▸
      hpsd.submatrix fun z : ball (0 : Fin g → ℂ) r ↦ (⟨z.1, hball z.2⟩ : Ω)
  refine ⟨M, hM, fun a ↦ ?_⟩
  have ha := nonneg_coeff_of_posSemidef_diagSeries hr hfc_sub hker_psd (a + b)
  simp only [fc, show b ≤ a + b from fun _ ↦ Nat.le_add_left _ _, ↓reduceIte,
    show a + b - b = a from funext fun _ ↦ Nat.add_sub_cancel _ _] at ha; linarith

end MonomialDefectPositivity

/-! ### 3. Polynomial Multiplier Operators and Matrix Multiplier Boundedness -/

section PolynomialMultiplierOperators
variable {g : ℕ}

private lemma monomialShiftAdjoint_mem_and_bound (kc ℓc : (Fin g → ℕ) → ℝ)
    (hℓ_pos : ∀ a, 0 < ℓc a) (b : Fin g → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, kc a ≤ M * ℓc (a + b)) (y : lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :
    ∃ hmem : Memℓp (fun a : Fin g → ℕ ↦
        ((Real.sqrt (kc a / ℓc (a + b)) : ℝ) : ℂ) * y (a + b)) 2,
      ‖(⟨_, hmem⟩ : lp (fun _ : Fin g → ℕ ↦ ℂ) 2)‖ ≤ Real.sqrt M * ‖y‖ := by
  have hinj : Function.Injective (· + b : (Fin g → ℕ) → Fin g → ℕ) :=
    fun _ _ h ↦ funext fun j ↦ Nat.add_right_cancel (congrFun h j)
  have hsy (f : lp (fun _ : Fin g → ℕ ↦ ℂ) 2) : Summable fun a ↦ ‖f a‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using f.2.summable (by simp : 0 < (2 : ℝ≥0∞).toReal)
  have hle_a (a : Fin g → ℕ) :
      ‖((Real.sqrt (kc a / ℓc (a + b)) : ℝ) : ℂ) * y (a + b)‖ ^ 2 ≤ M * ‖y (a + b)‖ ^ 2 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    by_cases hka : 0 ≤ kc a
    · rw [Real.sq_sqrt (div_nonneg hka (hℓ_pos _).le), div_le_iff₀ (hℓ_pos _)]; exact hbound a
    · rw [Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (not_le.mp hka).le
        (hℓ_pos _).le), sq, mul_zero]; exact hM
  have hmem : Memℓp (fun a : Fin g → ℕ ↦
      ((Real.sqrt (kc a / ℓc (a + b)) : ℝ) : ℂ) * y (a + b)) 2 := memℓp_gen <|
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun a ↦ by simpa [ENNReal.toReal_ofNat] using hle_a a)
      (((hsy y).comp_injective hinj).mul_left M)
  refine ⟨hmem, ?_⟩
  have hny (f : lp (fun _ : Fin g → ℕ ↦ ℂ) 2) : ‖f‖ ^ 2 = ∑' a, ‖f a‖ ^ 2 := by
    simpa [ENNReal.toReal_ofNat] using lp.norm_rpow_eq_tsum (by simp : 0 < (2 : ℝ≥0∞).toReal) f
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)), mul_pow,
    Real.sq_sqrt hM, hny, hny]
  have hle1 := (hsy ⟨_, hmem⟩).tsum_le_tsum hle_a (((hsy y).comp_injective hinj).mul_left M)
  rw [tsum_mul_left] at hle1
  exact hle1.trans (mul_le_mul_of_nonneg_left
    (tsum_comp_le_tsum_of_inj (hsy y) (fun _ ↦ sq_nonneg _) hinj) hM)

/-- Weighted backward shift operator `y ↦ (√(kc a / ℓc (a + b)) * y (a + b))` on `ℓ²(ℕ^g)`,
representing the adjoint of multiplication by `z^b` from `H_k` to `H_ℓ`. -/
def monomialShiftAdjoint (kc ℓc : (Fin g → ℕ) → ℝ) (hℓ_pos : ∀ a, 0 < ℓc a)
    (b : Fin g → ℕ) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ a, kc a ≤ M * ℓc (a + b)) :
    lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : Fin g → ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ ⟨_, (monomialShiftAdjoint_mem_and_bound kc ℓc hℓ_pos b hM hbound y).1⟩
      map_add' := fun x y ↦ by ext a; exact mul_add _ (x (a + b)) (y (a + b))
      map_smul' := fun c x ↦ by
        ext a; change _ * (c • x) (a + b) = c * (_ * x (a + b)); simp [lp.coeFn_smul]; ring }
    (Real.sqrt M) fun y ↦ (monomialShiftAdjoint_mem_and_bound kc ℓc hℓ_pos b hM hbound y).2

/-- Coordinate evaluation of `monomialShiftAdjoint`. -/
@[simp]
theorem monomialShiftAdjoint_apply (kc ℓc : (Fin g → ℕ) → ℝ) (hℓ_pos : ∀ a, 0 < ℓc a)
    (b : Fin g → ℕ) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ a, kc a ≤ M * ℓc (a + b))
    (y : lp (fun _ : Fin g → ℕ ↦ ℂ) 2) (a : Fin g → ℕ) :
    monomialShiftAdjoint kc ℓc hℓ_pos b hM hbound y a =
      ((Real.sqrt (kc a / ℓc (a + b)) : ℝ) : ℂ) * y (a + b) := by
  dsimp only [monomialShiftAdjoint]; rw [LinearMap.mkContinuous_apply]; rfl

/-- Operator norm bound for `monomialShiftAdjoint`. -/
theorem opNorm_monomialShiftAdjoint_le (kc ℓc : (Fin g → ℕ) → ℝ) (hℓ_pos : ∀ a, 0 < ℓc a)
    (b : Fin g → ℕ) {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ a, kc a ≤ M * ℓc (a + b)) :
    ‖monomialShiftAdjoint kc ℓc hℓ_pos b hM hbound‖ ≤ Real.sqrt M :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg M)
    fun y ↦ (monomialShiftAdjoint_mem_and_bound kc ℓc hℓ_pos b hM hbound y).2

/-- Action of `monomialShiftAdjoint` on diagonal feature vectors. -/
theorem monomialShiftAdjoint_diagFeatureVec {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk_nn : ∀ a, 0 ≤ kc a) (hℓ_pos : ∀ a, 0 < ℓc a) (b : Fin g → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, kc a ≤ M * ℓc (a + b)) {z : Fin g → ℂ}
    (hzℓ : z ∈ Complex.diagConvDomain ℓc) (hzk : z ∈ Complex.diagConvDomain kc) :
    monomialShiftAdjoint kc ℓc hℓ_pos b hM hbound
        (diagFeatureVec ℓc (fun a ↦ (hℓ_pos a).le) z hzℓ) =
      (∏ j : Fin g, starRingEnd ℂ (z j) ^ b j) • diagFeatureVec kc hk_nn z hzk := by
  ext a; simp only [monomialShiftAdjoint_apply, diagFeatureVec_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul]
  have hsq : ((Real.sqrt (kc a / ℓc (a + b)) : ℝ) : ℂ) * ((Real.sqrt (ℓc (a + b)) : ℝ) : ℂ) =
      ((Real.sqrt (kc a) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_div (hk_nn a),
      div_mul_cancel₀ _ (Real.sqrt_pos.mpr (hℓ_pos (a + b))).ne']
  have hpr : (∏ j : Fin g, star (z j) ^ (a + b) j) =
      (∏ j : Fin g, starRingEnd ℂ (z j) ^ b j) * (∏ j : Fin g, star (z j) ^ a j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [Pi.add_apply, add_comm, pow_add]; rfl
  rw [← mul_assoc, hsq, hpr]; ring

/-- Matrix entry of `monomialShiftAdjoint` in the standard orthonormal basis. -/
theorem inner_stdBasisVec_monomialShiftAdjoint_stdBasisVec (kc ℓc : (Fin g → ℕ) → ℝ)
    (hℓ_pos : ∀ a, 0 < ℓc a) (b : Fin g → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, kc a ≤ M * ℓc (a + b)) (a u : Fin g → ℕ) :
    ⟪stdBasisVec a, monomialShiftAdjoint kc ℓc hℓ_pos b hM hbound (stdBasisVec u)⟫_ℂ =
      if a + b = u then ((Real.sqrt (kc a / ℓc u) : ℝ) : ℂ) else 0 := by
  rw [inner_stdBasisVec_left, monomialShiftAdjoint_apply, stdBasisVec_apply]
  split_ifs with h <;> [ (subst h; rw [mul_one]); rw [mul_zero] ]

/-- Action of `monomialShiftAdjoint` on `stdBasisVec 0`. -/
@[simp]
theorem monomialShiftAdjoint_stdBasisVec_zero (kc ℓc : (Fin g → ℕ) → ℝ)
    (hℓ_pos : ∀ a, 0 < ℓc a) (b : Fin g → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hbound : ∀ a, kc a ≤ M * ℓc (a + b)) :
    monomialShiftAdjoint kc ℓc hℓ_pos b hM hbound (stdBasisVec 0) =
      if b = 0 then ((Real.sqrt (kc 0 / ℓc 0) : ℝ) : ℂ) • stdBasisVec 0 else 0 := by
  classical
  ext a; by_cases hb : b = 0
  · subst hb; simp only [↓reduceIte, monomialShiftAdjoint_apply, add_zero, lp.coeFn_smul,
      Pi.smul_apply, smul_eq_mul, stdBasisVec_apply]; by_cases ha : a = 0 <;> simp [ha]
  · simp [hb, add_eq_zero, stdBasisVec_apply]

/-- Embedding of `ℓ²(ℕ^g)` into the `j`-th coordinate block of `PiLp 2 (Fin J → ℓ²(ℕ^g))`. -/
def lpBlockSingle (J : ℕ) (j : Fin J) :
    lp (fun _ : Fin g → ℕ ↦ ℂ) 2 →L[ℂ] PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 (Pi.single (M := fun _ : Fin J ↦ _) j x)
      map_add' := fun _ _ ↦ by ext i _; by_cases hij : i = j <;> simp [hij]
      map_smul' := fun _ _ ↦ by ext i _; by_cases hij : i = j <;> simp [hij] }
    1 fun x ↦ by
      rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2,
        Finset.sum_eq_single j] <;> simp_all

/-- Block evaluation of `lpBlockSingle`. -/
@[simp]
theorem lpBlockSingle_apply (J : ℕ) (j i : Fin J) (x : lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :
    lpBlockSingle J j x i = if i = j then x else 0 := by
  dsimp only [lpBlockSingle]; rw [LinearMap.mkContinuous_apply]
  change Pi.single (M := fun _ : Fin J ↦ _) j x i = _; by_cases hij : i = j <;> simp [hij]

/-- Inner product with `lpBlockSingle J j x` extracts the `j`-th block inner product. -/
theorem inner_lpBlockSingle_left (J : ℕ) (j : Fin J) (x : lp (fun _ : Fin g → ℕ ↦ ℂ) 2)
    (y : PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2)) :
    ⟪lpBlockSingle J j x, y⟫_ℂ = ⟪x, y j⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j] <;> simp_all

/-- Coordinate projection from `PiLp 2 (Fin J → ℓ²(ℕ^g))` onto its `j`-th `ℓ²(ℕ^g)` block. -/
def lpBlockProj (J : ℕ) (j : Fin J) :
    PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2) →L[ℂ] lp (fun _ : Fin g → ℕ ↦ ℂ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun y ↦ y j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    1 fun y ↦ by rw [one_mul]; exact PiLp.norm_apply_le y j

/-- Evaluation of `lpBlockProj`. -/
@[simp]
theorem lpBlockProj_apply (J : ℕ) (j : Fin J)
    (y : PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2)) : lpBlockProj J j y = y j := by
  dsimp only [lpBlockProj]; rw [LinearMap.mkContinuous_apply]; rfl

/-- The adjoint `M_p^*` on `PiLp 2 (Fin J → ℓ²(ℕ^g))` of a matrix-valued polynomial multiplier
`p(z) = ∑_{b ∈ F} z^b (c b)ᴴ`. -/
def polyMultAdjoint (kc ℓc : (Fin g → ℕ) → ℝ) (hℓ_pos : ∀ a, 0 < ℓc a)
    {J : ℕ} (F : Finset (Fin g → ℕ)) (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ)
    (M : (Fin g → ℕ) → ℝ) (hM : ∀ b ∈ F, 0 ≤ M b)
    (hbound : ∀ b ∈ F, ∀ a, kc a ≤ M b * ℓc (a + b)) :
    PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2) →L[ℂ]
      PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2) :=
  ∑ i : Fin J, ∑ j : Fin J, ∑ b ∈ F.attach, (c b.1 i j) • (lpBlockSingle J i ∘L
    (monomialShiftAdjoint kc ℓc hℓ_pos b.1 (hM b.1 b.2) (hbound b.1 b.2) ∘L lpBlockProj J j))

/-- Blockwise evaluation of `polyMultAdjoint`. -/
@[simp]
theorem polyMultAdjoint_apply (kc ℓc : (Fin g → ℕ) → ℝ) (hℓ_pos : ∀ a, 0 < ℓc a)
    {J : ℕ} (F : Finset (Fin g → ℕ)) (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ)
    (M : (Fin g → ℕ) → ℝ) (hM : ∀ b ∈ F, 0 ≤ M b)
    (hbound : ∀ b ∈ F, ∀ a, kc a ≤ M b * ℓc (a + b))
    (y : PiLp 2 (fun _ : Fin J ↦ lp (fun _ : Fin g → ℕ ↦ ℂ) 2)) (i : Fin J) :
    polyMultAdjoint kc ℓc hℓ_pos F c M hM hbound y i =
      ∑ j : Fin J, ∑ b ∈ F.attach, c b.1 i j •
        monomialShiftAdjoint kc ℓc hℓ_pos b.1 (hM b.1 b.2) (hbound b.1 b.2) (y j) := by
  simp only [polyMultAdjoint, FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, lpBlockProj_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    lpBlockSingle_apply, smul_ite, smul_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro b _ hbi; simp [Ne.symm hbi]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Action of `polyMultAdjoint` on a block-embedded diagonal feature vector. -/
theorem polyMultAdjoint_lpBlockSingle_diagFeatureVec {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk_nn : ∀ a, 0 ≤ kc a) (hℓ_pos : ∀ a, 0 < ℓc a)
    {J : ℕ} (F : Finset (Fin g → ℕ)) (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ)
    (M : (Fin g → ℕ) → ℝ) (hM : ∀ b ∈ F, 0 ≤ M b)
    (hbound : ∀ b ∈ F, ∀ a, kc a ≤ M b * ℓc (a + b))
    {z : Fin g → ℂ} (hzℓ : z ∈ Complex.diagConvDomain ℓc) (hzk : z ∈ Complex.diagConvDomain kc)
    (j : Fin J) :
    polyMultAdjoint kc ℓc hℓ_pos F c M hM hbound
        (lpBlockSingle J j (diagFeatureVec ℓc (fun a ↦ (hℓ_pos a).le) z hzℓ)) =
      ∑ i : Fin J, ((∑ b ∈ F, (∏ r : Fin g, z r ^ b r) • (c b)ᴴ)ᴴ i j) •
        lpBlockSingle J i (diagFeatureVec kc hk_nn z hzk) := by
  ext i a
  simp only [polyMultAdjoint_apply, lpBlockSingle_apply, WithLp.ofLp_sum, WithLp.ofLp_smul,
    Finset.sum_apply, Pi.smul_apply, smul_ite, smul_zero]
  rw [Finset.sum_eq_single j]
  · simp only [↓reduceIte, monomialShiftAdjoint_diagFeatureVec hk_nn hℓ_pos _ _ _ hzℓ hzk,
      Finset.sum_attach (s := F) (f := fun b ↦ c b i j • (∏ r : Fin g, starRingEnd ℂ (z r) ^ b r)
        • diagFeatureVec kc hk_nn z hzk)]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
        Matrix.conjTranspose_conjTranspose, Complex.star_def, Matrix.sum_apply, Matrix.smul_apply,
        smul_eq_mul, lp.coeFn_sum, lp.coeFn_smul, Finset.sum_apply, Pi.smul_apply, Finset.sum_mul,
        map_prod, map_pow]; exact Finset.sum_congr rfl fun b _ ↦ by ring
    · exact fun i' _ hi' ↦ by simp [hi'.symm]
    · exact fun hi ↦ (hi (Finset.mem_univ i)).elim
  · exact fun j' _ hj' ↦ by simp [hj']
  · exact fun hj ↦ (hj (Finset.mem_univ j)).elim

private lemma inner_sum_lpBlockSingle_sq {ι : Type*} [Fintype ι] {J : ℕ}
    {Ω : Set (Fin g → ℂ)} {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hk_nn : ∀ a, 0 ≤ kc a)
    (z : ι → Ω) (idx : ι → Fin J) (w : ι → ℂ) :
    ((‖∑ p : ι, w p • lpBlockSingle J (idx p)
        (diagFeatureVec kc hk_nn (z p).1 (hk.subset_diagConvDomain (z p).2))‖ ^ 2 : ℝ) : ℂ) =
      ∑ p : ι, ∑ q : ι,
        if idx p = idx q then star (w p) * k (z p).1 (z q).1 * w q else 0 := by
  rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
    ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) _, sum_inner]
  refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [inner_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [inner_smul_left, inner_smul_right, inner_lpBlockSingle_left, lpBlockSingle_apply,
    RCLike.star_def]
  split_ifs with h
  · rw [hk.inner_diagFeatureVec (z p).2 (z q).2]; ring
  · rw [inner_zero_right, mul_zero, mul_zero]

/-- Matrix-valued polynomial multiplier positivity: if `(k, ℓ)` is a
complete Pick pair of diagonal holomorphic kernels on `Ω`, then for every polynomial
`Φ(z) = ∑_{b ∈ F} z^b (c b)ᴴ` there exists `M > 0` such that `M ℓ(z, w) I_J - k(z, w) Φ(z) Φ(w)ᴴ`
is positive semidefinite on `Ω`. -/
theorem exists_posSemidef_polynomial_matrixMultiplier {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    {J : ℕ} (F : Finset (Fin g → ℕ)) (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ) :
    let Φ : (Fin g → ℂ) → Matrix (Fin J) (Fin J) ℂ :=
      fun z ↦ ∑ b ∈ F, (∏ j : Fin g, z j ^ b j) • (c b)ᴴ
    ∃ M : ℝ, 0 < M ∧
      (matrixMultiplierDefect (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ (M : ℂ) * ℓ z.1 w.1)
        (fun z ↦ Φ z.1)).PosSemidef := by
  intro Φ
  choose M_fn hM_pos hbound using monomial_coeff_le_of_isCompletePickPair hk hℓ hcp
  let T := polyMultAdjoint kc ℓc hℓ.coeff_pos F c M_fn
    (fun b _ ↦ (hM_pos b).le) (fun b _ ↦ hbound b)
  let M : ℝ := ‖T‖ ^ 2 + 1
  have hk_nn : ∀ a, 0 ≤ kc a := fun a ↦ (hk.coeff_pos a).le
  have hℓ_nn : ∀ a, 0 ≤ ℓc a := fun a ↦ (hℓ.coeff_pos a).le
  let D := matrixMultiplierDefect
    (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ (M : ℂ) * ℓ z.1 w.1) (fun z ↦ Φ z.1)
  have hD_herm : D.IsHermitian := by
    ext ⟨z, i⟩ ⟨w, j⟩
    have hΦ : star ((Φ w.1 * (Φ z.1)ᴴ) j i) = (Φ z.1 * (Φ w.1)ᴴ) i j := by
      simpa using congrArg (fun X : Matrix (Fin J) (Fin J) ℂ ↦ X i j)
        (by rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] :
          (Φ w.1 * (Φ z.1)ᴴ)ᴴ = Φ z.1 * (Φ w.1)ᴴ)
    simp only [D, Matrix.conjTranspose_apply, matrixMultiplierDefect_apply, star_sub, star_mul,
      hℓ.posSemidef.isHermitian.apply z w, hk.posSemidef.isHermitian.apply z w,
      Matrix.isHermitian_one.apply i j, hΦ, Complex.star_def, Complex.conj_ofReal]; ring
  refine ⟨M, by positivity, TauCeti.posSemidef_of_support_posSemidef _ hD_herm fun S ↦
    Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hD_herm.submatrix Subtype.val) fun v ↦ ?_⟩
  let u := ∑ p : S.support, v p • lpBlockSingle J p.1.2
    (diagFeatureVec ℓc hℓ_nn p.1.1.1 (hℓ.subset_diagConvDomain p.1.1.2))
  have hu_sq : ((‖u‖ ^ 2 : ℝ) : ℂ) = ∑ p : S.support, ∑ q : S.support,
      star (v p) * (ℓ p.1.1.1 q.1.1.1 * (1 : Matrix (Fin J) (Fin J) ℂ) p.1.2 q.1.2) * v q := by
    rw [inner_sum_lpBlockSingle_sq hℓ hℓ_nn (fun p : S.support ↦ p.1.1) (fun p ↦ p.1.2) v]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    by_cases h : p.1.2 = q.1.2 <;> simp [h, Matrix.one_apply]
  have hTu_eq : T u = ∑ pi : S.support × Fin J, (v pi.1 * (Φ pi.1.1.1.1)ᴴ pi.2 pi.1.1.2) •
      lpBlockSingle J pi.2
        (diagFeatureVec kc hk_nn pi.1.1.1.1 (hk.subset_diagConvDomain pi.1.1.1.2)) := by
    rw [Fintype.sum_prod_type]; simp only [u, map_sum, map_smul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [polyMultAdjoint_lpBlockSingle_diagFeatureVec hk_nn hℓ.coeff_pos F c M_fn
      (fun b _ ↦ (hM_pos b).le) (fun b _ ↦ hbound b) (hℓ.subset_diagConvDomain p.1.1.2)
      (hk.subset_diagConvDomain p.1.1.2) p.1.2, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [smul_smul]
  have hTu_sq : ((‖T u‖ ^ 2 : ℝ) : ℂ) = ∑ p : S.support, ∑ q : S.support,
      star (v p) * (k p.1.1.1 q.1.1.1 * (Φ p.1.1.1 * (Φ q.1.1.1)ᴴ) p.1.2 q.1.2) * v q := by
    rw [hTu_eq, inner_sum_lpBlockSingle_sq hk hk_nn (fun pi : S.support × Fin J ↦ pi.1.1.1)
      (fun pi ↦ pi.2) (fun pi ↦ v pi.1 * (Φ pi.1.1.1.1)ᴴ pi.2 pi.1.1.2), Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm, Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun q _ ↦ ?_
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.mul_apply, Finset.mul_sum,
      Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [star_mul, Matrix.conjTranspose_apply, Complex.star_def, starRingEnd_self_apply]; ring
  have hquad : star v ⬝ᵥ (Matrix.of fun i j : S.support ↦ D i.1 j.1).mulVec v =
      (((M * ‖u‖ ^ 2 - ‖T u‖ ^ 2 : ℝ)) : ℂ) := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, hu_sq, hTu_sq, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
    refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [D]; rw [matrixMultiplierDefect_apply]; ring
  have hle : ‖T u‖ ^ 2 ≤ M * ‖u‖ ^ 2 := (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  change 0 ≤ star v ⬝ᵥ (Matrix.of fun i j : S.support ↦ D i.1 j.1).mulVec v
  rw [hquad, RCLike.nonneg_iff, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.ofReal_re,
    Complex.ofReal_im]; exact ⟨sub_nonneg.mpr hle, rfl⟩

/-- Boundedness of matrix-valued polynomial multipliers: if `(k, ℓ)` is a
complete Pick pair of diagonal holomorphic kernels on `Ω`, then every matrix-valued polynomial
`Φ(z) = ∑_{b ∈ F} z^b (c b)ᴴ` defines a bounded multiplier `H_k ⊗ ℂ^J →L[ℂ] H_ℓ ⊗ ℂ^J`. -/
theorem exists_polynomial_multCLM_of_isCompletePickPair {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    {J : ℕ} (F : Finset (Fin g → ℕ)) (c : (Fin g → ℕ) → Matrix (Fin J) (Fin J) ℂ)
    {Hk Hℓ : Type*} [NormedAddCommGroup Hk] [InnerProductSpace ℂ Hk] [CompleteSpace Hk]
    [RKHS ℂ Hk Ω (EuclideanSpace ℂ (Fin J))] [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ]
    [CompleteSpace Hℓ] [RKHS ℂ Hℓ Ω (EuclideanSpace ℂ (Fin J))]
    (hkK : RKHS.kernel Hk =
      RKHS.scalarOpKernel (fun z w : Ω ↦ k z.1 w.1) (EuclideanSpace ℂ (Fin J)))
    (hℓK : RKHS.kernel Hℓ =
      RKHS.scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) (EuclideanSpace ℂ (Fin J))) :
    let Φ : (Fin g → ℂ) → Matrix (Fin J) (Fin J) ℂ :=
      fun z ↦ ∑ b ∈ F, (∏ j : Fin g, z j ^ b j) • (c b)ᴴ
    ∃ M_op : Hk →L[ℂ] Hℓ, ∀ (f : Hk) (z : Ω),
      M_op f z = ((Φ z.1).toEuclideanLin.toContinuousLinearMap) (f z) := by
  intro Φ
  obtain ⟨M, hM, hpsd⟩ := exists_posSemidef_polynomial_matrixMultiplier hk hℓ hcp F c
  rw [show (fun z w : Ω ↦ (M : ℂ) * ℓ z.1 w.1) = fun z w : Ω ↦ (Real.sqrt M : ℂ) ^ 2 * ℓ z.1 w.1
    by ext z w; rw [← Complex.ofReal_pow, Real.sq_sqrt hM.le]] at hpsd
  rw [RKHS.posSemidef_matrixMultiplierDefect_iff] at hpsd
  obtain ⟨M_op, _, hM_op⟩ := ((RKHS.exists_multCLM_norm_le_tfae hkK hℓK
    (fun z : Ω ↦ (Φ z.1).toEuclideanLin.toContinuousLinearMap) (Real.sqrt_nonneg M)).out 1 2).mpr
    hpsd
  exact ⟨M_op, hM_op⟩

private lemma inv_coeff_le_norm_sq_of_rkhs {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {ℓc : (Fin g → ℕ) → ℝ}
    (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    {Hℓ : Type*} [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ] [CompleteSpace Hℓ]
    [RKHS ℂ Hℓ Ω ℂ]
    (hℓK : RKHS.kernel Hℓ = RKHS.scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) ℂ)
    (b : Fin g → ℕ) (zb : Hℓ) (hzb : ∀ z : Ω, zb z = ∏ j : Fin g, z.1 j ^ b j) :
    (ℓc b)⁻¹ ≤ ‖zb‖ ^ 2 := by
  classical
  let D : Matrix Ω Ω ℂ :=
    Matrix.of fun z w ↦ ((‖zb‖ ^ 2 : ℝ) : ℂ) * ℓ z.1 w.1 - zb z * starRingEnd ℂ (zb w)
  have hD_herm : D.IsHermitian := by
    ext z w
    simp only [D, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul,
      hℓ.posSemidef.isHermitian.apply z w, Complex.star_def, Complex.conj_ofReal,
      starRingEnd_self_apply]
    ring
  have hD_psd : D.PosSemidef := by
    refine TauCeti.posSemidef_of_support_posSemidef _ hD_herm fun S ↦
      Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (hD_herm.submatrix Subtype.val) fun v ↦ ?_
    let u : Hℓ := ∑ p : S.support, v p • RKHS.kerFun Hℓ p.1 (1 : ℂ)
    have hu_sq : ((‖u‖ ^ 2 : ℝ) : ℂ) =
        ∑ p : S.support, ∑ q : S.support, star (v p) * ℓ p.1.1 q.1.1 * v q := by
      rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
        ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u, sum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_; rw [inner_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [inner_smul_left, inner_smul_right, ← RKHS.kernel_inner, hℓK, RKHS.scalarOpKernel_apply,
        smul_eq_mul, mul_one, RCLike.inner_apply, one_mul, ← Complex.star_def,
        hℓ.posSemidef.isHermitian.apply p.1 q.1, RCLike.star_def]
      ring
    have huz_eq : ⟪u, zb⟫_ℂ = ∑ p : S.support, star (v p) * zb p.1 := by
      rw [sum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [inner_smul_left, RKHS.kerFun_inner, RCLike.inner_apply, map_one, mul_one,
        RCLike.star_def]
    have huz_sq : ((‖⟪u, zb⟫_ℂ‖ ^ 2 : ℝ) : ℂ) =
        ∑ p : S.support, ∑ q : S.support, star (v p) * (zb p.1 * starRingEnd ℂ (zb q.1)) * v q := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
        huz_eq, map_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [map_mul, Complex.star_def, starRingEnd_self_apply]
      ring
    have hquad : star v ⬝ᵥ (Matrix.of fun i j : S.support ↦ D i.1 j.1).mulVec v =
        (((‖zb‖ ^ 2 * ‖u‖ ^ 2 - ‖⟪u, zb⟫_ℂ‖ ^ 2 : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sub, Complex.ofReal_mul, hu_sq, huz_sq, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun q _ ↦ by dsimp only [D]; rw [Matrix.of_apply]; ring
    have hcs : ‖⟪u, zb⟫_ℂ‖ ^ 2 ≤ ‖zb‖ ^ 2 * ‖u‖ ^ 2 := by
      calc ‖⟪u, zb⟫_ℂ‖ ^ 2 ≤ (‖u‖ * ‖zb‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm u zb) 2
        _ = ‖zb‖ ^ 2 * ‖u‖ ^ 2 := by ring
    change 0 ≤ star v ⬝ᵥ (Matrix.of fun i j : S.support ↦ D i.1 j.1).mulVec v
    rw [hquad, RCLike.nonneg_iff, RCLike.re_eq_complex_re, RCLike.im_eq_complex_im,
      Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨sub_nonneg.mpr hcs, rfl⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hℓ.isOpen 0 hℓ.zero_mem
  let fc : (Fin g → ℕ) → ℝ := fun a ↦ ‖zb‖ ^ 2 * ℓc a - if a = b then 1 else 0
  have hfc_sub : ball (0 : Fin g → ℂ) r ⊆ Complex.diagConvDomain fc := fun x hx ↦ by
    rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable]
    obtain ⟨r₁, hr₁, hb₁⟩ := Complex.diagConvDomain_eq_setOf_exists_ball_summable ℓc ▸
      hℓ.subset_diagConvDomain (hball hx)
    refine ⟨r₁, hr₁, fun y hy ↦ ?_⟩
    have hsm1 : Summable fun a ↦ ‖zb‖ ^ 2 * ℓc a * ∏ j : Fin g, ‖y j‖ ^ (2 * a j) :=
      ((hb₁ y hy).mul_left (‖zb‖ ^ 2)).congr fun a ↦ by
        rw [abs_of_pos (hℓ.coeff_pos a), mul_assoc]
    have hsm2 : Summable fun a : Fin g → ℕ ↦
        (if a = b then (1 : ℝ) else 0) * ∏ j : Fin g, ‖y j‖ ^ (2 * a j) :=
      summable_of_ne_finset_zero (s := {b}) fun a ha ↦ by
        simp [Finset.mem_singleton.not.mp ha]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_) (hsm1.add hsm2)
    refine (mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add ?_ ?_))
      (by positivity)).trans_eq (add_mul _ _ _)
    · rw [abs_of_nonneg (mul_nonneg (sq_nonneg _) (hℓ.coeff_pos a).le)]
    · split_ifs <;> simp
  have hker_psd : Matrix.PosSemidef fun z w : ball (0 : Fin g → ℂ) r ↦
      Complex.diagSeriesKernel fc z.1 w.1 := by
    have hsum_b (z w : ball (0 : Fin g → ℂ) r) :
        HasSum (fun a : Fin g → ℕ ↦ (if a = b then (1 : ℂ) else 0) *
            ∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ a j)
          (zb ⟨z.1, hball z.2⟩ * starRingEnd ℂ (zb ⟨w.1, hball w.2⟩)) := by
      rw [hzb, hzb, map_prod]
      simp_rw [map_pow, ← Finset.prod_mul_distrib, ← mul_pow]
      have hsingle := hasSum_ite_eq b (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j)
      exact hsingle.congr_fun fun a ↦ by split_ifs with hab <;> simp [hab]
    rw [show (fun z w : ball (0 : Fin g → ℂ) r ↦ Complex.diagSeriesKernel fc z.1 w.1) =
        fun z w : ball (0 : Fin g → ℂ) r ↦ D ⟨z.1, hball z.2⟩ ⟨w.1, hball w.2⟩ by
      ext z w
      rw [Complex.diagSeriesKernel_def,
        (((hℓ.hasSum (hball z.2) (hball w.2)).mul_left ((‖zb‖ ^ 2 : ℝ) : ℂ)).sub
          (hsum_b z w)).congr_fun (fun a ↦ by
            dsimp [fc]; split_ifs <;> simp <;> ring) |>.tsum_eq]
      dsimp only [D]; rw [Matrix.of_apply]]
    exact hD_psd.submatrix fun z : ball (0 : Fin g → ℂ) r ↦ (⟨z.1, hball z.2⟩ : Ω)
  have hb_nn := nonneg_coeff_of_posSemidef_diagSeries hr hfc_sub hker_psd b
  simp only [fc, ↓reduceIte] at hb_nn
  calc (ℓc b)⁻¹ = 1 * (ℓc b)⁻¹ := (one_mul _).symm
    _ ≤ (‖zb‖ ^ 2 * ℓc b) * (ℓc b)⁻¹ :=
      mul_le_mul_of_nonneg_right (by linarith) (inv_nonneg.mpr (hℓ.coeff_pos b).le)
    _ = ‖zb‖ ^ 2 := mul_inv_cancel_right₀ (hℓ.coeff_pos b).ne' _

/-- Scalar monomial multiplier norm equality: if `(k, ℓ)` is a complete Pick pair of diagonal
holomorphic kernels on `Ω` with `k` normalized (`kc 0 = 1`), then for every multi-index `b`,
the monomial `z^b` belongs to `H_ℓ`, defines a bounded multiplier `M_op : H_k →L[ℂ] H_ℓ`, and
satisfies `‖M_op‖ = ‖z^b‖_{H_ℓ} = (ℓc b)⁻¹/²`. -/
theorem exists_monomial_multCLM_norm_eq_of_normalized {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    (b : Fin g → ℕ)
    {Hk Hℓ : Type*} [NormedAddCommGroup Hk] [InnerProductSpace ℂ Hk] [CompleteSpace Hk]
    [RKHS ℂ Hk Ω ℂ] [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ] [CompleteSpace Hℓ]
    [RKHS ℂ Hℓ Ω ℂ]
    (hkK : RKHS.kernel Hk = RKHS.scalarOpKernel (fun z w : Ω ↦ k z.1 w.1) ℂ)
    (hℓK : RKHS.kernel Hℓ = RKHS.scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) ℂ) :
    ∃ (M_op : Hk →L[ℂ] Hℓ) (zb : Hℓ),
      (∀ (f : Hk) (z : Ω), M_op f z = (∏ j : Fin g, z.1 j ^ b j) * f z) ∧
      (∀ z : Ω, zb z = ∏ j : Fin g, z.1 j ^ b j) ∧
      ‖M_op‖ = ‖zb‖ ∧ ‖zb‖ = Real.sqrt (ℓc b)⁻¹ := by
  have hpsd := posSemidef_inv_coeff_monomial_defect_of_normalized hk hℓ hcp b
  let c : ℝ := Real.sqrt (ℓc b)⁻¹
  have hc_nn : 0 ≤ c := Real.sqrt_nonneg _
  have hc_sq : (c : ℂ) ^ 2 = ((ℓc b)⁻¹ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (inv_nonneg.mpr (hℓ.coeff_pos b).le),
      Complex.ofReal_inv]
  let Φ : Ω → (ℂ →L[ℂ] ℂ) :=
    fun z ↦ (∏ j : Fin g, z.1 j ^ b j) • ContinuousLinearMap.id ℂ ℂ
  have hΦ_psd :
      (RKHS.multiplierDefectKernel (fun z w : Ω ↦ k z.1 w.1)
        (fun z w : Ω ↦ (c : ℂ) ^ 2 * ℓ z.1 w.1) Φ).PosSemidef := by
    have h1 : RKHS.multiplierDefectKernel (fun z w : Ω ↦ k z.1 w.1)
        (fun z w : Ω ↦ (c : ℂ) ^ 2 * ℓ z.1 w.1) Φ =
        RKHS.scalarOpKernel (fun z w : Ω ↦ ((ℓc b)⁻¹ : ℂ) * ℓ z.1 w.1 -
          (∏ j : Fin g, (z.1 j * starRingEnd ℂ (w.1 j)) ^ b j) * k z.1 w.1) ℂ := by
      ext z w
      simp only [RKHS.multiplierDefectKernel_apply, RKHS.scalarOpKernel_apply, Φ,
        smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, map_smulₛₗ,
        ContinuousLinearMap.adjoint_id, map_prod, map_pow, hc_sq, mul_one]
      simp_rw [← Finset.prod_mul_distrib, ← mul_pow]
      ring
    rw [h1]
    exact RKHS.posSemidef_scalarOpKernel hpsd
  obtain ⟨M_op, hM_norm, hM_op⟩ :=
    ((RKHS.exists_multCLM_norm_le_tfae hkK hℓK Φ hc_nn).out 1 2).mpr hΦ_psd
  have hM_mul : ∀ (f : Hk) (z : Ω), M_op f z = (∏ j : Fin g, z.1 j ^ b j) * f z := by
    intro f z; simpa [Φ, smul_eq_mul] using hM_op f z
  let z₀ : Ω := ⟨0, hk.isDiagHolomorphicKernelOn.zero_mem⟩
  let k₀ : Hk := RKHS.kerFun Hk z₀ (1 : ℂ)
  have hk₀_apply (z : Ω) : k₀ z = 1 := by
    dsimp [k₀]
    rw [RKHS.kerFun_apply, hkK, RKHS.scalarOpKernel_apply, smul_eq_mul, mul_one,
      hk.eval_zero_right z.2]
  have hk₀_norm : ‖k₀‖ = 1 := by
    have hsq : ‖k₀‖ ^ 2 = 1 := by
      have hc_eq : ((‖k₀‖ ^ 2 : ℝ) : ℂ) = ⟪k₀, k₀⟫_ℂ := by
        rw [Complex.ofReal_pow, ← RCLike.ofReal_eq_complex_ofReal,
          ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ) k₀]
      have hinner : ⟪k₀, k₀⟫_ℂ = 1 := by
        dsimp [k₀]
        rw [← RKHS.kernel_inner, hkK, RKHS.scalarOpKernel_apply, smul_eq_mul, mul_one,
          hk.eval_zero_right z₀.2, RCLike.inner_apply, map_one, mul_one]
      exact_mod_cast hc_eq.trans hinner
    nlinarith [norm_nonneg k₀]
  let zb : Hℓ := M_op k₀
  have hzb : ∀ z : Ω, zb z = ∏ j : Fin g, z.1 j ^ b j := by
    intro z; dsimp [zb]; rw [hM_mul k₀ z, hk₀_apply z, mul_one]
  have hzb_ge : c ≤ ‖zb‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg zb, inv_coeff_le_norm_sq_of_rkhs hℓ hℓK b zb hzb⟩
  have hzb_le_M : ‖zb‖ ≤ ‖M_op‖ := by
    calc ‖zb‖ = ‖M_op k₀‖ := rfl
      _ ≤ ‖M_op‖ * ‖k₀‖ := M_op.le_opNorm k₀
      _ = ‖M_op‖ := by rw [hk₀_norm, mul_one]
  exact ⟨M_op, zb, hM_mul, hzb, le_antisymm (hM_norm.trans hzb_ge) hzb_le_M,
    le_antisymm (hzb_le_M.trans hM_norm) hzb_ge⟩

/-- Norm equality for scalar monomial multipliers: if `k` is normalized, `(k, ℓ)` is a complete
Pick pair of diagonal holomorphic kernels on `Ω`, `M_op : H_k →L[ℂ] H_ℓ` is multiplication by
`z^b`, and `zb : H_ℓ` represents `z^b`, then `‖M_op‖ = ‖zb‖`. -/
theorem opNorm_monomial_multCLM_eq_norm_of_normalized {Ω : Set (Fin g → ℂ)}
    {k ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc ℓc : (Fin g → ℕ) → ℝ}
    (hk : IsNormalizedDiagHolomorphicKernelOn Ω k kc) (hℓ : IsDiagHolomorphicKernelOn Ω ℓ ℓc)
    (hcp : IsCompletePickPair (fun z w : Ω ↦ k z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1))
    (b : Fin g → ℕ)
    {Hk Hℓ : Type*} [NormedAddCommGroup Hk] [InnerProductSpace ℂ Hk] [CompleteSpace Hk]
    [RKHS ℂ Hk Ω ℂ] [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ] [CompleteSpace Hℓ]
    [RKHS ℂ Hℓ Ω ℂ]
    (hkK : RKHS.kernel Hk = RKHS.scalarOpKernel (fun z w : Ω ↦ k z.1 w.1) ℂ)
    (hℓK : RKHS.kernel Hℓ = RKHS.scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) ℂ)
    {M_op : Hk →L[ℂ] Hℓ} (hM : ∀ (f : Hk) (z : Ω), M_op f z = (∏ j : Fin g, z.1 j ^ b j) * f z)
    {zb : Hℓ} (hzb : ∀ z : Ω, zb z = ∏ j : Fin g, z.1 j ^ b j) :
    ‖M_op‖ = ‖zb‖ := by
  obtain ⟨M_op', zb', hM', hzb', hnorm, _⟩ :=
    exists_monomial_multCLM_norm_eq_of_normalized hk hℓ hcp b hkK hℓK
  have hMeq : M_op = M_op' := RKHS.multCLM_unique
    (Φ := fun z : Ω ↦ (∏ j : Fin g, z.1 j ^ b j) • ContinuousLinearMap.id ℂ ℂ)
    (fun f z ↦ by simpa [smul_eq_mul] using hM f z)
    (fun f z ↦ by simpa [smul_eq_mul] using hM' f z)
  have hzeq : zb = zb' := RKHS.ext fun z ↦ (hzb z).trans (hzb' z).symm
  rw [hMeq, hzeq, hnorm]

end PolynomialMultiplierOperators
end Papers.arxiv_2405_16319
