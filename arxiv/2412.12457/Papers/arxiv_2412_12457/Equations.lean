module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sultan Aitzhan, David M. Ambrose, "Local
   well-posedness of the Benjamin-Ono equation with spatially quasiperiodic data",
   arXiv:2412.12457v1, https://arxiv.org/abs/2412.12457. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.ODE.Gronwall
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2412_12457.SobolevCalculus

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2412_12457.FractionalLeibniz

/-!
# Regularized and Full Quasiperiodic Benjamin-Ono Evolution Equations

This module defines the vector fields, solution predicates, spatial-reflection and time-reversal
symmetries, operator commutation identities, and Hilbert-space Grönwall comparison lemmas for both
the frequency-truncated regularized Benjamin-Ono equation ((2)) and the full
quasiperiodic Benjamin-Ono equation ((19)).

## Source correspondence

Formalizes the evolution equations (2) (Introduction & Section 3) and
(19) (Section 4), together with the time-shift and `(t, x) ↦ (-t, -x)` symmetry
reductions of Section 4 (`L1761–1770`) in Aitzhan–Ambrose, `arXiv:2412.12457v1` (2024-12-16).

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace Topology

noncomputable section

namespace Papers.arxiv_2412_12457

/-! ### Hilbert-Space and Riccati Grönwall Comparison Lemmas -/

section GronwallHelpers

/-- Restricting a derivative within `[a, b]` at `t ∈ [a, b)` to the right-hand ray `(t, ∞)`. -/
lemma hasDerivWithinAt_Ioi_of_Icc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} {f' : E} {a b t : ℝ} (ht : t ∈ Set.Ico a b)
    (hf : HasDerivWithinAt f f' (Set.Icc a b) t) :
    HasDerivWithinAt f f' (Set.Ioi t) t := by
  have hsub : Set.Ioc t b ⊆ Set.Icc a b := fun z hz ↦ ⟨ht.1.trans hz.1.le, hz.2⟩
  have hmem : Set.Ioc t b ∈ 𝓝[>] t :=
    mem_nhdsWithin.mpr ⟨Set.Iio b, isOpen_Iio, ht.2, fun z hz ↦ ⟨hz.2, hz.1.le⟩⟩
  exact (hf.mono hsub).mono_of_mem_nhdsWithin hmem

private lemma exists_frequently_slope_lt_of_hasDerivWithinAt_Ioi {f : ℝ → ℝ} {f' t r : ℝ}
    (hf : HasDerivWithinAt f f' (Set.Ioi t) t) (hr : f' < r) :
    ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (f z - f t) < r := by
  have hlim := hasDerivWithinAt_iff_tendsto_slope.mp hf
  rw [Set.sdiff_singleton_eq_self (fun h : t ∈ Set.Ioi t ↦ lt_irrefl t h)] at hlim
  have hlim' : Filter.Tendsto (fun z ↦ (z - t)⁻¹ * (f z - f t)) (𝓝[>] t) (𝓝 f') :=
    hlim.congr fun z ↦ by simp [slope_def_field, div_eq_inv_mul]
  exact (hlim'.eventually (gt_mem_nhds hr)).frequently

/-- Elementary upper bound `gronwallBound δ K ε t ≤ (δ + ε * t) * exp (K * t)` valid uniformly for
all `K ≥ 0` and `ε ≥ 0` without `K = 0` case splits in downstream estimates. -/
lemma gronwallBound_le_add_mul_exp {δ K ε t : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε) :
    gronwallBound δ K ε t ≤ (δ + ε * t) * Real.exp (K * t) := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0]
  · rw [gronwallBound_of_K_ne_0 hK0]
    have hexp_pos : 0 < Real.exp (K * t) := Real.exp_pos _
    have h1 : 1 - K * t ≤ Real.exp (-(K * t)) := by
      linarith [Real.add_one_le_exp (-(K * t))]
    have h2 : (1 - K * t) * Real.exp (K * t) ≤ 1 := by
      calc (1 - K * t) * Real.exp (K * t)
          ≤ Real.exp (-(K * t)) * Real.exp (K * t) :=
            mul_le_mul_of_nonneg_right h1 hexp_pos.le
        _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have h3 : Real.exp (K * t) - 1 ≤ K * t * Real.exp (K * t) := by linarith
    have h4 : ε / K * (Real.exp (K * t) - 1) ≤ ε * t * Real.exp (K * t) := by
      calc ε / K * (Real.exp (K * t) - 1)
          ≤ ε / K * (K * t * Real.exp (K * t)) :=
            mul_le_mul_of_nonneg_left h3 (div_nonneg hε hK)
        _ = ε * t * Real.exp (K * t) := by field_simp [hK0]
    linarith

private lemma gronwallBound_add_init (δ η K ε t : ℝ) :
    gronwallBound (δ + η) K ε t ≤ gronwallBound δ K ε t + η * Real.exp (K * t) := by
  by_cases hK0 : K = 0
  · subst hK0
    rw [gronwallBound_K0, gronwallBound_K0, zero_mul, Real.exp_zero, mul_one]; dsimp; linarith
  · rw [gronwallBound_of_K_ne_0 hK0, gronwallBound_of_K_ne_0 hK0]; linarith

private lemma gronwallBound_mono_init {δ₁ δ₂ K ε t : ℝ} (hδ : δ₁ ≤ δ₂) :
    gronwallBound δ₁ K ε t ≤ gronwallBound δ₂ K ε t := by
  by_cases hK0 : K = 0
  · subst hK0; simp [gronwallBound_K0, hδ]
  · rw [gronwallBound_of_K_ne_0 hK0, gronwallBound_of_K_ne_0 hK0]
    nlinarith [Real.exp_pos (K * t)]

/-- Hilbert-space Grönwall inequality from an inner-product differential estimate: if `f` has
derivative `f'` within `[0, T]` and `⟪f t, f' t⟫_ℝ ≤ K * ‖f t‖ ^ 2 + ε * ‖f t‖`, then
`‖f t‖ ≤ gronwallBound ‖f 0‖ K ε t` on `[0, T]`. -/
theorem norm_le_gronwallBound_of_inner_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f f' : ℝ → F} {T K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (f' t) (Set.Icc 0 T) t)
    (hinner : ∀ t ∈ Set.Icc 0 T, ⟪f t, f' t⟫_ℝ ≤ K * ‖f t‖ ^ 2 + ε * ‖f t‖) :
    ∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ gronwallBound ‖f 0‖ K ε t := by
  intro t ht
  refine le_of_forall_pos_lt_add fun δ_pos hδ_pos ↦ ?_
  set η : ℝ := δ_pos / (2 * Real.exp (K * t))
  have hη : 0 < η := div_pos hδ_pos (mul_pos zero_lt_two (Real.exp_pos _))
  let y : ℝ → ℝ := fun τ ↦ Real.sqrt (‖f τ‖ ^ 2 + η ^ 2)
  let y' : ℝ → ℝ := fun τ ↦ ⟪f τ, f' τ⟫_ℝ / y τ
  have hy_pos : ∀ τ, 0 < y τ := fun τ ↦ Real.sqrt_pos.mpr (by positivity)
  have hy_ge : ∀ τ, ‖f τ‖ ≤ y τ := fun τ ↦ by
    rw [← Real.sqrt_sq (norm_nonneg (f τ))]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg η])
  have hy_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt y (y' τ) (Set.Icc 0 T) τ := by
    intro τ hτ
    have hsq : HasDerivWithinAt (fun s ↦ ‖f s‖ ^ 2 + η ^ 2) (2 * ⟪f τ, f' τ⟫_ℝ) (Set.Icc 0 T) τ :=
      (hf τ hτ).norm_sq.add_const (η ^ 2)
    have hrt : HasDerivWithinAt y
        (1 / (2 * Real.sqrt (‖f τ‖ ^ 2 + η ^ 2)) * (2 * ⟪f τ, f' τ⟫_ℝ)) (Set.Icc 0 T) τ :=
      (Real.hasDerivAt_sqrt (by positivity : ‖f τ‖ ^ 2 + η ^ 2 ≠ 0)).comp_hasDerivWithinAt τ hsq
    refine hrt.congr_deriv ?_
    change 1 / (2 * y τ) * (2 * ⟪f τ, f' τ⟫_ℝ) = ⟪f τ, f' τ⟫_ℝ / y τ
    field_simp [(hy_pos τ).ne']
  have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
    fun τ hτ ↦ (hy_deriv τ hτ).continuousWithinAt
  have hy_bound : ∀ τ ∈ Set.Ico 0 T, y' τ ≤ K * y τ + ε := by
    intro τ hτ
    have hτ_mem : τ ∈ Set.Icc 0 T := ⟨hτ.1, hτ.2.le⟩
    have h1 : ⟪f τ, f' τ⟫_ℝ ≤ K * y τ ^ 2 + ε * y τ := by
      have hsq_le : ‖f τ‖ ^ 2 ≤ y τ ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hy_ge τ) 2
      calc ⟪f τ, f' τ⟫_ℝ
          ≤ K * ‖f τ‖ ^ 2 + ε * ‖f τ‖ := hinner τ hτ_mem
        _ ≤ K * y τ ^ 2 + ε * y τ :=
            add_le_add (mul_le_mul_of_nonneg_left hsq_le hK)
              (mul_le_mul_of_nonneg_left (hy_ge τ) hε)
    dsimp [y']
    rw [div_le_iff₀ (hy_pos τ)]
    linarith
  have hy_gron := le_gronwallBound_of_liminf_deriv_right_le hy_cont
    (fun τ hτ r hr ↦ exists_frequently_slope_lt_of_hasDerivWithinAt_Ioi
      (hasDerivWithinAt_Ioi_of_Icc hτ (hy_deriv τ ⟨hτ.1, hτ.2.le⟩)) hr)
    le_rfl hy_bound t ht
  rw [sub_zero] at hy_gron
  have hy0_le : y 0 ≤ ‖f 0‖ + η := by
    have hsq : ‖f 0‖ ^ 2 + η ^ 2 ≤ (‖f 0‖ + η) ^ 2 := by
      nlinarith [norm_nonneg (f 0), hη]
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (by positivity))
  have hstep1 : ‖f t‖ ≤ gronwallBound (‖f 0‖ + η) K ε t :=
    (hy_ge t).trans (hy_gron.trans (gronwallBound_mono_init hy0_le))
  have hstep2 : gronwallBound (‖f 0‖ + η) K ε t ≤
      gronwallBound ‖f 0‖ K ε t + η * Real.exp (K * t) :=
    gronwallBound_add_init ‖f 0‖ η K ε t
  have hη_mul : η * Real.exp (K * t) = δ_pos / 2 := by
    dsimp [η]; field_simp [(Real.exp_pos (K * t)).ne']
  linarith [hstep1, hstep2, hη_mul, hδ_pos]

/-- Exponential Hilbert-space Grönwall corollary: under the hypotheses of
`norm_le_gronwallBound_of_inner_le`, `‖f t‖ ≤ (‖f 0‖ + ε * t) * exp (K * t)` on `[0, T]`. -/
theorem norm_le_add_mul_exp_of_inner_le {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] {f f' : ℝ → F} {T K ε : ℝ}
    (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hf : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt f (f' t) (Set.Icc 0 T) t)
    (hinner : ∀ t ∈ Set.Icc 0 T, ⟪f t, f' t⟫_ℝ ≤ K * ‖f t‖ ^ 2 + ε * ‖f t‖) :
    ∀ t ∈ Set.Icc 0 T, ‖f t‖ ≤ (‖f 0‖ + ε * t) * Real.exp (K * t) := fun t ht ↦
  (norm_le_gronwallBound_of_inner_le hK hε hf hinner t ht).trans
    (gronwallBound_le_add_mul_exp hK hε)

/-- Riccati differential inequality comparison: if `y > 0` on `[0, T]` satisfies `y 0 ≤ A` and
`y' t ≤ C * y t ^ 2` with `C * A * T < 1`, then `y t ≤ A / (1 - C * A * t)` for all
`t ∈ [0, T]`. -/
theorem le_div_one_sub_of_deriv_le_sq {y y' : ℝ → ℝ} {T C A : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A)
    (hy_pos : ∀ t ∈ Set.Icc 0 T, 0 < y t)
    (hy0 : y 0 ≤ A)
    (hy' : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (y' t) (Set.Icc 0 T) t)
    (hbound : ∀ t ∈ Set.Icc 0 T, y' t ≤ C * y t ^ 2)
    (hT : C * A * T < 1) :
    ∀ t ∈ Set.Icc 0 T, y t ≤ A / (1 - C * A * t) := by
  intro t ht
  have hT_nonneg : 0 ≤ T := ht.1.trans ht.2
  let g : ℝ → ℝ := fun τ ↦ -(y τ)⁻¹
  let g' : ℝ → ℝ := fun τ ↦ y' τ / y τ ^ 2
  have hg_deriv : ∀ τ ∈ Set.Icc 0 T, HasDerivWithinAt g (g' τ) (Set.Icc 0 T) τ := by
    intro τ hτ
    have hinv := (hy' τ hτ).inv (hy_pos τ hτ).ne'
    have hneg : HasDerivWithinAt g (-(-y' τ / y τ ^ 2)) (Set.Icc 0 T) τ := hinv.neg
    exact hneg.congr_deriv (by dsimp [g']; ring)
  have hg_cont : ContinuousOn g (Set.Icc 0 T) :=
    fun τ hτ ↦ (hg_deriv τ hτ).continuousWithinAt
  have hg_bound : ∀ τ ∈ Set.Ico 0 T, g' τ ≤ 0 * g τ + C := by
    intro τ hτ
    rw [zero_mul, zero_add]
    exact (div_le_iff₀ (sq_pos_of_pos (hy_pos τ ⟨hτ.1, hτ.2.le⟩))).mpr (hbound τ ⟨hτ.1, hτ.2.le⟩)
  have hg_gron := le_gronwallBound_of_liminf_deriv_right_le hg_cont
    (fun τ hτ r hr ↦ exists_frequently_slope_lt_of_hasDerivWithinAt_Ioi
      (hasDerivWithinAt_Ioi_of_Icc hτ (hg_deriv τ ⟨hτ.1, hτ.2.le⟩)) hr)
    le_rfl hg_bound t ht
  rw [gronwallBound_K0, sub_zero] at hg_gron
  dsimp [g] at hg_gron
  have hinv_y0 : A⁻¹ ≤ (y 0)⁻¹ :=
    inv_anti₀ (hy_pos 0 ⟨le_rfl, hT_nonneg⟩) hy0
  have hCAt : C * A * t < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_left ht.2 (mul_nonneg hC hA.le)) hT
  have h1_pos : 0 < 1 - C * A * t := sub_pos.mpr hCAt
  have hdiv_eq : (1 - C * A * t) / A = A⁻¹ - C * t := by field_simp [hA.ne']
  have hinv_le : (1 - C * A * t) / A ≤ (y t)⁻¹ := by
    rw [hdiv_eq]; linarith
  have hres := inv_anti₀ (div_pos h1_pos hA) hinv_le
  rwa [inv_inv, inv_div] at hres

end GronwallHelpers

/-! ### Spatial Reflection and Fourier Operator Commutation -/

namespace QPSobolev

variable {N : ℕ} {s : ℝ}

/-- Spatial reflection `(spatialReflect N s u)(x) = u(-x)` on `QPSobolev N s`, acting on Fourier
modes by `k ↦ -k` as a linear isometry. -/
def spatialReflect (N : ℕ) (s : ℝ) : QPSobolev N s →ₗᵢ[ℝ] QPSobolev N s where
  toFun u :=
    { coeff := fun k ↦ u.coeff (-k)
      hermitian := fun k ↦ by rw [neg_neg, u.hermitian, star_star]
      summable_sq := by
        refine ((Equiv.neg (Fin N → ℤ)).summable_iff.mpr u.summable_sq).congr fun k ↦ ?_
        simp [jpBracket_neg] }
  map_add' u v := by ext k; simp
  map_smul' c u := by ext k; simp
  norm_map' u := by
    let v : QPSobolev N s :=
      { coeff := fun k ↦ u.coeff (-k)
        hermitian := fun k ↦ by rw [neg_neg, u.hermitian, star_star]
        summable_sq := ((Equiv.neg (Fin N → ℤ)).summable_iff.mpr u.summable_sq).congr
          fun k ↦ by simp [jpBracket_neg] }
    change ‖v‖ = ‖u‖
    refine (sq_eq_sq₀ (norm_nonneg v) (norm_nonneg u)).mp ?_
    rw [norm_sq_eq, norm_sq_eq]
    conv_rhs => rw [← (Equiv.neg (Fin N → ℤ)).tsum_eq]
    exact tsum_congr fun k ↦ by simp [v, jpBracket_neg]

@[simp] lemma spatialReflect_coeff (u : QPSobolev N s) (k : Fin N → ℤ) :
    (spatialReflect N s u).coeff k = u.coeff (-k) := by rfl

@[simp] lemma spatialReflect_involutive (u : QPSobolev N s) :
    spatialReflect N s (spatialReflect N s u) = u := by ext k; simp [spatialReflect_coeff]

lemma spatialReflect_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (u : QPSobolev N s₂) :
    spatialReflect N s₁ (castLE h u) = castLE h (spatialReflect N s₂ u) := by
  ext k; simp [spatialReflect_coeff, castLE_coeff]

lemma evalComplex_spatialReflect (α : Fin N → ℝ) (u : QPSobolev N s) (x : ℝ) :
    (spatialReflect N s u).evalComplex α x = u.evalComplex α (-x) := by
  rw [evalComplex_def, evalComplex_def, ← (Equiv.neg (Fin N → ℤ)).tsum_eq]
  refine tsum_congr fun k ↦ ?_
  simp only [spatialReflect_coeff, Equiv.neg_apply, neg_neg, freqDot_neg, Complex.ofReal_neg]
  congr 2; ring

/-- Pointwise evaluation of `spatialReflect N s u` at `x` equals `u.eval α (-x)`. -/
theorem eval_spatialReflect (α : Fin N → ℝ) (u : QPSobolev N s) (x : ℝ) :
    (spatialReflect N s u).eval α x = u.eval α (-x) := by
  rw [eval_def, eval_def, evalComplex_spatialReflect α u x]

lemma derivOp_spatialReflect (α : Fin N → ℝ) (u : QPSobolev N s) :
    derivOp α (spatialReflect N s u) = -spatialReflect N (s - 1) (derivOp α u) := by
  ext k; simp only [derivOp_coeff, spatialReflect_coeff, neg_coeff, freqDot_neg, Complex.ofReal_neg]
  ring

lemma deriv2Op_spatialReflect (α : Fin N → ℝ) (u : QPSobolev N s) :
    deriv2Op α (spatialReflect N s u) = spatialReflect N (s - 2) (deriv2Op α u) := by
  ext k; simp [deriv2Op_coeff, freqDot_neg]

lemma hilbertTransform_spatialReflect (α : Fin N → ℝ) (u : QPSobolev N s) :
    hilbertTransform α (spatialReflect N s u) = -spatialReflect N s (hilbertTransform α u) := by
  ext k; simp only [hilbertTransform_coeff, spatialReflect_coeff, neg_coeff, freqDot_neg,
    Real.sign_neg, Complex.ofReal_neg]
  ring

lemma algebraMul_spatialReflect {s : ℝ} (hs : (N : ℝ) / 2 < s) (u v : QPSobolev N s) :
    algebraMul hs (spatialReflect N s u) (spatialReflect N s v) =
      spatialReflect N s (algebraMul hs u v) := by
  ext k; simp only [algebraMul_coeff, spatialReflect_coeff]
  rw [← (Equiv.neg (Fin N → ℤ)).tsum_eq]
  exact tsum_congr fun j ↦ by simp only [Equiv.neg_apply, neg_neg, show -(k - -j) = -k - j by abel]

/-! #### Commutation and Embedding Identities for Multiplier Operators -/

lemma derivOp_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂) :
    derivOp α (castLE h u) = castLE (by linarith : s₁ - 1 ≤ s₂ - 1) (derivOp α u) := by
  ext k; simp [derivOp_coeff, castLE_coeff]

lemma deriv2Op_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂) :
    deriv2Op α (castLE h u) = castLE (by linarith : s₁ - 2 ≤ s₂ - 2) (deriv2Op α u) := by
  ext k; simp [deriv2Op_coeff, castLE_coeff]

lemma hilbertTransform_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂) :
    hilbertTransform α (castLE h u) = castLE h (hilbertTransform α u) := by
  ext k; simp [hilbertTransform_coeff, castLE_coeff]

lemma chiDerivOp_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s₂) :
    chiDerivOp α n (castLE h u) = castLE h (chiDerivOp α n u) := by
  ext k; simp [chiDerivOp_coeff, castLE_coeff]

lemma chiHilbertDeriv2Op_castLE {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s₂) :
    chiHilbertDeriv2Op α n (castLE h u) = castLE h (chiHilbertDeriv2Op α n u) := by
  ext k; simp [chiHilbertDeriv2Op_coeff, castLE_coeff]

@[simp] lemma chiDerivOp_chiTrunc (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    chiDerivOp α n (chiTrunc α n u) = chiDerivOp α n u := by
  ext k; simp only [chiDerivOp_coeff, chiTrunc_coeff]; split_ifs <;> rfl

@[simp] lemma chiTrunc_chiDerivOp (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    chiTrunc α n (chiDerivOp α n u) = chiDerivOp α n u := by
  ext k; simp only [chiTrunc_coeff, chiDerivOp_coeff]; split_ifs <;> rfl

@[simp] lemma chiHilbertDeriv2Op_chiTrunc (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    chiHilbertDeriv2Op α n (chiTrunc α n u) = chiHilbertDeriv2Op α n u := by
  ext k; simp only [chiHilbertDeriv2Op_coeff, chiTrunc_coeff]; split_ifs <;> rfl

@[simp] lemma chiTrunc_chiHilbertDeriv2Op (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    chiTrunc α n (chiHilbertDeriv2Op α n u) = chiHilbertDeriv2Op α n u := by
  ext k; simp only [chiTrunc_coeff, chiHilbertDeriv2Op_coeff]; split_ifs <;> rfl

lemma castLE_chiDerivOp_eq (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    castLE (by linarith : s - 1 ≤ s) (chiDerivOp α n u) = chiTrunc α n (derivOp α u) := by
  ext k; simp only [castLE_coeff, chiDerivOp_coeff, chiTrunc_coeff, derivOp_coeff]

lemma derivOp_chiTrunc_eq (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    derivOp α (chiTrunc α n u) = castLE (by linarith : s - 1 ≤ s) (chiDerivOp α n u) := by
  ext k; simp only [derivOp_coeff, chiTrunc_coeff, castLE_coeff, chiDerivOp_coeff]
  split_ifs <;> simp

lemma castLE_chiHilbertDeriv2Op_eq (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    castLE (by linarith : s - 2 ≤ s) (chiHilbertDeriv2Op α n u) =
      chiTrunc α n (hilbertTransform α (deriv2Op α u)) := by
  ext k
  simp only [castLE_coeff, chiHilbertDeriv2Op_coeff, chiTrunc_coeff, hilbertTransform_coeff,
    deriv2Op_coeff]
  split_ifs
  · have hi2 : (Complex.I * (freqDot α k : ℂ)) ^ 2 = -((freqDot α k : ℂ) ^ 2) := by
      rw [mul_pow, Complex.I_sq]; ring
    rw [hi2]; ring
  · rfl

lemma fracDerivL2_chiTrunc {s : ℝ} (hs : 0 ≤ s) (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    fracDerivL2 hs (chiTrunc α n u) = chiTrunc α n (fracDerivL2 hs u) := by
  ext k; simp only [fracDerivL2_coeff, chiTrunc_coeff]; split_ifs <;> simp

lemma fracDerivL2_chiHilbertDeriv2Op {s : ℝ} (hs : 0 ≤ s) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s) :
    fracDerivL2 hs (chiHilbertDeriv2Op α n u) = chiHilbertDeriv2Op α n (fracDerivL2 hs u) := by
  ext k; simp only [fracDerivL2_coeff, chiHilbertDeriv2Op_coeff]; split_ifs <;> ring

lemma toL2_chiTrunc {s : ℝ} (hs : 0 ≤ s) (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    toL2 hs (chiTrunc α n u) = chiTrunc α n (toL2 hs u) := by
  ext k; simp [toL2_coeff, chiTrunc_coeff]

lemma toL2_chiDerivOp {s : ℝ} (hs : 0 ≤ s) (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    toL2 hs (chiDerivOp α n u) = chiDerivOp α n (toL2 hs u) := by
  ext k; simp [toL2_coeff, chiDerivOp_coeff]

lemma toL2_chiHilbertDeriv2Op {s : ℝ} (hs : 0 ≤ s) (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s) :
    toL2 hs (chiHilbertDeriv2Op α n u) = chiHilbertDeriv2Op α n (toL2 hs u) := by
  ext k; simp [toL2_coeff, chiHilbertDeriv2Op_coeff]

lemma hilbertTransform_derivOp_comm (α : Fin N → ℝ) (u : QPSobolev N s) :
    hilbertTransform α (derivOp α u) = derivOp α (hilbertTransform α u) := by
  ext k; simp only [hilbertTransform_coeff, derivOp_coeff]; ring

lemma derivOp_derivOp_coeff (α : Fin N → ℝ) (u : QPSobolev N s) (k : Fin N → ℤ) :
    (derivOp α (derivOp α u)).coeff k = (deriv2Op α u).coeff k := by
  simp only [derivOp_coeff, deriv2Op_coeff]
  have : Complex.I * (freqDot α k : ℂ) * (Complex.I * (freqDot α k : ℂ) * u.coeff k) =
      (Complex.I ^ 2) * (freqDot α k : ℂ) ^ 2 * u.coeff k := by ring
  rw [this, Complex.I_sq]; ring

end QPSobolev

/-! ### Regularized Benjamin-Ono Vector Field and Solutions ((2)) -/

section RegularizedBO

variable {N : ℕ}

/-- Nonlinear term $\chi_n [(\chi_n u)(\chi_n u_x)]$ of the regularized Benjamin-Ono equation
(2) on `QPSobolev N s` ($s > N / 2$). -/
def regBONonlinear {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s) : QPSobolev N s :=
  QPSobolev.chiTrunc α n
    (QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n u) (QPSobolev.chiDerivOp α n u))

lemma regBONonlinear_def {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s) :
    regBONonlinear hs α n u =
      QPSobolev.chiTrunc α n
        (QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n u) (QPSobolev.chiDerivOp α n u)) := by
  show regBONonlinear hs α n u = _
  rfl

/-- Full vector field $F_n(u) = \chi_n [(\chi_n u)(\chi_n u_x)] + \chi_n [H u_{xx}]$ of the
regularized Benjamin-Ono equation (2) on `QPSobolev N s` ($s > N / 2$). -/
def regBOVectorField {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s) : QPSobolev N s :=
  regBONonlinear hs α n u + QPSobolev.chiHilbertDeriv2Op α n u

lemma regBOVectorField_def {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s) :
    regBOVectorField hs α n u =
      regBONonlinear hs α n u + QPSobolev.chiHilbertDeriv2Op α n u := by
  show regBOVectorField hs α n u = _
  rfl

@[simp] lemma regBONonlinear_zero {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ) :
    regBONonlinear hs α n (0 : QPSobolev N s) = 0 := by
  ext k; simp [regBONonlinear_def, QPSobolev.zero_coeff]

@[simp] lemma regBOVectorField_zero {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ) :
    regBOVectorField hs α n (0 : QPSobolev N s) = 0 := by
  ext k; simp [regBOVectorField_def, regBONonlinear_zero, QPSobolev.zero_coeff]

lemma castLE_regBONonlinear {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 < s₁) (hs₂ : (N : ℝ) / 2 < s₂)
    (h : s₁ ≤ s₂) (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s₂) :
    QPSobolev.castLE h (regBONonlinear hs₂ α n u) =
      regBONonlinear hs₁ α n (QPSobolev.castLE h u) := by
  rw [regBONonlinear_def, regBONonlinear_def, ← QPSobolev.chiTrunc_comm_castLE,
    QPSobolev.castLE_algebraMul hs₁ hs₂ h, QPSobolev.chiTrunc_comm_castLE h α n u,
    QPSobolev.chiDerivOp_castLE]

lemma castLE_regBOVectorField {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 < s₁) (hs₂ : (N : ℝ) / 2 < s₂)
    (h : s₁ ≤ s₂) (α : Fin N → ℝ) (n : ℝ) (u : QPSobolev N s₂) :
    QPSobolev.castLE h (regBOVectorField hs₂ α n u) =
      regBOVectorField hs₁ α n (QPSobolev.castLE h u) := by
  rw [regBOVectorField_def, regBOVectorField_def, map_add,
    castLE_regBONonlinear hs₁ hs₂ h α n u, QPSobolev.chiHilbertDeriv2Op_castLE]

lemma toL2_regBONonlinear {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s) :
    QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs) (regBONonlinear hs α n u) =
      QPSobolev.chiTrunc α n (QPSobolev.l1L2Mul hs (QPSobolev.chiTrunc α n u)
        (QPSobolev.chiDerivOp α n (QPSobolev.toL2 (QPSobolev.nonneg_of_div_two_lt hs) u))) := by
  rw [regBONonlinear_def, QPSobolev.toL2_chiTrunc, QPSobolev.toL2_algebraMul,
    QPSobolev.toL2_chiDerivOp _ α n u]

/-- Norm bound for `regBONonlinear`:
`‖regBONonlinear hs α n u‖ ≤ algebraConst N s * max n 0 * ‖u‖ ^ 2`. -/
theorem norm_regBONonlinear_le {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s) :
    ‖regBONonlinear hs α n u‖ ≤ algebraConst N s * max n 0 * ‖u‖ ^ 2 := by
  rw [regBONonlinear_def]
  calc ‖QPSobolev.chiTrunc α n
          (QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n u) (QPSobolev.chiDerivOp α n u))‖
      ≤ ‖QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n u) (QPSobolev.chiDerivOp α n u)‖ :=
        QPSobolev.norm_chiTrunc_le α n _
    _ ≤ algebraConst N s * ‖QPSobolev.chiTrunc α n u‖ *
          ‖QPSobolev.chiDerivOp α n u‖ :=
        QPSobolev.norm_algebraMul_le hs _ _
    _ ≤ algebraConst N s * ‖u‖ * (max n 0 * ‖u‖) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_left (QPSobolev.norm_chiTrunc_le α n u)
            (algebraConst_nonneg N s))
          (QPSobolev.norm_chiDerivOp_le α n u) (norm_nonneg _)
          (mul_nonneg (algebraConst_nonneg N s) (norm_nonneg u))
    _ = algebraConst N s * max n 0 * ‖u‖ ^ 2 := by ring

/-- Local Lipschitz bound for `regBONonlinear`:
`‖regBONonlinear u - regBONonlinear v‖ ≤ algebraConst N s * max n 0 * (‖u‖ + ‖v‖) * ‖u - v‖`. -/
theorem norm_regBONonlinear_sub_le {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u v : QPSobolev N s) :
    ‖regBONonlinear hs α n u - regBONonlinear hs α n v‖ ≤
      algebraConst N s * max n 0 * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  have hsplit : QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n u) (QPSobolev.chiDerivOp α n u) -
      QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n v) (QPSobolev.chiDerivOp α n v) =
      QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n (u - v)) (QPSobolev.chiDerivOp α n u) +
      QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n v) (QPSobolev.chiDerivOp α n (u - v)) := by
    rw [map_sub, map_sub, QPSobolev.sub_algebraMul, QPSobolev.algebraMul_sub]
    abel
  rw [regBONonlinear_def, regBONonlinear_def, ← map_sub, hsplit]
  have h1 : ‖QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n (u - v))
      (QPSobolev.chiDerivOp α n u)‖ ≤
      algebraConst N s * max n 0 * ‖u‖ * ‖u - v‖ := by
    calc ‖QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n (u - v)) (QPSobolev.chiDerivOp α n u)‖
        ≤ algebraConst N s * ‖QPSobolev.chiTrunc α n (u - v)‖ *
            ‖QPSobolev.chiDerivOp α n u‖ := QPSobolev.norm_algebraMul_le hs _ _
      _ ≤ algebraConst N s * ‖u - v‖ * (max n 0 * ‖u‖) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (QPSobolev.norm_chiTrunc_le α n (u - v))
              (algebraConst_nonneg N s))
            (QPSobolev.norm_chiDerivOp_le α n u) (norm_nonneg _)
            (mul_nonneg (algebraConst_nonneg N s) (norm_nonneg _))
      _ = algebraConst N s * max n 0 * ‖u‖ * ‖u - v‖ := by ring
  have h2 : ‖QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n v)
      (QPSobolev.chiDerivOp α n (u - v))‖ ≤
      algebraConst N s * max n 0 * ‖v‖ * ‖u - v‖ := by
    calc ‖QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n v) (QPSobolev.chiDerivOp α n (u - v))‖
        ≤ algebraConst N s * ‖QPSobolev.chiTrunc α n v‖ *
            ‖QPSobolev.chiDerivOp α n (u - v)‖ := QPSobolev.norm_algebraMul_le hs _ _
      _ ≤ algebraConst N s * ‖v‖ * (max n 0 * ‖u - v‖) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (QPSobolev.norm_chiTrunc_le α n v)
              (algebraConst_nonneg N s))
            (QPSobolev.norm_chiDerivOp_le α n (u - v)) (norm_nonneg _)
            (mul_nonneg (algebraConst_nonneg N s) (norm_nonneg _))
      _ = algebraConst N s * max n 0 * ‖v‖ * ‖u - v‖ := by ring
  calc ‖QPSobolev.chiTrunc α n
          (QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n (u - v)) (QPSobolev.chiDerivOp α n u) +
           QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n v)
             (QPSobolev.chiDerivOp α n (u - v)))‖
      ≤ ‖QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n (u - v)) (QPSobolev.chiDerivOp α n u) +
          QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n v)
            (QPSobolev.chiDerivOp α n (u - v))‖ := QPSobolev.norm_chiTrunc_le α n _
    _ ≤ ‖QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n (u - v)) (QPSobolev.chiDerivOp α n u)‖ +
          ‖QPSobolev.algebraMul hs (QPSobolev.chiTrunc α n v)
            (QPSobolev.chiDerivOp α n (u - v))‖ := norm_add_le _ _
    _ ≤ algebraConst N s * max n 0 * ‖u‖ * ‖u - v‖ +
          algebraConst N s * max n 0 * ‖v‖ * ‖u - v‖ := add_le_add h1 h2
    _ = algebraConst N s * max n 0 * (‖u‖ + ‖v‖) * ‖u - v‖ := by ring

/-- Norm bound for `regBOVectorField`:
`‖regBOVectorField hs α n u‖ ≤ algebraConst N s * max n 0 * ‖u‖ ^ 2 + max n 0 ^ 2 * ‖u‖`. -/
theorem norm_regBOVectorField_le {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u : QPSobolev N s) :
    ‖regBOVectorField hs α n u‖ ≤
      algebraConst N s * max n 0 * ‖u‖ ^ 2 + max n 0 ^ 2 * ‖u‖ :=
  (norm_add_le _ _).trans
    (add_le_add (norm_regBONonlinear_le hs α n u) (QPSobolev.norm_chiHilbertDeriv2Op_le α n u))

/-- Local Lipschitz bound for `regBOVectorField` on `QPSobolev N s`:
`‖F_n(u) - F_n(v)‖ ≤ (algebraConst N s * max n 0 * (‖u‖ + ‖v‖) + max n 0 ^ 2) * ‖u - v‖`. -/
theorem norm_regBOVectorField_sub_le {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u v : QPSobolev N s) :
    ‖regBOVectorField hs α n u - regBOVectorField hs α n v‖ ≤
      (algebraConst N s * max n 0 * (‖u‖ + ‖v‖) + max n 0 ^ 2) * ‖u - v‖ := by
  have hsub : regBOVectorField hs α n u - regBOVectorField hs α n v =
      (regBONonlinear hs α n u - regBONonlinear hs α n v) +
        QPSobolev.chiHilbertDeriv2Op α n (u - v) := by
    rw [regBOVectorField_def, regBOVectorField_def, map_sub]; abel
  rw [hsub]
  calc ‖(regBONonlinear hs α n u - regBONonlinear hs α n v) +
          QPSobolev.chiHilbertDeriv2Op α n (u - v)‖
      ≤ ‖regBONonlinear hs α n u - regBONonlinear hs α n v‖ +
          ‖QPSobolev.chiHilbertDeriv2Op α n (u - v)‖ := norm_add_le _ _
    _ ≤ algebraConst N s * max n 0 * (‖u‖ + ‖v‖) * ‖u - v‖ +
          max n 0 ^ 2 * ‖u - v‖ :=
        add_le_add (norm_regBONonlinear_sub_le hs α n u v)
          (QPSobolev.norm_chiHilbertDeriv2Op_le α n (u - v))
    _ = (algebraConst N s * max n 0 * (‖u‖ + ‖v‖) + max n 0 ^ 2) * ‖u - v‖ := by ring

/-- `regBOVectorField hs α n` is Lipschitz on every closed ball `closedBall u₀ R` in
`QPSobolev N s`. -/
theorem lipschitzOnWith_regBOVectorField_closedBall {s : ℝ} (hs : (N : ℝ) / 2 < s)
    (α : Fin N → ℝ) (n : ℝ) (u₀ : QPSobolev N s) {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith
      ⟨algebraConst N s * max n 0 * (2 * (‖u₀‖ + R)) + max n 0 ^ 2,
        by positivity [algebraConst_nonneg N s, norm_nonneg u₀, le_max_right n 0]⟩
      (regBOVectorField hs α n) (Metric.closedBall u₀ R) := by
  refine LipschitzOnWith.of_dist_le_mul fun u hu v hv ↦ ?_
  rw [Metric.mem_closedBall, dist_eq_norm] at hu hv
  have hu_norm : ‖u‖ ≤ ‖u₀‖ + R := by
    have : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by
      calc ‖u‖ = ‖u₀ + (u - u₀)‖ := by abel_nf
        _ ≤ ‖u₀‖ + ‖u - u₀‖ := norm_add_le _ _
    linarith
  have hv_norm : ‖v‖ ≤ ‖u₀‖ + R := by
    have : ‖v‖ ≤ ‖u₀‖ + ‖v - u₀‖ := by
      calc ‖v‖ = ‖u₀ + (v - u₀)‖ := by abel_nf
        _ ≤ ‖u₀‖ + ‖v - u₀‖ := norm_add_le _ _
    linarith
  rw [dist_eq_norm, dist_eq_norm]
  change ‖regBOVectorField hs α n u - regBOVectorField hs α n v‖ ≤
    (algebraConst N s * max n 0 * (2 * (‖u₀‖ + R)) + max n 0 ^ 2) * ‖u - v‖
  refine (norm_regBOVectorField_sub_le hs α n u v).trans ?_
  refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
  have hsum : ‖u‖ + ‖v‖ ≤ 2 * (‖u₀‖ + R) := by linarith
  have hc : 0 ≤ algebraConst N s * max n 0 :=
    mul_nonneg (algebraConst_nonneg N s) (le_max_right n 0)
  linarith [mul_le_mul_of_nonneg_left hsum hc]

/-- `regBOVectorField hs α n` is continuous on `QPSobolev N s`. -/
theorem continuous_regBOVectorField {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ) :
    Continuous (regBOVectorField hs α n) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  exact ((lipschitzOnWith_regBOVectorField_closedBall hs α n u₀ zero_le_one).continuousOn
    ).continuousAt (Metric.closedBall_mem_nhds u₀ zero_lt_one)

/-- Classical $C^1([0, T]; H^s_{qp})$ solution predicate for the regularized Benjamin-Ono equation
(2) with parameter `n` and initial data `u₀` on `[0, T]`. -/
def IsRegBOSolution {s : ℝ} (hs : (N : ℝ) / 2 < s) (α : Fin N → ℝ) (n : ℝ)
    (u₀ : QPSobolev N s) (T : ℝ) (u : ℝ → QPSobolev N s) : Prop :=
  u 0 = u₀ ∧ ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (regBOVectorField hs α n (u t)) (Set.Icc 0 T) t

lemma isRegBOSolution_iff {s : ℝ} {hs : (N : ℝ) / 2 < s} {α : Fin N → ℝ} {n : ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s} :
    IsRegBOSolution hs α n u₀ T u ↔
      u 0 = u₀ ∧
        ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt u (regBOVectorField hs α n (u t)) (Set.Icc 0 T) t :=
  Iff.rfl

lemma IsRegBOSolution.mk {s : ℝ} {hs : (N : ℝ) / 2 < s} {α : Fin N → ℝ} {n : ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hinit : u 0 = u₀)
    (hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt u (regBOVectorField hs α n (u t)) (Set.Icc 0 T) t) :
    IsRegBOSolution hs α n u₀ T u := ⟨hinit, hderiv⟩

lemma IsRegBOSolution.init {s : ℝ} {hs : (N : ℝ) / 2 < s} {α : Fin N → ℝ} {n : ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution hs α n u₀ T u) : u 0 = u₀ := hu.1

lemma IsRegBOSolution.hasDerivWithinAt {s : ℝ} {hs : (N : ℝ) / 2 < s} {α : Fin N → ℝ} {n : ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution hs α n u₀ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt u (regBOVectorField hs α n (u t)) (Set.Icc 0 T) t := hu.2 t ht

lemma IsRegBOSolution.continuousOn {s : ℝ} {hs : (N : ℝ) / 2 < s} {α : Fin N → ℝ} {n : ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution hs α n u₀ T u) : ContinuousOn u (Set.Icc 0 T) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt

lemma IsRegBOSolution.hasDerivAt {s : ℝ} {hs : (N : ℝ) / 2 < s} {α : Fin N → ℝ} {n : ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution hs α n u₀ T u) {t : ℝ} (ht : t ∈ Set.Ioo 0 T) :
    HasDerivAt u (regBOVectorField hs α n (u t)) t :=
  (hu.hasDerivWithinAt ⟨ht.1.le, ht.2.le⟩).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma IsRegBOSolution.mono {s : ℝ} {hs : (N : ℝ) / 2 < s} {α : Fin N → ℝ} {n : ℝ}
    {u₀ : QPSobolev N s} {T₁ T₂ : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution hs α n u₀ T₂ u) (hT : T₁ ≤ T₂) :
    IsRegBOSolution hs α n u₀ T₁ u :=
  ⟨hu.1, fun t ht ↦ (hu.2 t ⟨ht.1, ht.2.trans hT⟩).mono
    (fun _ hτ ↦ ⟨hτ.1, hτ.2.trans hT⟩)⟩

lemma IsRegBOSolution.castLE {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 < s₁) {hs₂ : (N : ℝ) / 2 < s₂}
    (h : s₁ ≤ s₂) {α : Fin N → ℝ} {n : ℝ} {u₀ : QPSobolev N s₂} {T : ℝ}
    {u : ℝ → QPSobolev N s₂} (hu : IsRegBOSolution hs₂ α n u₀ T u) :
    IsRegBOSolution hs₁ α n (QPSobolev.castLE h u₀) T (fun t ↦ QPSobolev.castLE h (u t)) := by
  refine ⟨congrArg (QPSobolev.castLE h) hu.1, fun t ht ↦ ?_⟩
  change HasDerivWithinAt (QPSobolev.castLE h ∘ u)
    (regBOVectorField hs₁ α n (QPSobolev.castLE h (u t))) (Set.Icc 0 T) t
  rw [← castLE_regBOVectorField hs₁ hs₂ h]
  exact (QPSobolev.castLE (N := N) h).hasFDerivAt.comp_hasDerivWithinAt t (hu.2 t ht)

/-- Mild (Bochner integral) equation (18) satisfied by any solution of the regularized
Benjamin-Ono equation on `[0, T]`:
$u(t) = u_0 + \int_0^t F_n(u(\tau))\, d\tau$. -/
theorem IsRegBOSolution.integral_eq {s : ℝ} {hs : (N : ℝ) / 2 < s} {α : Fin N → ℝ} {n : ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsRegBOSolution hs α n u₀ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    u t = u₀ + ∫ τ in (0 : ℝ)..t, regBOVectorField hs α n (u τ) := by
  have hsub : Set.Icc 0 t ⊆ Set.Icc 0 T := fun _ hτ ↦ ⟨hτ.1, hτ.2.trans ht.2⟩
  have hcont_F : ContinuousOn (fun τ ↦ regBOVectorField hs α n (u τ)) (Set.Icc 0 t) :=
    (continuous_regBOVectorField hs α n).comp_continuousOn (hu.continuousOn.mono hsub)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
    (hu.continuousOn.mono hsub)
    (fun _ hτ ↦ hu.hasDerivAt ⟨hτ.1, lt_of_lt_of_le hτ.2 ht.2⟩)
    (hcont_F.intervalIntegrable_of_Icc ht.1)
  rw [hu.init] at hftc
  exact eq_add_of_sub_eq' hftc.symm

end RegularizedBO

/-! ### Full Quasiperiodic Benjamin-Ono Equation and Symmetries ((19)) -/

section FullBO

variable {N : ℕ}

/-- Nonlinear Burgers-type term $u u_x \in H^{s - 1}_{qp}$ of the Benjamin-Ono equation for
$u \in H^s_{qp}$ ($s > N / 2 + 1$). -/
def boNonlinear {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u : QPSobolev N s) :
    QPSobolev N (s - 1) :=
  QPSobolev.algebraMul (lt_sub_iff_add_lt.mpr hs)
    (QPSobolev.castLE (sub_le_self s zero_le_one) u) (QPSobolev.derivOp α u)

lemma boNonlinear_def {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u : QPSobolev N s) :
    boNonlinear hs α u =
      QPSobolev.algebraMul (lt_sub_iff_add_lt.mpr hs)
        (QPSobolev.castLE (sub_le_self s zero_le_one) u) (QPSobolev.derivOp α u) := by rfl

/-- Linear dispersive term $H u_{xx} \in H^{s - 2}_{qp}$ of the Benjamin-Ono equation for
$u \in H^s_{qp}$. -/
def boLinear {s : ℝ} (α : Fin N → ℝ) (u : QPSobolev N s) : QPSobolev N (s - 2) :=
  QPSobolev.hilbertTransform α (QPSobolev.deriv2Op α u)

lemma boLinear_def {s : ℝ} (α : Fin N → ℝ) (u : QPSobolev N s) :
    boLinear α u = QPSobolev.hilbertTransform α (QPSobolev.deriv2Op α u) := by rfl

/-- Full Benjamin-Ono vector field $F(u) = u u_x + H u_{xx} \in H^{s - 2}_{qp}$ for
$u \in H^s_{qp}$ ($s > N / 2 + 1$). -/
def boVectorField {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u : QPSobolev N s) :
    QPSobolev N (s - 2) :=
  QPSobolev.castLE (by linarith : s - 2 ≤ s - 1) (boNonlinear hs α u) + boLinear α u

lemma boVectorField_def {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) (u : QPSobolev N s) :
    boVectorField hs α u =
      QPSobolev.castLE (by linarith : s - 2 ≤ s - 1) (boNonlinear hs α u) + boLinear α u := by rfl

lemma castLE_boNonlinear {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 + 1 < s₁) (hs₂ : (N : ℝ) / 2 + 1 < s₂)
    (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂) :
    QPSobolev.castLE (by linarith : s₁ - 1 ≤ s₂ - 1) (boNonlinear hs₂ α u) =
      boNonlinear hs₁ α (QPSobolev.castLE h u) := by
  ext k; simp [boNonlinear_def, QPSobolev.castLE_coeff]

lemma castLE_boLinear {s₁ s₂ : ℝ} (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂) :
    QPSobolev.castLE (by linarith : s₁ - 2 ≤ s₂ - 2) (boLinear α u) =
      boLinear α (QPSobolev.castLE h u) := by
  ext k; simp [boLinear_def, QPSobolev.castLE_coeff]

lemma castLE_boVectorField {s₁ s₂ : ℝ} (hs₁ : (N : ℝ) / 2 + 1 < s₁) (hs₂ : (N : ℝ) / 2 + 1 < s₂)
    (h : s₁ ≤ s₂) (α : Fin N → ℝ) (u : QPSobolev N s₂) :
    QPSobolev.castLE (by linarith : s₁ - 2 ≤ s₂ - 2) (boVectorField hs₂ α u) =
      boVectorField hs₁ α (QPSobolev.castLE h u) := by
  ext k; simp [boVectorField_def, boNonlinear_def, boLinear_def, QPSobolev.castLE_coeff]

/-- Oddness of `boVectorField` under spatial reflection `x ↦ -x`:
$F(u(-\cdot)) = -(F(u))(-\cdot)$. -/
theorem boVectorField_spatialReflect {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u : QPSobolev N s) :
    boVectorField hs α (QPSobolev.spatialReflect N s u) =
      -QPSobolev.spatialReflect N (s - 2) (boVectorField hs α u) := by
  have hnonlin : boNonlinear hs α (QPSobolev.spatialReflect N s u) =
      -QPSobolev.spatialReflect N (s - 1) (boNonlinear hs α u) := by
    rw [boNonlinear_def, ← QPSobolev.spatialReflect_castLE, QPSobolev.derivOp_spatialReflect,
      QPSobolev.algebraMul_neg, QPSobolev.algebraMul_spatialReflect, ← boNonlinear_def]
  have hlin : boLinear α (QPSobolev.spatialReflect N s u) =
      -QPSobolev.spatialReflect N (s - 2) (boLinear α u) := by
    rw [boLinear_def, QPSobolev.deriv2Op_spatialReflect,
      QPSobolev.hilbertTransform_spatialReflect, ← boLinear_def]
  rw [boVectorField_def, hnonlin, hlin, map_neg, ← QPSobolev.spatialReflect_castLE,
    boVectorField_def, map_add, neg_add]

/-- Local Lipschitz bound for `boNonlinear : H^s_{qp} → H^{s - 1}_{qp}` ($s > N / 2 + 1$). -/
theorem norm_boNonlinear_sub_le {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u v : QPSobolev N s) :
    ‖boNonlinear hs α u - boNonlinear hs α v‖ ≤
      algebraConst N (s - 1) * freqNorm α * (‖u‖ + ‖v‖) * ‖u - v‖ := by
  let hs₁ : (N : ℝ) / 2 < s - 1 := lt_sub_iff_add_lt.mpr hs
  let hle : s - 1 ≤ s := sub_le_self s zero_le_one
  have hcast : QPSobolev.castLE hle u - QPSobolev.castLE hle v = QPSobolev.castLE hle (u - v) :=
    (map_sub _ _ _).symm
  have hderiv : QPSobolev.derivOp α u - QPSobolev.derivOp α v = QPSobolev.derivOp α (u - v) :=
    (map_sub _ _ _).symm
  have hsplit : boNonlinear hs α u - boNonlinear hs α v =
      QPSobolev.algebraMul hs₁ (QPSobolev.castLE hle (u - v)) (QPSobolev.derivOp α u) +
      QPSobolev.algebraMul hs₁ (QPSobolev.castLE hle v) (QPSobolev.derivOp α (u - v)) := by
    change QPSobolev.algebraMul hs₁ (QPSobolev.castLE hle u) (QPSobolev.derivOp α u) -
        QPSobolev.algebraMul hs₁ (QPSobolev.castLE hle v) (QPSobolev.derivOp α v) = _
    rw [← hcast, ← hderiv, QPSobolev.sub_algebraMul, QPSobolev.algebraMul_sub]
    abel
  rw [hsplit]
  have h1 : ‖QPSobolev.algebraMul hs₁ (QPSobolev.castLE hle (u - v)) (QPSobolev.derivOp α u)‖ ≤
      algebraConst N (s - 1) * freqNorm α * ‖u‖ * ‖u - v‖ := by
    calc ‖QPSobolev.algebraMul hs₁ (QPSobolev.castLE hle (u - v)) (QPSobolev.derivOp α u)‖
        ≤ algebraConst N (s - 1) * ‖QPSobolev.castLE hle (u - v)‖ *
            ‖QPSobolev.derivOp α u‖ := QPSobolev.norm_algebraMul_le hs₁ _ _
      _ ≤ algebraConst N (s - 1) * ‖u - v‖ * (freqNorm α * ‖u‖) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (QPSobolev.norm_castLE_le hle (u - v))
              (algebraConst_nonneg N (s - 1)))
            (QPSobolev.norm_derivOp_le α u) (norm_nonneg _)
            (mul_nonneg (algebraConst_nonneg N (s - 1)) (norm_nonneg _))
      _ = algebraConst N (s - 1) * freqNorm α * ‖u‖ * ‖u - v‖ := by ring
  have h2 : ‖QPSobolev.algebraMul hs₁ (QPSobolev.castLE hle v) (QPSobolev.derivOp α (u - v))‖ ≤
      algebraConst N (s - 1) * freqNorm α * ‖v‖ * ‖u - v‖ := by
    calc ‖QPSobolev.algebraMul hs₁ (QPSobolev.castLE hle v) (QPSobolev.derivOp α (u - v))‖
        ≤ algebraConst N (s - 1) * ‖QPSobolev.castLE hle v‖ *
            ‖QPSobolev.derivOp α (u - v)‖ := QPSobolev.norm_algebraMul_le hs₁ _ _
      _ ≤ algebraConst N (s - 1) * ‖v‖ * (freqNorm α * ‖u - v‖) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (QPSobolev.norm_castLE_le hle v)
              (algebraConst_nonneg N (s - 1)))
            (QPSobolev.norm_derivOp_le α (u - v)) (norm_nonneg _)
            (mul_nonneg (algebraConst_nonneg N (s - 1)) (norm_nonneg _))
      _ = algebraConst N (s - 1) * freqNorm α * ‖v‖ * ‖u - v‖ := by ring
  exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

/-- Local Lipschitz bound for `boVectorField : H^s_{qp} → H^{s - 2}_{qp}` ($s > N / 2 + 1$). -/
theorem norm_boVectorField_sub_le {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u v : QPSobolev N s) :
    ‖boVectorField hs α u - boVectorField hs α v‖ ≤
      (algebraConst N (s - 1) * freqNorm α * (‖u‖ + ‖v‖) + freqNorm α ^ 2) *
        ‖u - v‖ := by
  have hlin_sub : boLinear α u - boLinear α v = boLinear α (u - v) := by
    rw [boLinear_def, boLinear_def, boLinear_def, map_sub, map_sub]
  have hsub : boVectorField hs α u - boVectorField hs α v =
      QPSobolev.castLE (by linarith : s - 2 ≤ s - 1) (boNonlinear hs α u - boNonlinear hs α v) +
        boLinear α (u - v) := by
    rw [boVectorField_def, boVectorField_def, map_sub, ← hlin_sub]; abel
  rw [hsub]
  have hlin : ‖boLinear α (u - v)‖ ≤ freqNorm α ^ 2 * ‖u - v‖ :=
    (QPSobolev.norm_hilbertTransform_le α _).trans (QPSobolev.norm_deriv2Op_le α (u - v))
  have hnonlin : ‖QPSobolev.castLE (by linarith : s - 2 ≤ s - 1)
      (boNonlinear hs α u - boNonlinear hs α v)‖ ≤
      algebraConst N (s - 1) * freqNorm α * (‖u‖ + ‖v‖) * ‖u - v‖ :=
    (QPSobolev.norm_castLE_le _ _).trans (norm_boNonlinear_sub_le hs α u v)
  exact (norm_add_le _ _).trans ((add_le_add hnonlin hlin).trans_eq (by ring))

/-- Continuity of `boVectorField hs α : QPSobolev N s → QPSobolev N (s - 2)`. -/
theorem continuous_boVectorField {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ) :
    Continuous (boVectorField hs α) := by
  rw [continuous_iff_continuousAt]
  intro u₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let K : ℝ := algebraConst N (s - 1) * freqNorm α * (2 * ‖u₀‖ + 1) + freqNorm α ^ 2 + 1
  have hK : 0 < K := by
    positivity [algebraConst_nonneg N (s - 1), freqNorm_nonneg α, norm_nonneg u₀]
  refine ⟨min 1 (ε / K), lt_min zero_lt_one (div_pos hε hK), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - u₀‖ < 1 := lt_of_lt_of_le hu (min_le_left _ _)
  have hu2 : ‖u - u₀‖ < ε / K := lt_of_lt_of_le hu (min_le_right _ _)
  have hsum : ‖u‖ + ‖u₀‖ ≤ 2 * ‖u₀‖ + 1 := by
    have : ‖u‖ ≤ ‖u₀‖ + ‖u - u₀‖ := by
      calc ‖u‖ = ‖u₀ + (u - u₀)‖ := by abel_nf
        _ ≤ ‖u₀‖ + ‖u - u₀‖ := norm_add_le _ _
    linarith
  have hC_le : algebraConst N (s - 1) * freqNorm α * (‖u‖ + ‖u₀‖) + freqNorm α ^ 2 ≤ K := by
    have hc : 0 ≤ algebraConst N (s - 1) * freqNorm α :=
      mul_nonneg (algebraConst_nonneg N (s - 1)) (freqNorm_nonneg α)
    dsimp [K]; linarith [mul_le_mul_of_nonneg_left hsum hc]
  calc ‖boVectorField hs α u - boVectorField hs α u₀‖
      ≤ K * ‖u - u₀‖ := (norm_boVectorField_sub_le hs α u u₀).trans
          (mul_le_mul_of_nonneg_right hC_le (norm_nonneg _))
    _ < K * (ε / K) := mul_lt_mul_of_pos_left hu2 hK
    _ = ε := mul_div_cancel₀ ε hK.ne'

/-- Solution predicate for the quasiperiodic Benjamin-Ono equation on `[0, T]` in
$L^\infty([0, T]; H^s_{qp})$ ($s > N / 2 + 1$): `u(0) = u₀`, `‖u(t)‖_{H^s_{qp}}` is bounded on
`[0, T]`, and `t ↦ u(t)` (viewed in $H^{s - 2}_{qp}$) has time derivative
`boVectorField hs α (u t) = u u_x + H u_{xx}` within `[0, T]` at every `t ∈ [0, T]`.
Note that strong continuity in $H^s_{qp}$ is *not* assumed in `IsBOSolution`; it is proved as a
theorem in Section 4 (`WellPosedness.lean`). -/
def IsBOSolution {s : ℝ} (hs : (N : ℝ) / 2 + 1 < s) (α : Fin N → ℝ)
    (u₀ : QPSobolev N s) (T : ℝ) (u : ℝ → QPSobolev N s) : Prop :=
  u 0 = u₀ ∧
  BddAbove ((fun t ↦ ‖u t‖) '' Set.Icc 0 T) ∧
  ∀ t ∈ Set.Icc 0 T,
    HasDerivWithinAt (fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u τ))
      (boVectorField hs α (u t)) (Set.Icc 0 T) t

lemma isBOSolution_iff {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s} :
    IsBOSolution hs α u₀ T u ↔
      u 0 = u₀ ∧
      BddAbove ((fun t ↦ ‖u t‖) '' Set.Icc 0 T) ∧
      ∀ t ∈ Set.Icc 0 T,
        HasDerivWithinAt (fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u τ))
          (boVectorField hs α (u t)) (Set.Icc 0 T) t := Iff.rfl

lemma IsBOSolution.mk {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hinit : u 0 = u₀) (hbdd : BddAbove ((fun t ↦ ‖u t‖) '' Set.Icc 0 T))
    (hderiv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt (fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u τ))
        (boVectorField hs α (u t)) (Set.Icc 0 T) t) :
    IsBOSolution hs α u₀ T u := ⟨hinit, hbdd, hderiv⟩

lemma IsBOSolution.init {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) : u 0 = u₀ := hu.1

lemma IsBOSolution.bddAbove {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) : BddAbove ((fun t ↦ ‖u t‖) '' Set.Icc 0 T) := hu.2.1

lemma IsBOSolution.hasDerivWithinAt {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    HasDerivWithinAt (fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u τ))
      (boVectorField hs α (u t)) (Set.Icc 0 T) t := hu.2.2 t ht

lemma IsBOSolution.continuousOn_sub_two {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) :
    ContinuousOn (fun τ ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u τ)) (Set.Icc 0 T) :=
  fun _ ht ↦ (hu.hasDerivWithinAt ht).continuousWithinAt

lemma IsBOSolution.mono {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    {u₀ : QPSobolev N s} {T₁ T₂ : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T₂ u) (hT : T₁ ≤ T₂) :
    IsBOSolution hs α u₀ T₁ u := by
  have hsub : Set.Icc 0 T₁ ⊆ Set.Icc 0 T₂ := fun _ ht ↦ ⟨ht.1, ht.2.trans hT⟩
  exact ⟨hu.init, hu.bddAbove.mono (Set.image_mono hsub),
    fun t ht ↦ (hu.hasDerivWithinAt (hsub ht)).mono hsub⟩

/-- Time-translation invariance of `IsBOSolution` (`L1761–1766`): if `u` solves the Benjamin-Ono
equation on `[0, T]` and `t₀ ∈ [0, T]`, then `τ ↦ u (t₀ + τ)` solves the Benjamin-Ono equation on
`[0, T - t₀]` with initial data `u t₀`. -/
theorem IsBOSolution.timeShift {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc 0 T) :
    IsBOSolution hs α (u t₀) (T - t₀) (fun τ ↦ u (t₀ + τ)) := by
  obtain ⟨M, hM⟩ := hu.bddAbove
  refine ⟨by simp, ⟨M, ?_⟩, fun τ hτ ↦ ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    exact hM ⟨t₀ + τ, ⟨by linarith [ht₀.1, hτ.1], by linarith [hτ.2]⟩, rfl⟩
  · have hmem : t₀ + τ ∈ Set.Icc 0 T := ⟨by linarith [ht₀.1, hτ.1], by linarith [hτ.2]⟩
    have hφ : HasDerivWithinAt (fun r : ℝ ↦ t₀ + r) 1 (Set.Icc 0 (T - t₀)) τ :=
      (hasDerivWithinAt_id τ _).const_add t₀
    have hmaps : Set.MapsTo (fun r : ℝ ↦ t₀ + r) (Set.Icc 0 (T - t₀)) (Set.Icc 0 T) :=
      fun _ hr ↦ ⟨by linarith [ht₀.1, hr.1], by linarith [hr.2]⟩
    have hcomp := HasDerivWithinAt.scomp τ
      (g₁ := fun r ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u r))
      (hu.hasDerivWithinAt hmem) hφ hmaps
    simpa [Function.comp_def, one_smul] using hcomp

/-- Time-space reversal symmetry `(t, x) ↦ (T* - t, -x)` of `IsBOSolution` (`L1768–1769`): if `u`
solves the Benjamin-Ono equation on `[0, T]` and `T* ∈ [0, T]`, then
`τ ↦ spatialReflect N s (u (T* - τ))` solves the Benjamin-Ono equation on `[0, T*]` with initial
data `spatialReflect N s (u T*)`. -/
theorem IsBOSolution.timeSpaceReverse {s : ℝ} {hs : (N : ℝ) / 2 + 1 < s} {α : Fin N → ℝ}
    {u₀ : QPSobolev N s} {T : ℝ} {u : ℝ → QPSobolev N s}
    (hu : IsBOSolution hs α u₀ T u) {Tstar : ℝ} (hTs : Tstar ∈ Set.Icc 0 T) :
    IsBOSolution hs α (QPSobolev.spatialReflect N s (u Tstar)) Tstar
      (fun τ ↦ QPSobolev.spatialReflect N s (u (Tstar - τ))) := by
  obtain ⟨M, hM⟩ := hu.bddAbove
  refine ⟨by simp, ⟨M, ?_⟩, fun τ hτ ↦ ?_⟩
  · rintro _ ⟨τ, hτ, rfl⟩
    dsimp only
    rw [(QPSobolev.spatialReflect N s).norm_map]
    exact hM ⟨Tstar - τ, ⟨by linarith [hτ.2], by linarith [hTs.2, hτ.1]⟩, rfl⟩
  · have hmem : Tstar - τ ∈ Set.Icc 0 T := ⟨by linarith [hτ.2], by linarith [hTs.2, hτ.1]⟩
    have hψ : HasDerivWithinAt (fun r : ℝ ↦ Tstar - r) (-1) (Set.Icc 0 Tstar) τ := by
      simpa using (hasDerivWithinAt_id τ (Set.Icc 0 Tstar)).const_sub Tstar
    have hmaps : Set.MapsTo (fun r : ℝ ↦ Tstar - r) (Set.Icc 0 Tstar) (Set.Icc 0 T) :=
      fun _ hr ↦ ⟨by linarith [hr.2], by linarith [hTs.2, hr.1]⟩
    have hcomp := HasDerivWithinAt.scomp τ
      (g₁ := fun r ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u r))
      (hu.hasDerivWithinAt hmem) hψ hmaps
    let R := (QPSobolev.spatialReflect N (s - 2)).toContinuousLinearMap
    have hR := R.hasFDerivAt.comp_hasDerivWithinAt τ hcomp
    have hfun : (R ∘ (fun r ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s) (u r)) ∘
        fun r ↦ Tstar - r) =
        fun r ↦ QPSobolev.castLE (by linarith : s - 2 ≤ s)
          (QPSobolev.spatialReflect N s (u (Tstar - r))) := by
      ext r k; simp [R, QPSobolev.spatialReflect_castLE]
    have hval : R ((-1 : ℝ) • boVectorField hs α (u (Tstar - τ))) =
        boVectorField hs α (QPSobolev.spatialReflect N s (u (Tstar - τ))) := by
      rw [neg_one_smul, map_neg, boVectorField_spatialReflect]; rfl
    rw [hfun] at hR
    rwa [hval] at hR

/-- Sobolev interpolation upgrades boundedness in $H^s_{qp}$ plus continuity in $L^2_{qp}$ to
continuity in $H^p_{qp}$ for every $0 \le p < s$. -/
theorem continuousOn_castLE_of_bddAbove_of_continuousOn_toL2 {p s : ℝ}
    (hp : 0 ≤ p) (hps : p < s) {S : Set ℝ} {u : ℝ → QPSobolev N s}
    (hbdd : BddAbove ((fun t ↦ ‖u t‖) '' S))
    (hL2 : ContinuousOn (fun t ↦ QPSobolev.toL2 (hp.trans hps.le) (u t)) S) :
    ContinuousOn (fun t ↦ QPSobolev.castLE hps.le (u t)) S := by
  have hs_pos : 0 < s := lt_of_le_of_lt hp hps
  obtain ⟨M, hM⟩ := hbdd
  let B : ℝ := max (2 * max M 0) 1
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  rw [Metric.continuousOn_iff] at hL2 ⊢
  intro t₀ ht₀ ε hε
  have hθ_pos : 0 < 1 - p / s := sub_pos.mpr ((div_lt_one hs_pos).mpr hps)
  let η : ℝ := (ε / (2 * B ^ (p / s))) ^ ((1 - p / s)⁻¹)
  have hη_pos : 0 < η :=
    Real.rpow_pos_of_pos (div_pos hε (mul_pos zero_lt_two (Real.rpow_pos_of_pos hB_pos _))) _
  obtain ⟨δ, hδ_pos, hδ⟩ := hL2 t₀ ht₀ η hη_pos
  refine ⟨δ, hδ_pos, fun t ht hdist ↦ ?_⟩
  have hL2_lt : ‖QPSobolev.toL2 hs_pos.le (u t - u t₀)‖ < η := by
    simpa [dist_eq_norm, map_sub] using hδ t ht hdist
  have hHs_le : ‖u t - u t₀‖ ≤ B := by
    have htM : ‖u t‖ ≤ max M 0 := (hM ⟨t, ht, rfl⟩).trans (le_max_left _ _)
    have ht0M : ‖u t₀‖ ≤ max M 0 := (hM ⟨t₀, ht₀, rfl⟩).trans (le_max_left _ _)
    have hsub : ‖u t - u t₀‖ ≤ 2 * max M 0 := by
      calc ‖u t - u t₀‖ ≤ ‖u t‖ + ‖u t₀‖ := norm_sub_le _ _
        _ ≤ 2 * max M 0 := by linarith
    exact hsub.trans (le_max_left _ _)
  rw [dist_eq_norm, ← map_sub]
  have hinterp := QPSobolev.norm_castLE_interpolation hp hps.le hs_pos (u t - u t₀)
  have h1 : ‖u t - u t₀‖ ^ (p / s) ≤ B ^ (p / s) :=
    Real.rpow_le_rpow (norm_nonneg _) hHs_le (div_nonneg hp hs_pos.le)
  have h2 : ‖QPSobolev.toL2 hs_pos.le (u t - u t₀)‖ ^ (1 - p / s) ≤ ε / (2 * B ^ (p / s)) := by
    calc ‖QPSobolev.toL2 hs_pos.le (u t - u t₀)‖ ^ (1 - p / s)
        ≤ η ^ (1 - p / s) := Real.rpow_le_rpow (norm_nonneg _) hL2_lt.le hθ_pos.le
      _ = ε / (2 * B ^ (p / s)) := by
          dsimp [η]
          rw [← Real.rpow_mul (by positivity), inv_mul_cancel₀ hθ_pos.ne', Real.rpow_one]
  calc ‖QPSobolev.castLE hps.le (u t - u t₀)‖
      ≤ B ^ (p / s) * (ε / (2 * B ^ (p / s))) :=
        hinterp.trans (mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _)
          (Real.rpow_nonneg hB_pos.le _))
    _ = ε / 2 := by field_simp [(Real.rpow_pos_of_pos hB_pos (p / s)).ne']
    _ < ε := half_lt_self hε

end FullBO

end Papers.arxiv_2412_12457

end
