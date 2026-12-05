module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaïs Ammari, Vilmos Komornik, Mauricio
   Sepúlveda, Octavio Vera, "Stability of the Rao-Nakra sandwich beam with a dissipation of
   fractional derivative type: theoretical and numerical study", arXiv:2405.18619v1,
   https://arxiv.org/abs/2405.18619, DOI: https://doi.org/10.1002/mma.10707. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.BorichevTomilov
public import Papers.arxiv_2405_18619.AbstractSystem.Resolvent

import TauCeti.Analysis.Semigroups.CauchyProblem.Uniqueness

/-!
# Polynomial Stability (`η > 0`) and Sharpness Counterexample (`η = 0`)

Establishes polynomial stability of order `(1 - α)⁻¹`, explicit semigroup decay, and quantitative
energy decay for the abstract fractional damped system `\eqref{abstract}` when `η > 0` (abstract
form of Proposition 4.3, `\label{corollary905}`, of Ammari, Komornik, Sepúlveda, and Vera) via the
Borichev–Tomilov theorem. Also proves an explicit sharpness counterexample at `η = 0` showing that
on any nontrivial Hilbert space `H`, the graph-norm-only `O(t^{-1/2})` decay estimate fails on
`D(𝒜) ∩ range 𝒜` via decoupled odd-in-`ξ` diffusive modes, together with concrete nontrivial
witnesses on `V = H = ℂ` at `α = 1 / 2`.

## Main declarations

- `Papers.arxiv_2405_18619.isPolynomiallyStableOfOrder_fractionalDampedSemigroup`: for `η > 0`,
  `fractionalDampedSemigroup` is polynomially stable of order `1 / (1 - α)`.
- `Papers.arxiv_2405_18619.polynomial_decay_fractionalDampedSemigroup_eta_pos`: direct vector
  decay `‖S(t) U₀‖ ≤ (C / (1 + t) ^ (1 / (1 - α))) * (‖U₀‖ + ‖𝒜 U₀‖)` for all `U₀ ∈ D(𝒜)` and
  `t ≥ 0` (first displayed inequality of Proposition 4.3).
- `Papers.arxiv_2405_18619.energy_decay_fractionalDampedSemigroup_eta_pos`: quantitative energy
  decay `(1 / 2) * ‖S(t) U₀‖² ≤ (C / (1 + t) ^ (2 / (1 - α))) * (‖U₀‖ + ‖𝒜 U₀‖)²` for all
  `U₀ ∈ D(𝒜)` and `t ≥ 0` (second displayed inequality of Proposition 4.3).
- `Papers.arxiv_2405_18619.not_battyChillTomilov_graphNorm_only_fractionalDamped`: explicit
  refutation at `η = 0` on nontrivial `H` of the graph-norm-only `O(t^{-1/2})` decay bound on
  `D(𝒜) ∩ range 𝒜`.
- `Papers.arxiv_2405_18619.fractionalDampedOscillator_eta_one_isPolynomiallyStableOfOrder`,
  `Papers.arxiv_2405_18619.fractionalDampedOscillator_eta_zero_witness`: concrete nontrivial
  witnesses on `V = H = ℂ` at `α = 1 / 2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Set
open scoped NNReal Topology InnerProductSpace

namespace Papers.arxiv_2405_18619

open TauCeti.Semigroups

/-! ### Section 1: Polynomial stability and energy decay for `η > 0` -/

section PolynomialStability

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Polynomial stability for `η > 0`**: under Poincaré coercivity and density of `L.domain` and
`range j`, `fractionalDampedSemigroup` is polynomially stable of order `1 / (1 - α)`. -/
theorem isPolynomiallyStableOfOrder_fractionalDampedSemigroup
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη.le hdenseL
      hdensej).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder (1 / (1 - α)) := by
  set C := fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη.le hdenseL hdensej
  set S := C.toStronglyContinuousSemigroup
  have hS := fractionalDampedSemigroup_isComplexLinear hj hL_symm hL_surj hα0 hα1 hη.le hdenseL
    hdensej
  have hgen := fractionalDampedSemigroup_complexGenerator hj hL_symm hL_surj hα0 hα1 hη.le hdenseL
    hdensej
  obtain ⟨h_imag, K, _, hup⟩ :=
    resolvent_bound_imag_eta_pos hj hL_symm hL_surj hα0 hα1 hη hc₀ hcoerc
  rw [← hgen] at h_imag hup
  have hord : 0 < 1 / (1 - α) := by positivity [sub_pos.mpr hα1]
  have hexp : 1 / (1 / (1 - α)) = 1 - α := one_div_one_div (1 - α)
  rw [← hexp] at hup
  exact S.isPolynomiallyStableOfOrder_of_resolvent_poly_imag hS C.hasGrowthBound hord h_imag hup

/-- **Direct semigroup polynomial decay for `η > 0`** (abstract form of Proposition 4.3, first
displayed estimate): there exists `C > 0` such that for every `U₀ ∈ D(𝒜)` and `t ≥ 0`,
`‖S(t) U₀‖ ≤ (C / (1 + t) ^ (1 / (1 - α))) * (‖U₀‖ + ‖𝒜 U₀‖)`. -/
theorem polynomial_decay_fractionalDampedSemigroup_eta_pos
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    ∃ C > 0, ∀ (U₀ : (fractionalDampedGenerator hj L hα0 hα1 η).domain) (t : ℝ), 0 ≤ t →
      ‖(fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη.le hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator t
          (U₀ : FractionalDampedSpace V H α hα0 hα1)‖ ≤
        (C / (1 + t) ^ (1 / (1 - α))) *
          (‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖ +
            ‖fractionalDampedGenerator hj L hα0 hα1 η U₀‖) := by
  set Csg := fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη.le hdenseL hdensej
  set S := Csg.toStronglyContinuousSemigroup
  have hpoly := isPolynomiallyStableOfOrder_fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη
    hc₀ hcoerc hdenseL hdensej
  rw [StronglyContinuousSemigroup.isPolynomiallyStableOfOrder_iff] at hpoly
  rcases hpoly with ⟨_, _, C₀, hC₀⟩
  set C : ℝ := max C₀ 0 + 1
  refine ⟨C, by positivity, fun U₀ t ht ↦ ?_⟩
  have hgen := fractionalDampedSemigroup_generator hj hL_symm hL_surj hα0 hα1 hη.le hdenseL hdensej
  have hU₀_mem : (U₀ : FractionalDampedSpace V H α hα0 hα1) ∈ S.generator.domain := by
    rw [S.generator_domain]
    exact (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mpr U₀.2
  have hgen_eq : S.generator ⟨(U₀ : FractionalDampedSpace V H α hα0 hα1), hU₀_mem⟩ =
      fractionalDampedGenerator hj L hα0 hα1 η U₀ :=
    LinearPMap.congr_fun_restrictScalars ℝ hgen hU₀_mem U₀.2
  have hbound0 := hC₀ t ht ⟨(U₀ : FractionalDampedSpace V H α hα0 hα1), hU₀_mem⟩
  rw [hgen_eq] at hbound0
  have h1t : 0 < 1 + t := by linarith
  have hC₀_le : C₀ ≤ C := (le_max_left C₀ 0).trans (by dsimp [C]; linarith)
  refine hbound0.trans ?_
  rw [Real.rpow_neg h1t.le, div_eq_mul_inv]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hC₀_le (by positivity))
    (le_add_of_nonneg_left (norm_nonneg _)) (norm_nonneg _) (by positivity)

/-- **Quantitative energy decay for `η > 0`** (abstract form of Proposition 4.3, second displayed
estimate): there exists `C > 0` such that for every `U₀ ∈ D(𝒜)` and `t ≥ 0`,
`(1 / 2) * ‖S(t) U₀‖² ≤ (C / (1 + t) ^ (2 / (1 - α))) * (‖U₀‖ + ‖𝒜 U₀‖)²`. -/
theorem energy_decay_fractionalDampedSemigroup_eta_pos
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α η : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hη : 0 < η)
    {c₀ : ℝ} (hc₀ : 0 < c₀) (hcoerc : ∀ u : V, c₀ * ‖j u‖ ≤ ‖u‖)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    ∃ C > 0, ∀ (U₀ : (fractionalDampedGenerator hj L hα0 hα1 η).domain) (t : ℝ), 0 ≤ t →
      (1 / 2 : ℝ) * ‖(fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 hη.le hdenseL
          hdensej).toStronglyContinuousSemigroup.realOperator t
          (U₀ : FractionalDampedSpace V H α hα0 hα1)‖ ^ 2 ≤
        (C / (1 + t) ^ (2 / (1 - α))) *
          (‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖ +
            ‖fractionalDampedGenerator hj L hα0 hα1 η U₀‖) ^ 2 := by
  obtain ⟨C₁, hC₁_pos, hC₁⟩ := polynomial_decay_fractionalDampedSemigroup_eta_pos hj hL_symm hL_surj
    hα0 hα1 hη hc₀ hcoerc hdenseL hdensej
  refine ⟨(1 / 2 : ℝ) * C₁ ^ 2, by positivity, fun U₀ t ht ↦ ?_⟩
  have hsq := pow_le_pow_left₀ (norm_nonneg _) (hC₁ U₀ t ht) 2
  have hpow_sq : ((1 + t) ^ (1 / (1 - α))) ^ 2 = (1 + t) ^ (2 / (1 - α)) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by linarith)]
    congr 1; push_cast; ring
  rw [mul_pow, div_pow, hpow_sq] at hsq
  exact (mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans_eq (by ring)

end PolynomialStability

/-! ### Section 2: Sharpness counterexample at `η = 0` -/

section ScalarHelpers

private lemma pos_of_sq_pos_nonneg {x : ℝ} (hx : 0 < x ^ 2) (hnn : 0 ≤ x) : 0 < x :=
  lt_of_le_of_ne hnn fun h0 ↦ by rw [← h0] at hx; norm_num at hx

private lemma l2_norm_sq_eq_integral {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (f : Lp E 2 (volume : Measure ℝ)) : ‖f‖ ^ 2 = ∫ ξ : ℝ, ‖f ξ‖ ^ 2 := by
  have hre : (⟪f, f⟫_ℂ).re = ‖f‖ ^ 2 := by simpa using inner_self_eq_norm_sq (𝕜 := ℂ) f
  rw [← hre, L2.inner_def,
    show (∫ ξ : ℝ, ⟪f ξ, f ξ⟫_ℂ) = ((∫ ξ : ℝ, ‖f ξ‖ ^ 2 : ℝ) : ℂ) by
      rw [← integral_complex_ofReal]
      exact integral_congr_ae (ae_of_all _ fun ξ ↦ by
        dsimp only; simp [inner_self_eq_norm_sq_to_K]),
    Complex.ofReal_re]

private lemma l2_norm_sq_le_const_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f g : Lp E 2 (volume : Measure ℝ)} {c : ℝ}
    (h : ∀ᵐ ξ ∂volume, ‖f ξ‖ ^ 2 ≤ c * ‖g ξ‖ ^ 2) : ‖f‖ ^ 2 ≤ c * ‖g‖ ^ 2 := by
  rw [l2_norm_sq_eq_integral f, l2_norm_sq_eq_integral g, ← integral_const_mul]
  exact integral_mono_ae
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f))
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)).const_mul c) h

private lemma const_mul_l2_norm_sq_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f g : Lp E 2 (volume : Measure ℝ)} {c : ℝ}
    (h : ∀ᵐ ξ ∂volume, c * ‖f ξ‖ ^ 2 ≤ ‖g ξ‖ ^ 2) : c * ‖f‖ ^ 2 ≤ ‖g‖ ^ 2 := by
  rw [l2_norm_sq_eq_integral f, l2_norm_sq_eq_integral g, ← integral_const_mul]
  exact integral_mono_ae
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)).const_mul c)
    ((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable g)).mp (Lp.memLp g)) h

private lemma integral_odd_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hodd : ∀ ξ : ℝ, f (-ξ) = -f ξ) : ∫ ξ : ℝ, f ξ = 0 := by
  have hneg : ∫ ξ : ℝ, f (-ξ) = ∫ ξ : ℝ, f ξ :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
      (Homeomorph.neg ℝ).measurableEmbedding f
  simp_rw [hodd, integral_neg] at hneg
  exact (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr hneg.symm :
    (2 : ℝ) • ∫ ξ : ℝ, f ξ = 0)).resolve_left two_ne_zero

private lemma abs_exp_neg_sub_le_sub {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |Real.exp (-a) - Real.exp (-b)| ≤ |a - b| := by
  have hlip : LipschitzOnWith 1 (fun x : ℝ ↦ Real.exp (-x)) (Ici 0) := by
    refine Convex.lipschitzOnWith_of_nnNorm_deriv_le (𝕜 := ℝ) (fun x _ ↦
      ((hasDerivAt_id' x).neg.exp).differentiableAt) (fun x hx ↦ ?_) (convex_Ici 0)
    have hd : deriv (fun y : ℝ ↦ Real.exp (-y)) x = -Real.exp (-x) :=
      (((hasDerivAt_id' x).neg.exp).congr_deriv (by simp)).deriv
    rw [hd, nnNorm_neg, Real.nnNorm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_one_iff.mpr (by linarith [mem_Ici.mp hx])
  simpa [Real.dist_eq, NNReal.coe_one, one_mul] using hlip.dist_le_mul a ha b hb

private lemma abs_exp_sub_one_sub_le_sq {x : ℝ} (hx : |x| ≤ 1) :
    |Real.exp x - 1 - x| ≤ x ^ 2 := by
  have hb := Real.exp_bound hx (by norm_num : 0 < 2)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at hb
  have hnorm : ((Nat.succ 2 : ℝ)) / ((Nat.factorial 2 : ℝ) * (2 : ℕ)) ≤ 1 := by norm_num
  rw [show |Real.exp x - 1 - x| = |Real.exp x - (1 + x)| by ring_nf]
  exact hb.trans ((mul_le_mul_of_nonneg_left hnorm (pow_nonneg (abs_nonneg x) 2)).trans_eq
    (by rw [mul_one, sq_abs]))

end ScalarHelpers

section OddBandProfiles

variable {H : Type*} [NormedAddCommGroup H]

private def oddBandProfile (e : H) (ε : ℝ) : ℝ → H :=
  (Ioo ε (2 * ε)).indicator (fun _ ↦ e) - (Ioo (-(2 * ε)) (-ε)).indicator (fun _ ↦ e)

private lemma oddBandProfile_neg (e : H) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    oddBandProfile e ε (-ξ) = -oddBandProfile e ε ξ := by
  dsimp only [oddBandProfile, Pi.sub_apply]
  have h1 : (-ξ ∈ Ioo ε (2 * ε)) ↔ (ξ ∈ Ioo (-(2 * ε)) (-ε)) := by
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  have h2 : (-ξ ∈ Ioo (-(2 * ε)) (-ε)) ↔ (ξ ∈ Ioo ε (2 * ε)) := by
    constructor <;> rintro ⟨a, b⟩ <;> exact ⟨by linarith, by linarith⟩
  by_cases ha : ξ ∈ Ioo ε (2 * ε) <;> by_cases hb : ξ ∈ Ioo (-(2 * ε)) (-ε)
  · exfalso; linarith [ha.1, hb.2, hε]
  · simp [h1.not.mpr hb, h2.mpr ha, ha, hb]
  · simp [h1.mpr hb, h2.not.mpr ha, ha, hb]
  · simp [h1.not.mpr hb, h2.not.mpr ha, ha, hb]

private lemma oddBandProfile_supp (e : H) {ε : ℝ} (hε : 0 < ε) {ξ : ℝ}
    (hne : oddBandProfile e ε ξ ≠ 0) : ε < |ξ| ∧ |ξ| < 2 * ε := by
  dsimp only [oddBandProfile, Pi.sub_apply] at hne
  by_cases ha : ξ ∈ Ioo ε (2 * ε)
  · rw [abs_of_pos (hε.trans ha.1)]; exact ha
  · by_cases hb : ξ ∈ Ioo (-(2 * ε)) (-ε)
    · rw [abs_of_neg (hb.2.trans (neg_lt_zero.mpr hε))]
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
    · exfalso; simp [ha, hb] at hne

private lemma memLp_oddBandProfile (e : H) (ε : ℝ) : MemLp (oddBandProfile e ε) 2 volume :=
  (memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet e
    (Or.inr measure_Ioo_lt_top.ne)).sub
    (memLp_indicator_const 2 measurableSet_Ioo.nullMeasurableSet e (Or.inr measure_Ioo_lt_top.ne))

variable [NormedSpace ℂ H]

private def oddBandDiffFn (e : H) (ε t : ℝ) : ℝ → H :=
  fun ξ ↦ Real.exp (-t * ξ ^ 2) • oddBandProfile e ε ξ

private lemma oddBandDiffFn_zero (e : H) (ε ξ : ℝ) :
    oddBandDiffFn e ε 0 ξ = oddBandProfile e ε ξ := by simp [oddBandDiffFn]

private def oddBandDerivFn (e : H) (ε t : ℝ) : ℝ → H :=
  fun ξ ↦ -((ξ ^ 2 + 0 : ℝ) : ℂ) • oddBandDiffFn e ε t ξ

private lemma memLp_oddBandDiffFn (e : H) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (oddBandDiffFn e ε t) 2 volume :=
  (memLp_oddBandProfile e ε).mono
    ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.pow 2))).aestronglyMeasurable.smul
      (memLp_oddBandProfile e ε).aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ by
      dsimp only [oddBandDiffFn]; rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])))

private lemma memLp_mul_oddBandDiffFn (e : H) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ξ : ℝ ↦ ξ • oddBandDiffFn e ε t ξ) 2 volume :=
  ((memLp_oddBandDiffFn e ε ht).const_smul (2 * ε)).mono
    (measurable_id.aestronglyMeasurable.smul (memLp_oddBandDiffFn e ε ht).aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ by
      rw [norm_smul, Real.norm_eq_abs, Pi.smul_apply, norm_smul,
        Real.norm_of_nonneg (by positivity)]
      by_cases h0 : oddBandProfile e ε ξ = 0
      · simp [oddBandDiffFn, h0]
      · exact mul_le_mul_of_nonneg_right (oddBandProfile_supp e hε h0).2.le (norm_nonneg _))

private lemma memLp_oddBandDerivFn (e : H) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (oddBandDerivFn e ε t) 2 volume :=
  ((memLp_oddBandDiffFn e ε ht).const_smul ((2 * ε) ^ 2)).mono
    ((((Complex.continuous_ofReal.measurable.comp
      ((measurable_id.pow_const 2).add_const 0)).neg).aestronglyMeasurable).smul
      (memLp_oddBandDiffFn e ε ht).aestronglyMeasurable)
    (ae_of_all _ fun ξ ↦ by
      dsimp only [oddBandDerivFn]
      rw [norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
      by_cases h0 : oddBandProfile e ε ξ = 0
      · simp [oddBandDiffFn, h0]
      · have hle : ξ ^ 2 ≤ (2 * ε) ^ 2 := by
          simpa only [sq_abs] using
            pow_le_pow_left₀ (abs_nonneg _) (oddBandProfile_supp e hε h0).2.le 2
        rw [add_zero]; exact mul_le_mul_of_nonneg_right hle (norm_nonneg _))

private def oddBandDiffLp (e : H) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) : Lp H 2 (volume : Measure ℝ) :=
  (memLp_oddBandDiffFn e ε ht).toLp _

private def oddBandDerivLp (e : H) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    Lp H 2 (volume : Measure ℝ) := (memLp_oddBandDerivFn e hε ht).toLp _

private lemma oddBandDiffLp_ae_eq (e : H) (ε : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ξ ∂volume, oddBandDiffLp e ε ht ξ = oddBandDiffFn e ε t ξ :=
  (memLp_oddBandDiffFn e ε ht).coeFn_toLp

private lemma oddBandDerivLp_ae_eq (e : H) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ ξ ∂volume, oddBandDerivLp e hε ht ξ = oddBandDerivFn e ε t ξ :=
  (memLp_oddBandDerivFn e hε ht).coeFn_toLp

private lemma memLp_mul_oddBandDiffLp (e : H) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ξ : ℝ ↦ ξ • oddBandDiffLp e ε ht ξ) 2 volume :=
  (memLp_mul_oddBandDiffFn e hε ht).ae_eq
    ((oddBandDiffLp_ae_eq e ε ht).mono fun ξ hξ ↦ by dsimp only; rw [hξ])

end OddBandProfiles

section OddBandOrbit

private def oddBandOrbit (V : Type*) {H : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (e : H) (ε : ℝ) (t : ℝ) : FractionalDampedSpace V H α hα0 hα1 :=
  if ht : 0 ≤ t then ⟨0, 0, oddBandDiffLp e ε ht⟩ else 0

private def oddBandOrbitDeriv (V : Type*) {H : Type*} [NormedAddCommGroup V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (e : H) {ε : ℝ} (hε : 0 < ε) (t : ℝ) : FractionalDampedSpace V H α hα0 hα1 :=
  if ht : 0 ≤ t then ⟨0, 0, oddBandDerivLp e hε ht⟩ else 0

section
variable {V H : Type*} [NormedAddCommGroup V] [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma oddBandOrbit_of_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (e : H) (ε : ℝ)
    {t : ℝ} (ht : 0 ≤ t) : oddBandOrbit V hα0 hα1 e ε t = ⟨0, 0, oddBandDiffLp e ε ht⟩ := by
  simp [oddBandOrbit, ht]

private lemma oddBandOrbitDeriv_of_nonneg {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (e : H)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    oddBandOrbitDeriv V hα0 hα1 e hε t = ⟨0, 0, oddBandDerivLp e hε ht⟩ := by
  simp [oddBandOrbitDeriv, ht]

end

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma norm_sq_mk_zero_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (Φ : Lp H 2 (volume : Measure ℝ)) :
    ‖(⟨0, 0, Φ⟩ : FractionalDampedSpace V H α hα0 hα1)‖ ^ 2 = mbodjeConstant α * ‖Φ‖ ^ 2 := by
  rw [FractionalDampedSpace.norm_sq_eq]; simp

private lemma memLp_diff_oddBandDiffLp (j : V →L[ℂ] H) {α : ℝ} (e : H) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun ξ : ℝ ↦
      -((ξ ^ 2 + 0 : ℝ) : ℂ) • oddBandDiffLp e ε ht ξ + (mbodjeWeight α ξ : ℝ) • j 0) 2 volume :=
  (memLp_oddBandDerivFn e hε ht).ae_eq
    ((oddBandDiffLp_ae_eq e ε ht).mono fun ξ hξ ↦ by
      dsimp only [oddBandDerivFn]; rw [hξ, map_zero, smul_zero, add_zero, add_zero])

private lemma oddBandOrbit_mem_domain {j : V →L[ℂ] H} (hj : Function.Injective j) (L : V →ₗ.[ℂ] H)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (e : H) {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht : 0 ≤ t) :
    oddBandOrbit V hα0 hα1 e ε t ∈ (fractionalDampedGenerator hj L hα0 hα1 0).domain := by
  rw [oddBandOrbit_of_nonneg hα0 hα1 e ε ht, ← map_zero j]
  exact mk_mem_fractionalDampedGenerator_domain hj L hα0 hα1 0 0 0 (oddBandDiffLp e ε ht)
    (memLp_mul_oddBandDiffLp e hε ht) (memLp_diff_oddBandDiffLp j e hε ht)

private lemma fractionalDampedGenerator_oddBandOrbit {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (e : H) {ε : ℝ} (hε : 0 < ε)
    {t : ℝ} (ht : 0 ≤ t) :
    fractionalDampedGenerator hj L hα0 hα1 0
        ⟨oddBandOrbit V hα0 hα1 e ε t, oddBandOrbit_mem_domain hj L hα0 hα1 e hε ht⟩ =
      oddBandOrbitDeriv V hα0 hα1 e hε t := by
  have hsub : (⟨oddBandOrbit V hα0 hα1 e ε t,
        oddBandOrbit_mem_domain hj L hα0 hα1 e hε ht⟩ :
        (fractionalDampedGenerator hj L hα0 hα1 0).domain) =
      ⟨⟨(0 : L.domain), j 0, oddBandDiffLp e ε ht⟩,
        mk_mem_fractionalDampedGenerator_domain hj L hα0 hα1 0 0 0 (oddBandDiffLp e ε ht)
          (memLp_mul_oddBandDiffLp e hε ht) (memLp_diff_oddBandDiffLp j e hε ht)⟩ :=
    Subtype.ext ((oddBandOrbit_of_nonneg hα0 hα1 e ε ht).trans
      (FractionalDampedSpace.ext rfl (map_zero j).symm rfl))
  rw [hsub, fractionalDampedGenerator_apply_mk hj L hα0 hα1 0 0 0 _
    (memLp_mul_oddBandDiffLp e hε ht) (memLp_diff_oddBandDiffLp j e hε ht),
    oddBandOrbitDeriv_of_nonneg hα0 hα1 e hε ht]
  refine FractionalDampedSpace.ext rfl ?_ ?_
  · have hint0 : ∫ ξ : ℝ, mbodjeWeight α ξ • oddBandDiffLp e ε ht ξ = 0 := by
      rw [show (∫ ξ : ℝ, mbodjeWeight α ξ • oddBandDiffLp e ε ht ξ) =
          ∫ ξ : ℝ, mbodjeWeight α ξ • oddBandDiffFn e ε t ξ from
        integral_congr_ae ((oddBandDiffLp_ae_eq e ε ht).mono fun ξ hξ ↦ by dsimp only; rw [hξ])]
      exact integral_odd_eq_zero fun ξ ↦ by
        dsimp only [oddBandDiffFn]
        rw [mbodjeWeight_neg, neg_sq, oddBandProfile_neg e hε, smul_neg, smul_neg]
    simp [hint0]
  · apply Lp.ext
    filter_upwards [(memLp_diff_oddBandDiffLp j (α := α) e hε ht).coeFn_toLp,
      oddBandDerivLp_ae_eq e hε ht, oddBandDiffLp_ae_eq e ε ht] with ξ hd hψ hφ
    rw [hd, hψ, hφ, map_zero, smul_zero, add_zero]; rfl

private lemma norm_mk_zero_zero_lt_of_lp_sq_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {Φ Φ₀ : Lp H 2 (volume : Measure ℝ)} {c δ : ℝ} (hc : 0 ≤ c) (hδ : 0 < δ)
    (hsq : ‖Φ‖ ^ 2 ≤ c ^ 2 * ‖Φ₀‖ ^ 2)
    (hlt : Real.sqrt (mbodjeConstant α) * c * ‖Φ₀‖ < δ) :
    ‖(⟨0, 0, Φ⟩ : FractionalDampedSpace V H α hα0 hα1)‖ < δ := by
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
  rw [norm_sq_mk_zero_zero]
  calc mbodjeConstant α * ‖Φ‖ ^ 2 ≤ mbodjeConstant α * (c ^ 2 * ‖Φ₀‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hsq hμ_pos.le
    _ = (Real.sqrt (mbodjeConstant α) * c * ‖Φ₀‖) ^ 2 := by
        simp only [mul_pow, Real.sq_sqrt hμ_pos.le]; ring
    _ < δ ^ 2 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero

private lemma continuousOn_oddBandOrbitDeriv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (e : H)
    {ε : ℝ} (hε : 0 < ε) :
    ContinuousOn (oddBandOrbitDeriv V hα0 hα1 e hε) (Ici 0) := by
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  rw [Metric.continuousOn_iff]; intro t ht δ hδ
  have ht0 : 0 ≤ t := mem_Ici.mp ht
  set Φ₀ := oddBandDiffLp e ε (le_refl (0 : ℝ))
  set M_lip : ℝ := Real.sqrt (mbodjeConstant α) * (2 * ε) ^ 4 * (‖Φ₀‖ + 1)
  have hM_pos : 0 < M_lip := by positivity
  refine ⟨δ / M_lip, div_pos hδ hM_pos, fun s hs hdist ↦ ?_⟩
  have hs0 : 0 ≤ s := mem_Ici.mp hs
  rw [dist_eq_norm, oddBandOrbitDeriv_of_nonneg hα0 hα1 e hε hs0,
    oddBandOrbitDeriv_of_nonneg hα0 hα1 e hε ht0,
    show (⟨0, 0, oddBandDerivLp e hε hs0⟩ : FractionalDampedSpace V H α hα0 hα1) -
        ⟨0, 0, oddBandDerivLp e hε ht0⟩ =
      ⟨0, 0, oddBandDerivLp e hε hs0 - oddBandDerivLp e hε ht0⟩ from
        FractionalDampedSpace.ext (sub_self _) (sub_self _) rfl]
  have hdiff_norm : ‖oddBandDerivLp e hε hs0 - oddBandDerivLp e hε ht0‖ ^ 2 ≤
      ((2 * ε) ^ 4 * |s - t|) ^ 2 * ‖Φ₀‖ ^ 2 := by
    refine l2_norm_sq_le_const_mul ?_
    filter_upwards [Lp.coeFn_sub (oddBandDerivLp e hε hs0) (oddBandDerivLp e hε ht0),
      oddBandDerivLp_ae_eq e hε hs0, oddBandDerivLp_ae_eq e hε ht0,
      oddBandDiffLp_ae_eq e ε le_rfl] with ξ hsub hψs hψt hφ0
    rw [hsub, Pi.sub_apply, hψs, hψt]
    change ‖oddBandDerivFn e ε s ξ - oddBandDerivFn e ε t ξ‖ ^ 2 ≤
      ((2 * ε) ^ 4 * |s - t|) ^ 2 * ‖oddBandDiffLp e ε (le_refl (0 : ℝ)) ξ‖ ^ 2
    rw [hφ0, oddBandDiffFn_zero]; dsimp only [oddBandDerivFn, oddBandDiffFn]
    rw [add_zero, ← smul_sub, ← Complex.coe_smul, ← Complex.coe_smul, ← sub_smul,
      ← Complex.ofReal_sub, ← Complex.ofReal_neg, smul_smul, ← Complex.ofReal_mul, norm_smul,
      Complex.norm_real, norm_mul, norm_neg, Real.norm_of_nonneg (sq_nonneg ξ),
      Real.norm_eq_abs, mul_pow]
    by_cases h0 : oddBandProfile e ε ξ = 0
    · simp [h0]
    · have hξ_sq : ξ ^ 2 ≤ (2 * ε) ^ 2 := by
        simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (oddBandProfile_supp e hε h0).2.le 2
      have hexp_le : |Real.exp (-s * ξ ^ 2) - Real.exp (-t * ξ ^ 2)| ≤ |s - t| * (2 * ε) ^ 2 := by
        rw [show -s * ξ ^ 2 = -(s * ξ ^ 2) by ring, show -t * ξ ^ 2 = -(t * ξ ^ 2) by ring]
        exact (abs_exp_neg_sub_le_sub (mul_nonneg hs0 (sq_nonneg ξ))
          (mul_nonneg ht0 (sq_nonneg ξ))).trans <| by
            rw [← sub_mul, abs_mul, abs_of_nonneg (sq_nonneg ξ)]
            exact mul_le_mul_of_nonneg_left hξ_sq (abs_nonneg _)
      have hmul_le : ξ ^ 2 * |Real.exp (-s * ξ ^ 2) - Real.exp (-t * ξ ^ 2)| ≤
          (2 * ε) ^ 4 * |s - t| :=
        (mul_le_mul hξ_sq hexp_le (abs_nonneg _) (by positivity)).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hmul_le 2) (sq_nonneg _)
  refine norm_mk_zero_zero_lt_of_lp_sq_le hα0 hα1 (by positivity) hδ hdiff_norm ?_
  rw [Real.dist_eq] at hdist
  calc Real.sqrt (mbodjeConstant α) * ((2 * ε) ^ 4 * |s - t|) * ‖Φ₀‖
      = Real.sqrt (mbodjeConstant α) * (2 * ε) ^ 4 * ‖Φ₀‖ * |s - t| := by ring
    _ ≤ M_lip * |s - t| := by dsimp [M_lip]; gcongr; linarith
    _ < M_lip * (δ / M_lip) := mul_lt_mul_of_pos_left hdist hM_pos
    _ = δ := mul_div_cancel₀ _ hM_pos.ne'

private lemma hasDerivWithinAt_oddBandOrbit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (e : H)
    {ε : ℝ} (hε : 0 < ε) {t : ℝ} (ht0 : 0 ≤ t) :
    HasDerivWithinAt (oddBandOrbit V hα0 hα1 e ε) (oddBandOrbitDeriv V hα0 hα1 e hε t)
      (Ici 0) t := by
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine Metric.tendsto_nhds.mpr fun δ hδ ↦ ?_
  set Φ₀ := oddBandDiffLp e ε (le_refl (0 : ℝ))
  set R : ℝ := Real.sqrt (mbodjeConstant α) * (2 * ε) ^ 4 * (‖Φ₀‖ + 1)
  have hR_pos : 0 < R := by positivity
  set r₀ : ℝ := min (1 / ((2 * ε) ^ 2 + 1)) (δ / R)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff]
  refine ⟨r₀, by positivity, fun {s} hs_ball hs ↦ ?_⟩
  have hs0 : 0 ≤ s := mem_Ici.mp hs.1
  have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr (mem_compl_singleton_iff.mp hs.2)
  have hs_dist : |s - t| < r₀ := by simpa [Real.dist_eq] using hs_ball
  rw [dist_eq_norm, slope_def_module, oddBandOrbit_of_nonneg hα0 hα1 e ε hs0,
    oddBandOrbit_of_nonneg hα0 hα1 e ε ht0, oddBandOrbitDeriv_of_nonneg hα0 hα1 e hε ht0,
    show (s - t)⁻¹ • (⟨0, 0, oddBandDiffLp e ε hs0⟩ - ⟨0, 0, oddBandDiffLp e ε ht0⟩ :
          FractionalDampedSpace V H α hα0 hα1) - ⟨0, 0, oddBandDerivLp e hε ht0⟩ =
        ⟨0, 0, (s - t)⁻¹ • (oddBandDiffLp e ε hs0 - oddBandDiffLp e ε ht0) -
          oddBandDerivLp e hε ht0⟩ from FractionalDampedSpace.ext (by simp) (by simp) rfl]
  have hsq_lp : ‖(s - t)⁻¹ • (oddBandDiffLp e ε hs0 - oddBandDiffLp e ε ht0) -
        oddBandDerivLp e hε ht0‖ ^ 2 ≤ ((2 * ε) ^ 4 * |s - t|) ^ 2 * ‖Φ₀‖ ^ 2 := by
    refine l2_norm_sq_le_const_mul ?_
    filter_upwards [Lp.coeFn_sub ((s - t)⁻¹ • (oddBandDiffLp e ε hs0 - oddBandDiffLp e ε ht0))
        (oddBandDerivLp e hε ht0),
      Lp.coeFn_smul (s - t)⁻¹ (oddBandDiffLp e ε hs0 - oddBandDiffLp e ε ht0),
      Lp.coeFn_sub (oddBandDiffLp e ε hs0) (oddBandDiffLp e ε ht0),
      oddBandDiffLp_ae_eq e ε hs0, oddBandDiffLp_ae_eq e ε ht0, oddBandDerivLp_ae_eq e hε ht0,
      oddBandDiffLp_ae_eq e ε le_rfl] with ξ h1 h2 h3 hφs hφt hψt hφ0
    rw [h1, Pi.sub_apply, h2, Pi.smul_apply, h3, Pi.sub_apply, hφs, hφt, hψt]
    change ‖(s - t)⁻¹ • (oddBandDiffFn e ε s ξ - oddBandDiffFn e ε t ξ) -
        oddBandDerivFn e ε t ξ‖ ^ 2 ≤
      ((2 * ε) ^ 4 * |s - t|) ^ 2 * ‖oddBandDiffLp e ε (le_refl (0 : ℝ)) ξ‖ ^ 2
    rw [hφ0, oddBandDiffFn_zero]; dsimp only [oddBandDerivFn, oddBandDiffFn]
    rw [add_zero, ← sub_smul, smul_smul, ← Complex.ofReal_neg, Complex.coe_smul, smul_smul,
      ← sub_smul, norm_smul, Real.norm_eq_abs, mul_pow]
    by_cases h0 : oddBandProfile e ε ξ = 0
    · simp [h0]
    · have hξ_sq : ξ ^ 2 ≤ (2 * ε) ^ 2 := by
        simpa only [sq_abs] using
          pow_le_pow_left₀ (abs_nonneg _) (oddBandProfile_supp e hε h0).2.le 2
      have hx_le1 : |-(s - t) * ξ ^ 2| ≤ 1 := by
        rw [abs_mul, abs_neg, abs_of_nonneg (sq_nonneg ξ)]
        calc |s - t| * ξ ^ 2 ≤ (1 / ((2 * ε) ^ 2 + 1)) * (2 * ε) ^ 2 :=
              mul_le_mul (hs_dist.le.trans (min_le_left _ _)) hξ_sq (sq_nonneg _) (by positivity)
          _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
      have hexp_eq : Real.exp (-s * ξ ^ 2) - Real.exp (-t * ξ ^ 2) =
          Real.exp (-t * ξ ^ 2) * (Real.exp (-(s - t) * ξ ^ 2) - 1) := by
        rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
      have hcoeff_eq : (s - t)⁻¹ * (Real.exp (-s * ξ ^ 2) - Real.exp (-t * ξ ^ 2)) -
            (-(ξ ^ 2) * Real.exp (-t * ξ ^ 2)) =
          Real.exp (-t * ξ ^ 2) * (s - t)⁻¹ *
            (Real.exp (-(s - t) * ξ ^ 2) - 1 - (-(s - t) * ξ ^ 2)) := by
        rw [hexp_eq]; field_simp [hst_ne]
      rw [hcoeff_eq, abs_mul, abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_inv]
      have hexp_t : Real.exp (-t * ξ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ξ])
      have hnum_le : |s - t|⁻¹ * |Real.exp (-(s - t) * ξ ^ 2) - 1 - -(s - t) * ξ ^ 2| ≤
          |s - t| * (2 * ε) ^ 4 := by
        calc |s - t|⁻¹ * |Real.exp (-(s - t) * ξ ^ 2) - 1 - -(s - t) * ξ ^ 2|
            ≤ |s - t|⁻¹ * (-(s - t) * ξ ^ 2) ^ 2 :=
              mul_le_mul_of_nonneg_left (abs_exp_sub_one_sub_le_sq hx_le1) (by positivity)
          _ = |s - t| * (ξ ^ 2) ^ 2 := by
              rw [mul_pow, neg_sq, ← sq_abs (s - t), sq, ← mul_assoc,
                inv_mul_cancel_left₀ (abs_pos.mpr hst_ne).ne']
          _ ≤ |s - t| * ((2 * ε) ^ 2) ^ 2 := by gcongr
          _ = |s - t| * (2 * ε) ^ 4 := by ring
      have htot_le : Real.exp (-t * ξ ^ 2) * |s - t|⁻¹ *
          |Real.exp (-(s - t) * ξ ^ 2) - 1 - -(s - t) * ξ ^ 2| ≤ (2 * ε) ^ 4 * |s - t| := by
        rw [mul_assoc]
        exact (mul_le_mul hexp_t hnum_le (by positivity) zero_le_one).trans_eq (by ring)
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) htot_le 2) (sq_nonneg _)
  refine norm_mk_zero_zero_lt_of_lp_sq_le hα0 hα1 (by positivity) hδ hsq_lp ?_
  calc Real.sqrt (mbodjeConstant α) * ((2 * ε) ^ 4 * |s - t|) * ‖Φ₀‖
      = Real.sqrt (mbodjeConstant α) * (2 * ε) ^ 4 * ‖Φ₀‖ * |s - t| := by ring
    _ ≤ R * |s - t| := by dsimp [R]; gcongr; linarith
    _ < R * (δ / R) := mul_lt_mul_of_pos_left (hs_dist.trans_le (min_le_right _ _)) hR_pos
    _ = δ := mul_div_cancel₀ _ hR_pos.ne'

private lemma oddBandOrbit_zero_mem_range {j : V →L[ℂ] H} (hj : Function.Injective j)
    (L : V →ₗ.[ℂ] H) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (e : H) {ε : ℝ} (hε : 0 < ε) :
    oddBandOrbit V hα0 hα1 e ε 0 ∈
      LinearMap.range (fractionalDampedGenerator hj L hα0 hα1 0).toFun := by
  let invFn : ℝ → H := fun ξ ↦ -((ξ ^ 2 : ℝ)⁻¹ : ℂ) • oddBandProfile e ε ξ
  have hcancel : ∀ ξ : ℝ, -((ξ ^ 2 + 0 : ℝ) : ℂ) • invFn ξ = oddBandProfile e ε ξ := fun ξ ↦ by
    dsimp only [invFn]; rw [add_zero, smul_smul, neg_mul_neg]
    by_cases h0 : oddBandProfile e ε ξ = 0
    · simp [h0]
    · have hξ_ne : ((ξ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr
          (pow_ne_zero 2 (abs_ne_zero.mp (hε.trans (oddBandProfile_supp e hε h0).1).ne'))
      rw [mul_inv_cancel₀ hξ_ne, one_smul]
  have hinv_mem : MemLp invFn 2 volume :=
    ((memLp_oddBandProfile e ε).const_smul (ε ^ 2)⁻¹).mono
      ((((Complex.continuous_ofReal.measurable.comp
        (measurable_id.pow_const 2)).inv.neg).aestronglyMeasurable).smul
        (memLp_oddBandProfile e ε).aestronglyMeasurable)
      (ae_of_all _ fun ξ ↦ by
        dsimp only [invFn]
        rw [norm_smul, norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ξ),
          Pi.smul_apply, norm_smul, Real.norm_of_nonneg (by positivity)]
        by_cases h0 : oddBandProfile e ε ξ = 0
        · simp [h0]
        · have hξ_sq : ε ^ 2 ≤ ξ ^ 2 := by
            simpa only [sq_abs] using
              pow_le_pow_left₀ hε.le (oddBandProfile_supp e hε h0).1.le 2
          exact mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hξ_sq) (norm_nonneg _))
  let Φinv : Lp H 2 (volume : Measure ℝ) := hinv_mem.toLp _
  have hΦinv_ae : ∀ᵐ ξ ∂volume, Φinv ξ = invFn ξ := hinv_mem.coeFn_toLp
  have hξΦinv : MemLp (fun ξ : ℝ ↦ ξ • Φinv ξ) 2 volume :=
    ((memLp_oddBandProfile e ε).const_smul ε⁻¹).mono
      (measurable_id.aestronglyMeasurable.smul (Lp.aestronglyMeasurable Φinv))
      (hΦinv_ae.mono fun ξ h1 ↦ by
        rw [h1, Pi.smul_apply]; dsimp only [invFn]
        rw [norm_smul, norm_smul, norm_smul, Real.norm_eq_abs, norm_neg, norm_inv,
          Complex.norm_real, Real.norm_of_nonneg (sq_nonneg ξ),
          Real.norm_of_nonneg (by positivity), ← mul_assoc]
        by_cases h0 : oddBandProfile e ε ξ = 0
        · simp [h0]
        · have hξ_gt : ε < |ξ| := (oddBandProfile_supp e hε h0).1
          have hinv_le : |ξ| * (ξ ^ 2)⁻¹ ≤ ε⁻¹ := by
            rw [← sq_abs ξ, sq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (abs_pos.mpr
              (fun h ↦ by rw [h, abs_zero] at hξ_gt; linarith)).ne', one_mul]
            exact inv_anti₀ hε hξ_gt.le
          exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg _))
  have hdiff_inv : MemLp (fun ξ : ℝ ↦
      -((ξ ^ 2 + 0 : ℝ) : ℂ) • Φinv ξ + (mbodjeWeight α ξ : ℝ) • j 0) 2 volume :=
    (memLp_oddBandProfile e ε).ae_eq (hΦinv_ae.mono fun ξ hξ ↦ by
      dsimp only; rw [hξ, map_zero, smul_zero, add_zero, hcancel])
  let V₀ : (fractionalDampedGenerator hj L hα0 hα1 0).domain :=
    ⟨⟨(0 : L.domain), j 0, Φinv⟩,
      mk_mem_fractionalDampedGenerator_domain hj L hα0 hα1 0 0 0 Φinv hξΦinv hdiff_inv⟩
  refine ⟨V₀, ?_⟩
  change fractionalDampedGenerator hj L hα0 hα1 0 V₀ = oddBandOrbit V hα0 hα1 e ε 0
  rw [fractionalDampedGenerator_apply_mk hj L hα0 hα1 0 0 0 Φinv hξΦinv hdiff_inv,
    oddBandOrbit_of_nonneg hα0 hα1 e ε le_rfl]
  refine FractionalDampedSpace.ext rfl ?_ ?_
  · have hint0 : ∫ ξ : ℝ, mbodjeWeight α ξ • Φinv ξ = 0 := by
      rw [show (∫ ξ : ℝ, mbodjeWeight α ξ • Φinv ξ) = ∫ ξ : ℝ, mbodjeWeight α ξ • invFn ξ from
        integral_congr_ae (hΦinv_ae.mono fun ξ hξ ↦ by dsimp only; rw [hξ])]
      exact integral_odd_eq_zero fun ξ ↦ by
        dsimp only [invFn]
        rw [mbodjeWeight_neg, neg_sq, oddBandProfile_neg e hε, smul_neg, smul_neg]
    simp [hint0]
  · apply Lp.ext
    filter_upwards [hdiff_inv.coeFn_toLp, oddBandDiffLp_ae_eq e ε le_rfl, hΦinv_ae]
      with ξ hd hφ hinv
    rw [hd, hφ, oddBandDiffFn_zero, hinv, map_zero, smul_zero, add_zero, hcancel]

private lemma norm_oddBandOrbit_zero_pos {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) {e : H}
    (he_norm : ‖e‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    0 < ‖oddBandOrbit V hα0 hα1 e ε 0‖ := by
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  have hsq : ‖oddBandOrbit V hα0 hα1 e ε 0‖ ^ 2 =
      mbodjeConstant α * ‖oddBandDiffLp e ε (le_refl (0 : ℝ))‖ ^ 2 := by
    rw [oddBandOrbit_of_nonneg hα0 hα1 e ε le_rfl, norm_sq_mk_zero_zero]
  have hΦ0_pos : 0 < ‖oddBandDiffLp e ε (le_refl (0 : ℝ))‖ ^ 2 := by
    rw [l2_norm_sq_eq_integral (oddBandDiffLp e ε (le_refl (0 : ℝ)))]
    have hint_ge : ∫ ξ in Ioo ε (2 * ε), (1 : ℝ) ≤
        ∫ ξ : ℝ, ‖oddBandDiffLp e ε (le_refl (0 : ℝ)) ξ‖ ^ 2 := by
      have hint_on : IntegrableOn (fun _ : ℝ ↦ (1 : ℝ)) (Ioo ε (2 * ε)) :=
        integrableOn_const (hs := measure_Ioo_lt_top.ne)
      have hΦ_sq_int : Integrable (fun ξ : ℝ ↦ ‖oddBandDiffLp e ε (le_refl (0 : ℝ)) ξ‖ ^ 2)
          volume :=
        (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable _)).mp (Lp.memLp _)
      refine (setIntegral_mono_ae_restrict hint_on hΦ_sq_int.integrableOn ?_).trans
        (setIntegral_le_integral hΦ_sq_int (ae_of_all _ fun _ ↦ sq_nonneg _))
      filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (oddBandDiffLp_ae_eq e ε le_rfl)] with ξ hξ hφ0
      rw [hφ0, oddBandDiffFn_zero]; dsimp only [oddBandProfile, Pi.sub_apply]
      have hnot : ξ ∉ Ioo (-(2 * ε)) (-ε) := fun hc ↦ by linarith [hξ.1, hc.2]
      rw [Set.indicator_of_mem hξ, Set.indicator_of_notMem hnot, sub_zero, he_norm, one_pow]
    rw [setIntegral_const, Real.volume_real_Ioo_of_le (by linarith),
      show 2 * ε - ε = ε by ring, smul_eq_mul, mul_one] at hint_ge
    linarith
  exact pos_of_sq_pos_nonneg (by rw [hsq]; positivity) (norm_nonneg _)

private lemma norm_oddBandOrbitDeriv_zero_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (e : H)
    {ε : ℝ} (hε : 0 < ε) (hε_lt1 : ε < 1) :
    ‖oddBandOrbitDeriv V hα0 hα1 e hε 0‖ ≤ 4 * ‖oddBandOrbit V hα0 hα1 e ε 0‖ := by
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  have hΨ_le : ‖oddBandDerivLp e hε (le_refl (0 : ℝ))‖ ^ 2 ≤
      4 ^ 2 * ‖oddBandDiffLp e ε (le_refl (0 : ℝ))‖ ^ 2 := by
    refine l2_norm_sq_le_const_mul ?_
    filter_upwards [oddBandDerivLp_ae_eq e hε le_rfl, oddBandDiffLp_ae_eq e ε le_rfl] with ξ hψ hφ
    rw [hψ, hφ]; dsimp only [oddBandDerivFn]
    rw [oddBandDiffFn_zero, add_zero, norm_smul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (sq_nonneg ξ), mul_pow]
    by_cases h0 : oddBandProfile e ε ξ = 0
    · simp [h0]
    · have hξ_sq : ξ ^ 2 ≤ 4 := by
        have h2 : |ξ| ≤ 2 := (oddBandProfile_supp e hε h0).2.le.trans (by linarith)
        nlinarith [pow_le_pow_left₀ (abs_nonneg ξ) h2 2, sq_abs ξ]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg ξ) hξ_sq 2) (sq_nonneg _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
  rw [oddBandOrbitDeriv_of_nonneg hα0 hα1 e hε le_rfl, oddBandOrbit_of_nonneg hα0 hα1 e ε le_rfl,
    mul_pow, norm_sq_mk_zero_zero, norm_sq_mk_zero_zero]
  nlinarith [hμ_pos]

private lemma exp_neg_four_mul_norm_le_oddBandOrbit {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (e : H)
    {ε : ℝ} (hε : 0 < ε) :
    Real.exp (-4) * ‖oddBandOrbit V hα0 hα1 e ε 0‖ ≤
      ‖oddBandOrbit V hα0 hα1 e ε (ε⁻¹ ^ 2)‖ := by
  have hμ_pos : 0 < mbodjeConstant α := mbodjeConstant_pos hα0 hα1
  set t₀ : ℝ := ε⁻¹ ^ 2
  have ht₀_pos : 0 < t₀ := by positivity
  have hΦ_ge : Real.exp (-4) ^ 2 * ‖oddBandDiffLp e ε (le_refl (0 : ℝ))‖ ^ 2 ≤
      ‖oddBandDiffLp e ε ht₀_pos.le‖ ^ 2 := by
    refine const_mul_l2_norm_sq_le ?_
    filter_upwards [oddBandDiffLp_ae_eq e ε le_rfl, oddBandDiffLp_ae_eq e ε ht₀_pos.le]
      with ξ hφ0 hφt
    rw [hφ0, hφt, oddBandDiffFn_zero]; dsimp only [oddBandDiffFn]
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow]
    by_cases h0 : oddBandProfile e ε ξ = 0
    · simp [h0]
    · have hξ_sq : ξ ^ 2 ≤ 4 * ε ^ 2 := by
        nlinarith [pow_le_pow_left₀ (abs_nonneg ξ) (oddBandProfile_supp e hε h0).2.le 2, sq_abs ξ]
      have hexp_ge : Real.exp (-4) ≤ Real.exp (-t₀ * ξ ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have h1 : t₀ * ξ ^ 2 ≤ t₀ * (4 * ε ^ 2) := mul_le_mul_of_nonneg_left hξ_sq ht₀_pos.le
        have h2 : t₀ * (4 * ε ^ 2) = 4 := by dsimp [t₀]; field_simp [hε.ne']
        linarith
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (Real.exp_pos _).le hexp_ge 2) (sq_nonneg _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  rw [oddBandOrbit_of_nonneg hα0 hα1 e ε ht₀_pos.le, oddBandOrbit_of_nonneg hα0 hα1 e ε le_rfl,
    mul_pow, norm_sq_mk_zero_zero, norm_sq_mk_zero_zero]
  nlinarith [hμ_pos]

end OddBandOrbit

section EtaZeroCounterexample

variable {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **Failure of graph-norm-only `O(t^{-1/2})` decay at `η = 0`**: when `H` is nontrivial, no
constant `C > 0` satisfies `‖S(t) U₀‖ ≤ (C / √t) * (‖U₀‖ + ‖𝒜 U₀‖)` for all `t > 0` and all
`U₀ ∈ D(𝒜) ∩ range 𝒜`. Constructed explicitly via decoupled odd-in-`ξ` diffusive modes. -/
theorem not_battyChillTomilov_graphNorm_only_fractionalDamped [Nontrivial H]
    {j : V →L[ℂ] H} (hj : Function.Injective j)
    {L : V →ₗ.[ℂ] H} (hL_symm : ∀ (u : L.domain) (w : V), ⟪j w, L u⟫_ℂ = ⟪w, (u : V)⟫_ℂ)
    (hL_surj : Function.Surjective L) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (hdenseL : Dense (L.domain : Set V)) (hdensej : DenseRange j) :
    ¬ ∃ C > 0, ∀ (t : ℝ), 0 < t →
      ∀ (U₀ : (fractionalDampedGenerator hj L hα0 hα1 0).domain),
        (U₀ : FractionalDampedSpace V H α hα0 hα1) ∈
          LinearMap.range (fractionalDampedGenerator hj L hα0 hα1 0).toFun →
        ‖(fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
            hdensej).toStronglyContinuousSemigroup.realOperator t
            (U₀ : FractionalDampedSpace V H α hα0 hα1)‖ ≤
          (C / Real.sqrt t) *
            (‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖ +
              ‖fractionalDampedGenerator hj L hα0 hα1 0 U₀‖) := by
  rintro ⟨C, hC_pos, hbound⟩
  obtain ⟨e₀, he₀⟩ := exists_ne (0 : H)
  let e : H := (‖e₀‖)⁻¹ • e₀
  have he_norm : ‖e‖ = 1 := by
    dsimp only [e]
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr he₀)]
  set ε : ℝ := min (1 / 2 : ℝ) (Real.exp (-4) / (10 * C))
  have hε_pos : 0 < ε := by positivity
  have hε_lt1 : ε < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hε_C : 5 * C * ε < Real.exp (-4) := by
    have h2 : 5 * C * ε ≤ Real.exp (-4) / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq
        (by field_simp [hC_pos.ne']; ring)
    linarith [Real.exp_pos (-4)]
  set A := fractionalDampedGenerator hj L hα0 hα1 0
  set S := (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
    hdensej).toStronglyContinuousSemigroup
  have hgen := fractionalDampedSemigroup_generator hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL hdensej
  let Y := oddBandOrbit V hα0 hα1 e ε
  let Y' := oddBandOrbitDeriv V hα0 hα1 e hε_pos
  have hsol : IsClassicalSolution S.generator (Y 0) Y := by
    rw [isClassicalSolution_iff]
    refine ⟨rfl, Y', continuousOn_oddBandOrbitDeriv hα0 hα1 e hε_pos, fun t ht ↦ ?_⟩
    have hY_mem : Y t ∈ A.domain := oddBandOrbit_mem_domain hj L hα0 hα1 e hε_pos ht
    have ht_dom : Y t ∈ S.generator.domain := by
      rw [S.generator_domain]
      exact (S.mem_domain_iff_of_generator_eq_restrictScalars hgen).mpr hY_mem
    refine ⟨ht_dom, hasDerivWithinAt_oddBandOrbit hα0 hα1 e hε_pos ht, ?_⟩
    dsimp only [Y, Y']
    rw [← fractionalDampedGenerator_oddBandOrbit hj L hα0 hα1 e hε_pos ht]
    exact (LinearPMap.congr_fun_restrictScalars ℝ hgen ht_dom hY_mem).symm
  let U₀ : A.domain := ⟨Y 0, oddBandOrbit_mem_domain hj L hα0 hα1 e hε_pos le_rfl⟩
  set t₀ : ℝ := ε⁻¹ ^ 2
  have ht₀_pos : 0 < t₀ := by positivity
  have hS_eq : S.realOperator t₀ (U₀ : FractionalDampedSpace V H α hα0 hα1) = Y t₀ :=
    (hsol.eq_realOperator ht₀_pos.le).symm
  have hAU₀_le : ‖A U₀‖ ≤ 4 * ‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖ := by
    rw [show A U₀ = Y' 0 from fractionalDampedGenerator_oddBandOrbit hj L hα0 hα1 e hε_pos le_rfl]
    exact norm_oddBandOrbitDeriv_zero_le hα0 hα1 e hε_pos hε_lt1
  have hup := hbound t₀ ht₀_pos U₀ (oddBandOrbit_zero_mem_range hj L hα0 hα1 e hε_pos)
  rw [show Real.sqrt t₀ = ε⁻¹ by dsimp only [t₀]; rw [Real.sqrt_sq (by positivity)],
    div_inv_eq_mul] at hup
  have hbad : Real.exp (-4) * ‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖ ≤
      (5 * C * ε) * ‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖ := by
    calc Real.exp (-4) * ‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖
        ≤ ‖S.realOperator t₀ (U₀ : FractionalDampedSpace V H α hα0 hα1)‖ := by
          rw [hS_eq]; exact exp_neg_four_mul_norm_le_oddBandOrbit hα0 hα1 e hε_pos
      _ ≤ C * ε * (‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖ + ‖A U₀‖) := hup
      _ ≤ C * ε * (‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖ +
            4 * ‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖) := by gcongr
      _ = (5 * C * ε) * ‖(U₀ : FractionalDampedSpace V H α hα0 hα1)‖ := by ring
  linarith [le_of_mul_le_mul_right hbad (norm_oddBandOrbit_zero_pos hα0 hα1 he_norm hε_pos)]

end EtaZeroCounterexample

/-! ### Section 3: Concrete `[Nontrivial]` witnesses on `ℂ` at `α = 1 / 2` -/

section Witnesses

/-- Positive nontrivial witness on `ℂ`: the fractional damped oscillator
`z'' + z + ∂_t^{1/2, 1} z = 0` (`j = id`, `L = id`, `α = 1 / 2`, `η = 1`) generates a contraction
semigroup that is polynomially stable of order `(1 - 1 / 2)⁻¹ = 2`. -/
theorem fractionalDampedOscillator_eta_one_isPolynomiallyStableOfOrder :
    (fractionalDampedSemigroup
      (show Function.Injective (ContinuousLinearMap.id ℂ ℂ) from fun _ _ h ↦ h)
      (L := (LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤) (fun _ _ ↦ rfl)
      (fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩)
      (α := 1 / 2) (η := 1) (by norm_num) (by norm_num) zero_le_one
      (dense_univ : Dense ((((LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤).domain :
        Submodule ℂ ℂ) : Set ℂ))
      (fun x ↦ subset_closure ⟨x, rfl⟩)).toStronglyContinuousSemigroup.IsPolynomiallyStableOfOrder
      2 := by
  simpa only [show (1 / (1 - (1 / 2 : ℝ)) : ℝ) = 2 by norm_num] using
    isPolynomiallyStableOfOrder_fractionalDampedSemigroup
      (show Function.Injective (ContinuousLinearMap.id ℂ ℂ) from fun _ _ h ↦ h)
      (L := (LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤) (fun _ _ ↦ rfl)
      (fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩)
      (α := 1 / 2) (η := 1) (by norm_num) (by norm_num) zero_lt_one
      (c₀ := 1) zero_lt_one (fun u ↦ by simp)
      (dense_univ : Dense ((((LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤).domain :
        Submodule ℂ ℂ) : Set ℂ))
      (fun x ↦ subset_closure ⟨x, rfl⟩)

/-- Negative/sharpness nontrivial witness on `ℂ`: at `α = 1 / 2` and `η = 0`, `𝒜` has trivial
kernel, `0 ∉ ρ(𝒜)`, `iℝ \ {0} ⊆ ρ(𝒜)`, and the graph-norm-only `O(t^{-1/2})` decay estimate
fails on `D(𝒜) ∩ range 𝒜`. -/
theorem fractionalDampedOscillator_eta_zero_witness :
    let hj : Function.Injective (ContinuousLinearMap.id ℂ ℂ) := fun _ _ h ↦ h
    let L : ℂ →ₗ.[ℂ] ℂ := (LinearMap.id (R := ℂ) (M := ℂ)).toPMap ⊤
    let hL_symm : ∀ (u : L.domain) (w : ℂ),
        ⟪ContinuousLinearMap.id ℂ ℂ w, L u⟫_ℂ = ⟪w, (u : ℂ)⟫_ℂ := fun _ _ ↦ rfl
    let hL_surj : Function.Surjective L := fun y ↦ ⟨⟨y, Submodule.mem_top⟩, rfl⟩
    let hα0 : (0 : ℝ) < 1 / 2 := by norm_num
    let hα1 : (1 / 2 : ℝ) < 1 := by norm_num
    let hdenseL : Dense (L.domain : Set ℂ) := dense_univ
    let hdensej : DenseRange (ContinuousLinearMap.id ℂ ℂ) := fun x ↦ subset_closure ⟨x, rfl⟩
    let 𝒜 := fractionalDampedGenerator hj L hα0 hα1 0
    let S := (fractionalDampedSemigroup hj hL_symm hL_surj hα0 hα1 le_rfl hdenseL
      hdensej).toStronglyContinuousSemigroup
    LinearPMap.ker 𝒜 = ⊥ ∧
      (0 : ℂ) ∉ LinearPMap.resolventSet 𝒜 ∧
      (∀ ω : ℝ, ω ≠ 0 → ((ω : ℂ) * Complex.I) ∈ LinearPMap.resolventSet 𝒜) ∧
      ¬ ∃ C > 0, ∀ (t : ℝ), 0 < t → ∀ (U₀ : 𝒜.domain),
        (U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1) ∈ LinearMap.range 𝒜.toFun →
          ‖S.realOperator t (U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ ≤
            (C / Real.sqrt t) *
              (‖(U₀ : FractionalDampedSpace ℂ ℂ (1 / 2) hα0 hα1)‖ + ‖𝒜 U₀‖) := by
  intro hj L hL_symm hL_surj hα0 hα1 hdenseL hdensej 𝒜 S
  refine ⟨ker_fractionalDampedGenerator_eq_bot hj hL_symm hα0 hα1 le_rfl,
    zero_notMem_resolventSet_fractionalDampedGenerator_eta_zero hj L hα0 hα1,
    (resolvent_bound_imag_eta_zero hj hL_symm hL_surj hα0 hα1 zero_lt_one
      (fun u ↦ by simp)).1,
    not_battyChillTomilov_graphNorm_only_fractionalDamped hj hL_symm hL_surj hα0 hα1 hdenseL
      hdensej⟩

end Witnesses

end Papers.arxiv_2405_18619

end
