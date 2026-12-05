module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Locke, Dmitry E. Pelinovsky, "On
   smooth and peaked traveling waves in a local model for shallow water waves",
   arXiv:2406.06722, https://arxiv.org/abs/2406.06722. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06722.LinearWaveGroup

/-!
# Canonical Periodic Sobolev Profiles, Conjugation, and Constrained Subspace $\mathcal{X}_c$

Defines canonical `CircleSobolev` embeddings `sobolevConstOne`, `sobolevEtaDeriv`, and
`sobolevEtaDeriv2` of $1$, $\eta'$, and $\eta''$, Fourier complex conjugation `sobolevConj` with
orthogonal `realPartSobolev`/`imagPartSobolev` decomposition, and the skew-orthogonality lemma
`re_fourierPairing_self_invDerivZeroMean_l2` alongside `SobolevConstrainedSpace` ($\mathcal{X}_c$)
of Spencer Locke and Dmitry E. Pelinovsky, *On smooth and peaked traveling waves in a local model
for shallow water waves* (`arXiv:2406.06722`).

## Main declarations
- `sobolevConstOne`, `sobolevEtaDeriv`, `sobolevEtaDeriv2`: canonical Sobolev realizations of $1$,
  $\eta'$, and $\eta''$.
- `sobolevConj`, `realPartSobolev`, `imagPartSobolev`: Fourier complex-conjugation and real/imag
  decomposition on `CircleSobolev s ℂ`.
- `fourierPairing_isRealValued`, `re_fourierPairing_self_invDerivZeroMean_l2`: reality and
  antiderivative skew-orthogonality of `fourierPairing`.
- `SobolevConstrainedSpace`, `sobolevConstrainedSpace_iff`,
  `sobolevConstrainedSpace_iff_realProfile`: constrained perturbation space $\mathcal{X}_c$ on
  $H^1_{\mathrm{per}}(\mathbb{T})$.

## Source correspondence
- `ToyModelBabenkoFin.tex` (`arXiv:2406.06722`):
  - `constraints-linear` (eq. 338), `function-space` (eq. 642), and `lin-model` (eq. 264).

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2406_06722

open Set Filter MeasureTheory intervalIntegral TauCeti TauCeti.Semigroups
open scoped Topology InnerProductSpace

local instance instFactTwoPiPosScj : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩

/-! ### Canonical Profiles and Smooth Periodic Embeddings -/

/-- Canonical $H^1_{\mathrm{per}}(\mathbb{T})$ constant function $1$. -/
@[expose] noncomputable def sobolevConstOne : CircleSobolev 1 ℂ :=
  CircleSobolev.single 0 (1 : ℂ)

theorem sobolevConstOne_def : sobolevConstOne = CircleSobolev.single 0 (1 : ℂ) := rfl

theorem isRealValued_sobolevConstOne : IsRealValued sobolevConstOne := by
  refine (isRealValued_iff _).mpr fun n ↦ ?_
  dsimp [sobolevConstOne]
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [CircleSobolev.coeff_single, hn]

theorem realProfile_sobolevConstOne : realProfile sobolevConstOne = fun _ ↦ 1 := by
  ext u
  rw [realProfile_def, sobolevConstOne, CircleSobolev.toContinuousMap_single]
  simp

theorem fourierPairing_sobolevConstOne (u : CircleSobolev 1 ℂ) :
    fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) sobolevConstOne)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u) =
      (2 * Real.pi : ℂ) * starRingEnd ℂ (u.coeff 0) := by
  rw [fourierPairing_def]; congr 1
  rw [tsum_eq_single 0]
  · simp [sobolevConstOne, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single]
  · intro n hn
    simp [sobolevConstOne, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_single, hn]

/-- Canonical $H^2_{\mathrm{per}}(\mathbb{T})$ embedding of $\eta'$ for `smoothWave c`. -/
@[expose] noncomputable def sobolevEtaDeriv {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    CircleSobolev 2 ℂ :=
  let h := deriv_smoothWave_props hc
  sobolevOfSmoothPeriodic₂ (deriv (smoothWave c)) h.1 h.2.2.1

theorem sobolevEtaDeriv_def {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    sobolevEtaDeriv hc =
      let h := deriv_smoothWave_props hc
      sobolevOfSmoothPeriodic₂ (deriv (smoothWave c)) h.1 h.2.2.1 := rfl

theorem isRealValued_sobolevEtaDeriv {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    IsRealValued (sobolevEtaDeriv hc) :=
  isRealValued_sobolevOfSmoothPeriodic₂ _ _ _

theorem realProfile_sobolevEtaDeriv {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    realProfile (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)) =
      deriv (smoothWave c) := by
  dsimp only [sobolevEtaDeriv]
  rw [(sobolevOfSmoothPeriodic₂_props _ _ _).1]
  exact (sobolevOfSmoothPeriodic₁_props _ _ _).2.2.1

/-- Canonical $H^1_{\mathrm{per}}(\mathbb{T})$ embedding of $\eta''$ for `smoothWave c`. -/
@[expose] noncomputable def sobolevEtaDeriv2 {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    CircleSobolev 1 ℂ :=
  let h := deriv_smoothWave_props hc
  sobolevOfSmoothPeriodic₁ (deriv (deriv (smoothWave c)))
    (periodic_deriv_two_pi h.1) (contDiff_top_deriv h.2.2.1)

theorem sobolevEtaDeriv2_def {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    sobolevEtaDeriv2 hc =
      let h := deriv_smoothWave_props hc
      sobolevOfSmoothPeriodic₁ (deriv (deriv (smoothWave c)))
        (periodic_deriv_two_pi h.1) (contDiff_top_deriv h.2.2.1) := rfl

theorem isRealValued_sobolevEtaDeriv2 {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    IsRealValued (sobolevEtaDeriv2 hc) :=
  (sobolevOfSmoothPeriodic₁_props _ _ _).2.2.2

theorem realProfile_sobolevEtaDeriv2 {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    realProfile (sobolevEtaDeriv2 hc) = deriv (deriv (smoothWave c)) :=
  (sobolevOfSmoothPeriodic₁_props _ _ _).2.2.1

theorem coeff_sobolevOfSmoothPeriodic₁ (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) (n : ℤ) :
    (sobolevOfSmoothPeriodic₁ f hf hsm).coeff n =
      fourierCoeff (liftPeriodicContinuous f hf hsm.continuous) n :=
  ((CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
    (sobolevOfSmoothPeriodic₁ f hf hsm) (liftPeriodicContinuous f hf hsm.continuous)).mp
      (sobolevOfSmoothPeriodic₁_props f hf hsm).1 n).symm

theorem toContinuousMap_sobolevOfSmoothPeriodic₁ (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
      (sobolevOfSmoothPeriodic₁ f hf hsm) = liftPeriodicContinuous f hf hsm.continuous :=
  (CircleSobolev.toContinuousMap_eq_iff (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
    (sobolevOfSmoothPeriodic₁ f hf hsm) (liftPeriodicContinuous f hf hsm.continuous)).mpr
      fun n ↦ (coeff_sobolevOfSmoothPeriodic₁ f hf hsm n).symm

theorem derivative_sobolevOfSmoothPeriodic₁ (f : ℝ → ℝ)
    (hf : Function.Periodic f (2 * Real.pi)) (hsm : ContDiff ℝ (⊤ : ℕ∞) f) :
    CircleSobolev.derivative (2 * Real.pi) (show (0 : ℝ) + 1 ≤ 1 by norm_num)
      (sobolevOfSmoothPeriodic₁ f hf hsm) =
      CircleSobolev.ofContinuousMap (2 * Real.pi)
        (liftPeriodicContinuous (deriv f) (periodic_deriv_two_pi hf)
          (contDiff_top_deriv hsm).continuous) := by
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  have h0 := congrArg (fun a : CircleSobolev 0 ℂ ↦ a.coeff n)
    (sobolevOfSmoothPeriodic₁_props f hf hsm).2.1
  simpa [CircleSobolev.coeff_derivative, CircleSobolev.coeff_ofContinuousMap] using h0

theorem sobolevOfSmoothPeriodic₁_add {f g : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hsmf : ContDiff ℝ (⊤ : ℕ∞) f)
    (hg : Function.Periodic g (2 * Real.pi)) (hsmg : ContDiff ℝ (⊤ : ℕ∞) g) :
    sobolevOfSmoothPeriodic₁ (fun x ↦ f x + g x)
        (show Function.Periodic (fun x ↦ f x + g x) (2 * Real.pi) from
          fun x ↦ by simp [hf x, hg x])
        (hsmf.add hsmg) =
      sobolevOfSmoothPeriodic₁ f hf hsmf + sobolevOfSmoothPeriodic₁ g hg hsmg := by
  apply CircleSobolev.toContinuousMap_injective (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
  rw [map_add, toContinuousMap_sobolevOfSmoothPeriodic₁,
    toContinuousMap_sobolevOfSmoothPeriodic₁, toContinuousMap_sobolevOfSmoothPeriodic₁]
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H u => simp

theorem sobolevOfSmoothPeriodic₁_real_smul (r : ℝ) {f : ℝ → ℝ}
    (hf : Function.Periodic f (2 * Real.pi)) (hsmf : ContDiff ℝ (⊤ : ℕ∞) f) :
    sobolevOfSmoothPeriodic₁ (fun x ↦ r * f x)
        (show Function.Periodic (fun x ↦ r * f x) (2 * Real.pi) from
          fun x ↦ by simp [hf x])
        (contDiff_const.mul hsmf) =
      r • sobolevOfSmoothPeriodic₁ f hf hsmf := by
  apply CircleSobolev.toContinuousMap_injective (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
  rw [ContinuousLinearMap.map_smul_of_tower, toContinuousMap_sobolevOfSmoothPeriodic₁,
    toContinuousMap_sobolevOfSmoothPeriodic₁]
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H u => simp [Complex.real_smul]

theorem sobolevOfSmoothPeriodic₁_const_one :
    sobolevOfSmoothPeriodic₁ (fun _ ↦ 1)
        (show Function.Periodic (fun _ ↦ (1 : ℝ)) (2 * Real.pi) from fun _ ↦ rfl)
        contDiff_const = sobolevConstOne := by
  apply CircleSobolev.toContinuousMap_injective (2 * Real.pi) (by norm_num : (1 : ℝ) / 2 < 1)
  rw [toContinuousMap_sobolevOfSmoothPeriodic₁, sobolevConstOne,
    CircleSobolev.toContinuousMap_single]
  ext x
  induction x using QuotientAddGroup.induction_on with
  | H u => simp

/-! ### Fourier Conjugation, Real/Imaginary Splitting, and Pairing Identities -/

/-- Complex conjugation on $H^s(\mathbb{T}; \mathbb{C})$ reversing Fourier mode indices. -/
@[expose] noncomputable def sobolevConj {s : ℝ} :
    CircleSobolev s ℂ →L[ℝ] CircleSobolev s ℂ :=
  LinearMap.mkContinuous
    { toFun := fun a ↦ ⟨fun n ↦ starRingEnd ℂ (a.coeff (-n)), by
        exact CircleSobolev.memℓp_of_forall_le (a := CircleSobolev.reflect a) (t := s) (C := 1)
          (c := fun n ↦ starRingEnd ℂ (a.coeff (-n))) fun n ↦ by
            rw [one_mul, CircleSobolev.coeff_reflect, starRingEnd_apply, norm_star]⟩
      map_add' := fun _ _ ↦ CircleSobolev.ext (funext fun n ↦ by simp)
      map_smul' := fun _ _ ↦ CircleSobolev.ext (funext fun n ↦ by
        simp [CircleSobolev.coeff_real_smul, Complex.real_smul]) }
    1 fun a ↦ by
      calc ‖(⟨fun n ↦ starRingEnd ℂ (a.coeff (-n)), _⟩ : CircleSobolev s ℂ)‖
          ≤ 1 * ‖CircleSobolev.reflect a‖ :=
            CircleSobolev.norm_le_of_forall_le (t := s) fun n ↦ by
              rw [one_mul]
              refine le_of_eq ?_
              change CircleSobolev.weight s n * ‖starRingEnd ℂ (a.coeff (-n))‖ =
                CircleSobolev.weight s n * ‖(CircleSobolev.reflect a).coeff n‖
              rw [CircleSobolev.coeff_reflect, starRingEnd_apply, norm_star]
        _ = 1 * ‖a‖ := by rw [(CircleSobolev.reflect (s := s) (E := ℂ)).norm_map]

@[simp] theorem coeff_sobolevConj {s : ℝ} (a : CircleSobolev s ℂ) (n : ℤ) :
    (sobolevConj a).coeff n = starRingEnd ℂ (a.coeff (-n)) := rfl

@[simp] theorem sobolevConj_sobolevConj {s : ℝ} (a : CircleSobolev s ℂ) :
    sobolevConj (sobolevConj a) = a :=
  CircleSobolev.ext (funext fun n ↦ by simp)

theorem isRealValued_iff_sobolevConj {s : ℝ} (a : CircleSobolev s ℂ) :
    IsRealValued a ↔ sobolevConj a = a := by
  rw [isRealValued_iff]
  refine ⟨fun h ↦ CircleSobolev.ext (funext fun n ↦ by
      rw [coeff_sobolevConj, h n, starRingEnd_self_apply]),
    fun h n ↦ ?_⟩
  have hn := congrArg (fun x : CircleSobolev s ℂ ↦ x.coeff (-n)) h
  rw [coeff_sobolevConj, neg_neg] at hn
  rw [← hn]

/-- Real part $\frac{1}{2}(a + \overline{a})$ of $a \in H^s(\mathbb{T}; \mathbb{C})$. -/
@[expose] noncomputable def realPartSobolev {s : ℝ} (a : CircleSobolev s ℂ) :
    CircleSobolev s ℂ :=
  (1 / 2 : ℝ) • (a + sobolevConj a)

theorem realPartSobolev_def {s : ℝ} (a : CircleSobolev s ℂ) :
    realPartSobolev a = (1 / 2 : ℝ) • (a + sobolevConj a) := rfl

/-- Imaginary part $\frac{1}{2i}(a - \overline{a})$ of $a \in H^s(\mathbb{T}; \mathbb{C})$. -/
@[expose] noncomputable def imagPartSobolev {s : ℝ} (a : CircleSobolev s ℂ) :
    CircleSobolev s ℂ :=
  (-(Complex.I / 2)) • (a - sobolevConj a)

theorem imagPartSobolev_def {s : ℝ} (a : CircleSobolev s ℂ) :
    imagPartSobolev a = (-(Complex.I / 2)) • (a - sobolevConj a) := rfl

theorem realPartSobolev_add_I_smul_imagPartSobolev {s : ℝ} (a : CircleSobolev s ℂ) :
    realPartSobolev a + Complex.I • imagPartSobolev a = a := by
  dsimp only [realPartSobolev, imagPartSobolev]
  refine CircleSobolev.ext (funext fun n ↦ ?_)
  simp only [CircleSobolev.coeff_add, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
    CircleSobolev.coeff_real_smul, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Complex.real_smul, coeff_sobolevConj]
  push_cast
  calc ((1 : ℂ) / 2) * (a.coeff n + starRingEnd ℂ (a.coeff (-n))) +
        Complex.I * (-(Complex.I / 2) * (a.coeff n - starRingEnd ℂ (a.coeff (-n))))
      = ((1 : ℂ) / 2) * (a.coeff n + starRingEnd ℂ (a.coeff (-n))) -
          ((Complex.I * Complex.I) / 2) * (a.coeff n - starRingEnd ℂ (a.coeff (-n))) := by ring
    _ = a.coeff n := by rw [Complex.I_mul_I]; ring

theorem isRealValued_realPartSobolev {s : ℝ} (a : CircleSobolev s ℂ) :
    IsRealValued (realPartSobolev a) := by
  refine (isRealValued_iff _).mpr fun n ↦ ?_
  simp only [realPartSobolev, CircleSobolev.coeff_real_smul, CircleSobolev.coeff_add,
    Pi.smul_apply, Pi.add_apply, Complex.real_smul, coeff_sobolevConj, map_mul, Complex.conj_ofReal,
    map_add, starRingEnd_self_apply, neg_neg]
  ring

theorem isRealValued_imagPartSobolev {s : ℝ} (a : CircleSobolev s ℂ) :
    IsRealValued (imagPartSobolev a) := by
  refine (isRealValued_iff _).mpr fun n ↦ ?_
  simp only [imagPartSobolev, CircleSobolev.coeff_smul, CircleSobolev.coeff_sub,
    Pi.smul_apply, Pi.sub_apply, smul_eq_mul, coeff_sobolevConj, map_mul, map_neg, map_div₀,
    Complex.conj_I, map_ofNat, map_sub, starRingEnd_self_apply, neg_neg]
  ring

theorem summable_fourierPairing_zero (a : CircleSobolev 0 ℂ) (b : CircleSobolev (-0) ℂ) :
    Summable fun n : ℤ ↦ a.coeff n * starRingEnd ℂ (b.coeff n) := by
  refine Summable.of_norm_bounded
    (((CircleSobolev.hasSum_sq_weight_mul_norm_coeff a).summable.add
      (CircleSobolev.hasSum_sq_weight_mul_norm_coeff b).summable).mul_left (1 / 2)) fun n ↦ ?_
  rw [norm_mul, starRingEnd_apply, norm_star]
  have hw := CircleSobolev.weight_mul_weight_neg 0 n
  set x := CircleSobolev.weight 0 n * ‖a.coeff n‖
  set y := CircleSobolev.weight (-0) n * ‖b.coeff n‖
  have hxy : ‖a.coeff n‖ * ‖b.coeff n‖ = x * y := by
    calc ‖a.coeff n‖ * ‖b.coeff n‖ = 1 * (‖a.coeff n‖ * ‖b.coeff n‖) := by ring
      _ = x * y := by rw [← hw]; dsimp [x, y]; ring
  rw [hxy]; nlinarith [sq_nonneg (x - y)]

/-- The Fourier pairing of two real-valued $L^2(\mathbb{T})$ elements is real. -/
theorem fourierPairing_isRealValued {a : CircleSobolev 0 ℂ} {b : CircleSobolev (-0) ℂ}
    (ha : IsRealValued a) (hb : IsRealValued b) :
    (fourierPairing a b).im = 0 := by
  rw [← Complex.conj_eq_iff_im, starRingEnd_apply]
  change starRingEnd ℂ (fourierPairing a b) = fourierPairing a b
  rw [fourierPairing_def, map_mul, show starRingEnd ℂ (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) from by
    rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]]
  have hs := summable_fourierPairing_zero a b
  have hconj : starRingEnd ℂ (∑' n : ℤ, a.coeff n * starRingEnd ℂ (b.coeff n)) =
      ∑' n : ℤ, starRingEnd ℂ (a.coeff n * starRingEnd ℂ (b.coeff n)) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hs.hasSum).tsum_eq.symm
  rw [hconj, ← (Equiv.neg ℤ).tsum_eq]
  congr 1; refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, map_mul, starRingEnd_self_apply]
  rw [(isRealValued_iff a).mp ha n, (isRealValued_iff b).mp hb n, starRingEnd_self_apply]

/-- Conjugating the second argument of `fourierPairing` when the first is real-valued conjugates
the pairing. -/
theorem fourierPairing_sobolevConj_right {a : CircleSobolev 0 ℂ}
    (ha : IsRealValued a) (b : CircleSobolev 1 ℂ) :
    fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) (sobolevConj b)) =
      starRingEnd ℂ
        (fourierPairing a (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)) := by
  rw [fourierPairing_def, fourierPairing_def, map_mul,
    show starRingEnd ℂ (2 * Real.pi : ℂ) = (2 * Real.pi : ℂ) from by
      rw [show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl, Complex.conj_ofReal]]
  have hs := summable_fourierPairing_zero a
    (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b)
  have hconj : starRingEnd ℂ (∑' n : ℤ, a.coeff n * starRingEnd ℂ
      ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b).coeff n)) =
      ∑' n : ℤ, starRingEnd ℂ (a.coeff n * starRingEnd ℂ
        ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) b).coeff n)) :=
    (Complex.conjCLE.toContinuousLinearMap.hasSum hs.hasSum).tsum_eq.symm
  rw [hconj, ← (Equiv.neg ℤ).tsum_eq]
  congr 1; refine tsum_congr fun n ↦ ?_
  simp only [Equiv.neg_apply, CircleSobolev.coeff_inclusion, coeff_sobolevConj, map_mul,
    starRingEnd_self_apply]
  rw [(isRealValued_iff a).mp ha n, neg_neg]

theorem fourierPairing_csmul_left {s : ℝ} (z : ℂ)
    (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    fourierPairing (z • a) b = z * fourierPairing a b := by
  rw [fourierPairing_def, fourierPairing_def]
  have hfn : (fun n : ℤ ↦ (z • a).coeff n * starRingEnd ℂ (b.coeff n)) =
      fun n ↦ z * (a.coeff n * starRingEnd ℂ (b.coeff n)) := funext fun n ↦ by
    simp only [CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hfn, tsum_mul_left]; ring

theorem fourierPairing_csmul_right {s : ℝ} (z : ℂ)
    (a : CircleSobolev s ℂ) (b : CircleSobolev (-s) ℂ) :
    fourierPairing a (z • b) = starRingEnd ℂ z * fourierPairing a b := by
  rw [fourierPairing_def, fourierPairing_def]
  have hfn : (fun n : ℤ ↦ a.coeff n * starRingEnd ℂ ((z • b).coeff n)) =
      fun n ↦ starRingEnd ℂ z * (a.coeff n * starRingEnd ℂ (b.coeff n)) := funext fun n ↦ by
    simp only [CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul, map_mul]; ring
  rw [hfn, tsum_mul_left]; ring

/-- Skew-orthogonality $\mathrm{Re}\,\langle g, \Pi_0 \partial_u^{-1} \Pi_0 g\rangle = 0$ for
$g \in L^2(\mathbb{T})$. -/
theorem re_fourierPairing_self_invDerivZeroMean_l2 (g : CircleSobolev 0 ℂ) :
    (fourierPairing g (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
      (invDerivZeroMean g))).re = 0 := by
  rw [fourierPairing_def,
    show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, ← Complex.reCLM_apply,
    Complex.reCLM.map_tsum (summable_fourierPairing_zero g _)]
  have htsum0 : (∑' n : ℤ, Complex.reCLM (g.coeff n *
      starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
        (invDerivZeroMean g)).coeff n))) = 0 := by
    have hterm : ∀ n : ℤ, Complex.reCLM (g.coeff n *
        starRingEnd ℂ ((CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ (0 : ℝ) + 1)
          (invDerivZeroMean g)).coeff n)) = 0 := fun n ↦ by
      simp only [Complex.reCLM_apply, CircleSobolev.coeff_inclusion, coeff_invDerivZeroMean]
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · simp only [hn, ↓reduceIte, map_mul, map_inv₀, Complex.conj_I, map_intCast]
        have hnC : (n : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
        have hfac : (-Complex.I * (n : ℂ))⁻¹ = Complex.I * (n : ℂ)⁻¹ := by
          field_simp [hnC]; simp
        rw [show g.coeff n * ((-Complex.I * (n : ℂ))⁻¹ * starRingEnd ℂ (g.coeff n)) =
            Complex.I * (((n : ℝ)⁻¹ * Complex.normSq (g.coeff n) : ℝ) : ℂ) from by
          calc g.coeff n * ((-Complex.I * (n : ℂ))⁻¹ * starRingEnd ℂ (g.coeff n))
              = (-Complex.I * (n : ℂ))⁻¹ * (g.coeff n * starRingEnd ℂ (g.coeff n)) := by ring
            _ = (Complex.I * (n : ℂ)⁻¹) * (Complex.normSq (g.coeff n) : ℂ) := by
                rw [hfac, Complex.mul_conj]
            _ = Complex.I * (((n : ℝ)⁻¹ * Complex.normSq (g.coeff n) : ℝ) : ℂ) := by
                push_cast; ring, Complex.I_mul_re]
        simp
    simp_rw [hterm, tsum_zero]
  rw [htsum0, mul_zero]

/-! ### Constrained Sobolev Subspace $\mathcal{X}_c$ -/

/-- Constrained subspace $\mathcal{X}_c = \{u \in H^1_{\mathrm{per}}(\mathbb{T}) :
\langle 1, u \rangle = 0 \wedge \langle \eta'', u \rangle = 0\}$
(`constraints-linear`, eq. 338; `function-space`, eq. 642). -/
def SobolevConstrainedSpace {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : CircleSobolev 1 ℂ) : Prop :=
  u.coeff 0 = 0 ∧
    fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u) = 0

/-- Definitional unfolding of `SobolevConstrainedSpace`. -/
theorem sobolevConstrainedSpace_iff {c : ℝ} (hc : c ∈ Ioo 1 cStar) (u : CircleSobolev 1 ℂ) :
    SobolevConstrainedSpace hc u ↔
      u.coeff 0 = 0 ∧
        fourierPairing (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
          (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u) = 0 :=
  Iff.rfl

/-- On real-valued elements of $H^1_{\mathrm{per}}(\mathbb{T})$, `SobolevConstrainedSpace`
coincides with `ConstrainedSpace (smoothWave c) (realProfile u)`. -/
theorem sobolevConstrainedSpace_iff_realProfile {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u : CircleSobolev 1 ℂ} (hu : IsRealValued u) :
    SobolevConstrainedSpace hc u ↔ ConstrainedSpace (smoothWave c) (realProfile u) := by
  rw [sobolevConstrainedSpace_iff, constrainedSpace_iff]
  have h1_re : (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) sobolevConstOne)
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u)).re =
      l2InnerPer (fun _ ↦ 1) (realProfile u) := by
    rw [re_fourierPairing_eq_l2InnerPer isRealValued_sobolevConstOne hu,
      realProfile_sobolevConstOne]
  have h2_re : (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u)).re =
      l2InnerPer (deriv (deriv (smoothWave c))) (realProfile u) := by
    rw [re_fourierPairing_eq_l2InnerPer (isRealValued_sobolevEtaDeriv2 hc) hu,
      realProfile_sobolevEtaDeriv2]
  have h2_im : (fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u)).im = 0 :=
    fourierPairing_isRealValued (isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv2 hc))
      (isRealValued_inclusion _ hu)
  have hc0 : u.coeff 0 = 0 ↔ l2InnerPer (fun _ ↦ 1) (realProfile u) = 0 := by
    rw [← h1_re, fourierPairing_sobolevConstOne]
    have hpi : (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) := by push_cast; rfl
    rw [hpi, Complex.re_ofReal_mul, Complex.conj_re]
    constructor
    · intro h; simp [h]
    · intro h
      have hre0 : (u.coeff 0).re = 0 := (mul_eq_zero.mp h).resolve_left Real.two_pi_pos.ne'
      have him0 : (u.coeff 0).im = 0 := by
        have hself := (isRealValued_iff u).mp hu 0
        rw [neg_zero] at hself
        exact Complex.conj_eq_iff_im.mp hself.symm
      exact Complex.ext hre0 him0
  have hc2 : fourierPairing
      (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 1) (sobolevEtaDeriv2 hc))
      (CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) u) = 0 ↔
      l2InnerPer (deriv (deriv (smoothWave c))) (realProfile u) = 0 := by
    rw [← h2_re]
    refine ⟨fun h ↦ by simp [h], fun h ↦ Complex.ext h h2_im⟩
  exact and_congr hc0 hc2

theorem sobolevConstrainedSpace_add {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u v : CircleSobolev 1 ℂ} (hu : SobolevConstrainedSpace hc u)
    (hv : SobolevConstrainedSpace hc v) : SobolevConstrainedSpace hc (u + v) := by
  refine ⟨by simp [hu.1, hv.1], ?_⟩
  rw [map_add, fourierPairing_add_right, hu.2, hv.2, add_zero]

theorem sobolevConstrainedSpace_sub {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u v : CircleSobolev 1 ℂ} (hu : SobolevConstrainedSpace hc u)
    (hv : SobolevConstrainedSpace hc v) : SobolevConstrainedSpace hc (u - v) := by
  refine ⟨by simp [hu.1, hv.1], ?_⟩
  rw [map_sub, sub_eq_add_neg, fourierPairing_add_right,
    show -CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v =
      (-1 : ℂ) • CircleSobolev.inclusion (by norm_num : -(0 : ℝ) ≤ 1) v by
      rw [neg_one_smul],
    fourierPairing_csmul_right, hu.2, hv.2, mul_zero, add_zero]

theorem sobolevConstrainedSpace_csmul {c : ℝ} (hc : c ∈ Ioo 1 cStar) (z : ℂ)
    {u : CircleSobolev 1 ℂ} (hu : SobolevConstrainedSpace hc u) :
    SobolevConstrainedSpace hc (z • u) := by
  refine ⟨by simp [hu.1], ?_⟩
  rw [map_smul, fourierPairing_csmul_right, hu.2, mul_zero]

theorem sobolevConstrainedSpace_real_smul {c : ℝ} (hc : c ∈ Ioo 1 cStar) (r : ℝ)
    {u : CircleSobolev 1 ℂ} (hu : SobolevConstrainedSpace hc u) :
    SobolevConstrainedSpace hc (r • u) := by
  rw [← Complex.coe_smul]
  exact sobolevConstrainedSpace_csmul hc (r : ℂ) hu

theorem sobolevConstrainedSpace_sobolevConj {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u : CircleSobolev 1 ℂ} (hu : SobolevConstrainedSpace hc u) :
    SobolevConstrainedSpace hc (sobolevConj u) := by
  refine ⟨by simp [coeff_sobolevConj, hu.1], ?_⟩
  rw [fourierPairing_sobolevConj_right
      (isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv2 hc)),
    hu.2, map_zero]

theorem sobolevConstrainedSpace_realPart {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u : CircleSobolev 1 ℂ} (hu : SobolevConstrainedSpace hc u) :
    SobolevConstrainedSpace hc (realPartSobolev u) :=
  sobolevConstrainedSpace_real_smul hc _
    (sobolevConstrainedSpace_add hc hu (sobolevConstrainedSpace_sobolevConj hc hu))

theorem sobolevConstrainedSpace_imagPart {c : ℝ} (hc : c ∈ Ioo 1 cStar)
    {u : CircleSobolev 1 ℂ} (hu : SobolevConstrainedSpace hc u) :
    SobolevConstrainedSpace hc (imagPartSobolev u) :=
  sobolevConstrainedSpace_csmul hc _
    (sobolevConstrainedSpace_sub hc hu (sobolevConstrainedSpace_sobolevConj hc hu))

theorem sobolevConstrainedSpace_sobolevEtaDeriv {c : ℝ} (hc : c ∈ Ioo 1 cStar) :
    SobolevConstrainedSpace hc
      (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) (sobolevEtaDeriv hc)) := by
  rw [sobolevConstrainedSpace_iff_realProfile hc
    (isRealValued_inclusion _ (isRealValued_sobolevEtaDeriv hc)), realProfile_sobolevEtaDeriv]
  exact (deriv_smoothWave_props hc).2.2.2.2.2

end Papers.arxiv_2406_06722
