module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Katarzyna Sławińska, "Kink-kink solutions
   in BPS impurity models", arXiv:2406.18296 (v1), https://arxiv.org/abs/2406.18296. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.CrumDarboux
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.ODE.Sturm
import PaperLib.Analysis.ODE.Wronskian
import Mathlib.Analysis.Calculus.LHopital
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# 1D Sturm–Liouville Spectral Toolkit and Darboux Exclusion

Formalizes the 1D Schrödinger spectral toolkit on `ODE.schrodingerOp` for Sections 3.1–3.2 of
*Kink-kink solutions in BPS impurity models* (`arXiv:2406.18296v1`):
1. `IsSchrodingerEigenmode`, asymptotic decay of `η, η'`, and parity dichotomy.
2. Half-line Sturm comparison (`no_odd_eigenmode_lt_zero`,
   `no_odd_eigenmode_in_Ioo_of_one_zero_threshold`) and Darboux spectral exclusion
   (`eq_smul_of_darbouxPotential_gt`).

All results use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2406_18296

open Filter MeasureTheory Set
open scoped ContDiff Topology

/-! ### 1. Eigenmode Predicate, Decay at Infinity, and Parity Dichotomy -/

/-- A real `L²` eigenmode of `ODE.schrodingerOp V` with eigenvalue `lam`. -/
@[expose] def IsSchrodingerEigenmode (V η : ℝ → ℝ) (lam : ℝ) : Prop :=
  ContDiff ℝ 2 η ∧ MeasureTheory.MemLp η 2 MeasureTheory.volume ∧ (∃ x, η x ≠ 0) ∧
    ∀ x, ODE.schrodingerOp V η x = lam * η x

/-- Definitional unfolding of `IsSchrodingerEigenmode`. -/
theorem isSchrodingerEigenmode_def (V η : ℝ → ℝ) (lam : ℝ) :
    IsSchrodingerEigenmode V η lam = (ContDiff ℝ 2 η ∧
      MeasureTheory.MemLp η 2 MeasureTheory.volume ∧ (∃ x, η x ≠ 0) ∧
      ∀ x, ODE.schrodingerOp V η x = lam * η x) := rfl

/-- Characterization of `IsSchrodingerEigenmode`. -/
@[simp]
theorem isSchrodingerEigenmode_iff {V η : ℝ → ℝ} {lam : ℝ} :
    IsSchrodingerEigenmode V η lam ↔ ContDiff ℝ 2 η ∧
      MeasureTheory.MemLp η 2 MeasureTheory.volume ∧ (∃ x, η x ≠ 0) ∧
      ∀ x, ODE.schrodingerOp V η x = lam * η x := Iff.rfl

private lemma hasDerivAt_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt f (deriv f x) x := (hf.differentiable (by norm_num) x).hasDerivAt

private lemma contDiff_one_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    ContDiff ℝ 1 (deriv f) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) f by norm_num; exact hf)).2.2

private lemma hasDerivAt_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (x : ℝ) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x :=
  ((contDiff_one_deriv_of_two hf).differentiable (by norm_num) x).hasDerivAt

private lemma continuous_deriv_of_two {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) :
    Continuous (deriv f) := hf.continuous_deriv (by norm_num)

private lemma isSturmLiouvilleSolOn_of_schrodingerOp {V η : ℝ → ℝ} {lam : ℝ} {S : Set ℝ}
    (hη : ContDiff ℝ 2 η) (hsol : ∀ x ∈ S, ODE.schrodingerOp V η x = lam * η x) :
    ODE.IsSturmLiouvilleSolOn (fun _ ↦ 1) (fun t ↦ lam - V t) η (deriv η) S := by
  rw [ODE.isSturmLiouvilleSolOn_iff]; intro t ht
  have heq := hsol t ht; rw [ODE.schrodingerOp_apply] at heq
  exact ⟨zero_lt_one, by simpa using (hasDerivAt_of_two hη t).hasDerivWithinAt,
    (show deriv (deriv η) t = -((lam - V t) * η t) by linarith) ▸
      (hasDerivAt_deriv_of_two hη t).hasDerivWithinAt⟩

private lemma eq_zero_on_of_schrodingerOp {V η : ℝ → ℝ} {lam a b x₀ : ℝ} (hV : Continuous V)
    (hη : ContDiff ℝ 2 η) (hsol : ∀ t ∈ Icc a b, ODE.schrodingerOp V η t = lam * η t)
    (hx₀ : x₀ ∈ Icc a b) (h0 : η x₀ = 0) (h0' : deriv η x₀ = 0) : ∀ t ∈ Icc a b, η t = 0 :=
  fun t ht ↦ (ODE.eq_zero_on_Icc_of_isSturmLiouvilleSolOn continuousOn_const
    (continuous_const.sub hV).continuousOn (isSturmLiouvilleSolOn_of_schrodingerOp hη hsol)
    hx₀ h0 h0' t ht).1

private lemma eq_zero_of_schrodingerOp_eq {V η : ℝ → ℝ} {lam x₀ : ℝ} (hV : Continuous V)
    (hη : ContDiff ℝ 2 η) (hsol : ∀ x, ODE.schrodingerOp V η x = lam * η x)
    (h0 : η x₀ = 0) (h0' : deriv η x₀ = 0) : ∀ x, η x = 0 := fun x ↦
  eq_zero_on_of_schrodingerOp hV hη (fun t _ ↦ hsol t) ⟨min_le_right x x₀, le_max_right x x₀⟩
    h0 h0' x ⟨min_le_left x x₀, le_max_left x x₀⟩

private lemma sign_const_of_isPreconnected {f : ℝ → ℝ} {S : Set ℝ} {x₀ : ℝ}
    (hS : IsPreconnected S) (hx₀ : x₀ ∈ S) (hf : ContinuousOn f S)
    (hne : ∀ x ∈ S, f x ≠ 0) : (∀ x ∈ S, 0 < f x) ∨ (∀ x ∈ S, f x < 0) := by
  rcases lt_trichotomy (f x₀) 0 with hneg | hz | hpos
  · exact Or.inr fun x hx ↦ by_contra fun hge ↦
      (hS.intermediate_value hx₀ hx hf ⟨hneg.le, not_lt.mp hge⟩).elim fun c hc ↦ hne c hc.1 hc.2
  · exact absurd hz (hne x₀ hx₀)
  · exact Or.inl fun x hx ↦ by_contra fun hle ↦
      (hS.intermediate_value hx hx₀ hf ⟨not_lt.mp hle, hpos.le⟩).elim fun c hc ↦ hne c hc.1 hc.2

private lemma deriv_zero_ne_of_exists_ne {V ψ : ℝ → ℝ} {lam : ℝ} (hV : Continuous V)
    (hψ : ContDiff ℝ 2 ψ) (hψ0 : ψ 0 = 0)
    (hsol : ∀ x ≥ 0, ODE.schrodingerOp V ψ x = lam * ψ x)
    (hne : ∃ x₀ ≥ 0, ψ x₀ ≠ 0) : deriv ψ 0 ≠ 0 := by
  obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
  exact fun hd0 ↦ hx₀_ne (eq_zero_on_of_schrodingerOp hV hψ (fun t ht ↦ hsol t ht.1)
    (left_mem_Icc.mpr hx₀) hψ0 hd0 x₀ (right_mem_Icc.mpr hx₀))

/-- Any `L²` eigenmode `η` of `ODE.schrodingerOp V` with bounded potential `V` has
square-integrable derivative `deriv η ∈ L²(ℝ)`, and both `η` and `deriv η` vanish at `±∞`. -/
theorem tendsto_zero_and_deriv_of_isSchrodingerEigenmode {V η : ℝ → ℝ} {lam : ℝ}
    (hV_bdd : ∃ M, ∀ x, |V x| ≤ M) (hη : IsSchrodingerEigenmode V η lam) :
    MeasureTheory.MemLp (deriv η) 2 MeasureTheory.volume ∧
      Tendsto η atTop (𝓝 0) ∧ Tendsto η atBot (𝓝 0) ∧
      Tendsto (deriv η) atTop (𝓝 0) ∧ Tendsto (deriv η) atBot (𝓝 0) := by
  obtain ⟨hcd, hL2, _, hsol⟩ := hη; obtain ⟨M, hM⟩ := hV_bdd
  let K := max 0 M + |lam|; have hK_nn : 0 ≤ K := add_nonneg (le_max_left 0 M) (abs_nonneg lam)
  have hbd : ∀ s, |deriv (deriv η) s| ≤ K * |η s| := fun s ↦ by
    have hs := hsol s; rw [ODE.schrodingerOp_apply] at hs
    rw [show deriv (deriv η) s = (V s - lam) * η s by linarith, abs_mul]
    exact mul_le_mul_of_nonneg_right
      ((abs_sub _ _).trans (add_le_add ((hM s).trans (le_max_right 0 M)) le_rfl)) (abs_nonneg _)
  have hint_sq := hL2.integrable_sq; have hη_c := hcd.continuous
  have hη'_c := continuous_deriv_of_two hcd
  have hη''_c := (contDiff_one_deriv_of_two hcd).continuous_deriv (by norm_num)
  have hL2' : MemLp (deriv η) 2 volume := by
    rw [memLp_two_iff_integrable_sq hη'_c.aestronglyMeasurable]
    refine integrable_of_intervalIntegral_norm_bounded ((16 / 9 : ℝ) * (1 + K) * ∫ x : ℝ, η x ^ 2)
      (fun R ↦ (hη'_c.pow 2).continuousOn.integrableOn_Icc.mono_set Ioc_subset_Icc_self)
      tendsto_neg_atTop_atBot tendsto_id ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    let A := 2 * R; have hA : 2 ≤ A := by dsimp [A]; linarith
    let φ : ℝ → ℝ := fun x ↦ (1 - (x / A) ^ 2) ^ 2
    let φ' : ℝ → ℝ := fun x ↦ -(4 / A ^ 2) * x * (1 - (x / A) ^ 2)
    let φ'' : ℝ → ℝ := fun x ↦ (4 / A ^ 2) * (3 * (x / A) ^ 2 - 1)
    let ψ : ℝ → ℝ := fun x ↦ φ x * η x * deriv η x - (1 / 2) * φ' x * η x ^ 2
    have hφ_c : Continuous φ := (continuous_const.sub ((continuous_id.div_const A).pow 2)).pow 2
    have hφ''_c : Continuous φ'' := continuous_const.mul
      ((continuous_const.mul ((continuous_id.div_const A).pow 2)).sub continuous_const)
    have hφ : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦
      (((hasDerivAt_const x (1 : ℝ)).sub (((hasDerivAt_id x).div_const A).pow 2)).pow 2
        ).congr_deriv (by dsimp [φ']; field_simp [show A ≠ 0 by linarith]; ring)
    have hφ' : ∀ x, HasDerivAt φ' (φ'' x) x := fun x ↦
      (((hasDerivAt_id x).const_mul (-(4 / A ^ 2))).mul ((hasDerivAt_const x (1 : ℝ)).sub
        (((hasDerivAt_id x).div_const A).pow 2))).congr_deriv
        (by dsimp [φ'']; field_simp [show A ≠ 0 by linarith]; ring)
    have hψ : ∀ x, HasDerivAt ψ
        (φ x * deriv η x ^ 2 + φ x * η x * deriv (deriv η) x - (1 / 2) * φ'' x * η x ^ 2) x :=
      fun x ↦ ((((hφ x).mul (hasDerivAt_of_two hcd x)).mul (hasDerivAt_deriv_of_two hcd x)).sub
        (((hφ' x).const_mul (1 / 2)).mul ((hasDerivAt_of_two hcd x).pow 2))).congr_deriv
        (by dsimp only [Pi.mul_apply, Pi.pow_apply]; ring)
    let g₁ : ℝ → ℝ := fun x ↦ φ x * deriv η x ^ 2
    let g₂ : ℝ → ℝ := fun x ↦ (1 / 2) * φ'' x * η x ^ 2 - φ x * η x * deriv (deriv η) x
    have hg₁ : ∀ a b, IntervalIntegrable g₁ volume a b :=
      fun a b ↦ (hφ_c.mul (hη'_c.pow 2)).intervalIntegrable a b
    have hg₂ : ∀ a b, IntervalIntegrable g₂ volume a b := fun a b ↦
      (((continuous_const.mul hφ''_c).mul (hη_c.pow 2)).sub
        ((hφ_c.mul hη_c).mul hη''_c)).intervalIntegrable a b
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := -A) (b := A)
      (fun x _ ↦ (hψ x).congr_deriv (by dsimp [g₁, g₂]; ring)) ((hg₁ (-A) A).sub (hg₂ (-A) A))
    rw [show ψ A = 0 by simp [ψ, φ, φ', div_self (by linarith : A ≠ 0)],
      show ψ (-A) = 0 by simp [ψ, φ, φ', neg_div, div_self (by linarith : A ≠ 0)], sub_zero,
      intervalIntegral.integral_sub (hg₁ (-A) A) (hg₂ (-A) A)] at hftc
    have hlhs : (9 / 16 : ℝ) * ∫ x in (-R)..R, deriv η x ^ 2 ≤ ∫ x in (-A)..A, g₁ x := by
      have hsub : (9 / 16 : ℝ) * ∫ x in (-R)..R, deriv η x ^ 2 ≤ ∫ x in (-R)..R, g₁ x := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_mono_on (by linarith) (((hη'_c.pow 2).const_mul _
          ).intervalIntegrable _ _) (hg₁ (-R) R) fun x hx ↦ ?_
        have : (x / A) ^ 2 ≤ 1 / 4 := by
          rw [div_pow, div_le_iff₀ (by positivity)]; dsimp [A]; nlinarith [hx.1, hx.2]
        exact mul_le_mul_of_nonneg_right (by dsimp [φ]; nlinarith) (sq_nonneg _)
      have hg_nn : ∀ a b, a ≤ b → 0 ≤ ∫ x in a..b, g₁ x := fun a b hab ↦
        intervalIntegral.integral_nonneg hab fun _ _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hg₁ (-A) (-R)) (hg₁ (-R) A),
        ← intervalIntegral.integral_add_adjacent_intervals (hg₁ (-R) R) (hg₁ R A)]
      linarith [hg_nn (-A) (-R) (by dsimp [A]; linarith), hg_nn R A (by dsimp [A]; linarith)]
    have hrhs : ∫ x in (-A)..A, g₂ x ≤ (1 + K) * ∫ x : ℝ, η x ^ 2 := by
      refine (intervalIntegral.integral_mono_on (by linarith) (hg₂ (-A) A)
        (((hη_c.pow 2).const_mul (1 + K)).intervalIntegrable (-A) A) fun x hx ↦ ?_).trans ?_
      · have hxa : (x / A) ^ 2 ≤ 1 := by
          rw [div_pow, div_le_one (by positivity)]; nlinarith [hx.1, hx.2]
        have hφ1 : φ x ≤ 1 := by dsimp [φ]; nlinarith [sq_nonneg (x / A)]
        have h4 : 4 / A ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr (by nlinarith)
        have hφ''2 : φ'' x ≤ 2 := by
          dsimp [φ'']; nlinarith [sq_nonneg (x / A), show (0 : ℝ) ≤ 4 / A ^ 2 by positivity]
        have h1 : |φ x * η x * deriv (deriv η) x| ≤ K * η x ^ 2 := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg _)]
          calc φ x * |η x| * |deriv (deriv η) x|
              ≤ 1 * |η x| * (K * |η x|) := mul_le_mul
                (mul_le_mul_of_nonneg_right hφ1 (abs_nonneg _)) (hbd x) (abs_nonneg _)
                (by positivity)
            _ = K * η x ^ 2 := by rw [one_mul, mul_left_comm, ← sq_abs]; ring
        dsimp [g₂]; nlinarith [(abs_le.mp h1).1, sq_nonneg (η x)]
      · rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le (by linarith)]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral hint_sq
          (Eventually.of_forall fun _ ↦ sq_nonneg _)) (by linarith)
    have hnorm : ∫ x in (-R)..R, ‖deriv η x ^ 2‖ = ∫ x in (-R)..R, deriv η x ^ 2 :=
      intervalIntegral.integral_congr fun x _ ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    change ∫ x in (-R)..R, ‖deriv η x ^ 2‖ ≤ _; rw [hnorm]; linarith
  have hint_sq' := hL2'.integrable_sq
  have hvan : ∀ {g g' : ℝ → ℝ}, Integrable (fun x ↦ g x ^ 2) → (∀ x, HasDerivAt g (g' x) x) →
      Integrable (fun x ↦ 2 * g x * g' x) → Tendsto g atTop (𝓝 0) ∧ Tendsto g atBot (𝓝 0) :=
    fun {g g'} hint2 hgd hint' ↦
      have hd : ∀ x, HasDerivAt (fun t ↦ g t ^ 2) (2 * g x * g' x) x :=
        fun x ↦ ((hgd x).pow 2).congr_deriv (by ring)
      ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
            (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _ ↦ hd x)
              hint'.integrableOn hint2.integrableOn).sqrt),
        tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using
            (tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun x _ ↦ hd x)
              hint'.integrableOn hint2.integrableOn).sqrt)⟩
  have hlim_η := hvan hint_sq (hasDerivAt_of_two hcd)
    ((hint_sq.add hint_sq').mono' ((continuous_const.mul hη_c).mul hη'_c).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]; dsimp only [Pi.add_apply]
        nlinarith [sq_nonneg (|η x| - |deriv η x|), sq_abs (η x), sq_abs (deriv η x)]))
  have hlim_η' := hvan hint_sq' (hasDerivAt_deriv_of_two hcd)
    (((hint_sq.add hint_sq').const_mul K).mono'
      ((continuous_const.mul hη'_c).mul hη''_c).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos zero_lt_two]
        have h1 := mul_le_mul_of_nonneg_left (hbd x)
          (show (0 : ℝ) ≤ 2 * |deriv η x| by positivity)
        nlinarith [mul_nonneg hK_nn (sq_nonneg (|deriv η x| - |η x|)),
          sq_abs (η x), sq_abs (deriv η x)]))
  exact ⟨hL2', hlim_η.1, hlim_η.2, hlim_η'.1, hlim_η'.2⟩

/-- **Parity dichotomy**: every `L²` eigenmode of `ODE.schrodingerOp V` for a continuous, bounded,
even potential `V` is either strictly even (`η 0 ≠ 0`) or strictly odd (`η 0 = 0`). -/
theorem even_or_odd_of_isSchrodingerEigenmode {V η : ℝ → ℝ} {lam : ℝ}
    (hV_cont : Continuous V) (hV_bdd : ∃ M, ∀ x, |V x| ≤ M) (hV_even : ∀ x, V (-x) = V x)
    (hη : IsSchrodingerEigenmode V η lam) :
    ((∀ x, η (-x) = η x) ∧ η 0 ≠ 0) ∨ ((∀ x, η (-x) = -η x) ∧ η 0 = 0) := by
  obtain ⟨_, hη_top, hη_bot, hη'_top, hη'_bot⟩ :=
    tendsto_zero_and_deriv_of_isSchrodingerEigenmode hV_bdd hη
  obtain ⟨hcd, _, ⟨x₀, hx₀⟩, hsol⟩ := hη
  let η_rev : ℝ → ℝ := fun x ↦ η (-x); have hrev_cd : ContDiff ℝ 2 η_rev := hcd.comp contDiff_neg
  have hrev_d1 : ∀ x, deriv η_rev x = -deriv η (-x) := fun x ↦ by
    simpa only [Function.comp_def, mul_neg, mul_one] using
      ((hasDerivAt_of_two hcd (-x)).comp x (hasDerivAt_neg x)).deriv
  have hrev_d2 : ∀ x, deriv (deriv η_rev) x = deriv (deriv η) (-x) := fun x ↦ by
    rw [show deriv η_rev = -fun t ↦ deriv η (-t) from funext hrev_d1]
    simpa only [Function.comp_def, mul_neg, mul_one, neg_neg] using
      (((hasDerivAt_deriv_of_two hcd (-x)).comp x (hasDerivAt_neg x)).neg).deriv
  have hrev_sol : ∀ x, ODE.schrodingerOp V η_rev x = lam * η_rev x := fun x ↦ by
    rw [ODE.schrodingerOp_apply, hrev_d2 x, ← hV_even x]
    simpa only [ODE.schrodingerOp_apply, η_rev] using hsol (-x)
  have hW_const : ∀ t, TauCeti.scalarWronskian η (deriv η) η_rev (deriv η_rev) t =
      TauCeti.scalarWronskian η (deriv η) η_rev (deriv η_rev) 0 := fun t ↦
    TauCeti.scalarWronskian_eq_of_hasDerivAt (q := fun s ↦ V s - lam)
      (hasDerivAt_of_two hrev_cd) (fun s ↦ by
        have hs := hrev_sol s; rw [ODE.schrodingerOp_apply] at hs
        exact (show deriv (deriv η_rev) s = (V s - lam) * η_rev s by linarith) ▸
          hasDerivAt_deriv_of_two hrev_cd s)
      (hasDerivAt_of_two hcd) (fun s ↦ by
        have hs := hsol s; rw [ODE.schrodingerOp_apply] at hs
        exact (show deriv (deriv η) s = (V s - lam) * η s by linarith) ▸
          hasDerivAt_deriv_of_two hcd s) t 0
  have hW_lim : Tendsto (fun t ↦ TauCeti.scalarWronskian η (deriv η) η_rev (deriv η_rev) t)
      atTop (𝓝 0) := by
    simp_rw [TauCeti.scalarWronskian_apply, hrev_d1]
    simpa only [Function.comp_def, η_rev, mul_zero, sub_zero, neg_zero] using
      (hη_top.mul (hη'_bot.comp tendsto_neg_atTop_atBot).neg).sub
        (hη'_top.mul (hη_bot.comp tendsto_neg_atTop_atBot))
  have hW0 : TauCeti.scalarWronskian η (deriv η) η_rev (deriv η_rev) 0 = 0 :=
    tendsto_nhds_unique (tendsto_const_nhds.congr fun t ↦ (hW_const t).symm) hW_lim
  simp only [TauCeti.scalarWronskian_apply, hrev_d1, η_rev, neg_zero] at hW0
  have hlin : ∀ c : ℝ, (η_rev 0 + c * η 0 = 0) → (c * deriv η 0 - deriv η 0 = 0) →
      ∀ x, η_rev x + c * η x = 0 := fun c hc0 hdc0 x ↦ by
    refine eq_zero_of_schrodingerOp_eq hV_cont (hrev_cd.add (contDiff_const.mul hcd))
      (fun t ↦ by
        rw [ODE.schrodingerOp_add hrev_cd.contDiffAt (contDiffAt_const.mul hcd.contDiffAt),
          ODE.schrodingerOp_smul, hrev_sol t, hsol t]; ring)
      hc0 (by
        have h := ((hasDerivAt_of_two hrev_cd 0).add
          ((hasDerivAt_of_two hcd 0).const_mul c)).deriv
        change deriv (fun t ↦ η_rev t + c * η t) 0 = deriv η_rev 0 + c * deriv η 0 at h
        rw [h, hrev_d1 0, neg_zero]; linarith) x
  rcases mul_eq_zero.mp (show η 0 * deriv η 0 = 0 by linarith) with h0 | hd0
  · exact Or.inr ⟨fun x ↦ by linarith [hlin 1 (by simp [η_rev, h0]) (by ring) x], h0⟩
  · exact Or.inl ⟨fun x ↦ by linarith [hlin (-1) (by simp [η_rev]) (by rw [hd0]; ring) x],
      fun h0 ↦ hx₀ (eq_zero_of_schrodingerOp_eq hV_cont hcd hsol h0 hd0 x₀)⟩

/-! ### 2. Half-Line Sturm Comparison and Darboux Spectral Exclusion -/

private lemma wronskian_schrodinger_hasDerivAt {V f g : ℝ → ℝ} {E₁ E₂ x : ℝ}
    (hf : ContDiff ℝ 2 f) (hg : ContDiff ℝ 2 g)
    (hsol₁ : ODE.schrodingerOp V f x = E₁ * f x) (hsol₂ : ODE.schrodingerOp V g x = E₂ * g x) :
    HasDerivAt (fun t ↦ f t * deriv g t - deriv f t * g t) ((E₁ - E₂) * f x * g x) x := by
  rw [ODE.schrodingerOp_apply] at hsol₁ hsol₂
  refine (((hasDerivAt_of_two hf x).mul (hasDerivAt_deriv_of_two hg x)).sub
    ((hasDerivAt_deriv_of_two hf x).mul (hasDerivAt_of_two hg x))).congr_deriv ?_
  have hf'' : deriv (deriv f) x = (V x - E₁) * f x := by linarith
  have hg'' : deriv (deriv g) x = (V x - E₂) * g x := by linarith
  rw [hf'', hg'']; ring

private lemma nontrivial_on_Icc_of_deriv_zero_ne {ψ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hψ : ContDiff ℝ 2 ψ) (hdψa : deriv ψ a ≠ 0) : ∃ t ∈ Icc a b, ψ t ≠ 0 := by
  by_contra hall; push Not at hall
  have hd : HasDerivWithinAt ψ (deriv ψ a) (Ici a) a := (hasDerivAt_of_two hψ a).hasDerivWithinAt
  have hd0 : HasDerivWithinAt ψ 0 (Ici a) a :=
    ((hasDerivWithinAt_const a (Icc a b) (0 : ℝ)).congr_of_mem (fun t ht ↦ hall t ht)
      (left_mem_Icc.mpr hab.le)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hab)
  exact hdψa ((hd.derivWithin (uniqueDiffWithinAt_Ici a)).symm.trans
    (hd0.derivWithin (uniqueDiffWithinAt_Ici a)))

private lemma exists_zero_of_schrodinger_lt {V u v : ℝ → ℝ} {E₁ E₂ a b : ℝ}
    (hV : Continuous V) (hab : a < b) (hE : E₁ < E₂)
    (hu_cd : ContDiff ℝ 2 u) (hu_sol : ∀ t ∈ Icc a b, ODE.schrodingerOp V u t = E₁ * u t)
    (hv_cd : ContDiff ℝ 2 v) (hv_sol : ∀ t ∈ Icc a b, ODE.schrodingerOp V v t = E₂ * v t)
    (hua : u a = 0) (hub : u b = 0) (hdu : deriv u a ≠ 0) : ∃ t ∈ Ioo a b, v t = 0 := by
  obtain ⟨t₁, ht₁, hut₁⟩ := nontrivial_on_Icc_of_deriv_zero_ne hab hu_cd hdu
  exact ODE.exists_mem_Ioo_eq_zero_of_lt_q hab continuousOn_const
    (continuous_const.sub hV).continuousOn continuousOn_const
    (continuous_const.sub hV).continuousOn (fun _ _ ↦ le_rfl)
    (fun _ _ ↦ by simp only [Pi.sub_apply]; linarith)
    (isSturmLiouvilleSolOn_of_schrodingerOp hu_cd hu_sol)
    (isSturmLiouvilleSolOn_of_schrodingerOp hv_cd hv_sol)
    hua hub ⟨t₁, ht₁, by simp only [Pi.sub_apply]; linarith, hut₁⟩

private lemma contradiction_of_monotone_wronskian {W W' : ℝ → ℝ} {a : ℝ}
    (hW_cont : ContinuousOn W (Ici a)) (hW_deriv : ∀ x ≥ a, HasDerivAt W (W' x) x)
    (hsign : (0 ≤ W a ∧ ∀ x > a, 0 < W' x) ∨ (W a ≤ 0 ∧ ∀ x > a, W' x < 0))
    (hW_lim : Tendsto W atTop (𝓝 0)) : False := by
  have hpos : ∀ U U' : ℝ → ℝ, ContinuousOn U (Ici a) → (∀ x ≥ a, HasDerivAt U (U' x) x) →
      0 ≤ U a → (∀ x > a, 0 < U' x) → Tendsto U atTop (𝓝 0) → False :=
    fun U U' hUc hUd hUa hU'pos hUlim ↦ by
      have hU_sm : StrictMonoOn U (Ici a) := strictMonoOn_of_deriv_pos (convex_Ici a) hUc
        fun x hx ↦ by rw [interior_Ici] at hx; rw [(hUd x hx.le).deriv]; exact hU'pos x hx
      have hle : U (a + 1) ≤ 0 := ge_of_tendsto hUlim (eventually_atTop.mpr ⟨a + 1, fun x hx ↦
        hU_sm.monotoneOn (by simp) (by simp only [mem_Ici]; linarith) hx⟩)
      have hlt : U a < U (a + 1) := hU_sm (by simp) (by simp) (by linarith)
      linarith
  rcases hsign with ⟨hWa, hW'pos⟩ | ⟨hWa, hW'neg⟩
  · exact hpos W W' hW_cont hW_deriv hWa hW'pos hW_lim
  · exact hpos (fun x ↦ -W x) (fun x ↦ -W' x) hW_cont.neg (fun x hx ↦ (hW_deriv x hx).neg)
      (by simp [hWa]) (fun x hx ↦ by simp [hW'neg x hx])
      (by simpa only [neg_zero] using hW_lim.neg)

private lemma contradiction_of_no_pos_zero_below_zeroMode {V η₀ ψ : ℝ → ℝ} {lam : ℝ}
    (hη₀_cd : ContDiff ℝ 2 η₀) (hη₀_zero : η₀ 0 = 0) (hη₀_ne : ∀ x > 0, η₀ x ≠ 0)
    (hη₀_lim : Tendsto η₀ atTop (𝓝 0)) (hη₀'_lim : Tendsto (deriv η₀) atTop (𝓝 0))
    (hη₀_sol : ∀ x ≥ 0, ODE.schrodingerOp V η₀ x = 0)
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_zero : ψ 0 = 0)
    (hψ_lim : Tendsto ψ atTop (𝓝 0)) (hψ'_lim : Tendsto (deriv ψ) atTop (𝓝 0))
    (hψ_sol : ∀ x ≥ 0, ODE.schrodingerOp V ψ x = lam * ψ x)
    (hlam_ne : lam ≠ 0) (hno : ∀ x > 0, ψ x ≠ 0) : False := by
  let W : ℝ → ℝ := fun t ↦ η₀ t * deriv ψ t - deriv η₀ t * ψ t
  let W' : ℝ → ℝ := fun t ↦ (-lam) * η₀ t * ψ t
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    simpa only [W, mul_zero, sub_zero] using (hη₀_lim.mul hψ'_lim).sub (hη₀'_lim.mul hψ_lim)
  have hW_cont : Continuous W :=
    (continuous_mul.comp (hη₀_cd.continuous.prodMk (continuous_deriv_of_two hψ_cd))).sub
      (continuous_mul.comp ((continuous_deriv_of_two hη₀_cd).prodMk hψ_cd.continuous))
  have hW0 : W 0 = 0 := by simp [W, hη₀_zero, hψ_zero]
  have hsign : (0 ≤ W 0 ∧ ∀ x > 0, 0 < W' x) ∨ (W 0 ≤ 0 ∧ ∀ x > 0, W' x < 0) := by
    rcases sign_const_of_isPreconnected isPreconnected_Ioi (by simp : (1 : ℝ) ∈ Ioi 0)
      ((continuous_const.mul hη₀_cd.continuous).mul hψ_cd.continuous).continuousOn
      (fun x hx ↦ mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hlam_ne) (hη₀_ne x hx)) (hno x hx))
      with hp | hn
    · exact Or.inl ⟨hW0.ge, hp⟩
    · exact Or.inr ⟨hW0.le, hn⟩
  exact contradiction_of_monotone_wronskian hW_cont.continuousOn (fun x hx ↦ by
    simpa only [W', zero_sub] using wronskian_schrodinger_hasDerivAt hη₀_cd hψ_cd
      ((hη₀_sol x hx).trans (zero_mul _).symm) (hψ_sol x hx)) hsign hW_lim

/-- **Half-line Sturm comparison below the zero mode**: if `η₀` solves `H η₀ = 0` on `[0, ∞)`
with `η₀ 0 = 0`, `η₀ ≠ 0` on `(0, ∞)`, and `η₀, η₀' → 0` at `+∞`, then there are no nontrivial
decaying solutions `ψ` with `ψ 0 = 0` and eigenvalue `lam < 0`. -/
theorem no_odd_eigenmode_lt_zero {V η₀ ψ : ℝ → ℝ} {lam : ℝ}
    (hV : Continuous V) (hη₀_cd : ContDiff ℝ 2 η₀) (hη₀_zero : η₀ 0 = 0)
    (hη₀_ne : ∀ x > 0, η₀ x ≠ 0) (hη₀_lim : Tendsto η₀ atTop (𝓝 0))
    (hη₀'_lim : Tendsto (deriv η₀) atTop (𝓝 0))
    (hη₀_sol : ∀ x ≥ 0, ODE.schrodingerOp V η₀ x = 0)
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_zero : ψ 0 = 0) (hψ_lim : Tendsto ψ atTop (𝓝 0))
    (hψ'_lim : Tendsto (deriv ψ) atTop (𝓝 0))
    (hψ_sol : ∀ x ≥ 0, ODE.schrodingerOp V ψ x = lam * ψ x) (hlam : lam < 0) :
    ∀ x ≥ 0, ψ x = 0 := by
  by_contra hne; push Not at hne
  have hψ'_zero := deriv_zero_ne_of_exists_ne hV hψ_cd hψ_zero hψ_sol hne
  by_cases hzero : ∃ z > 0, ψ z = 0
  · obtain ⟨z, hz_pos, hψz⟩ := hzero
    obtain ⟨t, ht, hη₀t⟩ := exists_zero_of_schrodinger_lt hV hz_pos hlam hψ_cd
      (fun t ht ↦ hψ_sol t ht.1) hη₀_cd (fun t ht ↦ (hη₀_sol t ht.1).trans (zero_mul _).symm)
      hψ_zero hψz hψ'_zero
    exact hη₀_ne t ht.1 hη₀t
  · push Not at hzero
    exact contradiction_of_no_pos_zero_below_zeroMode hη₀_cd hη₀_zero hη₀_ne hη₀_lim hη₀'_lim
      hη₀_sol hψ_cd hψ_zero hψ_lim hψ'_lim hψ_sol hlam.ne hzero

private lemma no_odd_eigenmode_in_Ioo_aux {V y ψ : ℝ → ℝ} {lam Λ x₁ z₁ C : ℝ}
    (hV : Continuous V) (hy_cd : ContDiff ℝ 2 y)
    (hy_sol : ∀ x ≥ 0, ODE.schrodingerOp V y x = Λ * y x)
    (hx₁ : 0 < x₁) (hx₁_lt : x₁ < z₁) (hy_pos : ∀ x > x₁, 0 < y x)
    (hy_bdd : ∀ x ≥ x₁, |y x| ≤ C ∧ |deriv y x| ≤ C) (hlam_lt : lam < Λ)
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_lim : Tendsto ψ atTop (𝓝 0))
    (hψ'_lim : Tendsto (deriv ψ) atTop (𝓝 0))
    (hψ_sol : ∀ x ≥ 0, ODE.schrodingerOp V ψ x = lam * ψ x) (hψz₁ : ψ z₁ = 0)
    (hdψz₁ : deriv ψ z₁ ≠ 0) (hψ_pos_left : ∀ z ∈ Ioo 0 z₁, 0 < ψ z) : False := by
  have hz₁_pos : 0 < z₁ := hx₁.trans hx₁_lt
  have hψ_no_right : ∀ z > z₁, ψ z ≠ 0 := fun z hz hψz ↦ by
    obtain ⟨t, ht, hyt⟩ := exists_zero_of_schrodinger_lt hV hz hlam_lt hψ_cd
      (fun t ht ↦ hψ_sol t (hz₁_pos.le.trans ht.1)) hy_cd
      (fun t ht ↦ hy_sol t (hz₁_pos.le.trans ht.1)) hψz₁ hψz hdψz₁
    exact (hy_pos t (hx₁_lt.trans ht.1)).ne' hyt
  have hdψ_neg : deriv ψ z₁ < 0 := lt_of_le_of_ne (le_of_tendsto
    (hasDerivAt_of_two hψ_cd z₁).tendsto_slope_zero_left (by
      filter_upwards [Ioo_mem_nhdsLT (neg_lt_zero.mpr hz₁_pos)] with h hh
      rw [smul_eq_mul, inv_mul_eq_div, hψz₁, sub_zero]
      exact div_nonpos_of_nonneg_of_nonpos
        (hψ_pos_left (z₁ + h) ⟨by linarith [hh.1], by linarith [hh.2]⟩).le hh.2.le)) hdψz₁
  have hψ_neg_right : ∀ z > z₁, ψ z < 0 := by
    rcases sign_const_of_isPreconnected isPreconnected_Ioi (by simp : z₁ + 1 ∈ Ioi z₁)
      hψ_cd.continuous.continuousOn hψ_no_right with hp | hn
    · have hnn : 0 ≤ deriv ψ z₁ := ge_of_tendsto
        (hasDerivAt_of_two hψ_cd z₁).tendsto_slope_zero_right (by
          filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh
          rw [smul_eq_mul, inv_mul_eq_div, hψz₁, sub_zero]
          exact div_nonneg (hp (z₁ + h) (mem_Ioi.mpr (by linarith [mem_Ioi.mp hh]))).le
            (mem_Ioi.mp hh).le)
      linarith
    · exact hn
  let W : ℝ → ℝ := fun t ↦ y t * deriv ψ t - deriv y t * ψ t
  have hW_lim : Tendsto W atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
      tendsto_const_nhds (by simpa only [abs_zero, mul_zero, add_zero] using
        ((hψ'_lim.abs.const_mul (max 0 C)).add (hψ_lim.abs.const_mul (max 0 C))))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_)
    filter_upwards [eventually_ge_atTop x₁] with t ht
    rw [Real.norm_eq_abs]; have hyb := hy_bdd t ht
    calc |W t| ≤ |y t| * |deriv ψ t| + |deriv y t| * |ψ t| := by
          simpa only [W, abs_mul] using abs_sub (y t * deriv ψ t) (deriv y t * ψ t)
      _ ≤ max 0 C * |deriv ψ t| + max 0 C * |ψ t| := by
          gcongr <;> [exact hyb.1.trans (le_max_right 0 C); exact hyb.2.trans (le_max_right 0 C)]
  have hW_cont : Continuous W :=
    (continuous_mul.comp (hy_cd.continuous.prodMk (continuous_deriv_of_two hψ_cd))).sub
      (continuous_mul.comp ((continuous_deriv_of_two hy_cd).prodMk hψ_cd.continuous))
  have hW0 : W z₁ ≤ 0 := by
    dsimp [W]; rw [hψz₁, mul_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos (hy_pos z₁ hx₁_lt).le hdψ_neg.le
  exact contradiction_of_monotone_wronskian hW_cont.continuousOn
    (fun x hx ↦ wronskian_schrodinger_hasDerivAt hy_cd hψ_cd
      (hy_sol x (hz₁_pos.le.trans hx)) (hψ_sol x (hz₁_pos.le.trans hx)))
    (Or.inr ⟨hW0, fun x hx ↦ mul_neg_of_pos_of_neg (mul_pos (by linarith) (hy_pos x
      (hx₁_lt.trans hx))) (hψ_neg_right x hx)⟩) hW_lim

/-- **Half-line Sturm comparison up to a one-node threshold mode**: if `η₀` solves `H η₀ = 0`
without positive zeros and `y` solves `H y = Λ y` with one positive zero `x₁ > 0` and `y, y'`
bounded on `[x₁, ∞)`, then no nontrivial decaying odd mode `ψ` exists for `0 < lam < Λ`. -/
theorem no_odd_eigenmode_in_Ioo_of_one_zero_threshold {V η₀ y ψ : ℝ → ℝ} {Λ lam x₁ : ℝ}
    (hV : Continuous V) (hη₀_cd : ContDiff ℝ 2 η₀) (hη₀_zero : η₀ 0 = 0)
    (hη₀_ne : ∀ x > 0, η₀ x ≠ 0) (hη₀_lim : Tendsto η₀ atTop (𝓝 0))
    (hη₀'_lim : Tendsto (deriv η₀) atTop (𝓝 0))
    (hη₀_sol : ∀ x ≥ 0, ODE.schrodingerOp V η₀ x = 0)
    (hy_cd : ContDiff ℝ 2 y) (hy_sol : ∀ x ≥ 0, ODE.schrodingerOp V y x = Λ * y x)
    (hx₁ : 0 < x₁) (hy_neg : ∀ x ∈ Set.Ioo 0 x₁, y x < 0)
    (hy_pos : ∀ x > x₁, 0 < y x) (hy_bdd : ∃ C, ∀ x ≥ x₁, |y x| ≤ C ∧ |deriv y x| ≤ C)
    (hlam_pos : 0 < lam) (hlam_lt : lam < Λ)
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_zero : ψ 0 = 0) (hψ_lim : Tendsto ψ atTop (𝓝 0))
    (hψ'_lim : Tendsto (deriv ψ) atTop (𝓝 0))
    (hψ_sol : ∀ x ≥ 0, ODE.schrodingerOp V ψ x = lam * ψ x) : ∀ x ≥ 0, ψ x = 0 := by
  by_contra hne; push Not at hne
  have hψ'_zero := deriv_zero_ne_of_exists_ne hV hψ_cd hψ_zero hψ_sol hne
  by_cases hzero : ∃ z > 0, ψ z = 0
  · have hno_le : ∀ z ∈ Ioc 0 x₁, ψ z ≠ 0 := fun z hz hψz ↦ by
      obtain ⟨t, ht, hyt⟩ := exists_zero_of_schrodinger_lt hV hz.1 hlam_lt hψ_cd
        (fun t ht ↦ hψ_sol t ht.1) hy_cd (fun t ht ↦ hy_sol t ht.1) hψ_zero hψz hψ'_zero
      exact (hy_neg t ⟨ht.1, ht.2.trans_le hz.2⟩).ne hyt
    obtain ⟨z₀, hz₀_pos, hψz₀⟩ := hzero
    let Z : Set ℝ := {z : ℝ | x₁ ≤ z ∧ ψ z = 0}
    have hZ_ne : Z.Nonempty := ⟨z₀, (not_le.mp fun h ↦ hno_le z₀ ⟨hz₀_pos, h⟩ hψz₀).le, hψz₀⟩
    have hZ_bdd : BddBelow Z := ⟨x₁, fun _ h ↦ h.1⟩; let z₁ := sInf Z
    have hz₁_mem : z₁ ∈ Z :=
      (isClosed_Ici.inter (isClosed_singleton.preimage hψ_cd.continuous)).csInf_mem hZ_ne hZ_bdd
    have hx₁_lt : x₁ < z₁ :=
      lt_of_le_of_ne hz₁_mem.1 fun h ↦ hno_le x₁ ⟨hx₁, le_rfl⟩ (h ▸ hz₁_mem.2)
    have hψ_no_left : ∀ z ∈ Ioo 0 z₁, ψ z ≠ 0 := fun z hz hψz ↦ by
      have hxz : x₁ < z := not_le.mp fun hle ↦ hno_le z ⟨hz.1, hle⟩ hψz
      linarith [hz.2, csInf_le hZ_bdd ⟨hxz.le, hψz⟩]
    have hdψz₁ : deriv ψ z₁ ≠ 0 := fun hd0 ↦ hψ_no_left (z₁ / 2) ⟨by linarith, by linarith⟩
      (eq_zero_on_of_schrodingerOp hV hψ_cd (fun t ht ↦ hψ_sol t ht.1)
        (right_mem_Icc.mpr (hx₁.trans hx₁_lt).le) hz₁_mem.2 hd0 (z₁ / 2)
        ⟨by linarith, by linarith⟩)
    obtain ⟨C, hC⟩ := hy_bdd
    rcases sign_const_of_isPreconnected (isPreconnected_Ioo (a := 0) (b := z₁))
      (⟨by linarith, by linarith⟩ : z₁ / 2 ∈ Ioo 0 z₁)
      hψ_cd.continuous.continuousOn hψ_no_left with hp | hn
    · exact no_odd_eigenmode_in_Ioo_aux hV hy_cd hy_sol hx₁ hx₁_lt hy_pos hC hlam_lt hψ_cd
        hψ_lim hψ'_lim hψ_sol hz₁_mem.2 hdψz₁ hp
    · have hdneg : deriv (fun t ↦ -ψ t) z₁ ≠ 0 := by
        rw [show deriv (fun t ↦ -ψ t) z₁ = -deriv ψ z₁ from
          (hasDerivAt_of_two hψ_cd z₁).neg.deriv]
        exact neg_ne_zero.mpr hdψz₁
      exact no_odd_eigenmode_in_Ioo_aux hV hy_cd hy_sol hx₁ hx₁_lt hy_pos hC hlam_lt hψ_cd.neg
        (by simpa only [neg_zero] using hψ_lim.neg)
        (by rw [show deriv (fun t ↦ -ψ t) = fun t ↦ -deriv ψ t from
              funext fun t ↦ (hasDerivAt_of_two hψ_cd t).neg.deriv]
            simpa only [neg_zero] using hψ'_lim.neg)
        (fun x hx ↦ by rw [ODE.schrodingerOp_neg, hψ_sol x hx]; ring)
        (by simp [hz₁_mem.2]) hdneg (fun z hz ↦ neg_pos.mpr (hn z hz))
  · push Not at hzero
    exact contradiction_of_no_pos_zero_below_zeroMode hη₀_cd hη₀_zero hη₀_ne hη₀_lim hη₀'_lim
      hη₀_sol hψ_cd hψ_zero hψ_lim hψ'_lim hψ_sol hlam_pos.ne' hzero


/-- **Darboux spectral exclusion**: if `η₀` solves `H η₀ = 0` on `(0, ∞)` with `η₀ 0 = 0`,
`η₀' 0 ≠ 0`, `η₀ ≠ 0` on `(0, ∞)`, and `lam ≤ ODE.darbouxPotential V η₀ x` for all `x > 0`,
then any `C²` solution `ψ` of `H ψ = lam * ψ` on `[0, ∞)` with `ψ 0 = 0` whose Darboux
transform vanishes at `+∞` satisfies `ODE.darbouxTransform η₀ ψ = 0` and `ψ = c * η₀` on
`[0, ∞)` (forcing `ψ = 0` on `[0, ∞)` whenever `lam ≠ 0`). -/
theorem eq_smul_of_darbouxPotential_gt {V η₀ ψ : ℝ → ℝ} {lam : ℝ}
    (hη₀_cd : ContDiff ℝ 2 η₀) (hη₀_zero : η₀ 0 = 0) (hη₀_deriv0 : deriv η₀ 0 ≠ 0)
    (hη₀_ne : ∀ x > 0, η₀ x ≠ 0) (hη₀_sol : ∀ x > 0, ODE.schrodingerOp V η₀ x = 0)
    (hdarboux : ∀ x > 0, lam ≤ ODE.darbouxPotential V η₀ x)
    (hψ_cd : ContDiff ℝ 2 ψ) (hψ_zero : ψ 0 = 0)
    (hψ_sol : ∀ x ≥ 0, ODE.schrodingerOp V ψ x = lam * ψ x)
    (hχ_lim : Tendsto (fun x ↦ ODE.darbouxTransform η₀ ψ x) atTop (𝓝 0)) :
    (∀ x ≥ 0, ODE.darbouxTransform η₀ ψ x = 0) ∧
      (∃ c : ℝ, ∀ x ≥ 0, ψ x = c * η₀ x) ∧ (lam ≠ 0 → ∀ x ≥ 0, ψ x = 0) := by
  let χ : ℝ → ℝ := ODE.darbouxTransform η₀ ψ
  have hχ_deriv : ∀ x > 0, HasDerivAt χ (-lam * ψ x - (deriv η₀ x / η₀ x) * χ x) x :=
    fun x hx ↦ by
      have hη₀x := hη₀_ne x hx
      have hdL : HasDerivAt (fun t ↦ deriv η₀ t / η₀ t)
          ((deriv (deriv η₀) x * η₀ x - deriv η₀ x ^ 2) / η₀ x ^ 2) x :=
        ((hasDerivAt_deriv_of_two hη₀_cd x).div (hasDerivAt_of_two hη₀_cd x) hη₀x).congr_deriv
          (by field_simp [hη₀x])
      have hsol0 := hη₀_sol x hx; have hsolψ := hψ_sol x hx.le
      rw [ODE.schrodingerOp_apply] at hsol0 hsolψ
      refine (((hasDerivAt_deriv_of_two hψ_cd x).sub
        (hdL.mul (hasDerivAt_of_two hψ_cd x))).congr_of_eventuallyEq
        (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦
          ODE.darbouxTransform_eq_sub (hη₀_ne t ht))).congr_deriv ?_
      have h0'' : deriv (deriv η₀) x = V x * η₀ x := by linarith
      have hψ'' : deriv (deriv ψ) x = (V x - lam) * ψ x := by linarith
      dsimp only [χ]; rw [ODE.darbouxTransform_eq_sub hη₀x, h0'', hψ'']; field_simp [hη₀x]; ring
  have hχ'_diff : ∀ x > 0, DifferentiableAt ℝ (deriv χ) x := fun x hx ↦
    (((hasDerivAt_of_two hψ_cd x).differentiableAt.const_mul (-lam)).sub
      (((hasDerivAt_deriv_of_two hη₀_cd x).differentiableAt.div
        (hasDerivAt_of_two hη₀_cd x).differentiableAt (hη₀_ne x hx)).mul
        (hχ_deriv x hx).differentiableAt)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ (hχ_deriv t ht).deriv)
  have hχ_schrod : ∀ x > 0, ODE.schrodingerOp (ODE.darbouxPotential V η₀) χ x = lam * χ x :=
    fun x hx ↦ ODE.schrodingerOp_darbouxTransform hη₀_cd.contDiffAt hψ_cd.contDiffAt (hη₀_ne x hx)
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦
        (hη₀_sol t ht).trans (zero_mul _).symm)
      (Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hx) fun t ht ↦ hψ_sol t ht.le)
  have hχ_lim0 : Tendsto χ (𝓝[>] 0) (𝓝 0) ∧ Tendsto (deriv χ) (𝓝[>] 0) (𝓝 0) := by
    let g : ℝ → ℝ := fun t ↦ ODE.analyticWronskian ![η₀, ψ] t
    have hg_eq : g = fun t ↦ η₀ t * deriv ψ t - deriv η₀ t * ψ t :=
      funext (ODE.analyticWronskian_pair η₀ ψ)
    have hg_cont : Continuous g := hg_eq ▸
      (hη₀_cd.continuous.mul (continuous_deriv_of_two hψ_cd)).sub
        ((continuous_deriv_of_two hη₀_cd).mul hψ_cd.continuous)
    have hg0 : g 0 = 0 := by simp [hg_eq, hη₀_zero, hψ_zero]
    have hg_deriv : ∀ t > 0, HasDerivAt g (-lam * η₀ t * ψ t) t := fun t ht ↦
      hg_eq ▸ (wronskian_schrodinger_hasDerivAt hη₀_cd hψ_cd
        ((hη₀_sol t ht).trans (zero_mul _).symm) (hψ_sol t ht.le)).congr_deriv (by ring)
    have hχ_div_tend : Tendsto (fun x ↦ χ x / η₀ x) (𝓝[>] 0) (𝓝 0) := by
      have hev : (fun x ↦ χ x / η₀ x) =ᶠ[𝓝[>] 0] fun x ↦ g x / η₀ x ^ 2 :=
        eventually_nhdsWithin_of_forall fun x _ ↦ by
          simp [χ, ODE.darbouxTransform_def, g, div_div, sq]
      refine Tendsto.congr' hev.symm (HasDerivAt.lhopital_zero_nhdsGT
        (g' := fun t ↦ 2 * η₀ t * deriv η₀ t)
        (eventually_nhdsWithin_of_forall fun t ht ↦ hg_deriv t (mem_Ioi.mp ht))
        (eventually_nhdsWithin_of_forall fun t _ ↦
          ((hasDerivAt_of_two hη₀_cd t).pow 2).congr_deriv (by ring)) ?_ ?_ ?_ ?_)
      · have hd_ne : ∀ᶠ t in 𝓝[>] 0, deriv η₀ t ≠ 0 :=
          ((continuous_deriv_of_two hη₀_cd).continuousAt.eventually_ne
            hη₀_deriv0).filter_mono nhdsWithin_le_nhds
        filter_upwards [self_mem_nhdsWithin, hd_ne] with t ht hdt
        exact mul_ne_zero (mul_ne_zero two_ne_zero (hη₀_ne t ht)) hdt
      · simpa only [hg0] using (hg_cont.tendsto 0).mono_left nhdsWithin_le_nhds
      · simpa only [hη₀_zero, sq, mul_zero] using
          ((hη₀_cd.continuous.tendsto 0).pow 2).mono_left nhdsWithin_le_nhds
      · have hev_r : (fun t ↦ (-lam * η₀ t * ψ t) / (2 * η₀ t * deriv η₀ t)) =ᶠ[𝓝[>] 0]
            fun t ↦ (-lam / 2) * (ψ t / deriv η₀ t) := by
          filter_upwards [self_mem_nhdsWithin] with t ht
          have hmul : (-lam * η₀ t * ψ t) / (2 * η₀ t * deriv η₀ t) =
              ((-lam * ψ t) * η₀ t) / ((2 * deriv η₀ t) * η₀ t) := by congr 1 <;> ring
          rw [hmul, mul_div_mul_right _ _ (hη₀_ne t ht)]; ring
        refine Tendsto.congr' hev_r.symm ?_
        simpa only [Pi.div_apply, hψ_zero, zero_div, mul_zero] using
          (((hψ_cd.continuous.tendsto 0).div ((continuous_deriv_of_two hη₀_cd).tendsto 0)
            hη₀_deriv0).const_mul (-lam / 2)).mono_left nhdsWithin_le_nhds
    have hχ_tend : Tendsto χ (𝓝[>] 0) (𝓝 0) := by
      have hev : χ =ᶠ[𝓝[>] 0] fun x ↦ (χ x / η₀ x) * η₀ x :=
        eventually_nhdsWithin_of_forall fun x hx ↦ by
          dsimp only; rw [div_mul_cancel₀ _ (hη₀_ne x (mem_Ioi.mp hx))]
      refine Tendsto.congr' hev.symm ?_
      simpa only [hη₀_zero, mul_zero] using
        hχ_div_tend.mul ((hη₀_cd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds)
    have hχ'_tend : Tendsto (deriv χ) (𝓝[>] 0) (𝓝 0) := by
      have hev : deriv χ =ᶠ[𝓝[>] 0] fun x ↦ -lam * ψ x - deriv η₀ x * (χ x / η₀ x) :=
        eventually_nhdsWithin_of_forall fun x hx ↦ by rw [(hχ_deriv x hx).deriv]; ring
      refine Tendsto.congr' hev.symm ?_
      simpa only [hψ_zero, mul_zero, sub_zero] using
        (((hψ_cd.continuous.tendsto 0).mono_left nhdsWithin_le_nhds).const_mul (-lam)).sub
          (((continuous_deriv_of_two hη₀_cd).continuousAt.tendsto.mono_left
            nhdsWithin_le_nhds).mul hχ_div_tend)
    exact ⟨hχ_tend, hχ'_tend⟩
  let f : ℝ → ℝ := fun x ↦ χ x * deriv χ x
  have hf_mono : MonotoneOn f (Ioi 0) := monotoneOn_of_deriv_nonneg (convex_Ioi 0)
    (fun x hx ↦
      ((hχ_deriv x hx).continuousAt.mul (hχ'_diff x hx).continuousAt).continuousWithinAt)
    (fun x hx ↦ ((hχ_deriv x (interior_subset hx)).differentiableAt.mul
      (hχ'_diff x (interior_subset hx))).differentiableWithinAt)
    (fun x hx ↦ by
      rw [interior_Ioi] at hx
      have hsc := hχ_schrod x hx; rw [ODE.schrodingerOp_apply] at hsc
      have hdf : HasDerivAt f (deriv χ x ^ 2 + χ x * deriv (deriv χ) x) x :=
        ((hχ_deriv x hx).differentiableAt.hasDerivAt.mul
          (hχ'_diff x hx).hasDerivAt).congr_deriv (by ring)
      have hχ'' : deriv (deriv χ) x = (ODE.darbouxPotential V η₀ x - lam) * χ x := by linarith
      rw [hdf.deriv, hχ'']; nlinarith [hdarboux x hx, sq_nonneg (deriv χ x), sq_nonneg (χ x)])
  have hsq_mono : MonotoneOn (fun x ↦ χ x ^ 2) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx ↦ ((hχ_deriv x hx).continuousAt.pow 2).continuousWithinAt)
      (fun x hx ↦
        ((hχ_deriv x (interior_subset hx)).differentiableAt.pow 2).differentiableWithinAt)
      (fun x hx ↦ by
        rw [interior_Ioi] at hx
        have hfn : 0 ≤ f x := le_of_tendsto
          (by simpa only [mul_zero] using hχ_lim0.1.mul hχ_lim0.2)
          (by filter_upwards [Ioo_mem_nhdsGT hx] with ε hε; exact hf_mono hε.1 hx hε.2.le)
        have hd : HasDerivAt (fun t ↦ χ t ^ 2) (2 * f x) x :=
          ((hχ_deriv x hx).differentiableAt.hasDerivAt.pow 2).congr_deriv (by dsimp [f]; ring)
        rw [hd.deriv]; exact mul_nonneg zero_le_two hfn)
  have hχ_zero : ∀ x ≥ 0, χ x = 0 := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · simp [χ, ODE.darbouxTransform_def, hη₀_zero]
    · have hsq_le : χ x ^ 2 ≤ 0 := ge_of_tendsto
        (by simpa only [sq, mul_zero] using hχ_lim.mul hχ_lim)
        (eventually_atTop.mpr ⟨x, fun y hy ↦ hsq_mono hgt (hgt.trans_le hy) hy⟩)
      exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
  have hprop : ∃ c : ℝ, ∀ x ≥ 0, ψ x = c * η₀ x := by
    have hquot_deriv : ∀ x ∈ Ioi (0 : ℝ), HasDerivWithinAt (fun t ↦ ψ t / η₀ t) 0 (Ioi 0) x :=
      fun x hx ↦ by
        have hη₀x := hη₀_ne x hx
        refine (((hasDerivAt_of_two hψ_cd x).div (hasDerivAt_of_two hη₀_cd x)
          hη₀x).hasDerivWithinAt).congr_deriv ?_
        have hχx := hχ_zero x (mem_Ioi.mp hx).le
        dsimp only [χ] at hχx; rw [ODE.darbouxTransform_eq_sub hη₀x] at hχx
        have hnum : deriv ψ x * η₀ x - ψ x * deriv η₀ x = 0 := by
          field_simp [hη₀x] at hχx; linarith
        rw [hnum, zero_div]
    refine ⟨ψ 1 / η₀ 1, fun x hx ↦ ?_⟩
    rcases eq_or_lt_of_le hx with rfl | hgt
    · simp [hψ_zero, hη₀_zero]
    · have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hquot_deriv
        (fun _ _ ↦ by simp) (convex_Ioi 0) (show (1 : ℝ) ∈ Ioi 0 by simp) hgt
      rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
      exact (div_eq_iff (hη₀_ne x hgt)).mp hmvt
  refine ⟨hχ_zero, hprop, fun hlam_ne x hx ↦ ?_⟩
  obtain ⟨c, hc⟩ := hprop
  have hev : ψ =ᶠ[𝓝 1] fun t ↦ c * η₀ t :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds zero_lt_one) fun t ht ↦ hc t (mem_Ioi.mp ht).le
  have h1 : lam * (c * η₀ 1) = c * ODE.schrodingerOp V η₀ 1 := by
    rw [← hc 1 zero_le_one, ← hψ_sol 1 zero_le_one, ODE.schrodingerOp_congr rfl hev,
      ODE.schrodingerOp_smul]
  rw [hη₀_sol 1 zero_lt_one, mul_zero] at h1
  have hc0 : c = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hlam_ne)).resolve_right
    (hη₀_ne 1 zero_lt_one)
  rw [hc x hx, hc0, zero_mul]

end Papers.arxiv_2406_18296
