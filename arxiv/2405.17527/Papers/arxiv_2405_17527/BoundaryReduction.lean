module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Zhou, Yuezhou Ma, Haixu Wu, Haowen
   Wang, Mingsheng Long, "Unisolver: PDE-Conditional Transformers Towards Universal Neural PDE
   Solvers", arXiv:2405.17527 (v5), https://arxiv.org/abs/2405.17527. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_17527.BoundaryForcing

import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Reflection Symmetry and Force Integrability for Boundary-Forcing Reduction

This internal helper module establishes reflection identities for `oddPeriodicExtend` and
`waveCauchySol`, together with the `HasWaveForceInt` Duhamel integrability predicate closed under
addition, spatial reflection, and linear boundary-forcing profiles, as well as the
periodic-extension and PDE-bridge lemmas (`oddPeriodicExtend_eq_neg_reflect_Icc`,
`continuousOn_Icc_periodic_param`, `deriv_oddPeriodicExtend_Icc`, `wave_within_eq_open_on_Ioo`,
`eqOn_Icc_of_open_continuousOn`, `isWave1DSolOn_Icc_of_open_hom`, `isWave1DSolOn_abs_iff`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2405_17527

open Filter Function MeasureTheory PaperLib Set Topology
open scoped ContDiff

private lemma oddPeriodicExtend_reflect_of_not_mem {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) {ξ : ℝ}
    (hξ : ξ ∉ Set.range (fun k : ℤ ↦ (k : ℝ) * L)) :
    PeriodicExtension.oddPeriodicExtend L (fun y ↦ g (L - y)) ξ =
      PeriodicExtension.oddPeriodicExtend L g (L - ξ) := by
  let k : ℤ := ⌊ξ / (2 * L)⌋
  let y : ℝ := ξ - (k : ℝ) * (2 * L)
  have h2L : 0 < 2 * L := by linarith
  have hy0 : 0 ≤ y := by
    dsimp [y, k]
    linarith [(le_div_iff₀ h2L).mp (Int.floor_le (ξ / (2 * L)))]
  have hy2L : y < 2 * L := by
    dsimp [y, k]
    linarith [(div_lt_iff₀ h2L).mp (Int.lt_floor_add_one (ξ / (2 * L)))]
  have hy_ne0 : y ≠ 0 := fun h ↦ hξ ⟨2 * k, by dsimp [y] at h; push_cast; linarith⟩
  have hy_neL : y ≠ L := fun h ↦ hξ ⟨2 * k + 1, by dsimp [y] at h; push_cast; linarith⟩
  have hper1 := (PeriodicExtension.periodic_oddPeriodicExtend hL.ne'
    (fun z ↦ g (L - z))).int_mul (-k) ξ
  have hper2 := (PeriodicExtension.periodic_oddPeriodicExtend hL.ne' g).int_mul k (L - ξ)
  have harg1 : ξ + ((-k : ℤ) : ℝ) * (2 * L) = y := by dsimp [y]; push_cast; ring
  have harg2 : L - ξ + (k : ℝ) * (2 * L) = L - y := by dsimp [y]; ring
  rw [← hper1, harg1, ← hper2, harg2]
  rcases lt_or_gt_of_ne hy_neL with hyL | hyL
  · have hyIco : y ∈ Ico 0 L := ⟨hy0, hyL⟩
    have hLyIco : L - y ∈ Ico 0 L := ⟨by linarith, by linarith [hy0.lt_of_ne' hy_ne0]⟩
    rw [PeriodicExtension.eqOn_oddPeriodicExtend_Ico hL _ hyIco,
      PeriodicExtension.eqOn_oddPeriodicExtend_Ico hL g hLyIco]
  · have hperR := (PeriodicExtension.periodic_oddPeriodicExtend hL.ne'
      (fun z ↦ g (L - z))) (y - 2 * L)
    rw [show y - 2 * L + 2 * L = y by ring] at hperR
    have hyIoo : y - 2 * L ∈ Ioo (-L) 0 := ⟨by linarith, by linarith⟩
    have hLyIoo : L - y ∈ Ioo (-L) 0 := ⟨by linarith, by linarith⟩
    rw [hperR, PeriodicExtension.eqOn_oddPeriodicExtend_neg_Ioo hL _ hyIoo,
      PeriodicExtension.eqOn_oddPeriodicExtend_neg_Ioo hL g hLyIoo]
    ring_nf

/-- Almost-everywhere spatial reflection identity for `oddPeriodicExtend`. -/
theorem oddPeriodicExtend_reflect_ae {L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) :
    ∀ᵐ ξ ∂volume, PeriodicExtension.oddPeriodicExtend L (fun y ↦ g (L - y)) ξ =
      PeriodicExtension.oddPeriodicExtend L g (L - ξ) := by
  have hzero : volume (Set.range (fun k : ℤ ↦ (k : ℝ) * L)) = 0 :=
    (Set.countable_range _).measure_zero volume
  filter_upwards [compl_mem_ae_iff.mpr (by simpa using hzero)] with ξ hξ
  exact oddPeriodicExtend_reflect_of_not_mem hL g hξ

/-- Pointwise spatial reflection identity for `oddPeriodicExtend` when `g 0 = 0` and `g L = 0`. -/
theorem oddPeriodicExtend_reflect {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hgL : g L = 0) (ξ : ℝ) :
    PeriodicExtension.oddPeriodicExtend L (fun y ↦ g (L - y)) ξ =
      PeriodicExtension.oddPeriodicExtend L g (L - ξ) := by
  by_cases hξ : ξ ∈ Set.range (fun k : ℤ ↦ (k : ℝ) * L)
  · rcases hξ with ⟨k, rfl⟩
    have h0' : (fun y ↦ g (L - y)) 0 = 0 := by simpa using hgL
    have hL' : (fun y ↦ g (L - y)) L = 0 := by simpa using hg0
    rw [PeriodicExtension.oddPeriodicExtend_int_mul hL h0' hL' k,
      show L - (k : ℝ) * L = ((1 - k : ℤ) : ℝ) * L by push_cast; ring,
      PeriodicExtension.oddPeriodicExtend_int_mul hL hg0 hgL (1 - k)]
  · exact oddPeriodicExtend_reflect_of_not_mem hL g hξ

/-- Spatial reflection invariance of `waveVelSolOp` under `oddPeriodicExtend`. -/
theorem waveVelSolOp_reflect {a L : ℝ} (hL : 0 < L) (g : ℝ → ℝ) (x r : ℝ) :
    waveVelSolOp a (PeriodicExtension.oddPeriodicExtend L (fun y ↦ g (L - y))) x r =
      waveVelSolOp a (PeriodicExtension.oddPeriodicExtend L g) (L - x) r := by
  simp only [waveVelSolOp_apply]
  have hae : ∀ᵐ ξ ∂volume, ξ ∈ uIoc (x - a * r) (x + a * r) →
      PeriodicExtension.oddPeriodicExtend L (fun y ↦ g (L - y)) ξ =
        PeriodicExtension.oddPeriodicExtend L g (L - ξ) :=
    (oddPeriodicExtend_reflect_ae hL g).mono fun _ h _ ↦ h
  rw [intervalIntegral.integral_congr_ae hae,
    intervalIntegral.integral_comp_sub_left (fun η ↦ PeriodicExtension.oddPeriodicExtend L g η) L,
    show L - (x + a * r) = (L - x) - a * r by ring,
    show L - (x - a * r) = (L - x) + a * r by ring]

/-- Spatial reflection invariance of `waveCauchySol` with `oddPeriodicExtend`. -/
theorem waveCauchySol_reflect {a L : ℝ} (hL : 0 < L) {φ ψ : ℝ → ℝ} {f : ℝ → ℝ → ℝ}
    (hφ0 : φ 0 = 0) (hφL : φ L = 0) (x t : ℝ) :
    waveCauchySol a
        (PeriodicExtension.oddPeriodicExtend L (fun y ↦ φ (L - y)))
        (PeriodicExtension.oddPeriodicExtend L (fun y ↦ ψ (L - y)))
        (fun ξ τ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f (L - y) τ) ξ) x t =
      waveCauchySol a
        (PeriodicExtension.oddPeriodicExtend L φ)
        (PeriodicExtension.oddPeriodicExtend L ψ)
        (fun ξ τ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f y τ) ξ) (L - x) t := by
  simp only [waveCauchySol_apply, wavePosSol_apply, waveForceSol_apply]
  rw [oddPeriodicExtend_reflect hL hφ0 hφL, oddPeriodicExtend_reflect hL hφ0 hφL,
    waveVelSolOp_reflect hL]
  have hforce : ∫ τ in (0 : ℝ)..t,
      waveVelSolOp a (PeriodicExtension.oddPeriodicExtend L (fun ξ ↦ f (L - ξ) τ)) x (t - τ) =
      ∫ τ in (0 : ℝ)..t,
        waveVelSolOp a (PeriodicExtension.oddPeriodicExtend L (fun ξ ↦ f ξ τ))
          (L - x) (t - τ) := by
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    exact waveVelSolOp_reflect hL (fun ξ ↦ f ξ τ) x (t - τ)
  rw [hforce, add_comm (PeriodicExtension.oddPeriodicExtend L φ (L - (x + a * t))),
    show L - (x + a * t) = (L - x) - a * t by ring,
    show L - (x - a * t) = (L - x) + a * t by ring]

/-- `waveVelSolOp` is additive in `g` under interval integrability. -/
theorem waveVelSolOp_add (a : ℝ) {g₁ g₂ : ℝ → ℝ} {x t : ℝ}
    (hg₁ : IntervalIntegrable g₁ volume (x - a * t) (x + a * t))
    (hg₂ : IntervalIntegrable g₂ volume (x - a * t) (x + a * t)) :
    waveVelSolOp a (g₁ + g₂) x t = waveVelSolOp a g₁ x t + waveVelSolOp a g₂ x t := by
  simp only [waveVelSolOp_apply, Pi.add_apply, intervalIntegral.integral_add hg₁ hg₂, mul_add]

/-- `wavePosSol` is additive in `Φ`. -/
theorem wavePosSol_add (a : ℝ) (Φ₁ Φ₂ : ℝ → ℝ) (x t : ℝ) :
    wavePosSol a (Φ₁ + Φ₂) x t = wavePosSol a Φ₁ x t + wavePosSol a Φ₂ x t := by
  simp only [wavePosSol_apply, Pi.add_apply]
  ring

/-- `waveForceSol` is additive in `F` under inner and outer interval integrability. -/
theorem waveForceSol_add (a : ℝ) {F₁ F₂ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hF₁ : ∀ τ ∈ uIcc 0 t, IntervalIntegrable (fun ξ ↦ F₁ ξ τ) volume
      (x - a * (t - τ)) (x + a * (t - τ)))
    (hF₂ : ∀ τ ∈ uIcc 0 t, IntervalIntegrable (fun ξ ↦ F₂ ξ τ) volume
      (x - a * (t - τ)) (x + a * (t - τ)))
    (hI₁ : IntervalIntegrable (fun τ ↦ waveVelSolOp a (fun ξ ↦ F₁ ξ τ) x (t - τ)) volume 0 t)
    (hI₂ : IntervalIntegrable (fun τ ↦ waveVelSolOp a (fun ξ ↦ F₂ ξ τ) x (t - τ)) volume 0 t) :
    waveForceSol a (F₁ + F₂) x t = waveForceSol a F₁ x t + waveForceSol a F₂ x t := by
  simp only [waveForceSol_apply]
  have hcongr : EqOn (fun τ ↦ waveVelSolOp a (fun ξ ↦ (F₁ + F₂) ξ τ) x (t - τ))
      (fun τ ↦ waveVelSolOp a (fun ξ ↦ F₁ ξ τ) x (t - τ) +
        waveVelSolOp a (fun ξ ↦ F₂ ξ τ) x (t - τ)) (uIcc 0 t) := by
    intro τ hτ
    exact waveVelSolOp_add a (hF₁ τ hτ) (hF₂ τ hτ)
  rw [intervalIntegral.integral_congr hcongr, intervalIntegral.integral_add hI₁ hI₂]

/-- Additivity of `waveCauchySol` under velocity and forcing `IntervalIntegrable` hypotheses. -/
theorem waveCauchySol_add {a : ℝ} {Φ₁ Φ₂ Ψ₁ Ψ₂ : ℝ → ℝ} {F₁ F₂ : ℝ → ℝ → ℝ} {x t : ℝ}
    (hψ₁ : IntervalIntegrable Ψ₁ volume (x - a * t) (x + a * t))
    (hψ₂ : IntervalIntegrable Ψ₂ volume (x - a * t) (x + a * t))
    (hi₁ : ∀ τ ∈ uIcc 0 t,
      IntervalIntegrable (fun ξ ↦ F₁ ξ τ) volume (x - a * (t - τ)) (x + a * (t - τ)))
    (hi₂ : ∀ τ ∈ uIcc 0 t,
      IntervalIntegrable (fun ξ ↦ F₂ ξ τ) volume (x - a * (t - τ)) (x + a * (t - τ)))
    (ho₁ : IntervalIntegrable (fun τ ↦ waveVelSolOp a (fun ξ ↦ F₁ ξ τ) x (t - τ)) volume 0 t)
    (ho₂ : IntervalIntegrable (fun τ ↦ waveVelSolOp a (fun ξ ↦ F₂ ξ τ) x (t - τ)) volume 0 t) :
    waveCauchySol a (Φ₁ + Φ₂) (Ψ₁ + Ψ₂) (fun ξ τ ↦ F₁ ξ τ + F₂ ξ τ) x t =
      waveCauchySol a Φ₁ Ψ₁ F₁ x t + waveCauchySol a Φ₂ Ψ₂ F₂ x t := by
  have hF_fun : (fun ξ τ ↦ F₁ ξ τ + F₂ ξ τ) = F₁ + F₂ := rfl
  simp only [waveCauchySol_apply, wavePosSol_add, waveVelSolOp_add a hψ₁ hψ₂, hF_fun,
    waveForceSol_add a hi₁ hi₂ ho₁ ho₂]
  ring

/-- Inner and outer Duhamel integrability predicate for the odd `2L`-periodic extension of `f` on
`ℝ × [0, T]`. -/
@[expose] def HasWaveForceInt (a L T : ℝ) (f : ℝ → ℝ → ℝ) : Prop :=
  ∀ x : ℝ, ∀ t ∈ Icc 0 T,
    (∀ τ ∈ uIcc 0 t, IntervalIntegrable
      (fun ξ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f y τ) ξ)
      volume (x - a * (t - τ)) (x + a * (t - τ))) ∧
    IntervalIntegrable
      (fun τ ↦ waveVelSolOp a
        (PeriodicExtension.oddPeriodicExtend L (fun y ↦ f y τ)) x (t - τ))
      volume 0 t

/-- `HasWaveForceInt` is closed under pointwise addition in `f`. -/
theorem hasWaveForceInt_add {a L T : ℝ} {f₁ f₂ : ℝ → ℝ → ℝ}
    (h₁ : HasWaveForceInt a L T f₁) (h₂ : HasWaveForceInt a L T f₂) :
    HasWaveForceInt a L T (fun x t ↦ f₁ x t + f₂ x t) := by
  intro x t ht
  obtain ⟨hi₁, ho₁⟩ := h₁ x t ht
  obtain ⟨hi₂, ho₂⟩ := h₂ x t ht
  have hi : ∀ τ ∈ uIcc 0 t, IntervalIntegrable
      (fun ξ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₁ y τ + f₂ y τ) ξ)
      volume (x - a * (t - τ)) (x + a * (t - τ)) := fun τ hτ ↦ by
    have heq : (fun ξ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₁ y τ + f₂ y τ) ξ) =
        (fun ξ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₁ y τ) ξ) +
          (fun ξ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₂ y τ) ξ) :=
      funext fun ξ ↦ PeriodicExtension.oddPeriodicExtend_add L (fun y ↦ f₁ y τ) (fun y ↦ f₂ y τ) ξ
    rw [heq]
    exact (hi₁ τ hτ).add (hi₂ τ hτ)
  refine ⟨hi, ?_⟩
  have heq_out : EqOn
      (fun τ ↦ waveVelSolOp a
        (PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₁ y τ + f₂ y τ)) x (t - τ))
      (fun τ ↦ waveVelSolOp a (PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₁ y τ)) x (t - τ) +
        waveVelSolOp a (PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₂ y τ)) x (t - τ))
      (uIcc 0 t) := by
    intro τ hτ
    dsimp only
    have hfτ : PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₁ y τ + f₂ y τ) =
        PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₁ y τ) +
          PeriodicExtension.oddPeriodicExtend L (fun y ↦ f₂ y τ) :=
      funext fun ξ ↦ PeriodicExtension.oddPeriodicExtend_add L (fun y ↦ f₁ y τ) (fun y ↦ f₂ y τ) ξ
    rw [hfτ]
    exact waveVelSolOp_add a (hi₁ τ hτ) (hi₂ τ hτ)
  exact (ho₁.add ho₂).congr (heq_out.symm.mono uIoc_subset_uIcc)

/-- `HasWaveForceInt` is preserved by spatial reflection `x ↦ L - x`. -/
theorem hasWaveForceInt_reflect {a L T : ℝ} (hL : 0 < L) {f : ℝ → ℝ → ℝ}
    (hf : HasWaveForceInt a L T f) :
    HasWaveForceInt a L T (fun x t ↦ f (L - x) t) := by
  intro x t ht
  obtain ⟨hi, ho⟩ := hf (L - x) t ht
  refine ⟨fun τ hτ ↦ ?_, ?_⟩
  · have hi' := (hi τ hτ).comp_sub_left L
    have heq_a : L - (L - x + a * (t - τ)) = x - a * (t - τ) := by ring
    have heq_b : L - (L - x - a * (t - τ)) = x + a * (t - τ) := by ring
    have hi_sym : IntervalIntegrable
        (fun ξ ↦ PeriodicExtension.oddPeriodicExtend L (fun y ↦ f y τ) (L - ξ))
        volume (x - a * (t - τ)) (x + a * (t - τ)) := by
      rw [← heq_a, ← heq_b]
      exact hi'.symm
    exact hi_sym.congr_ae
      (ae_restrict_of_ae ((oddPeriodicExtend_reflect_ae hL (fun y ↦ f y τ)).mono
        fun _ h ↦ h.symm))
  · have heq : (fun τ ↦ waveVelSolOp a
        (PeriodicExtension.oddPeriodicExtend L (fun y ↦ f (L - y) τ)) x (t - τ)) =
        fun τ ↦ waveVelSolOp a
          (PeriodicExtension.oddPeriodicExtend L (fun y ↦ f y τ)) (L - x) (t - τ) := by
      ext τ
      exact waveVelSolOp_reflect hL (fun y ↦ f y τ) x (t - τ)
    rw [heq]
    exact ho

/-- `HasWaveForceInt` holds for any time-modulated linear boundary profile
`leftLinearProfile L x * g t` with `g` continuous on `[0, T]`. -/
theorem hasWaveForceInt_leftLinearProfile_mul {a L T : ℝ} (hL : 0 < L)
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 T)) :
    HasWaveForceInt a L T (fun y τ ↦ leftLinearProfile L y * g τ) := by
  intro x t ht
  have hlin_cont : Continuous (fun y ↦ leftLinearProfile L y) := by
    simp_rw [leftLinearProfile_apply]
    exact continuous_const.sub (continuous_id.div_const L)
  refine ⟨fun τ _ ↦ ?_, ?_⟩
  · have hgτ : ContinuousOn (fun y ↦ leftLinearProfile L y * g τ) (Icc 0 L) :=
      (hlin_cont.mul continuous_const).continuousOn
    exact intervalIntegrable_oddPeriodicExtend hL hgτ _ _
  · let Φ₀ : ℝ → ℝ := PeriodicExtension.oddPeriodicExtend L (leftCubicProfile L)
    have hΦ₀ : ContDiff ℝ 1 Φ₀ :=
      PeriodicExtension.contDiff_oddPeriodicExtend_one hL
        ((contDiff_leftCubicProfile L).of_le one_le_two).contDiffOn
        (leftCubicProfile_zero L) (leftCubicProfile_length L)
    have hderiv_cont : Continuous (deriv Φ₀) := hΦ₀.continuous_deriv le_rfl
    have heq : ∀ τ, waveVelSolOp a
        (PeriodicExtension.oddPeriodicExtend L (fun y ↦ leftLinearProfile L y * g τ)) x (t - τ) =
        g τ * ((2 * a)⁻¹ *
          (deriv Φ₀ (x - a * (t - τ)) - deriv Φ₀ (x + a * (t - τ)))) := by
      intro τ
      have hsm : (fun y ↦ leftLinearProfile L y * g τ) = g τ • leftLinearProfile L := by
        ext y
        exact mul_comm _ _
      have hext : PeriodicExtension.oddPeriodicExtend L (fun y ↦ leftLinearProfile L y * g τ) =
          g τ • PeriodicExtension.oddPeriodicExtend L (leftLinearProfile L) := by
        ext ξ
        rw [hsm]
        exact PeriodicExtension.oddPeriodicExtend_smul L (g τ) (leftLinearProfile L) ξ
      rw [hext, waveVelSolOp_smul, waveVelSolOp_apply,
        intervalIntegral_oddPeriodicExtend_leftLinearProfile hL]
    simp_rw [heq]
    have hcont_rhs : ContinuousOn
        (fun τ ↦ g τ * ((2 * a)⁻¹ *
          (deriv Φ₀ (x - a * (t - τ)) - deriv Φ₀ (x + a * (t - τ))))) (uIcc 0 t) := by
      have hsub : uIcc 0 t ⊆ Icc 0 T := by
        rw [uIcc_of_le ht.1]
        exact Icc_subset_Icc_right ht.2
      have hm1 : Continuous fun τ ↦ deriv Φ₀ (x - a * (t - τ)) :=
        hderiv_cont.comp (continuous_const.sub (continuous_const.mul (continuous_const.sub
          continuous_id)))
      have hm2 : Continuous fun τ ↦ deriv Φ₀ (x + a * (t - τ)) :=
        hderiv_cont.comp (continuous_const.add (continuous_const.mul (continuous_const.sub
          continuous_id)))
      exact (hg.mono hsub).mul ((continuousOn_const).mul (hm1.sub hm2).continuousOn)
    exact hcont_rhs.intervalIntegrable

/-- Value of `oddPeriodicExtend L g` on `[L, 2 * L]` via odd reflection when `g 0 = g L = 0`. -/
theorem oddPeriodicExtend_eq_neg_reflect_Icc {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg0 : g 0 = 0) (hgL : g L = 0) {x : ℝ} (hx : x ∈ Icc L (2 * L)) :
    PeriodicExtension.oddPeriodicExtend L g x = -g (2 * L - x) := by
  have hper := PeriodicExtension.periodic_oddPeriodicExtend hL.ne' g
  have hodd := PeriodicExtension.odd_oddPeriodicExtend hL hg0 hgL
  have hshift : x - 2 * L + 2 * L = x := by ring
  have hmem : 2 * L - x ∈ Icc 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  calc PeriodicExtension.oddPeriodicExtend L g x
      = PeriodicExtension.oddPeriodicExtend L g (x - 2 * L) := by
          conv_lhs => rw [← hshift]
          exact hper (x - 2 * L)
    _ = -PeriodicExtension.oddPeriodicExtend L g (2 * L - x) := by
          have := hodd (2 * L - x)
          rw [show -(2 * L - x) = x - 2 * L by ring] at this
          exact this
    _ = -g (2 * L - x) := by
          rw [PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hgL hmem]

/-- Global joint continuity on `Icc 0 T ×ˢ univ` from `(2 * L)`-periodicity and continuity on
`Icc (-L) L` and `Icc 0 (2 * L)`. -/
theorem continuousOn_Icc_periodic_param {L T : ℝ} (hL : 0 < L) {H : ℝ → ℝ → ℝ}
    (hper : ∀ t ∈ Icc 0 T, Function.Periodic (H t) (2 * L))
    (hH_neg : ContinuousOn (uncurry H) (Icc 0 T ×ˢ Icc (-L) L))
    (hH_pos : ContinuousOn (uncurry H) (Icc 0 T ×ˢ Icc 0 (2 * L))) :
    ContinuousOn (uncurry H) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t₀, x₀⟩ ⟨ht₀, _⟩
  let k : ℤ := ⌊x₀ / (2 * L)⌋
  let shift : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, p.2 - (k : ℝ) * (2 * L))
  have hshift_cont : Continuous shift :=
    continuous_fst.prodMk (continuous_snd.sub continuous_const)
  have heq_shift : EqOn (uncurry H) (uncurry H ∘ shift) (Icc 0 T ×ˢ univ) := by
    rintro ⟨t, x⟩ ⟨ht, _⟩
    simp only [Function.comp_def, uncurry_apply_pair, shift]
    have hp := (hper t ht).int_mul (-k) x
    have hadd : x + ((-k : ℤ) : ℝ) * (2 * L) = x - (k : ℝ) * (2 * L) := by
      push_cast
      ring
    rw [← hadd, hp]
  have hx₀_mod : x₀ - (k : ℝ) * (2 * L) ∈ Ico 0 (2 * L) := by
    have h2L : (0 : ℝ) < 2 * L := by linarith
    have hfloor := Int.floor_le (x₀ / (2 * L))
    have hceil := Int.lt_floor_add_one (x₀ / (2 * L))
    have h1 : (k : ℝ) * (2 * L) ≤ x₀ := (le_div_iff₀ h2L).mp hfloor
    have h2 : x₀ < ((k : ℝ) + 1) * (2 * L) := (div_lt_iff₀ h2L).mp hceil
    exact ⟨by linarith, by linarith⟩
  by_cases hlt : x₀ - (k : ℝ) * (2 * L) < L
  · let U : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc ((k : ℝ) * (2 * L) - L) ((k : ℝ) * (2 * L) + L)
    have hU_mem : U ∈ 𝓝[Icc 0 T ×ˢ univ] (t₀, x₀) := by
      refine mem_nhdsWithin.mpr
        ⟨univ ×ˢ Ioo ((k : ℝ) * (2 * L) - L) ((k : ℝ) * (2 * L) + L),
          isOpen_univ.prod isOpen_Ioo,
          ⟨trivial, by linarith [hx₀_mod.1], by linarith⟩, ?_⟩
      rintro ⟨t, x⟩ ⟨⟨_, hx⟩, ⟨ht, _⟩⟩
      exact ⟨ht, hx.1.le, hx.2.le⟩
    have hcontU : ContinuousOn (uncurry H ∘ shift) U := by
      refine hH_neg.comp hshift_cont.continuousOn ?_
      rintro ⟨t, x⟩ ⟨ht, hx1, hx2⟩
      exact ⟨ht, by dsimp [shift]; linarith, by dsimp [shift]; linarith⟩
    have hpt := hcontU (t₀, x₀) ⟨ht₀, by linarith [hx₀_mod.1], by linarith⟩
    exact (hpt.mono_of_mem_nhdsWithin hU_mem).congr heq_shift (heq_shift ⟨ht₀, trivial⟩)
  · let U : Set (ℝ × ℝ) := Icc 0 T ×ˢ Icc ((k : ℝ) * (2 * L)) ((k : ℝ) * (2 * L) + 2 * L)
    have hge : L ≤ x₀ - (k : ℝ) * (2 * L) := not_lt.mp hlt
    have hU_mem : U ∈ 𝓝[Icc 0 T ×ˢ univ] (t₀, x₀) := by
      refine mem_nhdsWithin.mpr
        ⟨univ ×ˢ Ioo ((k : ℝ) * (2 * L)) ((k : ℝ) * (2 * L) + 2 * L),
          isOpen_univ.prod isOpen_Ioo,
          ⟨trivial, by linarith, by linarith [hx₀_mod.2]⟩, ?_⟩
      rintro ⟨t, x⟩ ⟨⟨_, hx⟩, ⟨ht, _⟩⟩
      exact ⟨ht, hx.1.le, hx.2.le⟩
    have hcontU : ContinuousOn (uncurry H ∘ shift) U := by
      refine hH_pos.comp hshift_cont.continuousOn ?_
      rintro ⟨t, x⟩ ⟨ht, hx1, hx2⟩
      exact ⟨ht, by dsimp [shift]; linarith, by dsimp [shift]; linarith⟩
    have hpt := hcontU (t₀, x₀) ⟨ht₀, by linarith, by linarith [hx₀_mod.2]⟩
    exact (hpt.mono_of_mem_nhdsWithin hU_mem).congr heq_shift (heq_shift ⟨ht₀, trivial⟩)

/-- Derivative of `oddPeriodicExtend L g` on `[0, L]` coincides with `derivWithin g (Icc 0 L)`. -/
theorem deriv_oddPeriodicExtend_Icc {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 L)) (hg0 : g 0 = 0) (hgL : g L = 0)
    {x : ℝ} (hx : x ∈ Icc 0 L) :
    deriv (PeriodicExtension.oddPeriodicExtend L g) x = derivWithin g (Icc 0 L) x := by
  have hG := (PeriodicExtension.contDiff_oddPeriodicExtend_one hL hg hg0 hgL).differentiable
    one_ne_zero
  have hdG : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (deriv (PeriodicExtension.oddPeriodicExtend L g) x) (Icc 0 L) x :=
    (hG x).hasDerivAt.hasDerivWithinAt
  have hdg : HasDerivWithinAt g (derivWithin g (Icc 0 L) x) (Icc 0 L) x :=
    (hg.differentiableOn one_ne_zero x hx).hasDerivWithinAt
  have hdg' : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (derivWithin g (Icc 0 L) x) (Icc 0 L) x :=
    hdg.congr (fun y hy ↦ PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hgL hy)
      (PeriodicExtension.eqOn_oddPeriodicExtend_Icc hL hgL hx)
  have hu := uniqueDiffOn_Icc hL x hx
  exact (hdG.derivWithin hu).symm.trans (hdg'.derivWithin hu)

/-- Derivative of `oddPeriodicExtend L g` on `[-L, 0]` equals `derivWithin g (Icc 0 L) (-x)`. -/
theorem deriv_oddPeriodicExtend_neg_Icc {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 L)) (hg0 : g 0 = 0) (hgL : g L = 0)
    {x : ℝ} (hx : x ∈ Icc (-L) 0) :
    deriv (PeriodicExtension.oddPeriodicExtend L g) x = derivWithin g (Icc 0 L) (-x) := by
  have hG := (PeriodicExtension.contDiff_oddPeriodicExtend_one hL hg hg0 hgL).differentiable
    one_ne_zero
  have hneg_lt : -L < (0 : ℝ) := by linarith
  have hdG : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (deriv (PeriodicExtension.oddPeriodicExtend L g) x) (Icc (-L) 0) x :=
    (hG x).hasDerivAt.hasDerivWithinAt
  have hx_mem : -x ∈ Icc 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdg : HasDerivWithinAt g (derivWithin g (Icc 0 L) (-x)) (Icc 0 L) (-x) :=
    (hg.differentiableOn one_ne_zero (-x) hx_mem).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ -y) (Icc (-L) 0) (Icc 0 L) := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hcomp : HasDerivWithinAt (fun y ↦ -g (-y))
      (derivWithin g (Icc 0 L) (-x)) (Icc (-L) 0) x := by
    have hc := ((hdg.comp x (hasDerivWithinAt_id x (Icc (-L) 0)).neg hmap).neg).congr_deriv
      (by ring)
    exact hc
  have hdg' : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (derivWithin g (Icc 0 L) (-x)) (Icc (-L) 0) x :=
    hcomp.congr (fun y hy ↦ PeriodicExtension.eqOn_oddPeriodicExtend_neg_Icc hL hg0 hy)
      (PeriodicExtension.eqOn_oddPeriodicExtend_neg_Icc hL hg0 hx)
  have hu := uniqueDiffOn_Icc hneg_lt x hx
  exact (hdG.derivWithin hu).symm.trans (hdg'.derivWithin hu)

/-- Derivative of `oddPeriodicExtend L g` on `[L, 2 * L]` equals
`derivWithin g (Icc 0 L) (2 * L - x)`. -/
theorem deriv_oddPeriodicExtend_Icc_right {L : ℝ} (hL : 0 < L) {g : ℝ → ℝ}
    (hg : ContDiffOn ℝ 1 g (Icc 0 L)) (hg0 : g 0 = 0) (hgL : g L = 0)
    {x : ℝ} (hx : x ∈ Icc L (2 * L)) :
    deriv (PeriodicExtension.oddPeriodicExtend L g) x = derivWithin g (Icc 0 L) (2 * L - x) := by
  have hG := (PeriodicExtension.contDiff_oddPeriodicExtend_one hL hg hg0 hgL).differentiable
    one_ne_zero
  have hL2 : L < 2 * L := by linarith
  have hdG : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (deriv (PeriodicExtension.oddPeriodicExtend L g) x) (Icc L (2 * L)) x :=
    (hG x).hasDerivAt.hasDerivWithinAt
  have hx_mem : 2 * L - x ∈ Icc 0 L := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have hdg : HasDerivWithinAt g (derivWithin g (Icc 0 L) (2 * L - x)) (Icc 0 L) (2 * L - x) :=
    (hg.differentiableOn one_ne_zero (2 * L - x) hx_mem).hasDerivWithinAt
  have hmap : MapsTo (fun y : ℝ ↦ 2 * L - y) (Icc L (2 * L)) (Icc 0 L) := fun y hy ↦
    ⟨by linarith [hy.2], by linarith [hy.1]⟩
  have hlin : HasDerivWithinAt (fun y : ℝ ↦ 2 * L - y) (-1) (Icc L (2 * L)) x :=
    ((hasDerivWithinAt_id x (Icc L (2 * L))).const_sub (2 * L)).congr_deriv (by ring)
  have hcomp : HasDerivWithinAt (fun y ↦ -g (2 * L - y))
      (derivWithin g (Icc 0 L) (2 * L - x)) (Icc L (2 * L)) x := by
    have hc := ((hdg.comp x hlin hmap).neg).congr_deriv (by ring)
    exact hc
  have hdg' : HasDerivWithinAt (PeriodicExtension.oddPeriodicExtend L g)
      (derivWithin g (Icc 0 L) (2 * L - x)) (Icc L (2 * L)) x :=
    hcomp.congr (fun y hy ↦ oddPeriodicExtend_eq_neg_reflect_Icc hL hg0 hgL hy)
      (oddPeriodicExtend_eq_neg_reflect_Icc hL hg0 hgL hx)
  have hu := uniqueDiffOn_Icc hL2 x hx
  exact (hdG.derivWithin hu).symm.trans (hdg'.derivWithin hu)

/-- Identification of second-order `Wave1D.timeDerivWithin` / `spaceDerivWithin` with open-interval
`deriv (deriv ...)` on `Ioo 0 T ×ˢ Ioo X_A X_B`. -/
theorem wave_within_eq_open_on_Ioo {T X_A X_B : ℝ}
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry fun t x ↦ u x t) (Icc 0 T ×ˢ Icc X_A X_B))
    {t x : ℝ} (ht : t ∈ Ioo 0 T) (hx : x ∈ Ioo X_A X_B) :
    Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s)) t x =
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t ∧
    Wave1D.spaceDerivWithin (Icc X_A X_B)
        (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun s y ↦ u y s)) t x =
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
  have hT : 0 < T := ht.1.trans ht.2
  have hAB : X_A < X_B := hx.1.trans hx.2
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
  have ht_nhds : Icc 0 T ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  have hx_nhds : Icc X_A X_B ∈ 𝓝 x := Icc_mem_nhds hx.1 hx.2
  have hdt_ev : (fun s ↦ Wave1D.timeDerivWithin (Icc 0 T) (fun r y ↦ u y r) s x) =ᶠ[𝓝 t]
      fun s ↦ deriv (fun r ↦ u x r) s := by
    filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
    have hd := Wave1D.hasDerivWithinAt_timeDerivWithin hu hI (Ioo_subset_Icc_self hs)
      (Ioo_subset_Icc_self hx)
    rw [Wave1D.timeDerivWithin_def, hd.derivWithin (hI s (Ioo_subset_Icc_self hs)),
      (hd.hasDerivAt (Icc_mem_nhds hs.1 hs.2)).deriv]
  have hdt2 : Wave1D.timeDerivWithin (Icc 0 T)
      (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s)) t x =
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t := by
    have h1 := ((Wave1D.hasDerivWithinAt_timeDerivWithin_time hu hI hΩ
      (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx)).hasDerivAt ht_nhds).deriv
    rw [← h1]
    exact Filter.EventuallyEq.deriv_eq hdt_ev
  have hdx_ev : (fun y ↦ Wave1D.spaceDerivWithin (Icc X_A X_B) (fun r z ↦ u z r) t y) =ᶠ[𝓝 x]
      fun y ↦ deriv (fun z ↦ u z t) y := by
    filter_upwards [Ioo_mem_nhds hx.1 hx.2] with y hy
    have hd := Wave1D.hasDerivWithinAt_spaceDerivWithin hu hΩ (Ioo_subset_Icc_self ht)
      (Ioo_subset_Icc_self hy)
    rw [Wave1D.spaceDerivWithin_def, hd.derivWithin (hΩ y (Ioo_subset_Icc_self hy)),
      (hd.hasDerivAt (Icc_mem_nhds hy.1 hy.2)).deriv]
  have hdx2 : Wave1D.spaceDerivWithin (Icc X_A X_B)
      (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun s y ↦ u y s)) t x =
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
    have h1 := ((Wave1D.hasDerivWithinAt_spaceDerivWithin_space hu hI hΩ
      (Ioo_subset_Icc_self ht) (Ioo_subset_Icc_self hx)).hasDerivAt hx_nhds).deriv
    rw [← h1]
    exact Filter.EventuallyEq.deriv_eq hdx_ev
  exact ⟨hdt2, hdx2⟩

/-- Extension of equality from the open rectangle `Ioo 0 T ×ˢ Ioo X_A X_B` to its closure
`Icc 0 T ×ˢ Icc X_A X_B` for jointly continuous functions. -/
theorem eqOn_Icc_of_open_continuousOn {T X_A X_B : ℝ} (hT : 0 < T) (hAB : X_A < X_B)
    {L R : ℝ × ℝ → ℝ} (hL : ContinuousOn L (Icc 0 T ×ˢ Icc X_A X_B))
    (hR : ContinuousOn R (Icc 0 T ×ˢ Icc X_A X_B))
    (heq : EqOn L R (Ioo 0 T ×ˢ Ioo X_A X_B)) :
    EqOn L R (Icc 0 T ×ˢ Icc X_A X_B) := by
  intro p hp
  have hsub : Ioo 0 T ×ˢ Ioo X_A X_B ⊆ Icc 0 T ×ˢ Icc X_A X_B :=
    prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self
  have hcl : closure (Ioo 0 T ×ˢ Ioo X_A X_B) = Icc 0 T ×ˢ Icc X_A X_B := by
    rw [closure_prod_eq, closure_Ioo hT.ne, closure_Ioo hAB.ne]
  have hmem : p ∈ closure (Ioo 0 T ×ˢ Ioo X_A X_B) := hcl ▸ hp
  have : (𝓝[Ioo 0 T ×ˢ Ioo X_A X_B] p).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hmem
  have htL : Tendsto L (𝓝[Ioo 0 T ×ˢ Ioo X_A X_B] p) (𝓝 (L p)) :=
    (hL p hp).mono_left (nhdsWithin_mono p hsub)
  have htR : Tendsto R (𝓝[Ioo 0 T ×ˢ Ioo X_A X_B] p) (𝓝 (R p)) :=
    (hR p hp).mono_left (nhdsWithin_mono p hsub)
  have hev : L =ᶠ[𝓝[Ioo 0 T ×ˢ Ioo X_A X_B] p] R :=
    eventually_nhdsWithin_of_forall fun q hq ↦ heq hq
  exact tendsto_nhds_unique htL (htR.congr' hev.symm)

/-- Promotion of an interior open-rectangle homogeneous wave PDE to `Wave1D.IsWave1DSolOn` on the
closed rectangle `Icc 0 T ×ˢ Icc X_A X_B`. -/
theorem isWave1DSolOn_Icc_of_open_hom {a T X_A X_B : ℝ} (hT : 0 < T) (hAB : X_A < X_B)
    {u : ℝ → ℝ → ℝ}
    (hu : ContDiffOn ℝ 2 (uncurry fun t x ↦ u x t) (Icc 0 T ×ˢ Icc X_A X_B))
    (hpde : ∀ x ∈ Ioo X_A X_B, ∀ t ∈ Ioo 0 T,
      deriv (fun s ↦ deriv (fun r ↦ u x r) s) t -
        a ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x = 0) :
    Wave1D.IsWave1DSolOn a (Icc 0 T) (Icc X_A X_B) (fun t x ↦ u x t) := by
  have hI : UniqueDiffOn ℝ (Icc 0 T) := uniqueDiffOn_Icc hT
  have hΩ : UniqueDiffOn ℝ (Icc X_A X_B) := uniqueDiffOn_Icc hAB
  refine ⟨hu, ?_⟩
  have heq_open : EqOn
      (uncurry (Wave1D.timeDerivWithin (Icc 0 T)
        (Wave1D.timeDerivWithin (Icc 0 T) (fun s y ↦ u y s))))
      (fun p ↦ a ^ 2 * Wave1D.spaceDerivWithin (Icc X_A X_B)
        (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun s y ↦ u y s)) p.1 p.2)
      (Ioo 0 T ×ˢ Ioo X_A X_B) := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    obtain ⟨hdt2, hdx2⟩ := wave_within_eq_open_on_Ioo hu ht hx
    dsimp only [uncurry_apply_pair]
    rw [hdt2, hdx2]
    exact sub_eq_zero.mp (hpde x hx t ht)
  have hcontL := Wave1D.continuousOn_timeDerivWithin_timeDerivWithin hu hI hΩ
  have hcontR : ContinuousOn
      (fun p : ℝ × ℝ ↦ a ^ 2 * Wave1D.spaceDerivWithin (Icc X_A X_B)
        (Wave1D.spaceDerivWithin (Icc X_A X_B) (fun s y ↦ u y s)) p.1 p.2)
      (Icc 0 T ×ˢ Icc X_A X_B) :=
    continuousOn_const.mul (Wave1D.continuousOn_spaceDerivWithin_spaceDerivWithin hu hI hΩ)
  have heq_closed := eqOn_Icc_of_open_continuousOn hT hAB hcontL hcontR heq_open
  intro t ht x hx
  exact @heq_closed (t, x) ⟨ht, hx⟩

/-- Invariance of `Wave1D.IsWave1DSolOn` under replacing the wave speed `a` by `|a|`. -/
theorem isWave1DSolOn_abs_iff (a : ℝ) (I Ω : Set ℝ) (u : ℝ → ℝ → ℝ) :
    Wave1D.IsWave1DSolOn |a| I Ω u ↔ Wave1D.IsWave1DSolOn a I Ω u := by
  simp [Wave1D.isWave1DSolOn_iff, sq_abs]

end Papers.arxiv_2405_17527

end

end
