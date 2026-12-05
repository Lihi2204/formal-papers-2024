module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexandre Guillemot, Pierre Lairez,
   "Validated numerics for algebraic path tracking", arXiv:2401.17973 (v1),
   https://arxiv.org/abs/2401.17973, DOI: https://doi.org/10.1145/3666000.3669673. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_17973.PathTrackingUniform

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Parametric Preconditioner Convergence and Interval Continuation

Formalizes parametric inverse-Jacobian preconditioner convergence (`tendsto_paramRefinePrecond`)
and the general continuation-interval connectedness and boundary dichotomy lemma
(`lem_track_interval`, Lemma 5.2, `path-continuation.tex:992-1038`) used in
both `algo:track` (`thm_track`) and `algo:track:fast` (`thm_track_fast`).

## Formalization Notes

None.
-/

public section

open Filter Metric NumericalAnalysis Set Topology
open scoped Matrix NNReal

namespace Papers.arxiv_2401_17973

noncomputable section

section ParametricPrecondAndContinuation

/-- Unchecked inverse-Jacobian preconditioners for `F_{t k}` at `y k` converge to
`(polyJac F s Z_s)⁻¹` whenever `t k → s`, `y k → Z_s`, `u k → 0`, and `det (polyJac F s Z_s)`
is invertible. -/
theorem tendsto_paramRefinePrecond {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {F : Set ℝ}
    (mInt : AdaptiveIntervalModel F) {s : ℝ} {Z_s : Fin n → ℂ}
    (hJs : IsUnit (polyJac F_circ.toMvPolynomial s Z_s).det)
    {t : ℕ → ℝ} {y : ℕ → Fin n → ℂ} {u : ℕ → ℝ}
    (hu0 : ∀ k, 0 < u k) (hu1 : ∀ k, u k < 1)
    (ht : Tendsto t atTop (𝓝 s)) (hy : Tendsto y atTop (𝓝 Z_s)) (hu : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k ↦ refinePrecond (F_circ.specializeParam (t k : ℂ)) mInt (u k)
        (hu0 k) (hu1 k) (y k))
      atTop (𝓝 (polyJac F_circ.toMvPolynomial s Z_s)⁻¹) := by
  set J_s := polyJac F_circ.toMvPolynomial s Z_s
  let M : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k i j ↦
    mInt.boxCMid (u k) (hu0 k) (hu1 k)
      ((F_circ.specializeParam (t k : ℂ)).evalJacBox mInt (u k) (hu0 k) (hu1 k)
        (singletonVecBox (y k)) i j)
  let J : ℕ → Matrix (Fin n) (Fin n) ℂ := fun k ↦ polyJac F_circ.toMvPolynomial (t k) (y k)
  set R₀ : ℝ := (|s| + 1) + (realInfNorm Z_s + 1)
  have hR₀ : 0 ≤ R₀ := by dsimp [R₀]; linarith [abs_nonneg s, realInfNorm_nonneg Z_s]
  have ht_ev : ∀ᶠ k in atTop, |t k| ≤ |s| + 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp ht) 1 zero_lt_one] with k hk
    rw [Real.dist_eq] at hk; linarith [abs_sub_abs_le_abs_sub (t k) s]
  have hy_ev : ∀ᶠ k in atTop, realInfNorm (y k) ≤ realInfNorm Z_s + 1 := by
    filter_upwards [(Metric.tendsto_nhds.mp hy) 1 zero_lt_one] with k hk
    have h1 : realInfNorm (y k - Z_s) ≤ 1 :=
      (realInfNorm_equiv_pi_norm (y k - Z_s)).1.trans (by simpa [dist_eq_norm] using hk.le)
    have htri := realInfNorm_add_le (y k - Z_s) Z_s
    rw [sub_add_cancel] at htri; linarith
  have hcons_ev : ∀ᶠ k in atTop, vecBoxNorm
      (Fin.cons (ComplexRectInterval.singleton (t k : ℂ)) (singletonVecBox (y k))) ≤ R₀ := by
    filter_upwards [ht_ev, hy_ev] with k htk hyk
    rw [vecBoxNorm_le_iff hR₀]; intro v
    refine Fin.cases (motive := fun w ↦
      (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.singleton (t k : ℂ)) (singletonVecBox (y k)) w).re.abs.hi ≤ R₀ ∧
      (Fin.cons (α := fun _ ↦ ComplexRectInterval)
        (ComplexRectInterval.singleton (t k : ℂ)) (singletonVecBox (y k)) w).im.abs.hi ≤ R₀)
      ?_ ?_ v
    · simp only [Fin.cons_zero, ComplexRectInterval.singleton_re, ComplexRectInterval.singleton_im,
        RealInterval.abs_hi_eq_max_abs, RealInterval.singleton_lo, RealInterval.singleton_hi,
        Complex.ofReal_re, Complex.ofReal_im, abs_zero, max_self]
      exact ⟨htk.trans (le_add_of_nonneg_right (by linarith [realInfNorm_nonneg Z_s])), hR₀⟩
    · intro j
      have hj := (vecBoxNorm_le_iff (realInfNorm_nonneg (y k))).mp
        (by rw [vecBoxNorm_singletonVecBox]) j
      exact ⟨hj.1.trans (by linarith [abs_nonneg s]), hj.2.trans (by linarith [abs_nonneg s])⟩
  have hJ_tendsto : Tendsto J atTop (𝓝 J_s) := by
    have hp : Tendsto (fun k ↦ (t k, y k)) atTop (𝓝 (s, Z_s)) := by
      rw [nhds_prod_eq]; exact ht.prodMk hy
    exact (continuous_polyJac F_circ.toMvPolynomial).continuousAt.tendsto.comp hp
  have hMJ_zero : Tendsto (fun k ↦ M k - J k) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    obtain ⟨L_j, hLj, hlip⟩ :=
      (F_circ.partialCircuit (Fin.succ j)).evalBox_lipschitz_on_bounded mInt hR₀
    have hnorm_le : ∀ᶠ k in atTop, ‖(M k - J k) i j‖ ≤ 2 * L_j * u k := by
      filter_upwards [hcons_ev] with k hk
      have hw := (hlip (hu0 k) (hu1 k) hk hk).1
      have hsw : vecBoxWidth
          (Fin.cons (ComplexRectInterval.singleton (t k : ℂ)) (singletonVecBox (y k))) = 0 :=
        le_antisymm ((vecBoxWidth_le_iff le_rfl).mpr fun v ↦
          Fin.cases (by simp [RealInterval.wid_singleton])
            (fun l ↦ by simp [singletonVecBox_apply, RealInterval.wid_singleton]) v)
          (vecBoxWidth_nonneg _)
      rw [hsw, zero_add] at hw
      have hw_ij := (vecBoxWidth_le_iff (mul_nonneg hLj (hu0 k).le)).mp hw i
      have hbox_eq : (F_circ.specializeParam (t k : ℂ)).evalJacBox mInt (u k) (hu0 k) (hu1 k)
          (singletonVecBox (y k)) i j =
          (F_circ.partialCircuit (Fin.succ j)).evalBox mInt (u k) (hu0 k) (hu1 k)
            (Fin.cons (ComplexRectInterval.singleton (t k : ℂ)) (singletonVecBox (y k))) i := by
        rw [← ofRealInterval_singleton, ← paramEvalJacBox_singleton, paramEvalJacBox_apply]
      have hM_mem : ((F_circ.partialCircuit (Fin.succ j)).evalBox mInt (u k) (hu0 k) (hu1 k)
          (Fin.cons (ComplexRectInterval.singleton (t k : ℂ)) (singletonVecBox (y k))) i).mem
          (M k i j) := by
        dsimp only [M]; rw [hbox_eq]; exact mInt.mem_boxCMid (hu0 k) (hu1 k) _
      have hJ_mem : ((F_circ.partialCircuit (Fin.succ j)).evalBox mInt (u k) (hu0 k) (hu1 k)
          (Fin.cons (ComplexRectInterval.singleton (t k : ℂ)) (singletonVecBox (y k))) i).mem
          (J k i j) := by
        have hmem := memMatBox_paramEvalJacBox F_circ mInt (hu0 k) (hu1 k)
          (T := RealInterval.singleton (t k)) ((RealInterval.mem_singleton _ _).mpr rfl)
          ((memVecBox_singletonVecBox_iff (y k) (y k)).mpr rfl) i j
        rwa [paramEvalJacBox_apply, ofRealInterval_singleton] at hmem
      have hre_m := hM_mem.1; have hre_j := hJ_mem.1
      have him_m := hM_mem.2; have him_j := hJ_mem.2
      rw [RealInterval.mem_def] at hre_m hre_j him_m him_j
      rw [RealInterval.wid_def, RealInterval.wid_def] at hw_ij
      have hre : |(M k i j - J k i j).re| ≤ L_j * u k := by
        rw [Complex.sub_re]; exact abs_le.mpr ⟨by linarith [hw_ij.1], by linarith [hw_ij.1]⟩
      have him : |(M k i j - J k i j).im| ≤ L_j * u k := by
        rw [Complex.sub_im]; exact abs_le.mpr ⟨by linarith [hw_ij.2], by linarith [hw_ij.2]⟩
      rw [Matrix.sub_apply]
      exact (Complex.norm_le_abs_re_add_abs_im _).trans (by linarith)
    exact squeeze_zero_norm' hnorm_le (by simpa using hu.const_mul (2 * L_j))
  have hM_tendsto : Tendsto M atTop (𝓝 J_s) := by simpa using hMJ_zero.add hJ_tendsto
  have hdet_ne : J_s.det ≠ 0 := isUnit_iff_ne_zero.mp hJs
  have hdet_tendsto : Tendsto (fun k ↦ (M k).det) atTop (𝓝 J_s.det) :=
    (Continuous.matrix_det continuous_id).tendsto J_s |>.comp hM_tendsto
  have hdet_ev : ∀ᶠ k in atTop, IsUnit (M k).det := by
    filter_upwards [hdet_tendsto.eventually_ne hdet_ne] with k hk
    exact isUnit_iff_ne_zero.mpr hk
  have hMinv_tendsto : Tendsto (fun k ↦ (M k)⁻¹) atTop (𝓝 J_s⁻¹) := by
    have hadj : Tendsto (fun k ↦ (M k).adjugate) atTop (𝓝 J_s.adjugate) :=
      (Continuous.matrix_adjugate continuous_id).tendsto J_s |>.comp hM_tendsto
    have hinv_eq : ∀ A : Matrix (Fin n) (Fin n) ℂ, A⁻¹ = (A.det)⁻¹ • A.adjugate := fun A ↦ by
      rw [Matrix.inv_def, Ring.inverse_eq_inv']
    simp_rw [hinv_eq]; exact (hdet_tendsto.inv₀ hdet_ne).smul hadj
  have hdiff_zero : Tendsto (fun k ↦ refinePrecond (F_circ.specializeParam (t k : ℂ)) mInt
      (u k) (hu0 k) (hu1 k) (y k) - (M k)⁻¹) atTop (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i ↦ tendsto_pi_nhds.mpr fun j ↦ ?_
    have hbound : ∀ᶠ k in atTop,
        ‖(refinePrecond (F_circ.specializeParam (t k : ℂ)) mInt (u k) (hu0 k) (hu1 k) (y k) -
          (M k)⁻¹) i j‖ ≤ 2 * u k := by
      filter_upwards [hdet_ev] with k hk
      rw [refinePrecond_def]
      set D := mInt.approxMatInv (u k) (hu0 k) (hu1 k) (M k) - (M k)⁻¹
      have hc := (singleton_complexBoxNorm_le_mat D i j).trans
        (mInt.approxMatInv_bound (hu0 k) (hu1 k) hk)
      simp only [singletonMatBox_apply, complexBoxNorm_def, ComplexRectInterval.singleton_re,
        ComplexRectInterval.singleton_im, RealInterval.abs_hi_eq_max_abs,
        RealInterval.singleton_lo, RealInterval.singleton_hi, max_self] at hc
      exact (Complex.norm_le_abs_re_add_abs_im _).trans
        (by linarith [(le_max_left _ _).trans hc, (le_max_right _ _).trans hc])
    exact squeeze_zero_norm' hbound (by simpa using hu.const_mul 2)
  simpa using hdiff_zero.add hMinv_tendsto

private lemma continuous_realInfNorm' (n : ℕ) :
    Continuous (fun z : Fin n → ℂ ↦ realInfNorm z) := by
  have h1 : Continuous (fun z : Fin n → ℂ ↦ ‖TauCeti.complexToRealPi (Fin n) z‖) :=
    continuous_norm.comp (TauCeti.complexToRealPi (Fin n)).continuous
  simpa [realInfNorm_def] using h1

private lemma mooreBox_param_spec {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {t r : ℝ}
    {x : Fin n → ℂ} {A : Matrix (Fin n) (Fin n) ℂ}
    (hm : IsMooreBox (polyMap F_circ.toMvPolynomial t) (polyJac F_circ.toMvPolynomial t)
      (7 / 8) x r A) :
    IsMooreBox (F_circ.specializeParam (t : ℂ)).eval
      (fun z ↦ TauCeti.jacobiMatrixAt (F_circ.specializeParam (t : ℂ)).toMvPolynomial z)
      (7 / 8) x r A := by
  have heq1 : (F_circ.specializeParam (t : ℂ)).eval = polyMap F_circ.toMvPolynomial t := by
    ext z i; rw [ArithCircuit.eval_specializeParam, polyMap_circuit_eq]
  have heq2 : (fun z ↦ TauCeti.jacobiMatrixAt (F_circ.specializeParam (t : ℂ)).toMvPolynomial z) =
      polyJac F_circ.toMvPolynomial t := by
    ext z i j; rw [ArithCircuit.jacobiMatrixAt_specializeParam, polyJac_circuit_eq]
  rwa [heq1, heq2]

/-- General single-step continuation lemma (`\label{lem:track}`, `path-continuation.tex:992-1038`)
along any continuous predictor curve `x_pred` on `T`: if `s ∈ T ∩ I`,
`realInfNorm (Z_s - x_pred s) ≤ r`, and `(x_pred t, r, A)` is a `(7/8)`-Moore box for `F_t` for
all `t ∈ T`, then `T ⊆ I` and for all `t ∈ T`, `Z_t` is the unique associated zero of
`(x_pred t, r, A)` for `F_t`. -/
theorem lem_track_interval {n : ℕ} (F_circ : ArithCircuit (n + 1) n) {ζ : Fin n → ℂ}
    {T : RealInterval} {s r : ℝ} {A : Matrix (Fin n) (Fin n) ℂ} {x_pred : ℝ → Fin n → ℂ}
    (hsT : T.mem s) (hsI : s ∈ maximalInterval F_circ.toMvPolynomial ζ)
    (hx_cont : ContinuousOn x_pred {t : ℝ | T.mem t})
    (hx_s : realInfNorm (maximalCurve F_circ.toMvPolynomial ζ s - x_pred s) ≤ r)
    (hm : ∀ t : ℝ, T.mem t → IsMooreBox (polyMap F_circ.toMvPolynomial t)
      (polyJac F_circ.toMvPolynomial t) (7 / 8) (x_pred t) r A) :
    ∀ t : ℝ, T.mem t →
      t ∈ maximalInterval F_circ.toMvPolynomial ζ ∧
      realInfNorm (maximalCurve F_circ.toMvPolynomial ζ t - x_pred t) ≤ (7 / 8 : ℝ) * r ∧
      (∀ ζ' : Fin n → ℂ, realInfNorm (ζ' - x_pred t) ≤ r →
        polyMap F_circ.toMvPolynomial t ζ' = 0 → ζ' = maximalCurve F_circ.toMvPolynomial ζ t) := by
  set p := F_circ.toMvPolynomial; set I := maximalInterval p ζ; set Z := maximalCurve p ζ
  have hr_pos : 0 < r := (hm s hsT).2.2.1
  have hsI_ex := hsI
  obtain ⟨I₀, ⟨γ₀, hbr₀⟩, _⟩ := hsI_ex
  have h0 : polyMap p 0 ζ = 0 := by
    have h := (hbr₀.2.2.2.2.2 0 hbr₀.2.2.1).1; rwa [hbr₀.2.2.2.2.1] at h
  have hdet0 : IsUnit (polyJac p 0 ζ).det := by
    have h := (hbr₀.2.2.2.2.2 0 hbr₀.2.2.1).2; rwa [hbr₀.2.2.2.2.1] at h
  set K_set : Set ℝ := {t : ℝ | T.mem t}
  have hK_eq : K_set = Set.Icc T.lo T.hi := by ext t; exact RealInterval.mem_def T t
  set S_set : Set ℝ := K_set ∩ I
  have hS_pre : IsPreconnected S_set :=
    isPreconnected_iff_ordConnected.mpr
      ((isPreconnected_iff_ordConnected.mp (by rw [hK_eq]; exact isPreconnected_Icc)).inter
        (isPreconnected_iff_ordConnected.mp (isPreconnected_maximalInterval p ζ)))
  have hps : PreconnectedSpace S_set := isPreconnected_iff_preconnectedSpace.mp hS_pre
  let J : Set S_set := {t : S_set | realInfNorm (Z t.1 - x_pred t.1) ≤ r}
  have hcont_fn : Continuous (fun t : S_set ↦ realInfNorm (Z t.1 - x_pred t.1)) :=
    (continuous_realInfNorm' n).comp
      (((continuousOn_maximalCurve p ζ).mono inter_subset_right).domRestrict.sub
        ((hx_cont.mono inter_subset_left).domRestrict))
  have hJ_closed : IsClosed J := isClosed_Iic.preimage hcont_fn
  have hJ_open : IsOpen J := by
    rw [isOpen_iff_mem_nhds]
    intro t ht
    obtain ⟨ζ_t, _, _, huniq, hloc, _⟩ := mooreBox_criterion (F_circ.specializeParam (t.1 : ℂ))
      (mooreBox_param_spec F_circ (hm t.1 t.2.1))
    have hZt_eq : Z t.1 = ζ_t := huniq (Z t.1) ht (by
      rw [ArithCircuit.eval_specializeParam, ← polyMap_circuit_eq]
      exact (maximalCurve_regular t.2.2).1)
    have hlt : realInfNorm (Z t.1 - x_pred t.1) < r := by
      rw [hZt_eq, realInfNorm_sub_comm]; exact hloc.trans_lt (by linarith)
    have hnhds : {w : S_set | realInfNorm (Z w.1 - x_pred w.1) < r} ∈ 𝓝 t :=
      (isOpen_Iio.preimage hcont_fn).mem_nhds hlt
    exact Filter.mem_of_superset hnhds fun w (hw : realInfNorm (Z w.1 - x_pred w.1) < r) ↦
      show w ∈ J from hw.le
  have hJ_univ : J = Set.univ := IsClopen.eq_univ ⟨hJ_closed, hJ_open⟩ ⟨⟨s, hsT, hsI⟩, hx_s⟩
  have hS_loc : ∀ t ∈ S_set,
      realInfNorm (Z t - x_pred t) ≤ (7 / 8 : ℝ) * r ∧
      (∀ ζ', realInfNorm (ζ' - x_pred t) ≤ r → polyMap p t ζ' = 0 → ζ' = Z t) ∧
      IsUnit (polyJac p t (Z t)).det ∧
      realInfMatNorm (polyJac p t (Z t))⁻¹ ≤ 8 * realInfMatNorm A := fun t htS ↦ by
    have hJt : realInfNorm (Z t - x_pred t) ≤ r :=
      show (⟨t, htS⟩ : S_set) ∈ J from hJ_univ.symm ▸ Set.mem_univ _
    obtain ⟨ζ_t, _, _, huniq, hloc, hpt⟩ := mooreBox_criterion (F_circ.specializeParam (t : ℂ))
      (mooreBox_param_spec F_circ (hm t htS.1))
    have hreg := maximalCurve_regular htS.2
    have hZt_eq : Z t = ζ_t := huniq (Z t) hJt (by
      rw [ArithCircuit.eval_specializeParam, ← polyMap_circuit_eq]; exact hreg.1)
    have huniq' : ∀ ζ', realInfNorm (ζ' - x_pred t) ≤ r → polyMap p t ζ' = 0 → ζ' = Z t := by
      intro ζ' hζ' hf'; rw [hZt_eq]; exact huniq ζ' hζ' (by
        rw [ArithCircuit.eval_specializeParam, ← polyMap_circuit_eq]; exact hf')
    have hloc' : realInfNorm (Z t - x_pred t) ≤ (7 / 8 : ℝ) * r := by
      rw [hZt_eq, realInfNorm_sub_comm]; exact hloc
    have hpt_Z := hpt (Z t) hJt
    have hjac_eq : TauCeti.jacobiMatrixAt (F_circ.specializeParam (t : ℂ)).toMvPolynomial (Z t) =
        polyJac p t (Z t) := by
      ext i j; rw [ArithCircuit.jacobiMatrixAt_specializeParam, polyJac_circuit_eq]
    rw [hjac_eq] at hpt_Z
    have hinv_bd : realInfMatNorm (polyJac p t (Z t))⁻¹ ≤ 8 * realInfMatNorm A := by
      have hid : (polyJac p t (Z t))⁻¹ = ((polyJac p t (Z t))⁻¹ * A⁻¹) * A := by
        rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul A hpt_Z.1, Matrix.mul_one]
      have hmul : ∀ M₁ M₂ : Matrix (Fin n) (Fin n) ℂ,
          realInfMatNorm (M₁ * M₂) ≤ realInfMatNorm M₁ * realInfMatNorm M₂ := fun M₁ M₂ ↦ by
        rw [realInfMatNorm_def, realInfMatNorm_def, realInfMatNorm_def, complexMatCLM_mul]
        exact ContinuousLinearMap.opNorm_comp_le _ _
      rw [hid]; refine (hmul _ _).trans (mul_le_mul_of_nonneg_right ?_ (realInfMatNorm_nonneg A))
      exact hpt_Z.2.2.1.trans (by norm_num)
    exact ⟨hloc', huniq', hreg.2, hinv_bd⟩
  have hno_bad_interval : ∀ {b : ℝ} {W : Set ℝ}, b ∈ closure I \ I →
      (𝓝[W] b).NeBot → (∀ t ∈ W, t ∈ S_set) → False := by
    intro b W hb hWne hWS
    have : (𝓝[W] b).NeBot := hWne
    have hle : 𝓝[W] b ≤ 𝓝[I] b := nhdsWithin_mono b fun t ht ↦ (hWS t ht).2
    have hK_cpt : IsCompact K_set := by rw [hK_eq]; exact isCompact_Icc
    obtain ⟨M_x, hMx⟩ :=
      (hK_cpt.image_of_continuousOn
        ((continuous_realInfNorm' n).comp_continuousOn hx_cont)).bddAbove
    rcases maximalCurve_boundary_dichotomy h0 hdet0 hb with h_blow | h_det0
    · have hbd : ∀ᶠ t in 𝓝[W] b, realInfNorm (Z t) ≤ M_x + r :=
        eventually_nhdsWithin_of_forall fun t ht ↦ by
          have htS := hWS t ht
          have htri := realInfNorm_add_le (Z t - x_pred t) (x_pred t)
          rw [sub_add_cancel] at htri
          have hx_le : realInfNorm (x_pred t) ≤ M_x := hMx ⟨t, htS.1, rfl⟩
          linarith [(hS_loc t htS).1]
      have htop := (Filter.tendsto_atTop.mp (h_blow.mono_left hle)) (M_x + r + 1)
      obtain ⟨_, ht1, ht2⟩ := (hbd.and htop).exists
      linarith
    · set M_inv := 8 * realInfMatNorm A
      have hM_inv0 : 0 ≤ M_inv := mul_nonneg (by norm_num) (realInfMatNorm_nonneg A)
      let B_set : Set (Matrix (Fin n) (Fin n) ℂ) :=
        Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : ℂ) (2 * M_inv)
      have hball_cpt : IsCompact B_set :=
        isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall _ _
      obtain ⟨D_max, hD⟩ :=
        (hball_cpt.image (Continuous.matrix_det continuous_id |>.norm)).bddAbove
      have hD0 : 0 ≤ D_max := by
        have h0mem : (0 : Matrix (Fin n) (Fin n) ℂ) ∈ B_set := fun _ _ _ _ ↦ by
          rw [Metric.mem_closedBall, dist_eq_norm, Matrix.zero_apply, sub_zero, norm_zero]
          exact mul_nonneg zero_le_two hM_inv0
        exact (norm_nonneg _).trans (hD ⟨0, h0mem, rfl⟩)
      have hbd_det : ∀ᶠ t in 𝓝[W] b, 1 ≤ D_max * ‖(polyJac p t (Z t)).det‖ :=
        eventually_nhdsWithin_of_forall fun t ht ↦ by
          have htS := hWS t ht
          obtain ⟨_, _, hreg_t, hinv_t⟩ := hS_loc t htS
          have hB_mem : (polyJac p t (Z t))⁻¹ ∈ B_set := fun i _ j _ ↦ by
            rw [Metric.mem_closedBall, dist_zero_right]
            have hej : realInfNorm (Pi.single j (1 : ℂ) : Fin n → ℂ) ≤ 1 := by
              rw [realInfNorm_le_iff zero_le_one]; intro l; by_cases hlj : l = j <;> simp [hlj]
            have hcol := (realInfNorm_mulVec_le (polyJac p t (Z t))⁻¹ _).trans
              (mul_le_of_le_one_right (realInfMatNorm_nonneg _) hej)
            have hcol_e : ((polyJac p t (Z t))⁻¹ *ᵥ Pi.single j (1 : ℂ)) i =
                (polyJac p t (Z t))⁻¹ i j := by simp [Matrix.mulVec_single]
            have hre := (abs_re_le_realInfNorm _ i).trans (hcol.trans hinv_t)
            have him := (abs_im_le_realInfNorm _ i).trans (hcol.trans hinv_t)
            rw [hcol_e] at hre him
            exact (Complex.norm_le_abs_re_add_abs_im _).trans (by dsimp [M_inv]; linarith)
          have hdet_le : ‖(polyJac p t (Z t))⁻¹.det‖ ≤ D_max :=
            hD ⟨(polyJac p t (Z t))⁻¹, hB_mem, rfl⟩
          have hmul1 : (polyJac p t (Z t))⁻¹.det * (polyJac p t (Z t)).det = 1 := by
            rw [← Matrix.det_mul, Matrix.nonsing_inv_mul _ hreg_t, Matrix.det_one]
          have hnorm1 : (1 : ℝ) = ‖(polyJac p t (Z t))⁻¹.det‖ * ‖(polyJac p t (Z t)).det‖ := by
            rw [← norm_mul, hmul1, norm_one]
          rw [hnorm1]; exact mul_le_mul_of_nonneg_right hdet_le (norm_nonneg _)
      have hdet_norm : Tendsto (fun t ↦ D_max * ‖(polyJac p t (Z t)).det‖) (𝓝[W] b) (𝓝 0) := by
        simpa using ((h_det0.mono_left hle).norm).const_mul D_max
      have hsmall := (Metric.tendsto_nhds.mp hdet_norm) (1 / 2 : ℝ) (by norm_num)
      obtain ⟨_, hge1, hlt⟩ := (hbd_det.and hsmall).exists
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hD0 (norm_nonneg _))] at hlt
      linarith
  have hK_sub_I : ∀ t : ℝ, T.mem t → t ∈ I := fun t htT ↦ by
    by_contra htI
    rcases lt_trichotomy t s with hts | rfl | hst
    · let E : Set ℝ := Set.Icc t s ∩ Iᶜ
      have hE_ne : E.Nonempty := ⟨t, ⟨le_rfl, hts.le⟩, htI⟩
      have hE_cl : IsClosed E := isClosed_Icc.inter (isOpen_maximalInterval p ζ).isClosed_compl
      set b := sSup E
      have hbE : b ∈ E := hE_cl.csSup_mem hE_ne (bddAbove_Icc.mono inter_subset_left)
      have hb_notI : b ∉ I := hbE.2
      have hb_lt : b < s := lt_of_le_of_ne hbE.1.2 fun h ↦ hb_notI (h ▸ hsI)
      have hWS : ∀ w ∈ Set.Ioo b s, w ∈ S_set := fun w ⟨hbw, hws⟩ ↦ by
        refine ⟨?_, ?_⟩
        · dsimp only [K_set]; rw [Set.mem_ofPred_eq, RealInterval.mem_def]
          rw [RealInterval.mem_def] at htT hsT
          exact ⟨htT.1.trans (hbE.1.1.trans hbw.le), hws.le.trans hsT.2⟩
        · by_contra hwI
          exact absurd (le_csSup (bddAbove_Icc.mono inter_subset_left)
            ⟨⟨hbE.1.1.trans hbw.le, hws.le⟩, hwI⟩) (not_le_of_gt hbw)
      have hb_clW : b ∈ closure (Set.Ioo b s) := by
        rw [closure_Ioo hb_lt.ne]; exact left_mem_Icc.mpr hb_lt.le
      have hb_clI : b ∈ closure I :=
        closure_mono (fun w hw ↦ (hWS w hw).2) hb_clW
      exact hno_bad_interval ⟨hb_clI, hb_notI⟩
        (mem_closure_iff_nhdsWithin_neBot.mp hb_clW) hWS
    · exact htI hsI
    · let E : Set ℝ := Set.Icc s t ∩ Iᶜ
      have hE_ne : E.Nonempty := ⟨t, ⟨hst.le, le_rfl⟩, htI⟩
      have hE_cl : IsClosed E := isClosed_Icc.inter (isOpen_maximalInterval p ζ).isClosed_compl
      set b := sInf E
      have hbE : b ∈ E := hE_cl.csInf_mem hE_ne (bddBelow_Icc.mono inter_subset_left)
      have hb_notI : b ∉ I := hbE.2
      have hsb : s < b := lt_of_le_of_ne hbE.1.1 fun h ↦ hb_notI (h.symm ▸ hsI)
      have hWS : ∀ w ∈ Set.Ioo s b, w ∈ S_set := fun w ⟨hsw, hwb⟩ ↦ by
        refine ⟨?_, ?_⟩
        · dsimp only [K_set]; rw [Set.mem_ofPred_eq, RealInterval.mem_def]
          rw [RealInterval.mem_def] at htT hsT
          exact ⟨hsT.1.trans hsw.le, (hwb.le.trans hbE.1.2).trans htT.2⟩
        · by_contra hwI
          exact absurd (csInf_le (bddBelow_Icc.mono inter_subset_left)
            ⟨⟨hsw.le, hwb.le.trans hbE.1.2⟩, hwI⟩) (not_le_of_gt hwb)
      have hb_clW : b ∈ closure (Set.Ioo s b) := by
        rw [closure_Ioo hsb.ne]; exact right_mem_Icc.mpr hsb.le
      have hb_clI : b ∈ closure I :=
        closure_mono (fun w hw ↦ (hWS w hw).2) hb_clW
      exact hno_bad_interval ⟨hb_clI, hb_notI⟩
        (mem_closure_iff_nhdsWithin_neBot.mp hb_clW) hWS
  exact fun t htT ↦ have htI := hK_sub_I t htT; ⟨htI, (hS_loc t ⟨htT, htI⟩).1,
    (hS_loc t ⟨htT, htI⟩).2.1⟩

end ParametricPrecondAndContinuation

end

end Papers.arxiv_2401_17973
