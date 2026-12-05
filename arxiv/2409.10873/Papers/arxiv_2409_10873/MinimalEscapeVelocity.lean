module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingxuan Zhang, "Spectral localization
   estimates for abstract linear Schr\"odinger equations", arXiv:2409.10873,
   https://arxiv.org/abs/2409.10873. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_10873.MainResults

/-!
# Forward-Time Localization, Minimal Escape Velocity, and Annular Confinement

This module proves the forward-time (`t > 0`) ASTLO-to-projection theorem (`thmAP_nonneg`) for
arbitrary signed commutator velocity bounds `κ < c`, and uses it to derive the minimal escape
velocity bounds (`thmMain_lower`, `thmMain_lower_apply`) and annular spectral confinement
(`thmMain_annular`) from Remark 2.4 of Jingxuan Zhang, *"Spectral localization estimates for
abstract linear Schrödinger equations"*, `arXiv:2409.10873v1`, in Lean with standard axioms.

## Main declarations

* `thmAP_nonneg`: forward-time (`t > 0`) spectral localization estimate allowing arbitrary real
  `κ < c`.
* `thmMain_lower`, `thmMain_lower_apply`: minimal escape velocity operator and state-level bounds
  under `θ • 1 ≤ i [H₀, φ]` (`ϑ < θ`).
* `thmMain_annular`: two-sided annular confinement inside `1_{(a + ϑ t, b + c t)}(φ)` for states
  initially supported in `(a, b)` (`a < b`).

## Source correspondence

* Section 2.1, Remark 2.4 (`MVENonLoc7.tex`, lines 599–606).
-/

public section

noncomputable section

namespace Papers.arxiv_2409_10873

open Complex Filter Function MeasureTheory Set Topology TauCeti
open scoped InnerProductSpace LinearPMap ContDiff BigOperators Interval

/-! ### 1. Operator-Inequality and PVM Helpers -/

section Helpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma real_smul_le_real_smul_of_nonneg {P : H →L[ℂ] H} (hP : 0 ≤ P)
    {a b : ℝ} (hab : a ≤ b) : (a : ℂ) • P ≤ (b : ℂ) • P := by
  have h := smul_le_smul_of_nonneg_left hP (sub_nonneg.mpr hab)
  rw [smul_zero, Complex.ofReal_sub, sub_smul, sub_nonneg] at h
  exact h

omit [CompleteSpace H] in
private lemma re_inner_le_of_le {A B : H →L[ℂ] H} (hAB : A ≤ B) (x : H) :
    (⟪x, A x⟫_ℂ).re ≤ (⟪x, B x⟫_ℂ).re := by
  have hpos := (ContinuousLinearMap.le_def.mp hAB).re_inner_nonneg_right x
  rw [sub_apply, inner_sub_right, RCLike.re_to_complex, Complex.sub_re] at hpos
  linarith

private lemma isSelfAdjoint_real_smul {A : H →L[ℂ] H} (hA : _root_.IsSelfAdjoint A) (r : ℝ) :
    _root_.IsSelfAdjoint ((r : ℂ) • A) := by
  change star ((r : ℂ) • A) = (r : ℂ) • A
  rw [star_smul, RCLike.star_def, Complex.conj_ofReal, hA.star_eq]

private lemma pvm_proj_mono' (P : ProjValMeasure ℝ H) {B C : Set ℝ}
    (hB : MeasurableSet B) (hC : MeasurableSet C) (hBC : B ⊆ C) :
    P.proj B hB ≤ P.proj C hC := by
  rw [ContinuousLinearMap.le_def]
  have hu := P.proj_union hB (hC.diff hB) disjoint_sdiff_self_right
  rw [P.proj_congr (Set.union_sdiff_cancel hBC) (hB.union (hC.diff hB)) hC] at hu
  rw [show P.proj C hC - P.proj B hB = P.proj (C \ B) (hC.diff hB) by
    linear_combination (norm := module) hu]
  exact P.isPositive_proj (C \ B) (hC.diff hB)

private lemma pvm_proj_union_le (P : ProjValMeasure ℝ H) {B C : Set ℝ}
    (hB : MeasurableSet B) (hC : MeasurableSet C) :
    P.proj (B ∪ C) (hB.union hC) ≤ P.proj B hB + P.proj C hC := by
  have hu := P.proj_union hB (hC.diff hB) disjoint_sdiff_self_right
  rw [P.proj_congr Set.union_sdiff_self (hB.union (hC.diff hB)) (hB.union hC)] at hu
  rw [hu]
  exact add_le_add le_rfl (pvm_proj_mono' P (hC.diff hB) hC Set.sdiff_subset)

end Helpers

/-! ### 2. Forward-Time Localization, Minimal Escape Velocity, and Annular Confinement -/

section MinimalEscapeVelocity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Forward-time (`t > 0`) spectral localization propagation estimate derived directly from
`thmME_nonneg` and `IsAstloCutoff.propGeo`, allowing arbitrary signed `κ < c`. -/
theorem thmAP_nonneg {U : ℝ → ℝ → H →L[ℂ] H}
    (hU₀ : U 0 0 = 1) (hU_norm : ∀ r, ‖U r 0‖ ≤ 1)
    (hU_cont : ∀ z : H, Continuous (fun r : ℝ ↦ U r 0 z))
    {φ : H →ₗ.[ℂ] H} {hφ : IsSelfAdjoint φ} {n : ℕ} (hn : 1 ≤ n)
    {κ c C_V : ℝ} {G : ℝ → ℝ} (hc : κ < c) (hCV : 0 ≤ C_V)
    (hG_nn : ∀ r, 0 ≤ G r) (hG_int : Integrable G volume) (hG_le : ∫ r : ℝ, G r ≤ C_V)
    (hrme : ∀ c' > κ, IsDifferentialRME U φ hφ n κ c' G) :
    ∃ C > 0, ∀ t : ℝ, 0 < t →
      LinearPMap.heisenbergEvol U t 0 (spectralUpperProj φ hφ (c * t)) ≤
        spectralUpperProj φ hφ 0 +
          ((C * t⁻¹ : ℝ) : ℂ) •
            (spectralUpperProj φ hφ 0 + (C_V : ℂ) • (1 : H →L[ℂ] H)) +
          ((C * (t⁻¹) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  set δ : ℝ := (c - κ) / 3
  have hδ : 0 < δ := by dsimp only [δ]; linarith
  set c' : ℝ := κ + δ
  have hc' : κ < c' := by dsimp only [c']; linarith
  have hgap : 0 < c - c' := by dsimp only [c', δ]; linarith
  let χ : ℝ → ℝ := stdAstloCutoff δ
  have hχ : IsAstloCutoff δ χ := isAstloCutoff_stdAstloCutoff hδ
  have hχ_ne : ∃ x, χ x ≠ 0 := stdAstloCutoff_ne_zero hδ
  have hc'_sub : c' - κ = δ := by dsimp only [c']; ring
  obtain ⟨C₁, hC₁, ξ, hξ, -, h_est⟩ := thmME_nonneg hU₀ hU_norm hU_cont hn hc' hCV
    hG_nn hG_int hG_le (hrme c' hc') (hc'_sub ▸ hχ)
  set Mχ : ℝ := sSup (Set.range χ)
  have hMχ_pos : 0 < Mχ := (stdAstloCutoff_pos_at_delta hδ).trans_le
    (le_csSup ⟨max (χ δ) 0, by rintro _ ⟨x, rfl⟩; exact hχ.le_at_delta x⟩ ⟨δ, rfl⟩)
  set Mξ : ℝ := max (ξ δ) 0
  have hMξ_nn : 0 ≤ Mξ := le_max_right _ _
  set η : ℝ := c - c'
  have hη : 0 < η := hgap
  set C₀ : ℝ := max (Mχ⁻¹ * C₁ * (Mξ + 1) * δ) (Mχ⁻¹ * C₁ * δ ^ (n + 1))
  set C : ℝ := max (C₀ * η⁻¹) (C₀ * (η⁻¹) ^ (n + 1))
  have hC₀_pos : 0 < C₀ := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  refine ⟨C, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun t ht ↦ ?_⟩
  have hft : c' * |t| < c * t := by
    rw [abs_of_pos ht]; exact mul_lt_mul_of_pos_right (by linarith) ht
  set Δ : ℝ := c * t - c' * |t|
  have hΔ_eq : Δ = η * t := by dsimp only [Δ, η]; rw [abs_of_pos ht]; ring
  have hΔ : 0 < Δ := by rw [hΔ_eq]; exact mul_pos hη ht
  set s : ℝ := δ⁻¹ * Δ
  have hs : 0 < s := mul_pos (inv_pos.mpr hδ) hΔ
  have hs_inv : s⁻¹ = δ * Δ⁻¹ := by dsimp only [s]; rw [mul_inv, inv_inv]
  obtain ⟨hgeo0, hgeot⟩ := hχ.propGeo hχ_ne φ hφ hδ hft
  have hξ_proj : scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le ≤
      (Mξ : ℂ) • spectralUpperProj φ hφ 0 :=
    scaledOp_zero_le_smul_spectralUpperProj φ hφ hs hξ.measurable hξ.exists_abs_le
      ((subset_tsupport ξ).trans (hc'_sub ▸ hξ).tsupport_subset) hMξ_nn (hc'_sub ▸ hξ).le_at_delta
  have hevol_le : LinearPMap.heisenbergEvol U t 0 (spectralUpperProj φ hφ (c * t)) ≤
      ((Mχ⁻¹ : ℝ) : ℂ) • LinearPMap.heisenbergEvol U t 0
        (astlo φ hφ c' s t χ hχ.measurable hχ.exists_abs_le) := by
    refine (LinearPMap.heisenbergEvol_mono U t 0 hgeot).trans_eq ?_
    ext z; simp [LinearPMap.heisenbergEvol_apply, Mχ, s, Δ]
  have hscaled_me := smul_le_smul_of_nonneg_left (h_est s hs t ht.le) (inv_nonneg.mpr hMχ_pos.le)
  rw [smul_add, smul_add, smul_smul, smul_smul, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    at hscaled_me
  have hone_nn : (0 : H →L[ℂ] H) ≤ 1 :=
    ContinuousLinearMap.nonneg_iff_isPositive.mpr ContinuousLinearMap.isPositive_one
  have hterm1 : ((Mχ⁻¹ * (C₁ * s⁻¹) : ℝ) : ℂ) •
      scaledOp φ hφ s 0 ξ hξ.measurable hξ.exists_abs_le ≤
      ((C * t⁻¹ : ℝ) : ℂ) • spectralUpperProj φ hφ 0 := by
    have h1 := smul_le_smul_of_nonneg_left hξ_proj (show 0 ≤ Mχ⁻¹ * (C₁ * s⁻¹) by positivity)
    rw [smul_smul, ← Complex.ofReal_mul] at h1
    refine h1.trans (real_smul_le_real_smul_of_nonneg (spectralUpperProj_nonneg φ hφ 0) ?_)
    have hleC₀ : Mχ⁻¹ * C₁ * Mξ * δ ≤ C₀ :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) hδ.le).trans (le_max_left _ _)
    rw [hs_inv, hΔ_eq, mul_inv]
    calc Mχ⁻¹ * (C₁ * (δ * (η⁻¹ * t⁻¹))) * Mξ
        = (Mχ⁻¹ * C₁ * Mξ * δ) * η⁻¹ * t⁻¹ := by ring
      _ ≤ C₀ * η⁻¹ * t⁻¹ := by gcongr
      _ ≤ C * t⁻¹ := mul_le_mul_of_nonneg_right (le_max_left _ _) (inv_nonneg.mpr ht.le)
  have hterm2 : ((Mχ⁻¹ * (C₁ * s⁻¹ * ((s⁻¹) ^ n * |t| + C_V)) : ℝ) : ℂ) • (1 : H →L[ℂ] H) ≤
      ((C * t⁻¹ * C_V + C * (t⁻¹) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    refine real_smul_le_real_smul_of_nonneg hone_nn ?_
    have hleC₁ : Mχ⁻¹ * C₁ * δ ≤ C₀ :=
      (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right (by positivity) (by linarith)) hδ.le).trans (le_max_left _ _)
    have hleC₂ : Mχ⁻¹ * C₁ * δ ^ (n + 1) ≤ C₀ := le_max_right _ _
    rw [hs_inv, abs_of_pos ht, hΔ_eq, mul_inv]
    have hpow : Mχ⁻¹ * (C₁ * (δ * (η⁻¹ * t⁻¹)) * ((δ * (η⁻¹ * t⁻¹)) ^ n * t + C_V)) =
        (Mχ⁻¹ * C₁ * δ) * η⁻¹ * t⁻¹ * C_V +
          (Mχ⁻¹ * C₁ * δ ^ (n + 1)) * (η⁻¹) ^ (n + 1) * (t * (t⁻¹) ^ (n + 1)) := by
      rw [mul_pow, mul_pow, pow_succ (t⁻¹) n, pow_succ (η⁻¹) n, pow_succ δ n]; ring
    have htt : t * (t⁻¹) ^ (n + 1) = (t⁻¹) ^ n := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
    rw [hpow, htt]
    have hb1 : (Mχ⁻¹ * C₁ * δ) * η⁻¹ * t⁻¹ * C_V ≤ C * t⁻¹ * C_V := by
      have := mul_le_mul_of_nonneg_right hleC₁ (inv_nonneg.mpr hη.le)
      have := this.trans (le_max_left (C₀ * η⁻¹) (C₀ * (η⁻¹) ^ (n + 1)))
      gcongr
    have hb2 : (Mχ⁻¹ * C₁ * δ ^ (n + 1)) * (η⁻¹) ^ (n + 1) * (t⁻¹) ^ n ≤ C * (t⁻¹) ^ n := by
      have := mul_le_mul_of_nonneg_right hleC₂ (pow_nonneg (inv_nonneg.mpr hη.le) (n + 1))
      have := this.trans (le_max_right (C₀ * η⁻¹) (C₀ * (η⁻¹) ^ (n + 1)))
      gcongr
    exact add_le_add hb1 hb2
  refine hevol_le.trans (hscaled_me.trans ?_)
  refine (add_le_add (add_le_add hgeo0 hterm1) hterm2).trans_eq ?_
  rw [smul_add, smul_smul, ← Complex.ofReal_mul, Complex.ofReal_add, add_smul]; abel

/-- **Remark 2.4 (Minimal escape velocity propagation bound, forward-time `t > 0`):**
under `θ • 1 ≤ i [H₀, φ]` (`θ : ℝ`), `[V(t), φ] = 0`, and `(C2)` up to order `n + 1`, for every
`ϑ < θ` and `a : ℝ` there exists `C > 0` such that for all `t > 0`,
`α_t(P_{a + ϑ t}^-) ≤ P_a^- + C t⁻¹ P_a^- + C t⁻ⁿ`. -/
theorem thmMain_lower {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) 0)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {θ ϑ : ℝ} (h_low : (θ : ℂ) • (1 : H →L[ℂ] H) ≤ (I : ℂ) • B 1) (hϑ : ϑ < θ) (a : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t →
      LinearPMap.heisenbergEvol
          (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb) t 0
          (spectralLowerProj φ hφ (a + ϑ * t)) ≤
        spectralLowerProj φ hφ a +
          ((C * t⁻¹ : ℝ) : ℂ) • spectralLowerProj φ hφ a +
          ((C * (t⁻¹) ^ n : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
  let ψ : H →ₗ.[ℂ] H := shiftOp (-φ) (-a)
  have hψ : IsSelfAdjoint ψ := isSelfAdjoint_shiftOp (isSelfAdjoint_neg hφ) (-a)
  have hinv_ψ : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, ψ.resolvent z x ∈ H₀.domain :=
    resolvent_inv_shiftOp (isSelfAdjoint_neg hφ) (resolvent_inv_neg_ref hφ hinv) (-a)
  let B_ψ : ℕ → H →L[ℂ] H := fun k ↦ (-1 : ℂ) ^ k • B k
  have hHB_ψ : LinearPMap.HasBoundedFormCommutator ψ H₀ (B_ψ 1) := by
    have h1 : LinearPMap.HasBoundedFormCommutator (-φ) H₀ (B_ψ 1) := by
      simpa [B_ψ] using hasBoundedFormCommutator_neg_ref hHB
    exact hasBoundedFormCommutator_shiftOp hH₀.isFormalAdjoint h1 (-a)
  have hB_ψ : LinearPMap.IsIteratedCommutatorSeq ψ B_ψ n :=
    isIteratedCommutatorSeq_shiftOp (isIteratedCommutatorSeq_neg_ref hB) (-a)
  have hBV_ψ : ∀ τ, LinearPMap.HasBoundedCommutatorCLM ψ (V τ) 0 := fun τ ↦ by
    have h1 : LinearPMap.HasBoundedCommutatorCLM (-φ) (V τ) 0 := by
      simpa using hasBoundedCommutatorCLM_neg_ref (hBV τ)
    exact hasBoundedCommutatorCLM_shiftOp h1 (-a)
  have hIB1_sa : _root_.IsSelfAdjoint ((I : ℂ) • B 1) := by
    have hdiff_sa : _root_.IsSelfAdjoint ((I : ℂ) • B 1 - (θ : ℂ) • (1 : H →L[ℂ] H)) :=
      (ContinuousLinearMap.le_def.mp h_low).isSelfAdjoint
    have h1_sa : _root_.IsSelfAdjoint ((θ : ℂ) • (1 : H →L[ℂ] H)) :=
      isSelfAdjoint_real_smul (_root_.IsSelfAdjoint.one (H →L[ℂ] H)) θ
    simpa using hdiff_sa.add h1_sa
  have hκ_sym : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((I : ℂ) • B_ψ 1 + ((I : ℂ) • B_ψ 1).adjoint) ≤
      ((-θ : ℝ) : ℂ) • (1 : H →L[ℂ] H) := by
    have hBψ1_eq : (I : ℂ) • B_ψ 1 = -((I : ℂ) • B 1) := by
      dsimp only [B_ψ]; rw [pow_one, neg_one_smul, smul_neg]
    have hadj : ((I : ℂ) • B_ψ 1).adjoint = (I : ℂ) • B_ψ 1 :=
      ContinuousLinearMap.isSelfAdjoint_iff'.mp (hBψ1_eq ▸ hIB1_sa.neg)
    have hhalf : (((2 : ℝ)⁻¹ : ℝ) : ℂ) • ((I : ℂ) • B_ψ 1 + ((I : ℂ) • B_ψ 1).adjoint) =
        -((I : ℂ) • B 1) := by
      rw [hadj, hBψ1_eq, ← two_smul ℂ (-((I : ℂ) • B 1)), smul_smul]
      norm_num
    rw [hhalf]
    simpa only [Complex.ofReal_neg, neg_smul] using neg_le_neg h_low
  obtain ⟨C, hC, hbd⟩ := thmAP_nonneg
    (LinearPMap.interactionTimeDepPropagator_self H₀ hH₀ V hVs hVb 0)
    (fun r ↦ LinearPMap.norm_interactionTimeDepPropagator_le_one H₀ hH₀ hVs hVb hV_sa r 0)
    (fun z ↦ (LinearPMap.continuous_interactionTimeDepPropagator_apply H₀ hH₀ hVs hVb z).comp
      (continuous_id.prodMk continuous_const))
    hn1 (κ := -θ) (c := -ϑ) (C_V := 0) (G := fun _ ↦ (0 : ℝ)) (by linarith) le_rfl
    (fun _ ↦ le_rfl) (integrable_zero _ _ _) (by simp) fun c' _ ↦
      isDifferentialRME_of_sym_commutators hH₀ hψ hinv_ψ hVs hVb hV_sa hBV_ψ (fun _ ↦ by simp)
        hn1 hHB_ψ hB_ψ hκ_sym
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  have h := hbd t ht
  have hpt : spectralUpperProj ψ hψ ((-ϑ) * t) = spectralLowerProj φ hφ (a + ϑ * t) := by
    dsimp only [ψ]
    rw [spectralUpperProj_shiftOp (-φ) (isSelfAdjoint_neg hφ),
      spectralLowerProj_eq_neg_spectralUpperProj]
    congr 1; ring
  have hp0 : spectralUpperProj ψ hψ 0 = spectralLowerProj φ hφ a := by
    dsimp only [ψ]
    rw [spectralUpperProj_shiftOp (-φ) (isSelfAdjoint_neg hφ), add_zero,
      spectralLowerProj_eq_neg_spectralUpperProj]
  rw [hpt, hp0, Complex.ofReal_zero, zero_smul, add_zero] at h
  exact h

/-- State-level minimal escape velocity bound: if `P_a^- ψ₀ = 0` (i.e. `ψ₀ ∈ Ran 1_{[a, ∞)}(φ)`),
then the `C t⁻¹ P_a^-` term vanishes and `‖P_{a + ϑ t}^- ψ_t‖² ≤ C t⁻ⁿ ‖ψ₀‖²` for `t > 0`. -/
theorem thmMain_lower_apply {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) 0)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {θ ϑ : ℝ} (h_low : (θ : ℂ) • (1 : H →L[ℂ] H) ≤ (I : ℂ) • B 1) (hϑ : ϑ < θ) (a : ℝ) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → ∀ ψ₀ : H, spectralLowerProj φ hφ a ψ₀ = 0 →
      ‖spectralLowerProj φ hφ (a + ϑ * t)
          (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀)‖ ^ 2 ≤
        C * (t⁻¹) ^ n * ‖ψ₀‖ ^ 2 := by
  obtain ⟨C, hC, hbd⟩ := thmMain_lower hH₀ hφ hinv hVs hVb hV_sa hBV hn1 hHB hB h_low hϑ a
  refine ⟨C, hC, fun t ht ψ₀ hψ₀ ↦ ?_⟩
  have hre := re_inner_le_of_le (hbd t ht) ψ₀
  rw [add_apply, add_apply, inner_add_right, inner_add_right, Complex.add_re, Complex.add_re,
    smul_apply, smul_apply, inner_smul_right, inner_smul_right, hψ₀] at hre
  simp only [inner_zero_right, mul_zero, Complex.zero_re, zero_add, one_apply_eq_self,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    LinearPMap.heisenbergEvol_apply, ContinuousLinearMap.adjoint_inner_right] at hre
  rw [← norm_sq_spectralLowerProj_apply φ hφ (a + ϑ * t), ← RCLike.re_to_complex,
    inner_self_eq_norm_sq] at hre
  exact hre

/-- **Remark 2.4 (Annular spectral confinement, forward-time `t > 0`):** for any `a, b : ℝ`
(Remark 2.4 states `a > b`, under which `(a, b)` is empty; here the bound holds for all `a, b`
and is nontrivial when `a < b`), `ϑ < θ`, `κ < c`, `θ • 1 ≤ i[H₀, φ]`, `‖[H₀, φ]‖ ≤ κ`, and
`[V(t), φ] = 0`, any initial state `ψ₀ ∈ Ran 1_{(a, b)}(φ)` satisfies
`‖1_{(a + ϑ t, b + c t)ᶜ}(φ) ψ_t‖² ≤ C t⁻ⁿ ‖ψ₀‖²` for all `t > 0`. -/
theorem thmMain_annular {H₀ φ : H →ₗ.[ℂ] H} (hH₀ : IsSelfAdjoint H₀) (hφ : IsSelfAdjoint φ)
    (hinv : ∀ z : ℂ, z.im ≠ 0 → ∀ x ∈ H₀.domain, φ.resolvent z x ∈ H₀.domain)
    {V : ℝ → H →L[ℂ] H} (hVs : ∀ z : H, Continuous (fun τ : ℝ ↦ V τ z))
    (hVb : ∀ a b : ℝ, ∃ M : ℝ, ∀ τ ∈ uIcc a b, ‖V τ‖ ≤ M)
    (hV_sa : ∀ τ, _root_.IsSelfAdjoint (V τ))
    (hBV : ∀ τ, LinearPMap.HasBoundedCommutatorCLM φ (V τ) 0)
    {B : ℕ → H →L[ℂ] H} {n : ℕ} (hn1 : 1 ≤ n)
    (hHB : LinearPMap.HasBoundedFormCommutator φ H₀ (B 1))
    (hB : LinearPMap.IsIteratedCommutatorSeq φ B n)
    {θ ϑ κ c a b : ℝ} (h_low : (θ : ℂ) • (1 : H →L[ℂ] H) ≤ (I : ℂ) • B 1)
    (hκ : ‖B 1‖ ≤ κ) (hϑ : ϑ < θ) (hc : κ < c) :
    ∃ C > 0, ∀ t : ℝ, 0 < t → ∀ ψ₀ : H,
      (φ.spectralPVM hφ).proj (Set.Ioo a b) measurableSet_Ioo ψ₀ = ψ₀ →
      ‖(φ.spectralPVM hφ).proj (Set.Ioo (a + ϑ * t) (b + c * t))ᶜ measurableSet_Ioo.compl
          (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀)‖ ^ 2 ≤
        C * (t⁻¹) ^ n * ‖ψ₀‖ ^ 2 := by
  set ϑ' : ℝ := (ϑ + θ) / 2
  set c' : ℝ := (κ + c) / 2
  have hϑ' : ϑ' < θ := by dsimp only [ϑ']; linarith
  have hϑ'_gt : ϑ < ϑ' := by dsimp only [ϑ']; linarith
  have hc' : κ < c' := by dsimp only [c']; linarith
  have hc'_lt : c' < c := by dsimp only [c']; linarith
  obtain ⟨C₁, hC₁, hlow⟩ := thmMain_lower_apply hH₀ hφ hinv hVs hVb hV_sa hBV hn1 hHB hB
    h_low hϑ' a
  obtain ⟨C₂, hC₂, hup⟩ := thmMain_shift hH₀ hφ hinv (BV := 0) hVs hVb hV_sa hBV
    (G := fun _ ↦ (0 : ℝ)) (fun _ ↦ by simp) (integrable_zero _ _ _) le_rfl (by simp)
    hn1 hHB hB hκ hc' b
  refine ⟨C₁ + C₂, by positivity, fun t ht ψ₀ hψ₀ ↦ ?_⟩
  have hlow0 : spectralLowerProj φ hφ a ψ₀ = 0 := by
    rw [spectralLowerProj_def, ← hψ₀, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def,
      (φ.spectralPVM hφ).proj_inter (Set.Iio a) (Set.Ioo a b) measurableSet_Iio
        measurableSet_Ioo,
      (φ.spectralPVM hφ).proj_congr (by ext r; simp only [Set.mem_inter_iff, Set.mem_Iio,
        Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, h2, _⟩; linarith)
        (measurableSet_Iio.inter measurableSet_Ioo) MeasurableSet.empty,
      (φ.spectralPVM hφ).proj_empty, zero_apply]
  have hup0 : spectralUpperProj φ hφ b ψ₀ = 0 := by
    rw [spectralUpperProj_def, ← hψ₀, ← ContinuousLinearMap.comp_apply,
      ← ContinuousLinearMap.mul_def,
      (φ.spectralPVM hφ).proj_inter (Set.Ioi b) (Set.Ioo a b) measurableSet_Ioi
        measurableSet_Ioo,
      (φ.spectralPVM hφ).proj_congr (by ext r; simp only [Set.mem_inter_iff, Set.mem_Ioi,
        Set.mem_Ioo, Set.mem_empty_iff_false, iff_false]; rintro ⟨h1, _, h2⟩; linarith)
        (measurableSet_Ioi.inter measurableSet_Ioo) MeasurableSet.empty,
      (φ.spectralPVM hφ).proj_empty, zero_apply]
  have hL := hlow t ht ψ₀ hlow0
  have hU : ‖spectralUpperProj φ hφ (b + c' * t)
      (LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀)‖ ^ 2 ≤
      C₂ * (t⁻¹) ^ n * ‖ψ₀‖ ^ 2 := by
    have hre := re_inner_le_of_le (hup t ht.ne') ψ₀
    rw [Complex.ofReal_zero, zero_smul, add_zero, add_apply, add_apply, inner_add_right,
      inner_add_right, Complex.add_re, Complex.add_re, smul_apply, smul_apply,
      inner_smul_right, inner_smul_right, hup0] at hre
    simp only [inner_zero_right, mul_zero, Complex.zero_re, zero_add, one_apply_eq_self,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_of_pos ht,
      LinearPMap.heisenbergEvol_apply, ContinuousLinearMap.adjoint_inner_right] at hre
    rw [← norm_sq_spectralUpperProj_apply φ hφ (b + c' * t), ← RCLike.re_to_complex,
      inner_self_eq_norm_sq] at hre
    exact hre
  set ψ_t := LinearPMap.interactionTimeDepPropagator H₀ hH₀ V hVs hVb t 0 ψ₀
  have hsub : (Set.Ioo (a + ϑ * t) (b + c * t))ᶜ ⊆
      Set.Iio (a + ϑ' * t) ∪ Set.Ioi (b + c' * t) := fun r hr ↦ by
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hr
    rcases hr with hr | hr
    · have hlt : ϑ * t < ϑ' * t := mul_lt_mul_of_pos_right hϑ'_gt ht
      exact Or.inl (by change r < a + ϑ' * t; linarith)
    · have hlt : c' * t < c * t := mul_lt_mul_of_pos_right hc'_lt ht
      exact Or.inr (by change b + c' * t < r; linarith)
  have hple := (pvm_proj_mono' (φ.spectralPVM hφ) measurableSet_Ioo.compl
    (measurableSet_Iio.union measurableSet_Ioi) hsub).trans
    (pvm_proj_union_le (φ.spectralPVM hφ) measurableSet_Iio measurableSet_Ioi)
  have hre_tot := re_inner_le_of_le hple ψ_t
  rw [add_apply, inner_add_right, Complex.add_re, (φ.spectralPVM hφ).inner_proj,
    Complex.ofReal_re,
    ← (φ.spectralPVM hφ).norm_sq_proj_apply (Set.Ioo (a + ϑ * t) (b + c * t))ᶜ
      measurableSet_Ioo.compl ψ_t] at hre_tot
  have hl_sq : (⟪ψ_t, (φ.spectralPVM hφ).proj (Set.Iio (a + ϑ' * t)) measurableSet_Iio
      ψ_t⟫_ℂ).re = ‖spectralLowerProj φ hφ (a + ϑ' * t) ψ_t‖ ^ 2 := by
    rw [← spectralLowerProj_def, ← norm_sq_spectralLowerProj_apply φ hφ (a + ϑ' * t) ψ_t]
  have hu_sq : (⟪ψ_t, (φ.spectralPVM hφ).proj (Set.Ioi (b + c' * t)) measurableSet_Ioi
      ψ_t⟫_ℂ).re = ‖spectralUpperProj φ hφ (b + c' * t) ψ_t‖ ^ 2 := by
    rw [← spectralUpperProj_def, ← norm_sq_spectralUpperProj_apply φ hφ (b + c' * t) ψ_t]
  rw [hl_sq, hu_sq] at hre_tot
  linarith

end MinimalEscapeVelocity

end Papers.arxiv_2409_10873

end
