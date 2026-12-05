module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nozomi Nakatsuyama, Masatomo Takahashi,
   "Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space", arXiv:2412.10708,
   https://arxiv.org/abs/2412.10708. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_10708.TimelikeMates

import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Section 2.3: Spacelike Mates `(n, n̄)`, `(n^S, n̄^S)`, `(n, n̄^S)`, `(n^S, n̄)`

This module formalizes all theorems and propositions in Section 2.3 of Nakatsuyama–Takahashi,
*Bertrand lightcone framed curves in the Lorentz-Minkowski 3-space* (`arXiv:2412.10708`):

1. **Mates `(n, n̄)`**: `lambda_const_of_areMates_nVec` (`Proposition lambda`),
   `isBertrandCurve_nVec` (`Theorem spacelike-mate-1`), and `curvature_nVec`
   (`Remark`, using `(c ℓ^+, (1/c) ℓ^-)`).
2. **Mates `(n^S, n̄^S)`**: `isBertrandCurve_nS_iff` (`Theorem spacelike-mate2`) and
   `curvature_nS` (`Proposition curvature-spacelike-mate2`).
3. **Mates `(n, n̄^S)`**: `isBertrandCurve_nVec_nS_iff` (`Theorem spacelike-mate3`) and
   `curvature_nVec_nS` (`Proposition curvature-spacelike-mate3`).
4. **Mates `(n^S, n̄)`**: `isBertrandCurve_nS_nVec` (`Theorem spacelike-mate4`) with the
   involute integral construction `λ(t) = -∫_{t₀}^t b(s) ds` (`Remark`).

## Source correspondence

- Section 2.3: `lambda_const_of_areMates_nVec` (`Proposition lambda`), `isBertrandCurve_nVec`
  (`Theorem spacelike-mate-1`), `isBertrandCurve_nS_iff` (`Theorem spacelike-mate2`),
  `curvature_nS` (`Proposition curvature-spacelike-mate2`), `isBertrandCurve_nVec_nS_iff`
  (`Theorem spacelike-mate3`), `curvature_nVec_nS` (`Proposition curvature-spacelike-mate3`),
  `isBertrandCurve_nS_nVec` (`Theorem spacelike-mate4`).

## Formalization Notes

- In Theorem `spacelike-mate4`, the proof sets `ℓ̄^+ = ℓ̃^- = n^T + n` and
  `ℓ̄^- = ℓ̃^+ = n^T - n` (swapping the labels `ℓ̃^±` relative to Section 2.1, since
  `ℓ̃^+ = n^T + n` and `ℓ̃^- = n^T - n`), and prints `(κ̄₁, κ̄^T, κ̄^S) = (-κ^T, κ^S, κ₁)` instead
  of the Frenet values `(-κ^T, κ₁, κ^S)` (for `(ℓ̄^+, ℓ̄^-) = (ℓ̃^-, ℓ̃^+)` with `n̄^S = -n`) or
  `(κ^T, κ₁, -κ^S)` (for `(ℓ̄^+, ℓ̄^-) = (ℓ̃^+, ℓ̃^-)` with `n̄^S = n`). Also, taking
  `λ(t) = c - ∫_{t₀}^t b(s) ds` with a suitable constant `c` guarantees `DenseNonzeroOn I λ`
  even when `b` vanishes on a subinterval. `isBertrandCurve_nS_nVec` and `curvature_nS_nVec`
  formalize the exact verified construction and curvature formulas. -/

@[expose] public section

open scoped BigOperators ContDiff Real

namespace Papers.arxiv_2412_10708

noncomputable section

/-! ### 1. Mates `(n, n̄)` — Parallel Curves (`Proposition lambda`, `Theorem spacelike-mate-1`) -/

/-- **Constancy of the distance function for `(n, n̄)`-mates** (`Proposition lambda`):
if `(γ, ℓ^+, ℓ^-)` and `(γBar, ℓ̄^+, ℓ̄^-)` are `(n, n̄)`-mates with `γBar = γ + λ n`, then `λ` is
a nonzero constant on `I`. -/
theorem lambda_const_of_areMates_nVec {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm γBar lpBar lmBar : ℝ → Fin 3 → ℝ}
    (hm : AreMates I γ lp lm γBar lpBar lmBar (nVec lp lm) (nVec lpBar lmBar))
    {lam : ℝ → ℝ} (heq : ∀ t ∈ I, γBar t = γ t + lam t • nVec lp lm t) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ t ∈ I, lam t = c := by
  obtain ⟨h, hBar, _, lam', hlam', hdnz', heq'⟩ := hm
  have hlam_eq : ∀ t ∈ I, lam t = lam' t := by
    intro t ht
    have h1 : γ t + lam t • nVec lp lm t = γ t + lam' t • nVec lp lm t := by
      rw [← heq t ht, (heq' t ht).1]
    have h2 : (lam t - lam' t) • nVec lp lm t = 0 := by
      rw [sub_smul, sub_eq_zero]
      exact add_left_cancel h1
    exact sub_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (nVec_ne_zero (h.2.2.2.1 t ht)))
  have hderiv0 : ∀ t ∈ I, deriv lam' t = 0 := by
    intro t ht
    have hdγ := hasDerivAt_gamma_orthonormal h ht
    have hdlam : HasDerivAt lam' (deriv lam' t) t :=
      ((hlam'.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdV := hasDerivAt_nVec_orthonormal hI.isOpen h ht
    have hd_sum : HasDerivAt (fun s ↦ γ s + lam' s • nVec lp lm s)
        ((aCoeff γ lp lm t + lam' t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam' t * kappaS lp lm t) • nS lp lm t +
          deriv lam' t • nVec lp lm t) t := by
      refine (hdγ.add (hdlam.smul hdV)).congr_deriv ?_
      module
    have hdγBar_eq : HasDerivAt γBar
        ((aCoeff γ lp lm t + lam' t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam' t * kappaS lp lm t) • nS lp lm t +
          deriv lam' t • nVec lp lm t) t :=
      hd_sum.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.isOpen.mem_nhds ht)
        fun s hs ↦ (heq' s hs).1)
    have hdγBar_bar := alphaCoeff_eq_of_isLightconeFramedCurve hBar t ht
    have heq_deriv := hdγBar_bar.unique hdγBar_eq
    have hinner : minkowskiInner (deriv lam' t • nVec lp lm t) (nVec lp lm t) = 0 := by
      have h1 : minkowskiInner (alphaCoeff γBar lmBar t • lpBar t +
          betaCoeff γBar lpBar t • lmBar t) (nVec lpBar lmBar t) = 0 := by
        rw [minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
          minkowskiInner_lp_nVec, minkowskiInner_lm_nVec, mul_zero, mul_zero, add_zero]
      rw [← (heq' t ht).2] at h1
      rw [heq_deriv, minkowskiInner_add_left, minkowskiInner_add_left, minkowskiInner_smul_left,
        minkowskiInner_smul_left, minkowskiInner_nT_nVec, minkowskiInner_nS_nVec, mul_zero,
        mul_zero, add_zero, zero_add] at h1
      exact h1
    rw [minkowskiInner_smul_left, minkowskiInner_nVec_self (h.2.2.2.1 t ht), mul_one] at hinner
    exact hinner
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  let c := lam' t₀
  have hconst : ∀ t ∈ I, lam' t = c := fun t ht ↦
    hI.eq_const_of_deriv_eq_zero (hlam'.differentiableOn (by simp)) hderiv0 ht ht₀
  exact ⟨c, hdnz'.eq_const_ne_zero hI.nonempty hconst,
    fun t ht ↦ (hlam_eq t ht).trans (hconst t ht)⟩

/-- **Universal `(n, n̄)`-Bertrand property** (`Theorem spacelike-mate-1`):
every lightcone framed curve `(γ, ℓ^+, ℓ^-)` on `I` is an `(n, n̄)`-Bertrand curve (taking
`γBar = γ + λ n`, `ℓ̄^± = ℓ^±` for any nonzero constant `λ`, with curvatures
`(κ₁, κ₂, κ₃, α + λ κ₂, β + λ κ₃)`). -/
theorem isBertrandCurve_nVec {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) := by
  let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + (1 : ℝ) • nVec lp lm t
  let αBar : ℝ → ℝ := fun t ↦ alphaCoeff γ lm t + kappa2 lp lm t
  let βBar : ℝ → ℝ := fun t ↦ betaCoeff γ lp t + kappa3 lp lm t
  have hαBar_cd : ContDiffOn ℝ ∞ αBar I :=
    (contDiffOn_alphaCoeff hI.isOpen h).add (contDiffOn_kappa2 hI.isOpen h)
  have hβBar_cd : ContDiffOn ℝ ∞ βBar I :=
    (contDiffOn_betaCoeff hI.isOpen h).add (contDiffOn_kappa3 hI.isOpen h)
  have hγBar_deriv : ∀ t ∈ I, HasDerivAt γBar (αBar t • lp t + βBar t • lm t) t := by
    intro t ht
    have hdγ := alphaCoeff_eq_of_isLightconeFramedCurve h t ht
    have hdV := hasDerivAt_nVec hI.isOpen h ht
    refine (hdγ.add (hdV.const_smul (1 : ℝ))).congr_deriv ?_
    dsimp only [αBar, βBar]
    module
  have hBar : IsLightconeFramedCurve I γBar lp lm :=
    ⟨h.1.add ((contDiffOn_nVec h.2.1 h.2.2.1).const_smul 1), h.2.1, h.2.2.1, h.2.2.2.1,
      αBar, βBar, hαBar_cd, hβBar_cd, hγBar_deriv⟩
  refine ⟨γBar, lp, lm, h, hBar, fun t ht ↦ ⟨nVec_ne_zero (h.2.2.2.1 t ht),
      nVec_ne_zero (h.2.2.2.1 t ht)⟩,
    fun _ ↦ 1, contDiffOn_const, denseNonzeroOn_of_ne_zero (fun _ _ ↦ one_ne_zero),
    fun _ _ ↦ ⟨rfl, rfl⟩⟩

/-- **Curvature formulas for `(n, n̄)`-mates** (explicit version of `Theorem spacelike-mate-1`
with arbitrary `λ ≠ 0` and general rescaling `c` from the `Remark`, `ℓ̄^+ = c ℓ^+`,
`ℓ̄^- = c⁻¹ ℓ^-`). -/
theorem curvature_nVec {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam : ℝ} (hlam_ne : lam ≠ 0) {c : ℝ → ℝ} (hc_cd : ContDiffOn ℝ ∞ c I)
    (hc_ne : ∀ t ∈ I, c t ≠ 0) {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam • nVec lp lm s
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦ c s • lp s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦ (c s)⁻¹ • lm s
    AreMates I γ lp lm γBar lpBar lmBar (nVec lp lm) (nVec lpBar lmBar) ∧
      kappa1 lpBar lmBar t = kappa1 lp lm t + deriv c t / c t ∧
      kappa2 lpBar lmBar t = (c t)⁻¹ * kappa2 lp lm t ∧
      kappa3 lpBar lmBar t = c t * kappa3 lp lm t ∧
      alphaCoeff γBar lmBar t = (c t)⁻¹ * (alphaCoeff γ lm t + lam * kappa2 lp lm t) ∧
      betaCoeff γBar lpBar t = c t * (betaCoeff γ lp t + lam * kappa3 lp lm t) := by
  intro γBar lpBar lmBar
  have hcinv_cd : ContDiffOn ℝ ∞ (fun s ↦ (c s)⁻¹) I := hc_cd.inv hc_ne
  have h4Bar : ∀ s ∈ I, (lpBar s, lmBar s) ∈ Delta4 := by
    intro s hs
    have h4s := h.2.2.2.1 s hs
    have hcs : c s ≠ 0 := hc_ne s hs
    refine ⟨⟨smul_ne_zero hcs h4s.1.1, ?_⟩, ⟨smul_ne_zero (inv_ne_zero hcs) h4s.2.1.1, ?_⟩, ?_⟩
    · dsimp only [lpBar]
      rw [minkowskiInner_smul_left, minkowskiInner_smul_right, h4s.1.2, mul_zero, mul_zero]
    · dsimp only [lmBar]
      rw [minkowskiInner_smul_left, minkowskiInner_smul_right, h4s.2.1.2, mul_zero, mul_zero]
    · dsimp only [lpBar, lmBar]
      rw [minkowskiInner_smul_left, minkowskiInner_smul_right, h4s.2.2]
      field_simp [hcs]
  have hnVec_eq : ∀ s ∈ I, nVec lpBar lmBar s = nVec lp lm s := by
    intro s hs
    have hcs : c s ≠ 0 := hc_ne s hs
    rw [nVec_def, nVec_def]
    dsimp only [lpBar, lmBar]
    rw [minkowskiCross_smul_left, minkowskiCross_smul_right, smul_smul, smul_smul]
    congr 1
    field_simp [hcs]
  let αBar : ℝ → ℝ := fun s ↦ (c s)⁻¹ * (alphaCoeff γ lm s + lam * kappa2 lp lm s)
  let βBar : ℝ → ℝ := fun s ↦ c s * (betaCoeff γ lp s + lam * kappa3 lp lm s)
  have hαBar_cd : ContDiffOn ℝ ∞ αBar I :=
    hcinv_cd.mul ((contDiffOn_alphaCoeff hI.isOpen h).add
      (contDiffOn_const.mul (contDiffOn_kappa2 hI.isOpen h)))
  have hβBar_cd : ContDiffOn ℝ ∞ βBar I :=
    hc_cd.mul ((contDiffOn_betaCoeff hI.isOpen h).add
      (contDiffOn_const.mul (contDiffOn_kappa3 hI.isOpen h)))
  have hγBar_deriv : ∀ s ∈ I, HasDerivAt γBar (αBar s • lpBar s + βBar s • lmBar s) s := by
    intro s hs
    have hcs : c s ≠ 0 := hc_ne s hs
    have hdγ := alphaCoeff_eq_of_isLightconeFramedCurve h s hs
    have hdV := hasDerivAt_nVec hI.isOpen h hs
    refine (hdγ.add (hdV.const_smul lam)).congr_deriv ?_
    dsimp only [αBar, βBar, lpBar, lmBar]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [hcs]
    ring
  have hBar : IsLightconeFramedCurve I γBar lpBar lmBar :=
    ⟨h.1.add ((contDiffOn_nVec h.2.1 h.2.2.1).const_smul lam),
      hc_cd.smul h.2.1, hcinv_cd.smul h.2.2.1, h4Bar, αBar, βBar, hαBar_cd, hβBar_cd, hγBar_deriv⟩
  have hmates : AreMates I γ lp lm γBar lpBar lmBar (nVec lp lm) (nVec lpBar lmBar) :=
    ⟨h, hBar, fun s hs ↦ by rw [hnVec_eq s hs]; exact ⟨nVec_ne_zero (h.2.2.2.1 s hs),
        nVec_ne_zero (h.2.2.2.1 s hs)⟩,
      fun _ ↦ lam, contDiffOn_const, denseNonzeroOn_of_ne_zero (fun _ _ ↦ hlam_ne),
      fun s hs ↦ ⟨rfl, (hnVec_eq s hs).symm⟩⟩
  have hk_eq : kappa1 lpBar lmBar t = kappa1 lp lm t + deriv c t / c t ∧
      kappa2 lpBar lmBar t = (c t)⁻¹ * kappa2 lp lm t ∧
      kappa3 lpBar lmBar t = c t * kappa3 lp lm t := by
    have hct : c t ≠ 0 := hc_ne t ht
    have hdc : HasDerivAt c (deriv c t) t :=
      ((hc_cd.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hd_lpBar : HasDerivAt lpBar
        ((kappa1 lp lm t + deriv c t / c t) • lpBar t +
          (2 * (c t * kappa3 lp lm t)) • nVec lpBar lmBar t) t := by
      have hdlp := hasDerivAt_lp hI.isOpen h ht
      refine (hdc.smul hdlp).congr_deriv ?_
      dsimp only [lpBar]
      rw [hnVec_eq t ht, smul_smul, add_mul, div_mul_cancel₀ _ hct]
      module
    have hdlmBar : HasDerivAt lmBar
        ((-(kappa1 lp lm t + deriv c t / c t)) • lmBar t +
          (2 * ((c t)⁻¹ * kappa2 lp lm t)) • nVec lpBar lmBar t) t := by
      have hdc_inv : HasDerivAt (fun s ↦ (c s)⁻¹) (-deriv c t / (c t ^ 2)) t :=
        (hdc.inv hct).congr_deriv (by ring)
      have hdlm := hasDerivAt_lm hI.isOpen h ht
      refine (hdc_inv.smul hdlm).congr_deriv ?_
      dsimp only [lmBar]
      rw [hnVec_eq t ht, smul_smul]
      have heqc : -(kappa1 lp lm t + deriv c t / c t) * (c t)⁻¹ =
          (-deriv c t / c t ^ 2) + (c t)⁻¹ * (-kappa1 lp lm t) := by
        field_simp [hct]; ring
      rw [heqc, add_smul]
      module
    have heq := eq_kappa_of_hasDerivAt (h4Bar t ht) hd_lpBar hdlmBar
    exact ⟨heq.1.symm, heq.2.1.symm, heq.2.2.symm⟩
  have hαβ := eq_alpha_beta_of_hasDerivAt (h4Bar t ht) (hγBar_deriv t ht)
  exact ⟨hmates, hk_eq.1, hk_eq.2.1, hk_eq.2.2, hαβ.1.symm, hαβ.2.symm⟩

/-! ### 2. Hyperbolic Angle Parametrization Helper -/

private theorem exists_cosh_sinh_eq_of_sq_sub_sq_eq_one {x y : ℝ} (hxy : x ^ 2 - y ^ 2 = 1)
    (hx : 0 < x) : ∃ θ : ℝ, Real.cosh θ = x ∧ Real.sinh θ = y := by
  refine ⟨Real.arsinh y, ?_, Real.sinh_arsinh y⟩
  have h1 : Real.cosh (Real.arsinh y) ^ 2 = x ^ 2 := by
    rw [Real.cosh_sq', Real.sinh_arsinh y]; linarith
  have hpos : 0 < Real.cosh (Real.arsinh y) := Real.cosh_pos _
  nlinarith [h1, hx, hpos]

private theorem contDiffOn_hyperbolic_angle {I : Set ℝ} (hI : IsOpenInterval I)
    {x y : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x I) (hy : ContDiffOn ℝ ∞ y I)
    (hxy : ∀ t ∈ I, x t ^ 2 - y t ^ 2 = 1) :
    ∃ (σ : ℝ) (θ : ℝ → ℝ), (σ = 1 ∨ σ = -1) ∧ ContDiffOn ℝ ∞ θ I ∧
      ∀ t ∈ I, x t = σ * Real.cosh (θ t) ∧ y t = σ * Real.sinh (θ t) := by
  have hne : ∀ t ∈ I, x t ≠ 0 := by
    intro t ht h0
    have h1 := hxy t ht
    rw [h0, sq, zero_mul, zero_sub] at h1
    nlinarith [sq_nonneg (y t)]
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  let σ : ℝ := if 0 < x t₀ then 1 else -1
  have hσ_sign : σ = 1 ∨ σ = -1 := by
    dsimp only [σ]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hpos_sign : ∀ t ∈ I, 0 < σ * x t := by
    intro t ht
    have hxt₀ : 0 < σ * x t₀ := by
      dsimp only [σ]; split_ifs with h
      · simpa using h
      · have hne0 := hne t₀ ht₀
        have hlt : x t₀ < 0 := lt_of_le_of_ne (le_of_not_gt h) hne0
        linarith
    by_contra hle
    push Not at hle
    have hlt : σ * x t < 0 := lt_of_le_of_ne hle
      (mul_ne_zero (by rcases hσ_sign with hs | hs <;> simp [hs]) (hne t ht))
    have hcont : ContinuousOn (fun s ↦ σ * x s) I := continuousOn_const.mul hx.continuousOn
    obtain ⟨c, hcI, hce⟩ := hI.isPreconnected.intermediate_value₂ ht ht₀ hcont continuousOn_const
      (le_of_lt hlt) (le_of_lt hxt₀)
    have hx0 : x c = 0 := by
      rcases hσ_sign with hs | hs
      · rw [hs, one_mul] at hce; exact hce
      · rw [hs, neg_one_mul, neg_eq_zero] at hce; exact hce
    exact hne c hcI hx0
  have hθ_eq : ∀ t ∈ I, x t = σ * Real.cosh (Real.arsinh (σ * y t)) ∧
      y t = σ * Real.sinh (Real.arsinh (σ * y t)) := by
    intro t ht
    have hxy_t := hxy t ht
    have hsq : (σ * x t) ^ 2 - (σ * y t) ^ 2 = 1 := by
      rcases hσ_sign with hs | hs <;> simp [hs, hxy_t]
    obtain ⟨θ, hch, hsh⟩ := exists_cosh_sinh_eq_of_sq_sub_sq_eq_one hsq (hpos_sign t ht)
    have hθ_eq : θ = Real.arsinh (σ * y t) := by
      rw [← Real.arsinh_sinh θ, hsh]
    rw [hθ_eq] at hch hsh
    rcases hσ_sign with hs | hs <;> simp only [hs, one_mul, neg_mul] at hch hsh ⊢
    · exact ⟨hch.symm, hsh.symm⟩
    · exact ⟨by linarith, by linarith⟩
  let θ : ℝ → ℝ := fun t ↦ Real.arsinh (σ * y t)
  have hθ_cd : ContDiffOn ℝ ∞ θ I :=
    Real.contDiff_arsinh.comp_contDiffOn (contDiffOn_const.mul hy)
  exact ⟨σ, θ, hσ_sign, hθ_cd, hθ_eq⟩

/-! ### 3. Mates `(n^S, n̄^S)`
(`Theorem spacelike-mate2`, `Proposition curvature-spacelike-mate2`) -/

private theorem nT_nVec_hyperbolic_of_eq_nS {lp lm lpBar lmBar : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (h4Bar : (lpBar t, lmBar t) ∈ Delta4)
    (hnS : nS lpBar lmBar t = nS lp lm t) :
    ∃ x y : ℝ, x ^ 2 - y ^ 2 = 1 ∧
      nVec lpBar lmBar t = x • nVec lp lm t + y • nT lp lm t ∧
      nT lpBar lmBar t = y • nVec lp lm t + x • nT lp lm t := by
  have hVBar := minkowskiInner_nVec_self h4Bar
  have hT := minkowskiInner_nT_self h4
  have hV := minkowskiInner_nVec_self h4
  have hTV := minkowskiInner_nT_nVec lp lm t
  have hVT : minkowskiInner (nVec lp lm t) (nT lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hTV
  have hexpV := eq_orthonormal_expansion h4 (nVec lpBar lmBar t)
  have hVs : minkowskiInner (nVec lpBar lmBar t) (nS lp lm t) = 0 := by
    rw [← hnS, minkowskiInner_comm]; exact minkowskiInner_nS_nVec lpBar lmBar t
  set x := minkowskiInner (nVec lpBar lmBar t) (nVec lp lm t)
  set y := -minkowskiInner (nVec lpBar lmBar t) (nT lp lm t)
  have hVeq : nVec lpBar lmBar t = x • nVec lp lm t + y • nT lp lm t := by
    rw [hexpV, hVs, zero_smul, add_zero]
    dsimp only [x, y]
    module
  have hnormV : x ^ 2 - y ^ 2 = 1 := by
    have h1 := hVBar
    rw [hVeq, minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right] at h1
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right, hV, hT, hTV, hVT] at h1
    linarith
  have hcross : nT lpBar lmBar t = y • nVec lp lm t + x • nT lp lm t := by
    have hcr := minkowskiCross_nS_nVec h4Bar
    rw [hnS, hVeq, minkowskiCross_add_right, minkowskiCross_smul_right, minkowskiCross_smul_right,
      minkowskiCross_nS_nVec h4, minkowskiCross_antisymm (nS lp lm t) (nT lp lm t),
      minkowskiCross_nT_nS] at hcr
    rw [← neg_neg (nT lpBar lmBar t), ← hcr]
    module
  exact ⟨x, y, hnormV, hVeq, hcross⟩

private theorem delta4_constructed_nS {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (σ θ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let nTB := σ • (Real.sinh θ • nVec lp lm t + Real.cosh θ • nT lp lm t)
    let nSB := nS lp lm t
    (nTB + nSB, nTB - nSB) ∈ Delta4 := by
  intro nTB nSB
  have hT := minkowskiInner_nT_self h4
  have hS := minkowskiInner_nS_self h4
  have hV := minkowskiInner_nVec_self h4
  have hTS := minkowskiInner_nT_nS h4
  have hTV := minkowskiInner_nT_nVec lp lm t
  have hSV := minkowskiInner_nS_nVec lp lm t
  have hVT : minkowskiInner (nVec lp lm t) (nT lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hTV
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hch : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hnTB : minkowskiInner nTB nTB = -1 := by
    dsimp only [nTB]
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_add_left,
      minkowskiInner_add_right, minkowskiInner_add_right]
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right, hV, hT, hVT, hTV]
    nlinarith [hσ2, hch]
  have hnSB : minkowskiInner nSB nSB = 1 := hS
  have hnTSB : minkowskiInner nTB nSB = 0 := by
    dsimp only [nTB, nSB]
    rw [minkowskiInner_smul_left, minkowskiInner_add_left]
    simp only [minkowskiInner_smul_left, minkowskiInner_comm (nVec lp lm t), hSV, hTS]
    ring
  have hnSTB : minkowskiInner nSB nTB = 0 := by rw [minkowskiInner_comm]; exact hnTSB
  refine ⟨⟨fun hz ↦ ?_, ?_⟩, ⟨fun hz ↦ ?_, ?_⟩, ?_⟩
  · have h1 : minkowskiInner (nTB + nSB) nTB = -1 := by
      rw [minkowskiInner_add_left, hnTB, hnSTB, add_zero]
    dsimp only at hz
    rw [hz, minkowskiInner_zero_left] at h1
    norm_num at h1
  · change minkowskiInner (nTB + nSB) (nTB + nSB) = 0
    have h1 : minkowskiInner (nTB + nSB) (nTB + nSB) =
        minkowskiInner nTB nTB + minkowskiInner nTB nSB +
        (minkowskiInner nSB nTB + minkowskiInner nSB nSB) := by
      rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right]
    rw [h1, hnTB, hnTSB, hnSTB, hnSB]
    ring
  · have h1 : minkowskiInner (nTB - nSB) nTB = -1 := by
      rw [minkowskiInner_sub_left, hnTB, hnSTB, sub_zero]
    dsimp only at hz
    rw [hz, minkowskiInner_zero_left] at h1
    norm_num at h1
  · change minkowskiInner (nTB - nSB) (nTB - nSB) = 0
    have h1 : minkowskiInner (nTB - nSB) (nTB - nSB) =
        minkowskiInner nTB nTB - minkowskiInner nTB nSB -
        (minkowskiInner nSB nTB - minkowskiInner nSB nSB) := by
      rw [minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_sub_right]
    rw [h1, hnTB, hnTSB, hnSTB, hnSB]
    ring
  · change minkowskiInner (nTB + nSB) (nTB - nSB) = -2
    have h1 : minkowskiInner (nTB + nSB) (nTB - nSB) =
        minkowskiInner nTB nTB - minkowskiInner nTB nSB +
        (minkowskiInner nSB nTB - minkowskiInner nSB nSB) := by
      rw [minkowskiInner_add_left, minkowskiInner_sub_right, minkowskiInner_sub_right]
    rw [h1, hnTB, hnTSB, hnSTB, hnSB]
    ring

private theorem frame_constructed_nS {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (σ θ : ℝ) :
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦
      σ • (Real.sinh θ • nVec lp lm s + Real.cosh θ • nT lp lm s) + nS lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦
      σ • (Real.sinh θ • nVec lp lm s + Real.cosh θ • nT lp lm s) - nS lp lm s
    nT lpBar lmBar t = σ • (Real.sinh θ • nVec lp lm t + Real.cosh θ • nT lp lm t) ∧
      nS lpBar lmBar t = nS lp lm t ∧
      nVec lpBar lmBar t = σ • (Real.cosh θ • nVec lp lm t + Real.sinh θ • nT lp lm t) := by
  intro lpBar lmBar
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [nT_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · ext i
    simp only [nS_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · rw [nVec_def]
    dsimp only [lpBar, lmBar]
    set v := σ • (Real.sinh θ • nVec lp lm t + Real.cosh θ • nT lp lm t)
    rw [minkowskiCross_add_left, minkowskiCross_sub_right, minkowskiCross_sub_right,
      minkowskiCross_self, minkowskiCross_self]
    dsimp only [v]
    rw [minkowskiCross_smul_left, minkowskiCross_smul_right, minkowskiCross_add_left,
      minkowskiCross_add_right, minkowskiCross_smul_left, minkowskiCross_smul_left,
      minkowskiCross_smul_right, minkowskiCross_smul_right,
      minkowskiCross_antisymm (nVec lp lm t) (nS lp lm t), minkowskiCross_nS_nVec h4,
      minkowskiCross_nT_nS, minkowskiCross_antisymm (nS lp lm t) (nT lp lm t),
      minkowskiCross_nT_nS]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, sub_zero, zero_sub]
    ring

/-- **Characterization of `(n^S, n̄^S)`-Bertrand curves** (`Theorem spacelike-mate2`). -/
theorem isBertrandCurve_nS_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar) ↔
      ∃ lam θ : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ θ I ∧
        DenseNonzeroOn I lam ∧
        ∀ t ∈ I, lam t * (kappa2 lp lm t - kappa3 lp lm t) * Real.cosh (θ t) +
          (alphaCoeff γ lm t + betaCoeff γ lp t + lam t * kappa1 lp lm t) *
            Real.sinh (θ t) = 0 := by
  constructor
  · rintro ⟨γBar, lpBar, lmBar, _, hBar, _, lam, hlam, hdnz, heq⟩
    have h4 : ∀ t ∈ I, (lp t, lm t) ∈ Delta4 := h.2.2.2.1
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := hBar.2.2.2.1
    let x : ℝ → ℝ := fun t ↦ minkowskiInner (nVec lpBar lmBar t) (nVec lp lm t)
    let y : ℝ → ℝ := fun t ↦ -minkowskiInner (nVec lpBar lmBar t) (nT lp lm t)
    have hx_cd : ContDiffOn ℝ ∞ x I :=
      contDiffOn_minkowskiInner (contDiffOn_nVec hBar.2.1 hBar.2.2.1)
        (contDiffOn_nVec h.2.1 h.2.2.1)
    have hy_cd : ContDiffOn ℝ ∞ y I :=
      (contDiffOn_minkowskiInner (contDiffOn_nVec hBar.2.1 hBar.2.2.1)
        (contDiffOn_nT h.2.1 h.2.2.1)).neg
    have hxy : ∀ t ∈ I, x t ^ 2 - y t ^ 2 = 1 := by
      intro t ht
      obtain ⟨x', y', hsq, hV, _⟩ := nT_nVec_hyperbolic_of_eq_nS (h4 t ht) (h4Bar t ht)
        (heq t ht).2.symm
      have h1V := minkowskiInner_nVec_self (h4 t ht)
      have h1T := minkowskiInner_nT_self (h4 t ht)
      have h2 := minkowskiInner_nT_nVec lp lm t
      have h2' : minkowskiInner (nVec lp lm t) (nT lp lm t) = 0 := by
        rw [minkowskiInner_comm]; exact h2
      have hx' : x' = x t := by
        dsimp only [x]
        rw [hV, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
          h1V, h2]
        ring
      have hy' : y' = y t := by
        dsimp only [y]
        rw [hV, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
          h2', h1T]
        ring
      rw [← hx', ← hy']; exact hsq
    obtain ⟨σ, θ, hσ_sign, hθ_cd, hθ_eq⟩ := contDiffOn_hyperbolic_angle hI hx_cd hy_cd hxy
    refine ⟨lam, θ, hlam, hθ_cd, hdnz, fun t ht ↦ ?_⟩
    obtain ⟨x', y', _, hV, hT⟩ := nT_nVec_hyperbolic_of_eq_nS (h4 t ht) (h4Bar t ht)
      (heq t ht).2.symm
    have h1V := minkowskiInner_nVec_self (h4 t ht)
    have h1T := minkowskiInner_nT_self (h4 t ht)
    have h2 := minkowskiInner_nT_nVec lp lm t
    have h2' : minkowskiInner (nVec lp lm t) (nT lp lm t) = 0 := by
      rw [minkowskiInner_comm]; exact h2
    have hx' : x' = x t := by
      dsimp only [x]
      rw [hV, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
        h1V, h2]
      ring
    have hy' : y' = y t := by
      dsimp only [y]
      rw [hV, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
        h2', h1T]
      ring
    have hT' : nT lpBar lmBar t = (σ * Real.sinh (θ t)) • nVec lp lm t +
        (σ * Real.cosh (θ t)) • nT lp lm t := by
      rw [hT, hx', hy', (hθ_eq t ht).1, (hθ_eq t ht).2]
    have hdγ := hasDerivAt_gamma_orthonormal h ht
    have hdlam : HasDerivAt lam (deriv lam t) t :=
      ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdnS := hasDerivAt_nS hI.isOpen h ht
    have hd_sum : HasDerivAt (fun s ↦ γ s + lam s • nS lp lm s)
        ((aCoeff γ lp lm t + lam t * kappa1 lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + deriv lam t) • nS lp lm t +
          (-lam t * kappaS lp lm t) • nVec lp lm t) t := by
      refine (hdγ.add (hdlam.smul hdnS)).congr_deriv ?_
      module
    have hdγBar_eq : HasDerivAt γBar
        ((aCoeff γ lp lm t + lam t * kappa1 lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + deriv lam t) • nS lp lm t +
          (-lam t * kappaS lp lm t) • nVec lp lm t) t :=
      hd_sum.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.isOpen.mem_nhds ht)
        fun s hs ↦ (heq s hs).1)
    have hdγBar_bar := hasDerivAt_gamma_orthonormal hBar ht
    have heq_deriv := hdγBar_bar.unique hdγBar_eq
    have hnSBar_eq : nS lpBar lmBar t = nS lp lm t := (heq t ht).2.symm
    rw [hnSBar_eq, hT'] at heq_deriv
    have hvec : (aCoeff γBar lpBar lmBar t * σ * Real.cosh (θ t)) • nT lp lm t +
        bCoeff γBar lpBar lmBar t • nS lp lm t +
        (aCoeff γBar lpBar lmBar t * σ * Real.sinh (θ t)) • nVec lp lm t =
        (aCoeff γ lp lm t + lam t * kappa1 lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + deriv lam t) • nS lp lm t +
          (-lam t * kappaS lp lm t) • nVec lp lm t := by
      rw [← heq_deriv]; module
    have hc1 := eq_coeffs_of_eq_orthonormal_combo (h4 t ht)
      (w := (aCoeff γBar lpBar lmBar t * σ * Real.cosh (θ t)) • nT lp lm t +
        bCoeff γBar lpBar lmBar t • nS lp lm t +
        (aCoeff γBar lpBar lmBar t * σ * Real.sinh (θ t)) • nVec lp lm t) rfl
    have hc2 := eq_coeffs_of_eq_orthonormal_combo (h4 t ht) hvec
    have hT_eq : (alphaCoeff γBar lmBar t + betaCoeff γBar lpBar t) * σ * Real.cosh (θ t) =
        aCoeff γ lp lm t + lam t * kappa1 lp lm t := by
      have h1 := hc1.1; have h2 := hc2.1; rw [hvec] at h1
      rw [← aCoeff_def]; linarith
    have hV_eq : (alphaCoeff γBar lmBar t + betaCoeff γBar lpBar t) * σ * Real.sinh (θ t) =
        -lam t * kappaS lp lm t := by
      have h1 := hc1.2.2; have h2 := hc2.2.2; rw [hvec] at h1
      rw [← aCoeff_def]; linarith
    rw [aCoeff_def] at hT_eq
    rw [kappaS_def] at hV_eq
    linear_combination Real.cosh (θ t) * hV_eq - Real.sinh (θ t) * hT_eq
  · rintro ⟨lam, θ, hlam, hθ, hdnz, hrel⟩
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • nS lp lm t
    let lpBar : ℝ → Fin 3 → ℝ := fun t ↦
      Real.sinh (θ t) • nVec lp lm t + Real.cosh (θ t) • nT lp lm t + nS lp lm t
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦
      Real.sinh (θ t) • nVec lp lm t + Real.cosh (θ t) • nT lp lm t - nS lp lm t
    have hsinh_cd : ContDiffOn ℝ ∞ (fun t ↦ Real.sinh (θ t)) I :=
      Real.contDiff_sinh.comp_contDiffOn hθ
    have hcosh_cd : ContDiffOn ℝ ∞ (fun t ↦ Real.cosh (θ t)) I :=
      Real.contDiff_cosh.comp_contDiffOn hθ
    have hlpBar_cd : ContDiffOn ℝ ∞ lpBar I :=
      ((hsinh_cd.smul (contDiffOn_nVec h.2.1 h.2.2.1)).add
        (hcosh_cd.smul (contDiffOn_nT h.2.1 h.2.2.1))).add
        (contDiffOn_nS h.2.1 h.2.2.1)
    have hlmBar_cd : ContDiffOn ℝ ∞ lmBar I :=
      ((hsinh_cd.smul (contDiffOn_nVec h.2.1 h.2.2.1)).add
        (hcosh_cd.smul (contDiffOn_nT h.2.1 h.2.2.1))).sub
        (contDiffOn_nS h.2.1 h.2.2.1)
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := by
      intro t ht
      simpa only [lpBar, lmBar, one_smul] using
        delta4_constructed_nS (h.2.2.2.1 t ht) 1 (θ t) (Or.inl rfl)
    let aBar : ℝ → ℝ := fun t ↦
      lam t * kappaS lp lm t * Real.sinh (θ t) +
        (aCoeff γ lp lm t + lam t * kappa1 lp lm t) * Real.cosh (θ t)
    let bBar : ℝ → ℝ := fun t ↦ bCoeff γ lp lm t + deriv lam t
    let αBar : ℝ → ℝ := fun t ↦ (aBar t + bBar t) / 2
    let βBar : ℝ → ℝ := fun t ↦ (aBar t - bBar t) / 2
    have haBar_cd : ContDiffOn ℝ ∞ aBar I :=
      ((hlam.mul (contDiffOn_kappaS hI.isOpen h)).mul hsinh_cd).add
        (((contDiffOn_aCoeff hI.isOpen h).add (hlam.mul (contDiffOn_kappa1 hI.isOpen h))).mul
          hcosh_cd)
    have hbBar_cd : ContDiffOn ℝ ∞ bBar I :=
      (contDiffOn_bCoeff hI.isOpen h).add (ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl)
    have hαBar_cd : ContDiffOn ℝ ∞ αBar I := (haBar_cd.add hbBar_cd).div_const 2
    have hβBar_cd : ContDiffOn ℝ ∞ βBar I := (haBar_cd.sub hbBar_cd).div_const 2
    have hγBar_deriv : ∀ t ∈ I, HasDerivAt γBar (αBar t • lpBar t + βBar t • lmBar t) t := by
      intro t ht
      have hdγ := hasDerivAt_gamma_orthonormal h ht
      have hdlam : HasDerivAt lam (deriv lam t) t :=
        ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
      have hdnS := hasDerivAt_nS hI.isOpen h ht
      refine (hdγ.add (hdlam.smul hdnS)).congr_deriv ?_
      have hc : lam t * kappaS lp lm t * Real.cosh (θ t) +
          (aCoeff γ lp lm t + lam t * kappa1 lp lm t) * Real.sinh (θ t) = 0 := by
        rw [aCoeff_def, kappaS_def]; exact hrel t ht
      have hch : Real.cosh (θ t) ^ 2 - Real.sinh (θ t) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq (θ t)
      have ha_cosh : aCoeff γ lp lm t + lam t * kappa1 lp lm t = aBar t * Real.cosh (θ t) := by
        dsimp only [aBar]
        linear_combination -(aCoeff γ lp lm t + lam t * kappa1 lp lm t) * hch -
          Real.sinh (θ t) * hc
      have ha_sinh : -(lam t * kappaS lp lm t) = aBar t * Real.sinh (θ t) := by
        dsimp only [aBar]
        linear_combination (lam t * kappaS lp lm t) * hch - Real.cosh (θ t) * hc
      dsimp only [αBar, βBar, bBar, lpBar, lmBar]
      have heq1 : (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) +
          (lam t • (kappa1 lp lm t • nT lp lm t + (-kappaS lp lm t) • nVec lp lm t) +
            deriv lam t • nS lp lm t) =
          (aCoeff γ lp lm t + lam t * kappa1 lp lm t) • nT lp lm t +
            (bCoeff γ lp lm t + deriv lam t) • nS lp lm t +
            (-(lam t * kappaS lp lm t)) • nVec lp lm t := by module
      rw [heq1, ha_cosh, ha_sinh]
      module
    have hBar : IsLightconeFramedCurve I γBar lpBar lmBar :=
      ⟨h.1.add (hlam.smul (contDiffOn_nS h.2.1 h.2.2.1)), hlpBar_cd, hlmBar_cd, h4Bar,
        αBar, βBar, hαBar_cd, hβBar_cd, hγBar_deriv⟩
    refine ⟨γBar, lpBar, lmBar, h, hBar, fun t ht ↦ ?_, lam, hlam, hdnz, fun t ht ↦ ⟨rfl, ?_⟩⟩
    · have hnS_eq : nS lpBar lmBar t = nS lp lm t := by
        ext i; simp only [nS_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]; ring
      change nS lp lm t ≠ 0 ∧ nS lpBar lmBar t ≠ 0
      rw [hnS_eq]
      exact ⟨nS_ne_zero (h.2.2.2.1 t ht), nS_ne_zero (h.2.2.2.1 t ht)⟩
    · ext i; simp only [nS_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]; ring

private lemma hasDerivAt_lp_lm_of_orthonormal {lpBar lmBar : ℝ → Fin 3 → ℝ} {t : ℝ}
    {k1Bar kTBar kSBar : ℝ}
    (hdT : HasDerivAt (nT lpBar lmBar)
      (k1Bar • nS lpBar lmBar t + kTBar • nVec lpBar lmBar t) t)
    (hdS : HasDerivAt (nS lpBar lmBar)
      (k1Bar • nT lpBar lmBar t + (-kSBar) • nVec lpBar lmBar t) t) :
    HasDerivAt lpBar
        (k1Bar • lpBar t + (2 * ((kTBar - kSBar) / 2)) • nVec lpBar lmBar t) t ∧
      HasDerivAt lmBar
        ((-k1Bar) • lmBar t + (2 * ((kTBar + kSBar) / 2)) • nVec lpBar lmBar t) t := by
  refine ⟨?_, ?_⟩
  · have hfn : nT lpBar lmBar + nS lpBar lmBar = lpBar := by
      ext s i; exact congr_fun (nT_add_nS lpBar lmBar s) i
    have hd : HasDerivAt (nT lpBar lmBar + nS lpBar lmBar)
        (k1Bar • lpBar t + (2 * ((kTBar - kSBar) / 2)) • nVec lpBar lmBar t) t := by
      refine (hdT.add hdS).congr_deriv ?_
      have hadd : nT lpBar lmBar t + nS lpBar lmBar t = lpBar t := nT_add_nS lpBar lmBar t
      rw [← hadd]
      module
    rwa [hfn] at hd
  · have hfn : nT lpBar lmBar - nS lpBar lmBar = lmBar := by
      ext s i; exact congr_fun (nT_sub_nS lpBar lmBar s) i
    have hd : HasDerivAt (nT lpBar lmBar - nS lpBar lmBar)
        ((-k1Bar) • lmBar t + (2 * ((kTBar + kSBar) / 2)) • nVec lpBar lmBar t) t := by
      refine (hdT.sub hdS).congr_deriv ?_
      have hsub : nT lpBar lmBar t - nS lpBar lmBar t = lmBar t := nT_sub_nS lpBar lmBar t
      rw [← hsub]
      module
    rwa [hfn] at hd

/-- **Curvature formulas for `(n^S, n̄^S)`-mates** (`Proposition curvature-spacelike-mate2`,
with sign parameter `σ ∈ {1, -1}` corresponding to `±` in the source; note `κ̄^T = θ' + κ^T`
without the `σ` factor since `n̄^T` and `n̄` both carry `σ` and `σ² = 1`). -/
theorem curvature_nS {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam θ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hθ : ContDiffOn ℝ ∞ θ I)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hrel : ∀ t ∈ I, lam t * (kappa2 lp lm t - kappa3 lp lm t) * Real.cosh (θ t) +
      (alphaCoeff γ lm t + betaCoeff γ lp t + lam t * kappa1 lp lm t) * Real.sinh (θ t) = 0)
    {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • nS lp lm s
    let nTB : ℝ → Fin 3 → ℝ := fun s ↦
      σ • (Real.sinh (θ s) • nVec lp lm s + Real.cosh (θ s) • nT lp lm s)
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s + nS lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s - nS lp lm s
    let k1Bar := σ * (kappa1 lp lm t * Real.cosh (θ t) + kappaS lp lm t * Real.sinh (θ t))
    let kTBar := deriv θ t + kappaT lp lm t
    let kSBar := σ * (kappa1 lp lm t * Real.sinh (θ t) + kappaS lp lm t * Real.cosh (θ t))
    let aBar := σ * (lam t * kappaS lp lm t * Real.sinh (θ t) +
      (aCoeff γ lp lm t + lam t * kappa1 lp lm t) * Real.cosh (θ t))
    let bBar := bCoeff γ lp lm t + deriv lam t
    kappa1 lpBar lmBar t = k1Bar ∧ kappa2 lpBar lmBar t = (kTBar + kSBar) / 2 ∧
      kappa3 lpBar lmBar t = (kTBar - kSBar) / 2 ∧
      alphaCoeff γBar lmBar t = (aBar + bBar) / 2 ∧
      betaCoeff γBar lpBar t = (aBar - bBar) / 2 := by
  intro γBar nTB lpBar lmBar k1Bar kTBar kSBar aBar bBar
  have h4 := h.2.2.2.1 t ht
  have h4Bar : (lpBar t, lmBar t) ∈ Delta4 := delta4_constructed_nS h4 σ (θ t) hσ
  have hf := frame_constructed_nS h4 σ (θ t)
  set nTBar := nT lpBar lmBar t
  set nSBar := nS lpBar lmBar t
  set nVBar := nVec lpBar lmBar t
  have hnTBar : nTBar = σ • (Real.sinh (θ t) • nVec lp lm t + Real.cosh (θ t) • nT lp lm t) := by
    ext i; simp only [nTBar, nT_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hnSBar : nSBar = nS lp lm t := by
    ext i; simp only [nSBar, nS_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hnVBar : nVBar = σ • (Real.cosh (θ t) • nVec lp lm t + Real.sinh (θ t) • nT lp lm t) := by
    dsimp only [nVBar, lpBar, lmBar, nTB]
    exact hf.2.2
  have hdθ : HasDerivAt θ (deriv θ t) t :=
    ((hθ.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdsinh : HasDerivAt (fun s ↦ Real.sinh (θ s)) (Real.cosh (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_sinh (θ t)).comp t hdθ
  have hdcosh : HasDerivAt (fun s ↦ Real.cosh (θ s)) (Real.sinh (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_cosh (θ t)).comp t hdθ
  have hdlam : HasDerivAt lam (deriv lam t) t :=
    ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdT := hasDerivAt_nT hI.isOpen h ht
  have hdS := hasDerivAt_nS hI.isOpen h ht
  have hdV := hasDerivAt_nVec_orthonormal hI.isOpen h ht
  have hdγ := hasDerivAt_gamma_orthonormal h ht
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hch : Real.cosh (θ t) ^ 2 - Real.sinh (θ t) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (θ t)
  have hdnTBar_eq : HasDerivAt (nT lpBar lmBar) (k1Bar • nSBar + kTBar • nVBar) t := by
    have hfn : nTB = nT lpBar lmBar := by
      ext s i; simp only [nT_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    have hd1 : HasDerivAt (fun s ↦ Real.sinh (θ s) • nVec lp lm s)
        ((Real.cosh (θ t) * deriv θ t) • nVec lp lm t +
          Real.sinh (θ t) • (kappaT lp lm t • nT lp lm t + kappaS lp lm t • nS lp lm t)) t :=
      (hdsinh.smul hdV).congr_deriv (by module)
    have hd2 : HasDerivAt (fun s ↦ Real.cosh (θ s) • nT lp lm s)
        ((Real.sinh (θ t) * deriv θ t) • nT lp lm t +
          Real.cosh (θ t) • (kappa1 lp lm t • nS lp lm t + kappaT lp lm t • nVec lp lm t)) t :=
      (hdcosh.smul hdT).congr_deriv (by module)
    have hd : HasDerivAt nTB (k1Bar • nSBar + kTBar • nVBar) t := by
      refine ((hd1.add hd2).const_smul σ).congr_deriv ?_
      rw [hnSBar, hnVBar]
      dsimp only [k1Bar, kTBar]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hfn] at hd
  have hdnSBar_eq : HasDerivAt (nS lpBar lmBar) (k1Bar • nTBar + (-kSBar) • nVBar) t := by
    have hfn : nS lp lm = nS lpBar lmBar := by
      ext s i; simp only [nS_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    rw [← hfn]
    refine hdS.congr_deriv ?_
    rw [hnTBar, hnVBar]
    dsimp only [k1Bar, kSBar]
    have hσch : σ ^ 2 * (Real.cosh (θ t) ^ 2 - Real.sinh (θ t) ^ 2) = 1 := by
      rw [hσ2, hch, one_mul]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(kappa1 lp lm t * nT lp lm t i - kappaS lp lm t * nVec lp lm t i) * hσch
  obtain ⟨hdlpBar, hdlmBar⟩ := hasDerivAt_lp_lm_of_orthonormal hdnTBar_eq hdnSBar_eq
  have hdγBar :
      HasDerivAt γBar (((aBar + bBar) / 2) • lpBar t + ((aBar - bBar) / 2) • lmBar t) t := by
    refine (hdγ.add (hdlam.smul hdS)).congr_deriv ?_
    have hc : lam t * kappaS lp lm t * Real.cosh (θ t) +
        (aCoeff γ lp lm t + lam t * kappa1 lp lm t) * Real.sinh (θ t) = 0 := by
      rw [aCoeff_def, kappaS_def]; exact hrel t ht
    have hσch : σ ^ 2 * (Real.cosh (θ t) ^ 2 - Real.sinh (θ t) ^ 2) = 1 := by
      rw [hσ2, hch, one_mul]
    have ha_cosh : aCoeff γ lp lm t + lam t * kappa1 lp lm t = aBar * σ * Real.cosh (θ t) := by
      dsimp only [aBar]
      linear_combination -(aCoeff γ lp lm t + lam t * kappa1 lp lm t) * hσch -
        Real.sinh (θ t) * σ ^ 2 * hc
    have ha_sinh : -(lam t * kappaS lp lm t) = aBar * σ * Real.sinh (θ t) := by
      dsimp only [aBar]
      linear_combination (lam t * kappaS lp lm t) * hσch - Real.cosh (θ t) * σ ^ 2 * hc
    dsimp only [bBar, lpBar, lmBar, nTB]
    have heq1 : (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) +
        (lam t • (kappa1 lp lm t • nT lp lm t + (-kappaS lp lm t) • nVec lp lm t) +
          deriv lam t • nS lp lm t) =
        (aCoeff γ lp lm t + lam t * kappa1 lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + deriv lam t) • nS lp lm t +
          (-(lam t * kappaS lp lm t)) • nVec lp lm t := by module
    rw [heq1, ha_cosh, ha_sinh]
    module
  obtain ⟨ek1, ek2, ek3⟩ := eq_kappa_of_hasDerivAt h4Bar hdlpBar hdlmBar
  obtain ⟨eα, eβ⟩ := eq_alpha_beta_of_hasDerivAt h4Bar hdγBar
  exact ⟨ek1.symm, ek2.symm, ek3.symm, eα.symm, eβ.symm⟩

/-! ### 4. Mates `(n, n̄^S)` (`Theorem spacelike-mate3`, `Proposition curvature-spacelike-mate3`) -/

private theorem nT_nVec_hyperbolic_of_eq_nVec_nS {lp lm lpBar lmBar : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (h4Bar : (lpBar t, lmBar t) ∈ Delta4)
    (hn : nS lpBar lmBar t = nVec lp lm t) :
    ∃ x y : ℝ, x ^ 2 - y ^ 2 = 1 ∧
      nVec lpBar lmBar t = y • nT lp lm t + x • nS lp lm t ∧
      nT lpBar lmBar t = (-x) • nT lp lm t - y • nS lp lm t := by
  have hVBar := minkowskiInner_nVec_self h4Bar
  have hT := minkowskiInner_nT_self h4
  have hS := minkowskiInner_nS_self h4
  have hTS := minkowskiInner_nT_nS h4
  have hST : minkowskiInner (nS lp lm t) (nT lp lm t) = 0 := by rw [minkowskiInner_comm]; exact hTS
  have hexpV := eq_orthonormal_expansion h4 (nVec lpBar lmBar t)
  have hVv : minkowskiInner (nVec lpBar lmBar t) (nVec lp lm t) = 0 := by
    rw [← hn, minkowskiInner_comm]; exact minkowskiInner_nS_nVec lpBar lmBar t
  set x := minkowskiInner (nVec lpBar lmBar t) (nS lp lm t)
  set y := -minkowskiInner (nVec lpBar lmBar t) (nT lp lm t)
  have hVeq : nVec lpBar lmBar t = y • nT lp lm t + x • nS lp lm t := by
    rw [hexpV, hVv, zero_smul, add_zero]
  have hnormV : x ^ 2 - y ^ 2 = 1 := by
    have h1 := hVBar
    rw [hVeq, minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right] at h1
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right, hT, hS, hTS, hST] at h1
    linarith
  have hcross : nT lpBar lmBar t = (-x) • nT lp lm t - y • nS lp lm t := by
    have hcr := minkowskiCross_nS_nVec h4Bar
    rw [hn, hVeq, minkowskiCross_add_right, minkowskiCross_smul_right, minkowskiCross_smul_right,
      minkowskiCross_nVec_nT h4, minkowskiCross_antisymm (nVec lp lm t) (nS lp lm t),
      minkowskiCross_nS_nVec h4] at hcr
    rw [← neg_neg (nT lpBar lmBar t), ← hcr]
    module
  exact ⟨x, y, hnormV, hVeq, hcross⟩

private theorem delta4_constructed_nVec_nS {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (σ θ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    let nTB := (-σ) • (Real.cosh θ • nT lp lm t + Real.sinh θ • nS lp lm t)
    let nSB := nVec lp lm t
    (nTB + nSB, nTB - nSB) ∈ Delta4 := by
  intro nTB nSB
  have hT := minkowskiInner_nT_self h4
  have hS := minkowskiInner_nS_self h4
  have hV := minkowskiInner_nVec_self h4
  have hTS := minkowskiInner_nT_nS h4
  have hTV := minkowskiInner_nT_nVec lp lm t
  have hSV := minkowskiInner_nS_nVec lp lm t
  have hST : minkowskiInner (nS lp lm t) (nT lp lm t) = 0 := by rw [minkowskiInner_comm]; exact hTS
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hch : Real.cosh θ ^ 2 - Real.sinh θ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq θ
  have hnTB : minkowskiInner nTB nTB = -1 := by
    dsimp only [nTB]
    rw [minkowskiInner_smul_left, minkowskiInner_smul_right, minkowskiInner_add_left,
      minkowskiInner_add_right, minkowskiInner_add_right]
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right, hT, hS, hTS, hST]
    nlinarith [hσ2, hch]
  have hnSB : minkowskiInner nSB nSB = 1 := hV
  have hnTSB : minkowskiInner nTB nSB = 0 := by
    dsimp only [nTB, nSB]
    rw [minkowskiInner_smul_left, minkowskiInner_add_left]
    simp only [minkowskiInner_smul_left, hTV, hSV]
    ring
  have hnSTB : minkowskiInner nSB nTB = 0 := by rw [minkowskiInner_comm]; exact hnTSB
  refine ⟨⟨fun hz ↦ ?_, ?_⟩, ⟨fun hz ↦ ?_, ?_⟩, ?_⟩
  · have h1 : minkowskiInner (nTB + nSB) nTB = -1 := by
      rw [minkowskiInner_add_left, hnTB, hnSTB, add_zero]
    dsimp only at hz
    rw [hz, minkowskiInner_zero_left] at h1
    norm_num at h1
  · change minkowskiInner (nTB + nSB) (nTB + nSB) = 0
    have h1 : minkowskiInner (nTB + nSB) (nTB + nSB) =
        minkowskiInner nTB nTB + minkowskiInner nTB nSB +
        (minkowskiInner nSB nTB + minkowskiInner nSB nSB) := by
      rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right]
    rw [h1, hnTB, hnTSB, hnSTB, hnSB]
    ring
  · have h1 : minkowskiInner (nTB - nSB) nTB = -1 := by
      rw [minkowskiInner_sub_left, hnTB, hnSTB, sub_zero]
    dsimp only at hz
    rw [hz, minkowskiInner_zero_left] at h1
    norm_num at h1
  · change minkowskiInner (nTB - nSB) (nTB - nSB) = 0
    have h1 : minkowskiInner (nTB - nSB) (nTB - nSB) =
        minkowskiInner nTB nTB - minkowskiInner nTB nSB -
        (minkowskiInner nSB nTB - minkowskiInner nSB nSB) := by
      rw [minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_sub_right]
    rw [h1, hnTB, hnTSB, hnSTB, hnSB]
    ring
  · change minkowskiInner (nTB + nSB) (nTB - nSB) = -2
    have h1 : minkowskiInner (nTB + nSB) (nTB - nSB) =
        minkowskiInner nTB nTB - minkowskiInner nTB nSB +
        (minkowskiInner nSB nTB - minkowskiInner nSB nSB) := by
      rw [minkowskiInner_add_left, minkowskiInner_sub_right, minkowskiInner_sub_right]
    rw [h1, hnTB, hnTSB, hnSTB, hnSB]
    ring

private theorem frame_constructed_nVec_nS {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (σ θ : ℝ) :
    let nTB : ℝ → Fin 3 → ℝ := fun s ↦
      (-σ) • (Real.cosh θ • nT lp lm s + Real.sinh θ • nS lp lm s)
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s + nVec lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s - nVec lp lm s
    nT lpBar lmBar t = (-σ) • (Real.cosh θ • nT lp lm t + Real.sinh θ • nS lp lm t) ∧
      nS lpBar lmBar t = nVec lp lm t ∧
      nVec lpBar lmBar t = σ • (Real.sinh θ • nT lp lm t + Real.cosh θ • nS lp lm t) := by
  intro nTB lpBar lmBar
  refine ⟨?_, ?_, ?_⟩
  · ext i
    simp only [nT_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · ext i
    simp only [nS_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]
    ring
  · rw [nVec_def]
    dsimp only [lpBar, lmBar, nTB]
    rw [minkowskiCross_add_left, minkowskiCross_sub_right, minkowskiCross_sub_right,
      minkowskiCross_self, minkowskiCross_self, minkowskiCross_smul_left,
      minkowskiCross_smul_right, minkowskiCross_add_left, minkowskiCross_add_right,
      minkowskiCross_smul_left, minkowskiCross_smul_left, minkowskiCross_smul_right,
      minkowskiCross_smul_right, minkowskiCross_antisymm (nT lp lm t) (nVec lp lm t),
      minkowskiCross_nVec_nT h4, minkowskiCross_nS_nVec h4,
      minkowskiCross_antisymm (nVec lp lm t) (nS lp lm t), minkowskiCross_nS_nVec h4]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, sub_zero, zero_sub]
    ring

/-- **Characterization of `(n, n̄^S)`-Bertrand curves** (`Theorem spacelike-mate3`). -/
theorem isBertrandCurve_nVec_nS_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm (nVec lp lm) (fun lpBar lmBar ↦ nS lpBar lmBar) ↔
      ∃ lam θ : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ θ I ∧
        DenseNonzeroOn I lam ∧
        ∀ t ∈ I, (alphaCoeff γ lm t + betaCoeff γ lp t +
            lam t * (kappa2 lp lm t + kappa3 lp lm t)) * Real.sinh (θ t) -
          (alphaCoeff γ lm t - betaCoeff γ lp t +
            lam t * (kappa2 lp lm t - kappa3 lp lm t)) * Real.cosh (θ t) = 0 := by
  constructor
  · rintro ⟨γBar, lpBar, lmBar, _, hBar, _, lam, hlam, hdnz, heq⟩
    have h4 : ∀ t ∈ I, (lp t, lm t) ∈ Delta4 := h.2.2.2.1
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := hBar.2.2.2.1
    let x : ℝ → ℝ := fun t ↦ minkowskiInner (nVec lpBar lmBar t) (nS lp lm t)
    let y : ℝ → ℝ := fun t ↦ -minkowskiInner (nVec lpBar lmBar t) (nT lp lm t)
    have hx_cd : ContDiffOn ℝ ∞ x I :=
      contDiffOn_minkowskiInner (contDiffOn_nVec hBar.2.1 hBar.2.2.1)
        (contDiffOn_nS h.2.1 h.2.2.1)
    have hy_cd : ContDiffOn ℝ ∞ y I :=
      (contDiffOn_minkowskiInner (contDiffOn_nVec hBar.2.1 hBar.2.2.1)
        (contDiffOn_nT h.2.1 h.2.2.1)).neg
    have hxy : ∀ t ∈ I, x t ^ 2 - y t ^ 2 = 1 := by
      intro t ht
      obtain ⟨x', y', hsq, hV, _⟩ := nT_nVec_hyperbolic_of_eq_nVec_nS (h4 t ht) (h4Bar t ht)
        (heq t ht).2.symm
      have h1T := minkowskiInner_nT_self (h4 t ht)
      have h1S := minkowskiInner_nS_self (h4 t ht)
      have hTS := minkowskiInner_nT_nS (h4 t ht)
      have hST : minkowskiInner (nS lp lm t) (nT lp lm t) = 0 := by
        rw [minkowskiInner_comm]; exact hTS
      have hx' : x' = x t := by
        dsimp only [x]
        rw [hV, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
          hTS, h1S]
        ring
      have hy' : y' = y t := by
        dsimp only [y]
        rw [hV, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
          h1T, hST]
        ring
      rw [← hx', ← hy']; exact hsq
    obtain ⟨σ, θ, _, hθ_cd, hθ_eq⟩ := contDiffOn_hyperbolic_angle hI hx_cd hy_cd hxy
    refine ⟨lam, θ, hlam, hθ_cd, hdnz, fun t ht ↦ ?_⟩
    obtain ⟨x', y', _, hV, hT⟩ := nT_nVec_hyperbolic_of_eq_nVec_nS (h4 t ht) (h4Bar t ht)
      (heq t ht).2.symm
    have h1T := minkowskiInner_nT_self (h4 t ht)
    have h1S := minkowskiInner_nS_self (h4 t ht)
    have hTS := minkowskiInner_nT_nS (h4 t ht)
    have hST : minkowskiInner (nS lp lm t) (nT lp lm t) = 0 := by
      rw [minkowskiInner_comm]; exact hTS
    have hx' : x' = x t := by
      dsimp only [x]
      rw [hV, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
        hTS, h1S]
      ring
    have hy' : y' = y t := by
      dsimp only [y]
      rw [hV, minkowskiInner_add_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
        h1T, hST]
      ring
    have hT' : nT lpBar lmBar t = (-(σ * Real.cosh (θ t))) • nT lp lm t -
        (σ * Real.sinh (θ t)) • nS lp lm t := by
      rw [hT, hx', hy', (hθ_eq t ht).1, (hθ_eq t ht).2]
    have hdγ := hasDerivAt_gamma_orthonormal h ht
    have hdlam : HasDerivAt lam (deriv lam t) t :=
      ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdV := hasDerivAt_nVec_orthonormal hI.isOpen h ht
    have hd_sum : HasDerivAt (fun s ↦ γ s + lam s • nVec lp lm s)
        ((aCoeff γ lp lm t + lam t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappaS lp lm t) • nS lp lm t +
          deriv lam t • nVec lp lm t) t := by
      refine (hdγ.add (hdlam.smul hdV)).congr_deriv ?_
      module
    have hdγBar_eq : HasDerivAt γBar
        ((aCoeff γ lp lm t + lam t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappaS lp lm t) • nS lp lm t +
          deriv lam t • nVec lp lm t) t :=
      hd_sum.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.isOpen.mem_nhds ht)
        fun s hs ↦ (heq s hs).1)
    have hdγBar_bar := hasDerivAt_gamma_orthonormal hBar ht
    have heq_deriv := hdγBar_bar.unique hdγBar_eq
    have hnSBar_eq : nS lpBar lmBar t = nVec lp lm t := (heq t ht).2.symm
    rw [hnSBar_eq, hT'] at heq_deriv
    have hvec : (-(aCoeff γBar lpBar lmBar t * σ * Real.cosh (θ t))) • nT lp lm t +
        (-(aCoeff γBar lpBar lmBar t * σ * Real.sinh (θ t))) • nS lp lm t +
        bCoeff γBar lpBar lmBar t • nVec lp lm t =
        (aCoeff γ lp lm t + lam t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappaS lp lm t) • nS lp lm t +
          deriv lam t • nVec lp lm t := by
      rw [← heq_deriv]; module
    have hc1 := eq_coeffs_of_eq_orthonormal_combo (h4 t ht)
      (w := (-(aCoeff γBar lpBar lmBar t * σ * Real.cosh (θ t))) • nT lp lm t +
        (-(aCoeff γBar lpBar lmBar t * σ * Real.sinh (θ t))) • nS lp lm t +
        bCoeff γBar lpBar lmBar t • nVec lp lm t) rfl
    have hc2 := eq_coeffs_of_eq_orthonormal_combo (h4 t ht) hvec
    have hT_eq : -(alphaCoeff γBar lmBar t + betaCoeff γBar lpBar t) * σ * Real.cosh (θ t) =
        aCoeff γ lp lm t + lam t * kappaT lp lm t := by
      have h1 := hc1.1; have h2 := hc2.1; rw [hvec] at h1
      rw [← aCoeff_def]; linarith
    have hS_eq : -(alphaCoeff γBar lmBar t + betaCoeff γBar lpBar t) * σ * Real.sinh (θ t) =
        bCoeff γ lp lm t + lam t * kappaS lp lm t := by
      have h1 := hc1.2.1; have h2 := hc2.2.1; rw [hvec] at h1
      rw [← aCoeff_def]; linarith
    rw [aCoeff_def, kappaT_def] at hT_eq
    rw [bCoeff_def, kappaS_def] at hS_eq
    linear_combination Real.cosh (θ t) * hS_eq - Real.sinh (θ t) * hT_eq
  · rintro ⟨lam, θ, hlam, hθ, hdnz, hrel⟩
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • nVec lp lm t
    let nTB : ℝ → Fin 3 → ℝ := fun t ↦
      -(Real.cosh (θ t) • nT lp lm t + Real.sinh (θ t) • nS lp lm t)
    let lpBar : ℝ → Fin 3 → ℝ := fun t ↦ nTB t + nVec lp lm t
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦ nTB t - nVec lp lm t
    have hcosh_cd : ContDiffOn ℝ ∞ (fun t ↦ Real.cosh (θ t)) I :=
      Real.contDiff_cosh.comp_contDiffOn hθ
    have hsinh_cd : ContDiffOn ℝ ∞ (fun t ↦ Real.sinh (θ t)) I :=
      Real.contDiff_sinh.comp_contDiffOn hθ
    have hnTB_cd : ContDiffOn ℝ ∞ nTB I :=
      ((hcosh_cd.smul (contDiffOn_nT h.2.1 h.2.2.1)).add
        (hsinh_cd.smul (contDiffOn_nS h.2.1 h.2.2.1))).neg
    have hlpBar_cd : ContDiffOn ℝ ∞ lpBar I := hnTB_cd.add (contDiffOn_nVec h.2.1 h.2.2.1)
    have hlmBar_cd : ContDiffOn ℝ ∞ lmBar I := hnTB_cd.sub (contDiffOn_nVec h.2.1 h.2.2.1)
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := by
      intro t ht
      have hd4 := delta4_constructed_nVec_nS (h.2.2.2.1 t ht) 1 (θ t) (Or.inl rfl)
      have heq : (-1 : ℝ) • (Real.cosh (θ t) • nT lp lm t + Real.sinh (θ t) • nS lp lm t) =
          nTB t := by dsimp only [nTB]; module
      rwa [heq] at hd4
    let aBar : ℝ → ℝ := fun t ↦
      -((aCoeff γ lp lm t + lam t * kappaT lp lm t) * Real.cosh (θ t) -
        (bCoeff γ lp lm t + lam t * kappaS lp lm t) * Real.sinh (θ t))
    let bBar : ℝ → ℝ := deriv lam
    let αBar : ℝ → ℝ := fun t ↦ (aBar t + bBar t) / 2
    let βBar : ℝ → ℝ := fun t ↦ (aBar t - bBar t) / 2
    have haBar_cd : ContDiffOn ℝ ∞ aBar I :=
      ((((contDiffOn_aCoeff hI.isOpen h).add (hlam.mul (contDiffOn_kappaT hI.isOpen h))).mul
          hcosh_cd).sub
        (((contDiffOn_bCoeff hI.isOpen h).add (hlam.mul (contDiffOn_kappaS hI.isOpen h))).mul
          hsinh_cd)).neg
    have hbBar_cd : ContDiffOn ℝ ∞ bBar I := ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl
    have hαBar_cd : ContDiffOn ℝ ∞ αBar I := (haBar_cd.add hbBar_cd).div_const 2
    have hβBar_cd : ContDiffOn ℝ ∞ βBar I := (haBar_cd.sub hbBar_cd).div_const 2
    have hγBar_deriv : ∀ t ∈ I, HasDerivAt γBar (αBar t • lpBar t + βBar t • lmBar t) t := by
      intro t ht
      have hdγ := hasDerivAt_gamma_orthonormal h ht
      have hdlam : HasDerivAt lam (deriv lam t) t :=
        ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
      have hdV := hasDerivAt_nVec_orthonormal hI.isOpen h ht
      refine (hdγ.add (hdlam.smul hdV)).congr_deriv ?_
      have hc : (aCoeff γ lp lm t + lam t * kappaT lp lm t) * Real.sinh (θ t) -
          (bCoeff γ lp lm t + lam t * kappaS lp lm t) * Real.cosh (θ t) = 0 := by
        rw [aCoeff_def, bCoeff_def, kappaT_def, kappaS_def]; exact hrel t ht
      have hch : Real.cosh (θ t) ^ 2 - Real.sinh (θ t) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq (θ t)
      have ha_eq : aCoeff γ lp lm t + lam t * kappaT lp lm t =
          -(aBar t * Real.cosh (θ t)) := by
        dsimp only [aBar]
        linear_combination -(aCoeff γ lp lm t + lam t * kappaT lp lm t) * hch -
          Real.sinh (θ t) * hc
      have hb_eq : bCoeff γ lp lm t + lam t * kappaS lp lm t =
          -(aBar t * Real.sinh (θ t)) := by
        dsimp only [aBar]
        linear_combination -(bCoeff γ lp lm t + lam t * kappaS lp lm t) * hch -
          Real.cosh (θ t) * hc
      dsimp only [αBar, βBar, bBar, lpBar, lmBar, nTB]
      have heq1 : (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) +
          (lam t • (kappaT lp lm t • nT lp lm t + kappaS lp lm t • nS lp lm t) +
            deriv lam t • nVec lp lm t) =
          (aCoeff γ lp lm t + lam t * kappaT lp lm t) • nT lp lm t +
            (bCoeff γ lp lm t + lam t * kappaS lp lm t) • nS lp lm t +
            deriv lam t • nVec lp lm t := by module
      rw [heq1, ha_eq, hb_eq]
      module
    have hBar : IsLightconeFramedCurve I γBar lpBar lmBar :=
      ⟨h.1.add (hlam.smul (contDiffOn_nVec h.2.1 h.2.2.1)), hlpBar_cd, hlmBar_cd, h4Bar,
        αBar, βBar, hαBar_cd, hβBar_cd, hγBar_deriv⟩
    refine ⟨γBar, lpBar, lmBar, h, hBar, fun t ht ↦ ?_, lam, hlam, hdnz, fun t ht ↦ ⟨rfl, ?_⟩⟩
    · have hnS_eq : nS lpBar lmBar t = nVec lp lm t := by
        ext i; simp only [nS_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]; ring
      change nVec lp lm t ≠ 0 ∧ nS lpBar lmBar t ≠ 0
      rw [hnS_eq]
      exact ⟨nVec_ne_zero (h.2.2.2.1 t ht), nVec_ne_zero (h.2.2.2.1 t ht)⟩
    · ext i; simp only [nS_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]; ring

/-- **Curvature formulas for `(n, n̄^S)`-mates** (`Proposition curvature-spacelike-mate3`,
with sign parameter `σ ∈ {1, -1}`; note `κ̄^T = -(θ' + κ₁)` without `σ` since `n̄^T` carries `-σ`,
`n̄` carries `+σ`, and `σ² = 1`). -/
theorem curvature_nVec_nS {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam θ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hθ : ContDiffOn ℝ ∞ θ I)
    (σ : ℝ) (hσ : σ = 1 ∨ σ = -1)
    (hrel : ∀ t ∈ I, (alphaCoeff γ lm t + betaCoeff γ lp t +
        lam t * (kappa2 lp lm t + kappa3 lp lm t)) * Real.sinh (θ t) -
      (alphaCoeff γ lm t - betaCoeff γ lp t +
        lam t * (kappa2 lp lm t - kappa3 lp lm t)) * Real.cosh (θ t) = 0)
    {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • nVec lp lm s
    let nTB : ℝ → Fin 3 → ℝ := fun s ↦
      (-σ) • (Real.cosh (θ s) • nT lp lm s + Real.sinh (θ s) • nS lp lm s)
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s + nVec lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦ nTB s - nVec lp lm s
    let k1Bar := -σ * (kappaT lp lm t * Real.cosh (θ t) - kappaS lp lm t * Real.sinh (θ t))
    let kTBar := -(deriv θ t + kappa1 lp lm t)
    let kSBar := σ * (kappaT lp lm t * Real.sinh (θ t) - kappaS lp lm t * Real.cosh (θ t))
    let aBar := -σ * ((aCoeff γ lp lm t + lam t * kappaT lp lm t) * Real.cosh (θ t) -
      (bCoeff γ lp lm t + lam t * kappaS lp lm t) * Real.sinh (θ t))
    let bBar := deriv lam t
    kappa1 lpBar lmBar t = k1Bar ∧ kappa2 lpBar lmBar t = (kTBar + kSBar) / 2 ∧
      kappa3 lpBar lmBar t = (kTBar - kSBar) / 2 ∧
      alphaCoeff γBar lmBar t = (aBar + bBar) / 2 ∧
      betaCoeff γBar lpBar t = (aBar - bBar) / 2 := by
  intro γBar nTB lpBar lmBar k1Bar kTBar kSBar aBar bBar
  have h4 := h.2.2.2.1 t ht
  have h4Bar : (lpBar t, lmBar t) ∈ Delta4 := delta4_constructed_nVec_nS h4 σ (θ t) hσ
  have hf := frame_constructed_nVec_nS h4 σ (θ t)
  set nTBar := nT lpBar lmBar t
  set nSBar := nS lpBar lmBar t
  set nVBar := nVec lpBar lmBar t
  have hnTBar : nTBar = (-σ) • (Real.cosh (θ t) • nT lp lm t + Real.sinh (θ t) • nS lp lm t) := by
    ext i; simp only [nTBar, nT_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hnSBar : nSBar = nVec lp lm t := by
    ext i; simp only [nSBar, nS_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hnVBar : nVBar = σ • (Real.sinh (θ t) • nT lp lm t + Real.cosh (θ t) • nS lp lm t) := by
    dsimp only [nVBar, lpBar, lmBar, nTB]
    exact hf.2.2
  have hdθ : HasDerivAt θ (deriv θ t) t :=
    ((hθ.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdcosh : HasDerivAt (fun s ↦ Real.cosh (θ s)) (Real.sinh (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_cosh (θ t)).comp t hdθ
  have hdsinh : HasDerivAt (fun s ↦ Real.sinh (θ s)) (Real.cosh (θ t) * deriv θ t) t :=
    (Real.hasDerivAt_sinh (θ t)).comp t hdθ
  have hdlam : HasDerivAt lam (deriv lam t) t :=
    ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdT := hasDerivAt_nT hI.isOpen h ht
  have hdS := hasDerivAt_nS hI.isOpen h ht
  have hdV := hasDerivAt_nVec_orthonormal hI.isOpen h ht
  have hdγ := hasDerivAt_gamma_orthonormal h ht
  have hσ2 : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hch : Real.cosh (θ t) ^ 2 - Real.sinh (θ t) ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq (θ t)
  have hσch : σ ^ 2 * (Real.cosh (θ t) ^ 2 - Real.sinh (θ t) ^ 2) = 1 := by
    rw [hσ2, hch, one_mul]
  have hdnTBar_eq : HasDerivAt (nT lpBar lmBar) (k1Bar • nSBar + kTBar • nVBar) t := by
    have hfn : nTB = nT lpBar lmBar := by
      ext s i; simp only [nT_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    have hd1 : HasDerivAt (fun s ↦ Real.cosh (θ s) • nT lp lm s)
        ((Real.sinh (θ t) * deriv θ t) • nT lp lm t +
          Real.cosh (θ t) • (kappa1 lp lm t • nS lp lm t + kappaT lp lm t • nVec lp lm t)) t :=
      (hdcosh.smul hdT).congr_deriv (by module)
    have hd2 : HasDerivAt (fun s ↦ Real.sinh (θ s) • nS lp lm s)
        ((Real.cosh (θ t) * deriv θ t) • nS lp lm t +
          Real.sinh (θ t) • (kappa1 lp lm t • nT lp lm t + (-kappaS lp lm t) • nVec lp lm t)) t :=
      (hdsinh.smul hdS).congr_deriv (by module)
    have hd : HasDerivAt nTB (k1Bar • nSBar + kTBar • nVBar) t := by
      refine ((hd1.add hd2).const_smul (-σ)).congr_deriv ?_
      rw [hnSBar, hnVBar]
      dsimp only [k1Bar, kTBar]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hfn] at hd
  have hdnSBar_eq : HasDerivAt (nS lpBar lmBar) (k1Bar • nTBar + (-kSBar) • nVBar) t := by
    have hfn : nVec lp lm = nS lpBar lmBar := by
      ext s i; simp only [nS_def, lpBar, lmBar, nTB, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
      ring
    rw [← hfn]
    refine hdV.congr_deriv ?_
    rw [hnTBar, hnVBar]
    dsimp only [k1Bar, kSBar]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(kappaT lp lm t * nT lp lm t i + kappaS lp lm t * nS lp lm t i) * hσch
  obtain ⟨hdlpBar, hdlmBar⟩ := hasDerivAt_lp_lm_of_orthonormal hdnTBar_eq hdnSBar_eq
  have hdγBar :
      HasDerivAt γBar (((aBar + bBar) / 2) • lpBar t + ((aBar - bBar) / 2) • lmBar t) t := by
    refine (hdγ.add (hdlam.smul hdV)).congr_deriv ?_
    have hc : (aCoeff γ lp lm t + lam t * kappaT lp lm t) * Real.sinh (θ t) -
        (bCoeff γ lp lm t + lam t * kappaS lp lm t) * Real.cosh (θ t) = 0 := by
      rw [aCoeff_def, bCoeff_def, kappaT_def, kappaS_def]; exact hrel t ht
    have ha_eq : aCoeff γ lp lm t + lam t * kappaT lp lm t =
        -(aBar * σ * Real.cosh (θ t)) := by
      dsimp only [aBar]
      linear_combination -(aCoeff γ lp lm t + lam t * kappaT lp lm t) * hσch -
        Real.sinh (θ t) * σ ^ 2 * hc
    have hb_eq : bCoeff γ lp lm t + lam t * kappaS lp lm t =
        -(aBar * σ * Real.sinh (θ t)) := by
      dsimp only [aBar]
      linear_combination -(bCoeff γ lp lm t + lam t * kappaS lp lm t) * hσch -
        Real.cosh (θ t) * σ ^ 2 * hc
    dsimp only [bBar, lpBar, lmBar, nTB]
    have heq1 : (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) +
        (lam t • (kappaT lp lm t • nT lp lm t + kappaS lp lm t • nS lp lm t) +
          deriv lam t • nVec lp lm t) =
        (aCoeff γ lp lm t + lam t * kappaT lp lm t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappaS lp lm t) • nS lp lm t +
          deriv lam t • nVec lp lm t := by module
    rw [heq1, ha_eq, hb_eq]
    module
  obtain ⟨ek1, ek2, ek3⟩ := eq_kappa_of_hasDerivAt h4Bar hdlpBar hdlmBar
  obtain ⟨eα, eβ⟩ := eq_alpha_beta_of_hasDerivAt h4Bar hdγBar
  exact ⟨ek1.symm, ek2.symm, ek3.symm, eα.symm, eβ.symm⟩

/-! ### 5. Mates `(n^S, n̄)` — Pseudo-Circular Involutes (`Theorem spacelike-mate4`) -/

private theorem frame_constructed_nS_nVec {lp lm : ℝ → Fin 3 → ℝ} (t : ℝ) :
    nT (ellTildeMinus lp lm) (ellTildePlus lp lm) t = nT lp lm t ∧
      nS (ellTildeMinus lp lm) (ellTildePlus lp lm) t = -nVec lp lm t ∧
      ((lp t, lm t) ∈ Delta4 →
        nVec (ellTildeMinus lp lm) (ellTildePlus lp lm) t = nS lp lm t) := by
  refine ⟨?_, ?_, fun h4 ↦ ?_⟩
  · ext i
    simp only [nT_def, ellTildePlus_def, ellTildeMinus_def, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, smul_eq_mul]
    ring
  · ext i
    simp only [nS_def, ellTildePlus_def, ellTildeMinus_def, Pi.smul_apply, Pi.add_apply,
      Pi.sub_apply, Pi.neg_apply, smul_eq_mul]
    ring
  · rw [nVec_def, ellTildePlus_def, ellTildeMinus_def, minkowskiCross_sub_left,
      minkowskiCross_add_right, minkowskiCross_add_right, minkowskiCross_self,
      minkowskiCross_self, minkowskiCross_antisymm (nT lp lm t) (nVec lp lm t),
      minkowskiCross_nVec_nT h4]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
      smul_eq_mul]
    ring

private theorem exists_sub_denseNonzeroOn {I : Set ℝ} (hI : IsOpen I) (F : ℝ → ℝ) :
    ∃ c : ℝ, DenseNonzeroOn I (fun t ↦ c - F t) := by
  let mid : ℚ × ℚ → ℝ := fun pq ↦ F (((pq.1 : ℝ) + (pq.2 : ℝ)) / 2)
  have hcount : (Set.range mid).Countable := Set.countable_range mid
  have huniv : ¬ (Set.range mid = Set.univ) := by
    intro h
    have hcu : (Set.univ : Set ℝ).Countable := h ▸ hcount
    exact not_countable (Set.countable_univ_iff.mp hcu)
  obtain ⟨c, hc⟩ := Set.ne_univ_iff_exists_notMem _ |>.mp huniv
  refine ⟨c, fun x hxI ↦ Metric.mem_closure_iff.mpr fun ε hε ↦ ?_⟩
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hI x hxI
  let δ := min ε r
  have hδ : 0 < δ := lt_min hε hr_pos
  obtain ⟨p, hp1, hp2⟩ := exists_rat_btwn (show x - δ < x by linarith)
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show x < x + δ by linarith)
  have hdist : dist (((p : ℝ) + (q : ℝ)) / 2) x < δ := by
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hmid_I : ((p : ℝ) + (q : ℝ)) / 2 ∈ I := hr_sub (lt_of_lt_of_le hdist (min_le_right _ _))
  refine ⟨((p : ℝ) + (q : ℝ)) / 2, ⟨hmid_I, fun h0 ↦ hc ⟨(p, q), ?_⟩⟩, ?_⟩
  · dsimp only [mid]; linarith
  · rw [dist_comm]; exact lt_of_lt_of_le hdist (min_le_left _ _)

/-- **Universal `(n^S, n̄)`-Bertrand property** (`Theorem spacelike-mate4` and `Remark`):
every lightcone framed curve `(γ, ℓ^+, ℓ^-)` on `I` is an `(n^S, n̄)`-Bertrand curve (taking
`γBar(t) = γ(t) + (c - ∫_{t₀}^t b(s) ds) n^S(t)`, `ℓ̄^+ = ℓ̃^-`, `ℓ̄^- = ℓ̃^+`, with integration
constant `c` chosen so `λ` is non-vanishing on a dense subset of `I`). -/
theorem isBertrandCurve_nS_nVec {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm (nS lp lm) (fun lpBar lmBar ↦ nVec lpBar lmBar) := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  let F : ℝ → ℝ := fun t ↦ ∫ s in t₀..t, bCoeff γ lp lm s
  have hF_cd : ContDiffOn ℝ ∞ F I :=
    hI.contDiffOn_intervalIntegral (contDiffOn_bCoeff hI.isOpen h) ht₀
  have hF_deriv : ∀ t ∈ I, HasDerivAt F (bCoeff γ lp lm t) t := fun t ht ↦
    hI.hasDerivAt_intervalIntegral (contDiffOn_bCoeff hI.isOpen h).continuousOn ht₀ ht
  obtain ⟨c, hlam_dnz⟩ := exists_sub_denseNonzeroOn hI.isOpen F
  let lam : ℝ → ℝ := fun t ↦ c - F t
  have hlam_cd : ContDiffOn ℝ ∞ lam I := contDiffOn_const.sub hF_cd
  let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • nS lp lm t
  let lpBar : ℝ → Fin 3 → ℝ := ellTildeMinus lp lm
  let lmBar : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
  let aBar : ℝ → ℝ := fun t ↦ aCoeff γ lp lm t + lam t * kappa1 lp lm t
  let bBar : ℝ → ℝ := fun t ↦ lam t * kappaS lp lm t
  let αBar : ℝ → ℝ := fun t ↦ (aBar t + bBar t) / 2
  let βBar : ℝ → ℝ := fun t ↦ (aBar t - bBar t) / 2
  have haBar_cd : ContDiffOn ℝ ∞ aBar I :=
    (contDiffOn_aCoeff hI.isOpen h).add (hlam_cd.mul (contDiffOn_kappa1 hI.isOpen h))
  have hbBar_cd : ContDiffOn ℝ ∞ bBar I := hlam_cd.mul (contDiffOn_kappaS hI.isOpen h)
  have hαBar_cd : ContDiffOn ℝ ∞ αBar I := (haBar_cd.add hbBar_cd).div_const 2
  have hβBar_cd : ContDiffOn ℝ ∞ βBar I := (haBar_cd.sub hbBar_cd).div_const 2
  have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := by
    intro t ht
    have h4e := ellTildePlus_ellTildeMinus_mem_Delta4 (h.2.2.2.1 t ht)
    exact ⟨h4e.2.1, h4e.1, by rw [minkowskiInner_comm]; exact h4e.2.2⟩
  have hγBar_deriv : ∀ t ∈ I, HasDerivAt γBar (αBar t • lpBar t + βBar t • lmBar t) t := by
    intro t ht
    have hdγ := hasDerivAt_gamma_orthonormal h ht
    have hdlam : HasDerivAt lam (-bCoeff γ lp lm t) t :=
      ((hasDerivAt_const t c).sub (hF_deriv t ht)).congr_deriv (by ring)
    have hdS := hasDerivAt_nS hI.isOpen h ht
    refine (hdγ.add (hdlam.smul hdS)).congr_deriv ?_
    dsimp only [αBar, βBar, aBar, bBar, lpBar, lmBar]
    rw [ellTildeMinus_def, ellTildePlus_def]
    module
  have hBar : IsLightconeFramedCurve I γBar lpBar lmBar :=
    ⟨h.1.add (hlam_cd.smul (contDiffOn_nS h.2.1 h.2.2.1)),
      contDiffOn_ellTildeMinus h.2.1 h.2.2.1, contDiffOn_ellTildePlus h.2.1 h.2.2.1, h4Bar,
      αBar, βBar, hαBar_cd, hβBar_cd, hγBar_deriv⟩
  refine ⟨γBar, lpBar, lmBar, h, hBar, fun t ht ↦ ?_, lam, hlam_cd, hlam_dnz, fun t ht ↦ ⟨rfl, ?_⟩⟩
  · change nS lp lm t ≠ 0 ∧ nVec lpBar lmBar t ≠ 0
    rw [(frame_constructed_nS_nVec t).2.2 (h.2.2.2.1 t ht)]
    exact ⟨nS_ne_zero (h.2.2.2.1 t ht), nS_ne_zero (h.2.2.2.1 t ht)⟩
  · exact ((frame_constructed_nS_nVec t).2.2 (h.2.2.2.1 t ht)).symm

/-- **Curvature formulas for `(n^S, n̄)`-mates** (exact verified formulas for the construction
`γBar(t) = γ(t) + λ(t) n^S(t)`, `ℓ̄^+ = ℓ̃^-`, `ℓ̄^- = ℓ̃^+` with `λ'(t) = -b(t)` in
`Theorem spacelike-mate4`, where `κ̄^T = κ₁` and `κ̄^S = κ^S`). -/
theorem curvature_nS_nVec {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I)
    (hlam_deriv : ∀ t ∈ I, deriv lam t = -bCoeff γ lp lm t) {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • nS lp lm s
    let lpBar : ℝ → Fin 3 → ℝ := ellTildeMinus lp lm
    let lmBar : ℝ → Fin 3 → ℝ := ellTildePlus lp lm
    let k1Bar := -kappaT lp lm t
    let kTBar := kappa1 lp lm t
    let kSBar := kappaS lp lm t
    let aBar := aCoeff γ lp lm t + lam t * kappa1 lp lm t
    let bBar := lam t * kappaS lp lm t
    kappa1 lpBar lmBar t = k1Bar ∧ kappa2 lpBar lmBar t = (kTBar + kSBar) / 2 ∧
      kappa3 lpBar lmBar t = (kTBar - kSBar) / 2 ∧
      alphaCoeff γBar lmBar t = (aBar + bBar) / 2 ∧
      betaCoeff γBar lpBar t = (aBar - bBar) / 2 := by
  intro γBar lpBar lmBar k1Bar kTBar kSBar aBar bBar
  have h4 := h.2.2.2.1 t ht
  have h4Bar : (lpBar t, lmBar t) ∈ Delta4 :=
    ⟨(ellTildePlus_ellTildeMinus_mem_Delta4 h4).2.1, (ellTildePlus_ellTildeMinus_mem_Delta4 h4).1,
      by rw [minkowskiInner_comm]; exact (ellTildePlus_ellTildeMinus_mem_Delta4 h4).2.2⟩
  have hf := frame_constructed_nS_nVec (lp := lp) (lm := lm) t
  have hnTBar : nT lpBar lmBar t = nT lp lm t := hf.1
  have hnSBar : nS lpBar lmBar t = -nVec lp lm t := hf.2.1
  have hnVBar : nVec lpBar lmBar t = nS lp lm t := hf.2.2 h4
  have hdlam : HasDerivAt lam (-bCoeff γ lp lm t) t := by
    have hd := ((hlam.differentiableOn (by simp) t ht).differentiableAt
      (hI.isOpen.mem_nhds ht)).hasDerivAt
    rwa [hlam_deriv t ht] at hd
  have hdT := hasDerivAt_nT hI.isOpen h ht
  have hdS := hasDerivAt_nS hI.isOpen h ht
  have hdV := hasDerivAt_nVec_orthonormal hI.isOpen h ht
  have hdγ := hasDerivAt_gamma_orthonormal h ht
  have hdnTBar_eq : HasDerivAt (nT lpBar lmBar)
      (k1Bar • nS lpBar lmBar t + kTBar • nVec lpBar lmBar t) t := by
    have hfn : nT lp lm = nT lpBar lmBar := by
      ext s i; exact congr_fun (frame_constructed_nS_nVec s).1.symm i
    rw [← hfn]
    refine hdT.congr_deriv ?_
    rw [hnSBar, hnVBar]
    dsimp only [k1Bar, kTBar]
    module
  have hdnSBar_eq : HasDerivAt (nS lpBar lmBar)
      (k1Bar • nT lpBar lmBar t + (-kSBar) • nVec lpBar lmBar t) t := by
    have hfn : (fun s ↦ -nVec lp lm s) = nS lpBar lmBar := by
      ext s i; exact congr_fun (frame_constructed_nS_nVec s).2.1.symm i
    rw [← hfn]
    refine hdV.neg.congr_deriv ?_
    rw [hnTBar, hnVBar]
    dsimp only [k1Bar, kSBar]
    module
  obtain ⟨hdlpBar, hdlmBar⟩ := hasDerivAt_lp_lm_of_orthonormal hdnTBar_eq hdnSBar_eq
  have hdγBar :
      HasDerivAt γBar (((aBar + bBar) / 2) • lpBar t + ((aBar - bBar) / 2) • lmBar t) t := by
    refine (hdγ.add (hdlam.smul hdS)).congr_deriv ?_
    dsimp only [aBar, bBar, lpBar, lmBar]
    rw [ellTildeMinus_def, ellTildePlus_def]
    module
  obtain ⟨ek1, ek2, ek3⟩ := eq_kappa_of_hasDerivAt h4Bar hdlpBar hdlmBar
  obtain ⟨eα, eβ⟩ := eq_alpha_beta_of_hasDerivAt h4Bar hdγBar
  exact ⟨ek1.symm, ek2.symm, ek3.symm, eα.symm, eβ.symm⟩

end

end Papers.arxiv_2412_10708
