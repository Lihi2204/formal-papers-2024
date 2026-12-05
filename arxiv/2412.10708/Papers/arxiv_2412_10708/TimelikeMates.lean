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

public import Papers.arxiv_2412_10708.LightlikeMates

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Section 2.2: Timelike Mates `(n^T, n̄^T)`

This module formalizes Section 2.2 of Nakatsuyama–Takahashi, *Bertrand lightcone framed curves in
the Lorentz-Minkowski 3-space* (`arXiv:2412.10708`), treating timelike `(n^T, n̄^T)`-mates:

1. **Characterization**: `isBertrandCurve_nT_iff` (`Theorem timelike-mate`), showing that
   `(γ, ℓ^+, ℓ^-)` is an `(n^T, n̄^T)`-Bertrand curve if and only if there exist smooth
   functions `λ, θ : ℝ → ℝ` with `DenseNonzeroOn I λ` satisfying
   `λ(t)(κ₂(t) + κ₃(t)) cos θ(t) - (α(t) - β(t) + λ(t) κ₁(t)) sin θ(t) = 0`.
2. **Curvature formulas**: `curvature_nT` (`Proposition curvature-timelike-mate`), computing
   `κ̄₁`, `κ̄^T`, `κ̄^S`, `ā`, `b̄` for the constructed mate.
3. **Lightcone-circle special case**: `isBertrandCurve_nT_of_lightconeCircleFrame` (`Remark`),
   showing that any lightcone framed curve with `κ₁ = 0` and `κ₂ + κ₃ = 0` is an
   `(n^T, n̄^T)`-Bertrand curve (via `θ ≡ 0`).

## Source correspondence

- Section 2.2: `isBertrandCurve_nT_iff` (`Theorem timelike-mate`), `curvature_nT`
  (`Proposition curvature-timelike-mate`), `isBertrandCurve_nT_of_lightconeCircleFrame`.

## Formalization Notes

- In Proposition `curvature-timelike-mate`, the final statement prints
  `κ̄₁(t) = κ₁(t) cos θ(t) - κ^T(t) sin θ(t)` whereas the proof (`dot{n̄^T}(t)` in the same
  proposition) and direct differentiation give `κ̄₁(t) = κ₁(t) cos θ(t) + κ^T(t) sin θ(t)`;
  `curvature_nT` states and proves the exact verified formula `κ₁(t) cos θ(t) + κ^T(t) sin θ(t)`.
-/

@[expose] public section

open scoped BigOperators ContDiff Real

namespace Papers.arxiv_2412_10708

noncomputable section

/-! ### 1. Smooth Angle Parametrization and `Delta4` Basis for `(n^T, n̄^T)`-Mates -/

private theorem nS_nVec_rotation_of_eq_nT {lp lm lpBar lmBar : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (h4Bar : (lpBar t, lmBar t) ∈ Delta4)
    (hnT : nT lpBar lmBar t = nT lp lm t) :
    ∃ x y : ℝ, x ^ 2 + y ^ 2 = 1 ∧
      nVec lpBar lmBar t = x • nVec lp lm t - y • nS lp lm t ∧
      nS lpBar lmBar t = y • nVec lp lm t + x • nS lp lm t := by
  have hVBar := minkowskiInner_nVec_self h4Bar
  have hV := minkowskiInner_nVec_self h4
  have hS := minkowskiInner_nS_self h4
  have hSV := minkowskiInner_nS_nVec lp lm t
  have hVS : minkowskiInner (nVec lp lm t) (nS lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hSV
  have hexpV := eq_orthonormal_expansion h4 (nVec lpBar lmBar t)
  have hVt : minkowskiInner (nVec lpBar lmBar t) (nT lp lm t) = 0 := by
    rw [← hnT, minkowskiInner_comm]; exact minkowskiInner_nT_nVec lpBar lmBar t
  set x := minkowskiInner (nVec lpBar lmBar t) (nVec lp lm t)
  set y := -minkowskiInner (nVec lpBar lmBar t) (nS lp lm t)
  have hVeq : nVec lpBar lmBar t = x • nVec lp lm t - y • nS lp lm t := by
    rw [hexpV, hVt, neg_zero, zero_smul, zero_add]
    dsimp only [x, y]
    module
  have hnormV : x ^ 2 + y ^ 2 = 1 := by
    have h1 := hVBar
    rw [hVeq, minkowskiInner_sub_left, minkowskiInner_sub_right, minkowskiInner_sub_right] at h1
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right, hV, hS, hSV, hVS] at h1
    linarith
  have hcross : nS lpBar lmBar t = y • nVec lp lm t + x • nS lp lm t := by
    have hcr := minkowskiCross_nVec_nT h4Bar
    rw [hnT, hVeq, minkowskiCross_sub_left, minkowskiCross_smul_left, minkowskiCross_smul_left,
      minkowskiCross_nVec_nT h4, minkowskiCross_antisymm (nS lp lm t) (nT lp lm t),
      minkowskiCross_nT_nS] at hcr
    rw [← hcr]
    module
  exact ⟨x, y, hnormV, hVeq, hcross⟩

private theorem exists_cos_sin_eq_of_sq_add_sq_eq_one {x y : ℝ} (hxy : x ^ 2 + y ^ 2 = 1) :
    ∃ θ : ℝ, Real.cos θ = x ∧ Real.sin θ = y := by
  have hx1 : -1 ≤ x := by nlinarith [sq_nonneg y]
  have hx2 : x ≤ 1 := by nlinarith [sq_nonneg y]
  have hsq : Real.sin (Real.arccos x) ^ 2 = y ^ 2 := by
    rw [Real.sin_arccos, Real.sq_sqrt (by nlinarith)]; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
  · exact ⟨Real.arccos x, Real.cos_arccos hx1 hx2, h⟩
  · exact ⟨-Real.arccos x, by rw [Real.cos_neg, Real.cos_arccos hx1 hx2],
      by rw [Real.sin_neg, h, neg_neg]⟩

private theorem contDiffOn_angle_of_unit_circle {I : Set ℝ} (hI : IsOpenInterval I)
    {x y : ℝ → ℝ} (hx : ContDiffOn ℝ ∞ x I) (hy : ContDiffOn ℝ ∞ y I)
    (hxy : ∀ t ∈ I, x t ^ 2 + y t ^ 2 = 1) :
    ∃ θ : ℝ → ℝ, ContDiffOn ℝ ∞ θ I ∧
      ∀ t ∈ I, x t = Real.cos (θ t) ∧ y t = Real.sin (θ t) := by
  obtain ⟨t₀, ht₀⟩ := hI.nonempty
  obtain ⟨θ₀, hcos0, hsin0⟩ := exists_cos_sin_eq_of_sq_add_sq_eq_one (hxy t₀ ht₀)
  let g : ℝ → ℝ := fun t ↦ x t * deriv y t - y t * deriv x t
  have hg_cd : ContDiffOn ℝ ∞ g I :=
    (hx.mul (ContDiffOn.deriv_of_isOpen hy hI.isOpen le_rfl)).sub
      (hy.mul (ContDiffOn.deriv_of_isOpen hx hI.isOpen le_rfl))
  let θ : ℝ → ℝ := fun t ↦ θ₀ + ∫ s in t₀..t, g s
  have hθ_deriv : ∀ t ∈ I, HasDerivAt θ (g t) t := by
    intro t ht
    have h1 := hI.hasDerivAt_intervalIntegral hg_cd.continuousOn ht₀ ht
    have h2 : HasDerivAt (fun s ↦ θ₀ + ∫ u in t₀..s, g u) (0 + g t) t :=
      (hasDerivAt_const t θ₀).add h1
    simpa only [zero_add] using h2
  have hθ_cd : ContDiffOn ℝ ∞ θ I :=
    contDiffOn_const.add (hI.contDiffOn_intervalIntegral hg_cd ht₀)
  refine ⟨θ, hθ_cd, fun t ht ↦ ?_⟩
  let u : ℝ → ℝ := fun s ↦ x s * Real.cos (θ s) + y s * Real.sin (θ s)
  let v : ℝ → ℝ := fun s ↦ y s * Real.cos (θ s) - x s * Real.sin (θ s)
  have hderiv_uv : ∀ s ∈ I, HasDerivAt u 0 s ∧ HasDerivAt v 0 s := by
    intro s hs
    have hdx : HasDerivAt x (deriv x s) s :=
      ((hx.differentiableOn (by simp) s hs).differentiableAt (hI.isOpen.mem_nhds hs)).hasDerivAt
    have hdy : HasDerivAt y (deriv y s) s :=
      ((hy.differentiableOn (by simp) s hs).differentiableAt (hI.isOpen.mem_nhds hs)).hasDerivAt
    have hdθ := hθ_deriv s hs
    have hcs := hdθ.cos
    have hsn := hdθ.sin
    have hsq_deriv : HasDerivAt (fun r ↦ x r ^ 2 + y r ^ 2)
        (2 * x s * deriv x s + 2 * y s * deriv y s) s := by
      have hx2 : HasDerivAt (fun r ↦ x r ^ 2) (2 * x s * deriv x s) s :=
        ((hdx.mul hdx).congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ by simp [sq])
      have hy2 : HasDerivAt (fun r ↦ y r ^ 2) (2 * y s * deriv y s) s :=
        ((hdy.mul hdy).congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun r ↦ by simp [sq])
      exact hx2.add hy2
    have hsq_const : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 s := hasDerivAt_const s 1
    have hsq_eq : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[nhds s] fun r ↦ x r ^ 2 + y r ^ 2 :=
      Filter.eventually_of_mem (hI.isOpen.mem_nhds hs) fun r hr ↦ (hxy r hr).symm
    have hdot0 : x s * deriv x s + y s * deriv y s = 0 := by
      have h0 := (hsq_deriv.congr_of_eventuallyEq hsq_eq).unique hsq_const
      linarith
    have hxy_s := hxy s hs
    have hu' : deriv x s * Real.cos (θ s) + x s * (-Real.sin (θ s) * g s) +
        (deriv y s * Real.sin (θ s) + y s * (Real.cos (θ s) * g s)) = 0 := by
      dsimp only [g]
      linear_combination -(Real.cos (θ s) * deriv x s + Real.sin (θ s) * deriv y s) * hxy_s +
        (Real.cos (θ s) * x s + Real.sin (θ s) * y s) * hdot0
    have hv' : deriv y s * Real.cos (θ s) + y s * (-Real.sin (θ s) * g s) -
        (deriv x s * Real.sin (θ s) + x s * (Real.cos (θ s) * g s)) = 0 := by
      dsimp only [g]
      linear_combination -(Real.cos (θ s) * deriv y s - Real.sin (θ s) * deriv x s) * hxy_s +
        (Real.cos (θ s) * y s - Real.sin (θ s) * x s) * hdot0
    exact ⟨((hdx.mul hcs).add (hdy.mul hsn)).congr_deriv hu',
      ((hdy.mul hcs).sub (hdx.mul hsn)).congr_deriv hv'⟩
  have hu_const := hI.eq_const_of_hasDerivAt_zero (fun s hs ↦ (hderiv_uv s hs).1) ht ht₀
  have hv_const := hI.eq_const_of_hasDerivAt_zero (fun s hs ↦ (hderiv_uv s hs).2) ht ht₀
  have hθt0 : θ t₀ = θ₀ := by dsimp only [θ]; simp
  have hu0 : u t₀ = 1 := by
    dsimp only [u]
    rw [hθt0, hcos0, hsin0]
    linear_combination hxy t₀ ht₀
  have hv0 : v t₀ = 0 := by
    dsimp only [v]
    rw [hθt0, hcos0, hsin0]
    ring
  have hut : x t * Real.cos (θ t) + y t * Real.sin (θ t) = 1 := hu_const.trans hu0
  have hvt : y t * Real.cos (θ t) - x t * Real.sin (θ t) = 0 := hv_const.trans hv0
  have hsc : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
  refine ⟨?_, ?_⟩
  · linear_combination Real.cos (θ t) * hut - Real.sin (θ t) * hvt - x t * hsc
  · linear_combination Real.sin (θ t) * hut + Real.cos (θ t) * hvt - y t * hsc

private theorem delta4_constructed_nT {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (θ : ℝ) :
    let nTB := nT lp lm t
    let nSB := Real.sin θ • nVec lp lm t + Real.cos θ • nS lp lm t
    (nTB + nSB, nTB - nSB) ∈ Delta4 := by
  intro nTB nSB
  have hT := minkowskiInner_nT_self h4
  have hS := minkowskiInner_nS_self h4
  have hV := minkowskiInner_nVec_self h4
  have hTS := minkowskiInner_nT_nS h4
  have hTV := minkowskiInner_nT_nVec lp lm t
  have hSV := minkowskiInner_nS_nVec lp lm t
  have hVS : minkowskiInner (nVec lp lm t) (nS lp lm t) = 0 := by
    rw [minkowskiInner_comm]; exact hSV
  have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hnTB : minkowskiInner nTB nTB = -1 := hT
  have hnSB : minkowskiInner nSB nSB = 1 := by
    dsimp only [nSB]
    rw [minkowskiInner_add_left, minkowskiInner_add_right, minkowskiInner_add_right]
    simp only [minkowskiInner_smul_left, minkowskiInner_smul_right, hV, hS, hVS, hSV]
    nlinarith [hsc]
  have hnTSB : minkowskiInner nTB nSB = 0 := by
    dsimp only [nTB, nSB]
    rw [minkowskiInner_add_right]
    simp only [minkowskiInner_smul_right, hTV, hTS]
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
      congr 1; rw [minkowskiInner_add_right]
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

private theorem frame_constructed_nT {lp lm : ℝ → Fin 3 → ℝ} {t : ℝ}
    (h4 : (lp t, lm t) ∈ Delta4) (θ : ℝ) :
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦ nT lp lm s + Real.sin θ • nVec lp lm s +
      Real.cos θ • nS lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦ nT lp lm s - Real.sin θ • nVec lp lm s -
      Real.cos θ • nS lp lm s
    nT lpBar lmBar t = nT lp lm t ∧
      nS lpBar lmBar t = Real.sin θ • nVec lp lm t + Real.cos θ • nS lp lm t ∧
      nVec lpBar lmBar t = Real.cos θ • nVec lp lm t - Real.sin θ • nS lp lm t := by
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
    have hlp : nT lp lm t + Real.sin θ • nVec lp lm t + Real.cos θ • nS lp lm t =
        nT lp lm t + (Real.sin θ • nVec lp lm t + Real.cos θ • nS lp lm t) := by module
    have hlm : nT lp lm t - Real.sin θ • nVec lp lm t - Real.cos θ • nS lp lm t =
        nT lp lm t - (Real.sin θ • nVec lp lm t + Real.cos θ • nS lp lm t) := by module
    rw [hlp, hlm, minkowskiCross_add_left, minkowskiCross_sub_right, minkowskiCross_sub_right,
      minkowskiCross_self, minkowskiCross_add_right, minkowskiCross_add_left,
      minkowskiCross_add_left, minkowskiCross_add_right, minkowskiCross_add_right]
    simp only [minkowskiCross_smul_left, minkowskiCross_smul_right, minkowskiCross_self]
    rw [minkowskiCross_nT_nS, minkowskiCross_antisymm (nT lp lm t) (nVec lp lm t),
      minkowskiCross_nVec_nT h4, minkowskiCross_antisymm (nVec lp lm t) (nS lp lm t),
      minkowskiCross_nS_nVec h4, minkowskiCross_antisymm (nS lp lm t) (nT lp lm t),
      minkowskiCross_nT_nS]
    ext i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.zero_apply,
      smul_eq_mul, add_zero]
    ring

/-! ### 2. Main Theorems of Section 2.2 -/

/-- **Characterization of `(n^T, n̄^T)`-Bertrand curves** (`Theorem timelike-mate`). -/
theorem isBertrandCurve_nT_iff {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm) :
    IsBertrandCurve I γ lp lm (nT lp lm) (fun lpBar lmBar ↦ nT lpBar lmBar) ↔
      ∃ lam θ : ℝ → ℝ, ContDiffOn ℝ ∞ lam I ∧ ContDiffOn ℝ ∞ θ I ∧
        DenseNonzeroOn I lam ∧
        ∀ t ∈ I, lam t * (kappa2 lp lm t + kappa3 lp lm t) * Real.cos (θ t) -
          (alphaCoeff γ lm t - betaCoeff γ lp t + lam t * kappa1 lp lm t) *
            Real.sin (θ t) = 0 := by
  constructor
  · rintro ⟨γBar, lpBar, lmBar, _, hBar, _, lam, hlam, hdnz, heq⟩
    have h4 : ∀ t ∈ I, (lp t, lm t) ∈ Delta4 := h.2.2.2.1
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := hBar.2.2.2.1
    let x : ℝ → ℝ := fun t ↦ minkowskiInner (nVec lpBar lmBar t) (nVec lp lm t)
    let y : ℝ → ℝ := fun t ↦ -minkowskiInner (nVec lpBar lmBar t) (nS lp lm t)
    have hx_cd : ContDiffOn ℝ ∞ x I :=
      contDiffOn_minkowskiInner (contDiffOn_nVec hBar.2.1 hBar.2.2.1)
        (contDiffOn_nVec h.2.1 h.2.2.1)
    have hy_cd : ContDiffOn ℝ ∞ y I :=
      (contDiffOn_minkowskiInner (contDiffOn_nVec hBar.2.1 hBar.2.2.1)
        (contDiffOn_nS h.2.1 h.2.2.1)).neg
    have hxy : ∀ t ∈ I, x t ^ 2 + y t ^ 2 = 1 := by
      intro t ht
      obtain ⟨x', y', hsq, hV, _⟩ := nS_nVec_rotation_of_eq_nT (h4 t ht) (h4Bar t ht)
        (heq t ht).2.symm
      have h1V := minkowskiInner_nVec_self (h4 t ht)
      have h1S := minkowskiInner_nS_self (h4 t ht)
      have h2 := minkowskiInner_nS_nVec lp lm t
      have h2' : minkowskiInner (nVec lp lm t) (nS lp lm t) = 0 := by
        rw [minkowskiInner_comm]; exact h2
      have hx' : x' = x t := by
        dsimp only [x]
        rw [hV, minkowskiInner_sub_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
          h1V, h2]
        ring
      have hy' : y' = y t := by
        dsimp only [y]
        rw [hV, minkowskiInner_sub_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
          h2', h1S]
        ring
      rw [← hx', ← hy']; exact hsq
    obtain ⟨θ, hθ_cd, hθ_eq⟩ := contDiffOn_angle_of_unit_circle hI hx_cd hy_cd hxy
    refine ⟨lam, θ, hlam, hθ_cd, hdnz, fun t ht ↦ ?_⟩
    obtain ⟨x', y', _, hV, hS⟩ := nS_nVec_rotation_of_eq_nT (h4 t ht) (h4Bar t ht)
      (heq t ht).2.symm
    have h1V := minkowskiInner_nVec_self (h4 t ht)
    have h1S := minkowskiInner_nS_self (h4 t ht)
    have h2 := minkowskiInner_nS_nVec lp lm t
    have h2' : minkowskiInner (nVec lp lm t) (nS lp lm t) = 0 := by
      rw [minkowskiInner_comm]; exact h2
    have hx' : x' = x t := by
      dsimp only [x]
      rw [hV, minkowskiInner_sub_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
        h1V, h2]
      ring
    have hy' : y' = y t := by
      dsimp only [y]
      rw [hV, minkowskiInner_sub_left, minkowskiInner_smul_left, minkowskiInner_smul_left,
        h2', h1S]
      ring
    have hS' : nS lpBar lmBar t = Real.sin (θ t) • nVec lp lm t +
        Real.cos (θ t) • nS lp lm t := by
      rw [hS, hx', hy', (hθ_eq t ht).1, (hθ_eq t ht).2]
    have hdγ := hasDerivAt_gamma_orthonormal h ht
    have hdlam : HasDerivAt lam (deriv lam t) t :=
      ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
    have hdnT := hasDerivAt_nT hI.isOpen h ht
    have hd_sum : HasDerivAt (fun s ↦ γ s + lam s • nT lp lm s)
        ((aCoeff γ lp lm t + deriv lam t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappa1 lp lm t) • nS lp lm t +
          (lam t * kappaT lp lm t) • nVec lp lm t) t := by
      refine (hdγ.add (hdlam.smul hdnT)).congr_deriv ?_
      module
    have hdγBar_eq : HasDerivAt γBar
        ((aCoeff γ lp lm t + deriv lam t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappa1 lp lm t) • nS lp lm t +
          (lam t * kappaT lp lm t) • nVec lp lm t) t :=
      hd_sum.congr_of_eventuallyEq (Filter.eventually_of_mem (hI.isOpen.mem_nhds ht)
        fun s hs ↦ (heq s hs).1)
    have hdγBar_bar := hasDerivAt_gamma_orthonormal hBar ht
    have heq_deriv := hdγBar_bar.unique hdγBar_eq
    have hnTBar_eq : nT lpBar lmBar t = nT lp lm t := (heq t ht).2.symm
    rw [hnTBar_eq, hS'] at heq_deriv
    have hvec : aCoeff γBar lpBar lmBar t • nT lp lm t +
        (bCoeff γBar lpBar lmBar t * Real.cos (θ t)) • nS lp lm t +
        (bCoeff γBar lpBar lmBar t * Real.sin (θ t)) • nVec lp lm t =
        (aCoeff γ lp lm t + deriv lam t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappa1 lp lm t) • nS lp lm t +
          (lam t * kappaT lp lm t) • nVec lp lm t := by
      rw [← heq_deriv]; module
    have hc1 := eq_coeffs_of_eq_orthonormal_combo (h4 t ht)
      (w := aCoeff γBar lpBar lmBar t • nT lp lm t +
        (bCoeff γBar lpBar lmBar t * Real.cos (θ t)) • nS lp lm t +
        (bCoeff γBar lpBar lmBar t * Real.sin (θ t)) • nVec lp lm t) rfl
    have hc2 := eq_coeffs_of_eq_orthonormal_combo (h4 t ht) hvec
    have hS_eq : (alphaCoeff γBar lmBar t - betaCoeff γBar lpBar t) * Real.cos (θ t) =
        bCoeff γ lp lm t + lam t * kappa1 lp lm t := by
      have h1 := hc1.2.1; have h2 := hc2.2.1; rw [hvec] at h1
      rw [← bCoeff_def]; linarith
    have hV_eq : (alphaCoeff γBar lmBar t - betaCoeff γBar lpBar t) * Real.sin (θ t) =
        lam t * kappaT lp lm t := by
      have h1 := hc1.2.2; have h2 := hc2.2.2; rw [hvec] at h1
      rw [← bCoeff_def]; linarith
    rw [kappaT_def] at hV_eq
    rw [bCoeff_def] at hS_eq
    linear_combination -Real.cos (θ t) * hV_eq + Real.sin (θ t) * hS_eq
  · rintro ⟨lam, θ, hlam, hθ, hdnz, hrel⟩
    let γBar : ℝ → Fin 3 → ℝ := fun t ↦ γ t + lam t • nT lp lm t
    let lpBar : ℝ → Fin 3 → ℝ := fun t ↦
      nT lp lm t + Real.sin (θ t) • nVec lp lm t + Real.cos (θ t) • nS lp lm t
    let lmBar : ℝ → Fin 3 → ℝ := fun t ↦
      nT lp lm t - Real.sin (θ t) • nVec lp lm t - Real.cos (θ t) • nS lp lm t
    have hlpBar_cd : ContDiffOn ℝ ∞ lpBar I :=
      ((contDiffOn_nT h.2.1 h.2.2.1).add ((Real.contDiff_sin.comp_contDiffOn hθ).smul
        (contDiffOn_nVec h.2.1 h.2.2.1))).add ((Real.contDiff_cos.comp_contDiffOn hθ).smul
        (contDiffOn_nS h.2.1 h.2.2.1))
    have hlmBar_cd : ContDiffOn ℝ ∞ lmBar I :=
      ((contDiffOn_nT h.2.1 h.2.2.1).sub ((Real.contDiff_sin.comp_contDiffOn hθ).smul
        (contDiffOn_nVec h.2.1 h.2.2.1))).sub ((Real.contDiff_cos.comp_contDiffOn hθ).smul
        (contDiffOn_nS h.2.1 h.2.2.1))
    have h4Bar : ∀ t ∈ I, (lpBar t, lmBar t) ∈ Delta4 := by
      intro t ht
      have hd4 := delta4_constructed_nT (h.2.2.2.1 t ht) (θ t)
      have heq1 : lpBar t = nT lp lm t + (Real.sin (θ t) • nVec lp lm t +
          Real.cos (θ t) • nS lp lm t) := by dsimp only [lpBar]; module
      have heq2 : lmBar t = nT lp lm t - (Real.sin (θ t) • nVec lp lm t +
          Real.cos (θ t) • nS lp lm t) := by dsimp only [lmBar]; module
      rwa [heq1, heq2]
    let aBar : ℝ → ℝ := fun t ↦ aCoeff γ lp lm t + deriv lam t
    let bBar : ℝ → ℝ := fun t ↦
      lam t * kappaT lp lm t * Real.sin (θ t) +
        (bCoeff γ lp lm t + lam t * kappa1 lp lm t) * Real.cos (θ t)
    let αBar : ℝ → ℝ := fun t ↦ (aBar t + bBar t) / 2
    let βBar : ℝ → ℝ := fun t ↦ (aBar t - bBar t) / 2
    have haBar_cd : ContDiffOn ℝ ∞ aBar I :=
      (contDiffOn_aCoeff hI.isOpen h).add (ContDiffOn.deriv_of_isOpen hlam hI.isOpen le_rfl)
    have hbBar_cd : ContDiffOn ℝ ∞ bBar I :=
      ((hlam.mul (contDiffOn_kappaT hI.isOpen h)).mul (Real.contDiff_sin.comp_contDiffOn hθ)).add
        (((contDiffOn_bCoeff hI.isOpen h).add (hlam.mul (contDiffOn_kappa1 hI.isOpen h))).mul
          (Real.contDiff_cos.comp_contDiffOn hθ))
    have hαBar_cd : ContDiffOn ℝ ∞ αBar I := (haBar_cd.add hbBar_cd).div_const 2
    have hβBar_cd : ContDiffOn ℝ ∞ βBar I := (haBar_cd.sub hbBar_cd).div_const 2
    have hγBar_deriv : ∀ t ∈ I, HasDerivAt γBar (αBar t • lpBar t + βBar t • lmBar t) t := by
      intro t ht
      have hdγ := hasDerivAt_gamma_orthonormal h ht
      have hdlam : HasDerivAt lam (deriv lam t) t :=
        ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
      have hdnT := hasDerivAt_nT hI.isOpen h ht
      refine (hdγ.add (hdlam.smul hdnT)).congr_deriv ?_
      have hc : (bCoeff γ lp lm t + lam t * kappa1 lp lm t) * Real.sin (θ t) =
          lam t * kappaT lp lm t * Real.cos (θ t) := by
        rw [bCoeff_def, kappaT_def]; linarith [hrel t ht]
      have hsc : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
      have hb_cos : bCoeff γ lp lm t + lam t * kappa1 lp lm t = bBar t * Real.cos (θ t) := by
        dsimp only [bBar]
        linear_combination -(bCoeff γ lp lm t + lam t * kappa1 lp lm t) * hsc +
          Real.sin (θ t) * hc
      have hb_sin : lam t * kappaT lp lm t = bBar t * Real.sin (θ t) := by
        dsimp only [bBar]
        linear_combination -(lam t * kappaT lp lm t) * hsc - Real.cos (θ t) * hc
      dsimp only [αBar, βBar, aBar, lpBar, lmBar]
      have heq1 : (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) +
          (lam t • (kappa1 lp lm t • nS lp lm t + kappaT lp lm t • nVec lp lm t) +
            deriv lam t • nT lp lm t) =
          (aCoeff γ lp lm t + deriv lam t) • nT lp lm t +
            (bCoeff γ lp lm t + lam t * kappa1 lp lm t) • nS lp lm t +
            (lam t * kappaT lp lm t) • nVec lp lm t := by module
      rw [heq1, hb_cos, hb_sin]
      module
    have hBar : IsLightconeFramedCurve I γBar lpBar lmBar :=
      ⟨h.1.add (hlam.smul (contDiffOn_nT h.2.1 h.2.2.1)), hlpBar_cd, hlmBar_cd, h4Bar,
        αBar, βBar, hαBar_cd, hβBar_cd, hγBar_deriv⟩
    refine ⟨γBar, lpBar, lmBar, h, hBar, fun t ht ↦ ?_, lam, hlam, hdnz, fun t ht ↦ ⟨rfl, ?_⟩⟩
    · have hnT_eq : nT lpBar lmBar t = nT lp lm t := by
        ext i; simp only [nT_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]; ring
      change nT lp lm t ≠ 0 ∧ nT lpBar lmBar t ≠ 0
      rw [hnT_eq]
      exact ⟨nT_ne_zero (h.2.2.2.1 t ht), nT_ne_zero (h.2.2.2.1 t ht)⟩
    · ext i; simp only [nT_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]; ring

/-- **Curvature formulas for `(n^T, n̄^T)`-mates** (resolving the `± κ^T sin θ` sign discrepancy
in Proposition `curvature-timelike-mate`). -/
theorem curvature_nT {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    {lam θ : ℝ → ℝ} (hlam : ContDiffOn ℝ ∞ lam I) (hθ : ContDiffOn ℝ ∞ θ I)
    (hrel : ∀ t ∈ I, lam t * (kappa2 lp lm t + kappa3 lp lm t) * Real.cos (θ t) -
      (alphaCoeff γ lm t - betaCoeff γ lp t + lam t * kappa1 lp lm t) * Real.sin (θ t) = 0)
    {t : ℝ} (ht : t ∈ I) :
    let γBar : ℝ → Fin 3 → ℝ := fun s ↦ γ s + lam s • nT lp lm s
    let lpBar : ℝ → Fin 3 → ℝ := fun s ↦
      nT lp lm s + Real.sin (θ s) • nVec lp lm s + Real.cos (θ s) • nS lp lm s
    let lmBar : ℝ → Fin 3 → ℝ := fun s ↦
      nT lp lm s - Real.sin (θ s) • nVec lp lm s - Real.cos (θ s) • nS lp lm s
    let k1Bar := kappa1 lp lm t * Real.cos (θ t) + kappaT lp lm t * Real.sin (θ t)
    let kTBar := -(kappa1 lp lm t * Real.sin (θ t)) + kappaT lp lm t * Real.cos (θ t)
    let kSBar := kappaS lp lm t - deriv θ t
    let aBar := aCoeff γ lp lm t + deriv lam t
    let bBar := lam t * kappaT lp lm t * Real.sin (θ t) +
      (bCoeff γ lp lm t + lam t * kappa1 lp lm t) * Real.cos (θ t)
    kappa1 lpBar lmBar t = k1Bar ∧ kappa2 lpBar lmBar t = (kTBar + kSBar) / 2 ∧
      kappa3 lpBar lmBar t = (kTBar - kSBar) / 2 ∧
      alphaCoeff γBar lmBar t = (aBar + bBar) / 2 ∧
      betaCoeff γBar lpBar t = (aBar - bBar) / 2 := by
  intro γBar lpBar lmBar k1Bar kTBar kSBar aBar bBar
  have h4 := h.2.2.2.1 t ht
  have h4Bar : (lpBar t, lmBar t) ∈ Delta4 := by
    have hd4 := delta4_constructed_nT h4 (θ t)
    have heq1 : lpBar t = nT lp lm t + (Real.sin (θ t) • nVec lp lm t +
        Real.cos (θ t) • nS lp lm t) := by dsimp only [lpBar]; module
    have heq2 : lmBar t = nT lp lm t - (Real.sin (θ t) • nVec lp lm t +
        Real.cos (θ t) • nS lp lm t) := by dsimp only [lmBar]; module
    rwa [heq1, heq2]
  have hf := frame_constructed_nT h4 (θ t)
  set nTBar := nT lpBar lmBar t
  set nSBar := nS lpBar lmBar t
  set nVBar := nVec lpBar lmBar t
  have hnTBar : nTBar = nT lp lm t := by
    ext i; simp only [nTBar, nT_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hnSBar : nSBar = Real.sin (θ t) • nVec lp lm t + Real.cos (θ t) • nS lp lm t := by
    ext i; simp only [nSBar, nS_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]
    ring
  have hnVBar : nVBar = Real.cos (θ t) • nVec lp lm t - Real.sin (θ t) • nS lp lm t := by
    dsimp only [nVBar, lpBar, lmBar]
    exact hf.2.2
  have hdθ : HasDerivAt θ (deriv θ t) t :=
    ((hθ.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdlam : HasDerivAt lam (deriv lam t) t :=
    ((hlam.differentiableOn (by simp) t ht).differentiableAt (hI.isOpen.mem_nhds ht)).hasDerivAt
  have hdT := hasDerivAt_nT hI.isOpen h ht
  have hdS := hasDerivAt_nS hI.isOpen h ht
  have hdV := hasDerivAt_nVec_orthonormal hI.isOpen h ht
  have hdγ := hasDerivAt_gamma_orthonormal h ht
  have hdnTBar_eq : HasDerivAt (nT lpBar lmBar) (k1Bar • nSBar + kTBar • nVBar) t := by
    have hfn : nT lp lm = nT lpBar lmBar := by
      ext s i; simp only [nT_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]; ring
    rw [← hfn]
    refine hdT.congr_deriv ?_
    rw [hnSBar, hnVBar]
    dsimp only [k1Bar, kTBar]
    have hsc : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    linear_combination -(kappa1 lp lm t * nS lp lm t i + kappaT lp lm t * nVec lp lm t i) * hsc
  have hdnSBar_eq : HasDerivAt (nS lpBar lmBar) (k1Bar • nTBar + (-kSBar) • nVBar) t := by
    have hfn : (fun s ↦ Real.sin (θ s) • nVec lp lm s + Real.cos (θ s) • nS lp lm s) =
        nS lpBar lmBar := by
      ext s i; simp only [nS_def, lpBar, lmBar, Pi.smul_apply, Pi.add_apply, Pi.sub_apply]; ring
    have hd1 : HasDerivAt (fun s ↦ Real.sin (θ s) • nVec lp lm s)
        ((Real.cos (θ t) * deriv θ t) • nVec lp lm t +
          Real.sin (θ t) • (kappaT lp lm t • nT lp lm t + kappaS lp lm t • nS lp lm t)) t :=
      (hdθ.sin.smul hdV).congr_deriv (by module)
    have hd2 : HasDerivAt (fun s ↦ Real.cos (θ s) • nS lp lm s)
        ((-Real.sin (θ t) * deriv θ t) • nS lp lm t + Real.cos (θ t) •
          (kappa1 lp lm t • nT lp lm t + (-kappaS lp lm t) • nVec lp lm t)) t :=
      (hdθ.cos.smul hdS).congr_deriv (by module)
    have hd : HasDerivAt (fun s ↦ Real.sin (θ s) • nVec lp lm s + Real.cos (θ s) • nS lp lm s)
        (k1Bar • nTBar + (-kSBar) • nVBar) t := by
      refine (hd1.add hd2).congr_deriv ?_
      rw [hnTBar, hnVBar]
      dsimp only [k1Bar, kSBar]
      ext i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    rwa [hfn] at hd
  have hdlpBar : HasDerivAt lpBar
      (k1Bar • lpBar t + (2 * ((kTBar - kSBar) / 2)) • nVec lpBar lmBar t) t := by
    have hfn : nT lpBar lmBar + nS lpBar lmBar = lpBar := by
      ext s i; exact congr_fun (nT_add_nS lpBar lmBar s) i
    have hd : HasDerivAt (nT lpBar lmBar + nS lpBar lmBar)
        (k1Bar • lpBar t + (2 * ((kTBar - kSBar) / 2)) • nVec lpBar lmBar t) t := by
      refine (hdnTBar_eq.add hdnSBar_eq).congr_deriv ?_
      change k1Bar • nSBar + kTBar • nVBar + (k1Bar • nTBar + (-kSBar) • nVBar) = _
      have hadd : nTBar + nSBar = lpBar t := nT_add_nS lpBar lmBar t
      rw [← hadd]
      module
    rwa [hfn] at hd
  have hdlmBar : HasDerivAt lmBar
      ((-k1Bar) • lmBar t + (2 * ((kTBar + kSBar) / 2)) • nVec lpBar lmBar t) t := by
    have hfn : nT lpBar lmBar - nS lpBar lmBar = lmBar := by
      ext s i; exact congr_fun (nT_sub_nS lpBar lmBar s) i
    have hd : HasDerivAt (nT lpBar lmBar - nS lpBar lmBar)
        ((-k1Bar) • lmBar t + (2 * ((kTBar + kSBar) / 2)) • nVec lpBar lmBar t) t := by
      refine (hdnTBar_eq.sub hdnSBar_eq).congr_deriv ?_
      change k1Bar • nSBar + kTBar • nVBar - (k1Bar • nTBar + (-kSBar) • nVBar) = _
      have hsub : nTBar - nSBar = lmBar t := nT_sub_nS lpBar lmBar t
      rw [← hsub]
      module
    rwa [hfn] at hd
  have hdγBar :
      HasDerivAt γBar (((aBar + bBar) / 2) • lpBar t + ((aBar - bBar) / 2) • lmBar t) t := by
    refine (hdγ.add (hdlam.smul hdT)).congr_deriv ?_
    have hc : (bCoeff γ lp lm t + lam t * kappa1 lp lm t) * Real.sin (θ t) =
        lam t * kappaT lp lm t * Real.cos (θ t) := by
      rw [bCoeff_def, kappaT_def]; linarith [hrel t ht]
    have hsc : Real.cos (θ t) ^ 2 + Real.sin (θ t) ^ 2 = 1 := Real.cos_sq_add_sin_sq (θ t)
    have hb_cos : bCoeff γ lp lm t + lam t * kappa1 lp lm t = bBar * Real.cos (θ t) := by
      dsimp only [bBar]
      linear_combination -(bCoeff γ lp lm t + lam t * kappa1 lp lm t) * hsc +
        Real.sin (θ t) * hc
    have hb_sin : lam t * kappaT lp lm t = bBar * Real.sin (θ t) := by
      dsimp only [bBar]
      linear_combination -(lam t * kappaT lp lm t) * hsc - Real.cos (θ t) * hc
    dsimp only [aBar, lpBar, lmBar]
    have heq1 : (aCoeff γ lp lm t • nT lp lm t + bCoeff γ lp lm t • nS lp lm t) +
        (lam t • (kappa1 lp lm t • nS lp lm t + kappaT lp lm t • nVec lp lm t) +
          deriv lam t • nT lp lm t) =
        (aCoeff γ lp lm t + deriv lam t) • nT lp lm t +
          (bCoeff γ lp lm t + lam t * kappa1 lp lm t) • nS lp lm t +
          (lam t * kappaT lp lm t) • nVec lp lm t := by module
    rw [heq1, hb_cos, hb_sin]
    module
  obtain ⟨ek1, ek2, ek3⟩ := eq_kappa_of_hasDerivAt h4Bar hdlpBar hdlmBar
  obtain ⟨eα, eβ⟩ := eq_alpha_beta_of_hasDerivAt h4Bar hdγBar
  exact ⟨ek1.symm, ek2.symm, ek3.symm, eα.symm, eβ.symm⟩

/-- **Lightcone-circle frame special case** (`Remark` after `Proposition curvature-timelike-mate`):
any lightcone framed curve with `κ₁ = 0` and `κ₂ + κ₃ = 0` on `I` is an `(n^T, n̄^T)`-Bertrand
lightcone framed curve (taking `θ ≡ 0` and `λ ≡ 1`). -/
theorem isBertrandCurve_nT_of_lightconeCircleFrame {I : Set ℝ} (hI : IsOpenInterval I)
    {γ lp lm : ℝ → Fin 3 → ℝ} (h : IsLightconeFramedCurve I γ lp lm)
    (hk1 : ∀ t ∈ I, kappa1 lp lm t = 0)
    (hk23 : ∀ t ∈ I, kappa2 lp lm t + kappa3 lp lm t = 0) :
    IsBertrandCurve I γ lp lm (nT lp lm) (fun lpBar lmBar ↦ nT lpBar lmBar) := by
  rw [isBertrandCurve_nT_iff hI h]
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, contDiffOn_const, contDiffOn_const,
    denseNonzeroOn_of_ne_zero (fun _ _ ↦ one_ne_zero), fun t ht ↦ ?_⟩
  rw [hk23 t ht, hk1 t ht, Real.cos_zero, Real.sin_zero]
  ring

end

end Papers.arxiv_2412_10708
