module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaming Liang, "Primal-dual proximal bundle
   and conditional gradient methods for convex problems", arXiv:2412.00585,
   https://arxiv.org/abs/2412.00585, DOI: https://doi.org/10.1007/s10107-025-02307-z. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_00585.ConditionalGradientDuality

/-!
# Section 3.3: Two-Cuts and Multi-Cuts Conditional Gradient Variants

This module formalizes Section 3.3 of Jiaming Liang,
*Primal-dual proximal bundle and conditional gradient methods for convex problems*
(`arXiv:2412.00585v4`):

* Dual-to-primal KKT complementary slackness lemmas (`twoCut_dual_opt_implies_cs`,
  `multiCut_dual_opt_implies_cs`) deriving primal complementary slackness directly from
  minimizing the two-cuts (`[0, 1]`) and multi-cuts (`\Delta(I)`) dual subproblems.
* Single-step KKT duality (`twoCut_cg_duality`, `multiCut_cg_duality`) and general GBM-variant
  convergence (`cg_gbmVariant_converge`).
* Full trajectory specifications (`IsTwoCutCgRun`, `IsMultiCutCgRun`), full trajectory duality
  to `IsPdcpRun` (`twoCut_cg_duality_isPdcpRun`, `multiCut_cg_duality_isPdcpRun`), and direct
  convergence theorems (`twoCut_cg_converge`, `multiCut_cg_converge`).
-/

public section

noncomputable section

open Filter Set Topology
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2412_00585

private lemma coe_max_ereal' (a b : ℝ) :
    ((max a b : ℝ) : EReal) = max (a : EReal) (b : EReal) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h, max_eq_right (EReal.coe_le_coe_iff.mpr h)]
  · rw [max_eq_left h, max_eq_left (EReal.coe_le_coe_iff.mpr h)]

section HilbertNoComplete

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma isClosedConvex_affine' (c : ℝ) (s : H) :
    IsClosedConvex (fun u : H ↦ ((c + ⟪s, u⟫ : ℝ) : EReal)) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hp ha; have h2 := mul_le_mul_of_nonneg_left hq hb
    have h3 : a * c + b * c = c := by rw [← add_mul, hab, one_mul]
    linarith
  · exact (EReal.continuous_coe_iff.mpr
      (continuous_const.add (innerSL ℝ s).continuous)).lowerSemicontinuous

private lemma mem_subdifferential_affine_iff' (c : ℝ) (s u v : H) :
    v ∈ TauCeti.subdifferential (innerₗ H) (fun w : H ↦ ((c + ⟪s, w⟫ : ℝ) : EReal)) u ↔
      v = s := by
  rw [TauCeti.mem_subdifferential_coe_iff]
  constructor
  · intro h
    have h0 : ∀ w : H, ⟪w, v - s⟫ ≤ 0 := fun w ↦ by
      have hw := h (u + w); simp only [innerₗ_apply_apply, add_sub_cancel_left] at hw
      rw [inner_add_right] at hw; rw [inner_sub_right, real_inner_comm s w]; linarith
    have hnorm : ‖v - s‖ ^ 2 ≤ 0 := by
      have := h0 (v - s); rwa [real_inner_self_eq_norm_sq] at this
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (v - s)]))
  · rintro rfl w; simp only [innerₗ_apply_apply]
    have hw : w = u + (w - u) := by abel
    conv_rhs => rw [hw]
    rw [inner_add_right, real_inner_comm (w - u) v]; linarith

private lemma isMin_pdcpModelVal_of_subdiff' {Γ h : H → EReal} {lam : ℝ} {x₀ x_j z_j : H}
    (hs : z_j ∈ TauCeti.subdifferential (innerₗ H) Γ x_j)
    (hns : -z_j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) x_j) (u : H) :
    pdcpModelVal Γ h lam x₀ x_j ≤ pdcpModelVal Γ h lam x₀ u := by
  rw [pdcpModelVal_def, pdcpModelVal_def]
  have h1 := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hs u
  have h2 := TauCeti.add_le_of_mem_subdifferential (innerₗ H) hns u
  have h1b := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hs
  have h1t := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hs
  have h2b := TauCeti.ne_bot_of_mem_subdifferential (innerₗ H) hns
  have h2t := TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hns
  have hΓub := ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.mpr ⟨h1b, EReal.coe_ne_bot _⟩) h1
  have hpub := ne_bot_of_le_ne_bot (EReal.add_ne_bot_iff.mpr ⟨h2b, EReal.coe_ne_bot _⟩) h2
  rcases eq_or_ne (Γ u) ⊤ with hΓu | hΓu
  · rw [hΓu, EReal.top_add_of_ne_bot hpub]; exact le_top
  · rcases eq_or_ne (proxRegularizer h lam x₀ u) ⊤ with hpu | hpu
    · rw [hpu, EReal.add_top_of_ne_bot hΓub]; exact le_top
    · rw [← EReal.coe_toReal h1t h1b, ← EReal.coe_toReal hΓu hΓub, ← EReal.coe_add,
        EReal.coe_le_coe_iff, innerₗ_apply_apply] at h1
      rw [← EReal.coe_toReal h2t h2b, ← EReal.coe_toReal hpu hpub, ← EReal.coe_add,
        EReal.coe_le_coe_iff, innerₗ_apply_apply, inner_neg_right] at h2
      rw [← EReal.coe_toReal h1t h1b, ← EReal.coe_toReal h2t h2b, ← EReal.coe_toReal hΓu hΓub,
        ← EReal.coe_toReal hpu hpub, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith

end HilbertNoComplete

section CompleteHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma dual_line_first_order_nonneg {h : H → EReal} {lam a b : ℝ} {x₀ z₁ z₂ : H}
    (hh : IsClosedConvex h) (hlam : 0 < lam)
    (hmin : ∀ t ∈ Icc (0 : ℝ) 1,
      a + dualSmoothPart h lam x₀ z₁ ≤
        (1 - t) * a + t * b + dualSmoothPart h lam x₀ ((1 - t) • z₁ + t • z₂)) :
    0 ≤ (b - a) - ⟪dualGradNeg h lam x₀ z₁, z₂ - z₁⟫ := by
  let γ : ℝ → H := fun t ↦ z₁ + t • (z₂ - z₁)
  let φ : ℝ → ℝ := fun t ↦ a + t * (b - a) + dualSmoothPart h lam x₀ (γ t)
  have hγ : ∀ t : ℝ, γ t = (1 - t) • z₁ + t • z₂ := fun t ↦ by
    dsimp only [γ]; module
  have hγ0 : γ 0 = z₁ := by simp [γ]
  have hφ_min : ∀ t ∈ Icc (0 : ℝ) 1, φ 0 ≤ φ t := fun t ht ↦ by
    dsimp only [φ]
    rw [hγ0, zero_mul, add_zero, hγ t]
    have hlin : a + t * (b - a) = (1 - t) * a + t * b := by ring
    rw [hlin]; exact hmin t ht
  have hderiv_γ : HasDerivAt γ (z₂ - z₁) 0 := by
    have h1 := ((hasDerivAt_id (0 : ℝ)).smul_const (z₂ - z₁)).const_add z₁
    simpa only [id_eq, one_smul] using h1
  have hgrad := hasGradientAt_toReal_fenchelConjugate_proxRegularizer_neg hh hlam x₀ z₁
  have hderiv_smooth : HasDerivAt (fun t ↦ dualSmoothPart h lam x₀ (γ t))
      ⟪-dualGradNeg h lam x₀ z₁, z₂ - z₁⟫ 0 := by
    have hgrad' : HasFDerivAt (fun w ↦ dualSmoothPart h lam x₀ w)
        ((InnerProductSpace.toDual ℝ H) (-dualGradNeg h lam x₀ z₁)) (γ 0) := by
      rw [hγ0]
      simpa only [dualSmoothPart_def, dualGradNeg_def] using hgrad.hasFDerivAt
    have hcomp := hgrad'.comp_hasDerivAt 0 hderiv_γ
    simpa only [Function.comp_def, InnerProductSpace.toDual_apply_apply] using hcomp
  have hderiv_lin : HasDerivAt (fun t : ℝ ↦ a + t * (b - a)) (b - a) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const (b - a)).const_add a
  have hderiv_φ : HasDerivAt φ ((b - a) + ⟪-dualGradNeg h lam x₀ z₁, z₂ - z₁⟫) 0 :=
    hderiv_lin.add hderiv_smooth
  have hnonneg : 0 ≤ (b - a) + ⟪-dualGradNeg h lam x₀ z₁, z₂ - z₁⟫ := by
    have hlim : Tendsto (fun t : ℝ ↦ (φ t - φ 0) / t) (nhdsWithin 0 (Ioi 0))
        (nhds ((b - a) + ⟪-dualGradNeg h lam x₀ z₁, z₂ - z₁⟫)) := by
      have hsub : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t (ht : 0 < t) ↦ ne_of_gt ht
      simpa only [zero_add, smul_eq_mul, inv_mul_eq_div] using
        (hasDerivAt_iff_tendsto_slope_zero.mp hderiv_φ).mono_left (nhdsWithin_mono 0 hsub)
    refine ge_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    exact div_nonneg (sub_nonneg.mpr (hφ_min t ⟨le_of_lt ht.1, le_of_lt ht.2⟩)) (le_of_lt ht.1)
  rwa [inner_neg_left, ← sub_eq_add_neg] at hnonneg

/-- Dual-to-primal KKT complementary slackness for the two-cuts dual subproblem: minimizing
`\theta \mapsto \theta (-c_1) + (1-\theta) (-c_2) + (h^\lambda)^*(-(\theta z_1 + (1-\theta) z_2))`
over `\theta \in [0, 1]` forces `\theta \ell_1(x_\theta) + (1-\theta) \ell_2(x_\theta) =
\max\{\ell_1(x_\theta), \ell_2(x_\theta)\}` where `\ell_i(u) = c_i + \langle z_i, u \rangle`. -/
theorem twoCut_dual_opt_implies_cs {h : H → EReal} {lam c₁ c₂ θ : ℝ} {x₀ z₁ z₂ : H}
    (hh : IsClosedConvex h) (hlam : 0 < lam) (hθ : θ ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ θ' ∈ Icc (0 : ℝ) 1,
      -(θ * c₁ + (1 - θ) * c₂) + dualSmoothPart h lam x₀ (θ • z₁ + (1 - θ) • z₂) ≤
        -(θ' * c₁ + (1 - θ') * c₂) + dualSmoothPart h lam x₀ (θ' • z₁ + (1 - θ') • z₂)) :
    let z_θ := θ • z₁ + (1 - θ) • z₂
    let x_θ := dualGradNeg h lam x₀ z_θ
    θ * (c₁ + ⟪z₁, x_θ⟫) + (1 - θ) * (c₂ + ⟪z₂, x_θ⟫) =
      max (c₁ + ⟪z₁, x_θ⟫) (c₂ + ⟪z₂, x_θ⟫) := by
  intro z_θ x_θ
  have h1 : c₁ + ⟪z₁, x_θ⟫ ≤ θ * (c₁ + ⟪z₁, x_θ⟫) + (1 - θ) * (c₂ + ⟪z₂, x_θ⟫) := by
    have hfo := dual_line_first_order_nonneg (a := -(θ * c₁ + (1 - θ) * c₂)) (b := -c₁)
      (x₀ := x₀) (z₁ := z_θ) (z₂ := z₁) hh hlam fun t ht ↦ by
        have hθ' : (1 - t) * θ + t ∈ Icc (0 : ℝ) 1 :=
          ⟨by nlinarith [hθ.1, ht.1, ht.2], by nlinarith [hθ.2, ht.1, ht.2]⟩
        have hz_eq : (1 - t) • z_θ + t • z₁ =
            ((1 - t) * θ + t) • z₁ + (1 - ((1 - t) * θ + t)) • z₂ := by
          dsimp only [z_θ]; module
        have hc_eq : (1 - t) * -(θ * c₁ + (1 - θ) * c₂) + t * (-c₁) =
            -(((1 - t) * θ + t) * c₁ + (1 - ((1 - t) * θ + t)) * c₂) := by ring
        rw [hz_eq, hc_eq]; exact hmin _ hθ'
    have hdiff : z₁ - z_θ = (1 - θ) • (z₁ - z₂) := by dsimp only [z_θ]; module
    rw [hdiff, inner_smul_right, inner_sub_right] at hfo
    have hcomm1 : ⟪z₁, x_θ⟫ = ⟪dualGradNeg h lam x₀ z_θ, z₁⟫ := real_inner_comm _ _
    have hcomm2 : ⟪z₂, x_θ⟫ = ⟪dualGradNeg h lam x₀ z_θ, z₂⟫ := real_inner_comm _ _
    rw [hcomm1, hcomm2]
    linarith
  have h2 : c₂ + ⟪z₂, x_θ⟫ ≤ θ * (c₁ + ⟪z₁, x_θ⟫) + (1 - θ) * (c₂ + ⟪z₂, x_θ⟫) := by
    have hfo := dual_line_first_order_nonneg (a := -(θ * c₁ + (1 - θ) * c₂)) (b := -c₂)
      (x₀ := x₀) (z₁ := z_θ) (z₂ := z₂) hh hlam fun t ht ↦ by
        have hθ' : (1 - t) * θ ∈ Icc (0 : ℝ) 1 :=
          ⟨by nlinarith [hθ.1, ht.1, ht.2], by nlinarith [hθ.2, ht.1, ht.2]⟩
        have hz_eq : (1 - t) • z_θ + t • z₂ =
            ((1 - t) * θ) • z₁ + (1 - (1 - t) * θ) • z₂ := by
          dsimp only [z_θ]; module
        have hc_eq : (1 - t) * -(θ * c₁ + (1 - θ) * c₂) + t * (-c₂) =
            -(((1 - t) * θ) * c₁ + (1 - (1 - t) * θ) * c₂) := by ring
        rw [hz_eq, hc_eq]; exact hmin _ hθ'
    have hdiff : z₂ - z_θ = θ • (z₂ - z₁) := by dsimp only [z_θ]; module
    rw [hdiff, inner_smul_right, inner_sub_right] at hfo
    have hcomm1 : ⟪z₁, x_θ⟫ = ⟪dualGradNeg h lam x₀ z_θ, z₁⟫ := real_inner_comm _ _
    have hcomm2 : ⟪z₂, x_θ⟫ = ⟪dualGradNeg h lam x₀ z_θ, z₂⟫ := real_inner_comm _ _
    rw [hcomm1, hcomm2]
    linarith
  apply le_antisymm
  · have ha := hθ.1; have hb := sub_nonneg.mpr hθ.2
    nlinarith [le_max_left (c₁ + ⟪z₁, x_θ⟫) (c₂ + ⟪z₂, x_θ⟫),
      le_max_right (c₁ + ⟪z₁, x_θ⟫) (c₂ + ⟪z₂, x_θ⟫)]
  · exact max_le h1 h2

/-- Dual-to-primal KKT complementary slackness for the multi-cuts dual simplex subproblem
(`eq:MC-min`, `eq:zjtheta`): minimizing `\theta \mapsto \sum_{i \in I} \theta_i (-c_i) +
(h^\lambda)^*(-\sum_{i \in I} \theta_i z_i)` over the simplex `\Delta(I)` forces
`\sum_{i \in I} \theta_i \ell_i(x_\theta) = \max_{i \in I} \ell_i(x_\theta)`. -/
theorem multiCut_dual_opt_implies_cs {h : H → EReal} {lam : ℝ} {I : Finset ℕ}
    {c θ : ℕ → ℝ} {z : ℕ → H} {x₀ : H}
    (hh : IsClosedConvex h) (hlam : 0 < lam) (hI : I.Nonempty)
    (hθ_nn : ∀ i ∈ I, 0 ≤ θ i) (hθ_sum : ∑ i ∈ I, θ i = 1)
    (hmin : ∀ θ' : ℕ → ℝ, (∀ i ∈ I, 0 ≤ θ' i) → (∑ i ∈ I, θ' i = 1) →
      -(∑ i ∈ I, θ i * c i) + dualSmoothPart h lam x₀ (∑ i ∈ I, θ i • z i) ≤
        -(∑ i ∈ I, θ' i * c i) + dualSmoothPart h lam x₀ (∑ i ∈ I, θ' i • z i)) :
    let z_θ := ∑ i ∈ I, θ i • z i
    let x_θ := dualGradNeg h lam x₀ z_θ
    ∑ i ∈ I, θ i * (c i + ⟪z i, x_θ⟫) = I.sup' hI (fun i ↦ c i + ⟪z i, x_θ⟫) := by
  intro z_θ x_θ
  classical
  have hle_each : ∀ k ∈ I, c k + ⟪z k, x_θ⟫ ≤ ∑ i ∈ I, θ i * (c i + ⟪z i, x_θ⟫) := by
    intro k hk
    have hfo := dual_line_first_order_nonneg (a := -(∑ i ∈ I, θ i * c i)) (b := -c k)
      (x₀ := x₀) (z₁ := z_θ) (z₂ := z k) hh hlam fun t ht ↦ by
        let θ' : ℕ → ℝ := fun i ↦ (1 - t) * θ i + if i = k then t else 0
        have hθ'_nn : ∀ i ∈ I, 0 ≤ θ' i := fun i hi ↦ by
          dsimp only [θ']; split_ifs <;> nlinarith [hθ_nn i hi, ht.1, ht.2]
        have hθ'_sum : ∑ i ∈ I, θ' i = 1 := by
          dsimp only [θ']
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, hθ_sum, mul_one,
            Finset.sum_ite_eq' I k (fun _ ↦ t)]
          simp [hk]
        have hz_eq : (1 - t) • z_θ + t • z k = ∑ i ∈ I, θ' i • z i := by
          dsimp only [z_θ, θ']
          rw [Finset.smul_sum]
          have hsum_ite : ∑ i ∈ I, (if i = k then t else 0) • z i = t • z k := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hbk; simp [hbk]
            · intro hnot; exact absurd hk hnot
          rw [← hsum_ite, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [add_smul, mul_smul]
        have hc_eq : (1 - t) * -(∑ i ∈ I, θ i * c i) + t * (-c k) = -(∑ i ∈ I, θ' i * c i) := by
          dsimp only [θ']
          have hsum_ite : ∑ i ∈ I, (if i = k then t else 0) * c i = t * c k := by
            rw [Finset.sum_eq_single k]
            · simp
            · intro b _ hbk; simp [hbk]
            · intro hnot; exact absurd hk hnot
          have hexp : ∑ i ∈ I, ((1 - t) * θ i + if i = k then t else 0) * c i =
              (1 - t) * (∑ i ∈ I, θ i * c i) + t * c k := by
            calc ∑ i ∈ I, ((1 - t) * θ i + if i = k then t else 0) * c i
                = ∑ i ∈ I, ((1 - t) * (θ i * c i) + (if i = k then t else 0) * c i) :=
                  Finset.sum_congr rfl fun i _ ↦ by ring
              _ = (1 - t) * (∑ i ∈ I, θ i * c i) + ∑ i ∈ I, (if i = k then t else 0) * c i := by
                  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
              _ = (1 - t) * (∑ i ∈ I, θ i * c i) + t * c k := by rw [hsum_ite]
          linarith
        rw [hz_eq, hc_eq]; exact hmin θ' hθ'_nn hθ'_sum
    have hinner : ⟪x_θ, z k - z_θ⟫ = ⟪z k, x_θ⟫ - ∑ i ∈ I, θ i * ⟪z i, x_θ⟫ := by
      rw [inner_sub_right, real_inner_comm x_θ (z k), inner_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_smul_right, real_inner_comm x_θ (z i)]
    have hsum_split : ∑ i ∈ I, θ i * (c i + ⟪z i, x_θ⟫) =
        (∑ i ∈ I, θ i * c i) + ∑ i ∈ I, θ i * ⟪z i, x_θ⟫ := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hinner] at hfo; linarith
  apply le_antisymm
  · calc ∑ i ∈ I, θ i * (c i + ⟪z i, x_θ⟫)
        ≤ ∑ i ∈ I, θ i * I.sup' hI (fun k ↦ c k + ⟪z k, x_θ⟫) :=
          Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
            (Finset.le_sup' (fun k ↦ c k + ⟪z k, x_θ⟫) hi) (hθ_nn i hi)
      _ = (∑ i ∈ I, θ i) * I.sup' hI (fun k ↦ c k + ⟪z k, x_θ⟫) := (Finset.sum_mul _ _ _).symm
      _ = I.sup' hI (fun k ↦ c k + ⟪z k, x_θ⟫) := by rw [hθ_sum, one_mul]
  · exact Finset.sup'_le hI _ hle_each

/-- Two-cuts CG duality correspondence (`subsec: new CG`, `eq:require`). -/
theorem twoCut_cg_duality {Γbar f h : H → EReal} {f' : H → H} {lam θ : ℝ}
    {x₀ x_prev z_prev z_j x_j : H} (hh : IsClosedConvex h) (hlam : 0 < lam)
    (hΓbar_aff : ∃ c : ℝ, ∀ u : H, Γbar u = ((c + ⟪z_prev, u⟫ : ℝ) : EReal))
    (hθ : θ ∈ Icc (0 : ℝ) 1) (hz_j : z_j = θ • z_prev + (1 - θ) • f' x_prev)
    (hx_j : x_j = dualGradNeg h lam x₀ z_j)
    (hcs : θ * (Γbar x_j).toReal + (1 - θ) * linearization f f' x_prev x_j =
      (twoCutModel Γbar f f' x_prev x_j).toReal) :
    z_j ∈ TauCeti.subdifferential (innerₗ H) (twoCutModel Γbar f f' x_prev) x_j ∧
      -z_j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) x_j ∧
      ∀ u : H, pdcpModelVal (twoCutModel Γbar f f' x_prev) h lam x₀ x_j ≤
        pdcpModelVal (twoCutModel Γbar f f' x_prev) h lam x₀ u := by
  obtain ⟨c, haff⟩ := hΓbar_aff
  have hval : ∀ u : H, twoCutModel Γbar f f' x_prev u =
      ((max (c + ⟪z_prev, u⟫) (linearization f f' x_prev u) : ℝ) : EReal) := fun u ↦ by
    rw [twoCutModel_def, haff u, erealLinearization_def, coe_max_ereal']
  have hs : z_j ∈ TauCeti.subdifferential (innerₗ H) (twoCutModel Γbar f f' x_prev) x_j := by
    rw [funext hval, TauCeti.mem_subdifferential_coe_iff]
    intro u
    rw [haff x_j, EReal.toReal_coe, hval x_j, EReal.toReal_coe] at hcs
    have h1 := le_max_left (c + ⟪z_prev, u⟫) (linearization f f' x_prev u)
    have h2 := le_max_right (c + ⟪z_prev, u⟫) (linearization f f' x_prev u)
    have hcomb : θ * (c + ⟪z_prev, u⟫) + (1 - θ) * linearization f f' x_prev u ≤
        max (c + ⟪z_prev, u⟫) (linearization f f' x_prev u) := by
      have ha := hθ.1; have hb := sub_nonneg.mpr hθ.2; nlinarith
    have hdiff : (θ * (c + ⟪z_prev, u⟫) + (1 - θ) * linearization f f' x_prev u) -
        (θ * (c + ⟪z_prev, x_j⟫) + (1 - θ) * linearization f f' x_prev x_j) =
        ⟪u - x_j, z_j⟫ := by
      rw [hz_j, linearization_def, linearization_def, inner_add_right, inner_smul_right,
        inner_smul_right, real_inner_comm z_prev (u - x_j), real_inner_comm (f' x_prev) (u - x_j),
        inner_sub_right, inner_sub_right, inner_sub_right, inner_sub_right]; ring
    rw [innerₗ_apply_apply]; linarith
  have hns : -z_j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) x_j :=
    (eq_proximalOp_iff_mem_subdifferential_proxRegularizer hh hlam x₀ z_j x_j).mp
      (by rwa [dualGradNeg_def] at hx_j)
  exact ⟨hs, hns, isMin_pdcpModelVal_of_subdiff' hs hns⟩

/-- Multi-cuts CG duality correspondence (`subsec: new CG`, `eq:mc`, `eq:zjtheta`). -/
theorem multiCut_cg_duality {f h : H → EReal} {f' : H → H} {lam : ℝ} {I : Finset ℕ}
    {θ : ℕ → ℝ} {x : ℕ → H} {x₀ z_j x_j : H} (hh : IsClosedConvex h) (hlam : 0 < lam)
    (hI : I.Nonempty) (hθ_nn : ∀ i ∈ I, 0 ≤ θ i) (hθ_sum : ∑ i ∈ I, θ i = 1)
    (hz_j : z_j = ∑ i ∈ I, θ i • f' (x i)) (hx_j : x_j = dualGradNeg h lam x₀ z_j)
    (hcs : ∑ i ∈ I, θ i * linearization f f' (x i) x_j = (multiCutModel f f' I x x_j).toReal) :
    z_j ∈ TauCeti.subdifferential (innerₗ H) (multiCutModel f f' I x) x_j ∧
      -z_j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) x_j ∧
      ∀ u : H, pdcpModelVal (multiCutModel f f' I x) h lam x₀ x_j ≤
        pdcpModelVal (multiCutModel f f' I x) h lam x₀ u := by
  have hval := fun u ↦ multiCutModel_eq_coe_sup' f f' hI x u
  have hs : z_j ∈ TauCeti.subdifferential (innerₗ H) (multiCutModel f f' I x) x_j := by
    rw [funext hval, TauCeti.mem_subdifferential_coe_iff]
    intro u
    rw [hval x_j, EReal.toReal_coe] at hcs
    have hle_sum : ∑ i ∈ I, θ i * linearization f f' (x i) u ≤
        I.sup' hI (fun i ↦ linearization f f' (x i) u) := by
      calc ∑ i ∈ I, θ i * linearization f f' (x i) u
          ≤ ∑ i ∈ I, θ i * I.sup' hI (fun k ↦ linearization f f' (x k) u) :=
            Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
              (Finset.le_sup' (fun k ↦ linearization f f' (x k) u) hi) (hθ_nn i hi)
        _ = (∑ i ∈ I, θ i) * I.sup' hI (fun k ↦ linearization f f' (x k) u) :=
            (Finset.sum_mul _ _ _).symm
        _ = I.sup' hI (fun k ↦ linearization f f' (x k) u) := by rw [hθ_sum, one_mul]
    have hdiff : (∑ i ∈ I, θ i * linearization f f' (x i) u) -
        (∑ i ∈ I, θ i * linearization f f' (x i) x_j) = ⟪u - x_j, z_j⟫ := by
      rw [← Finset.sum_sub_distrib, hz_j, inner_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [linearization_def, linearization_def, inner_smul_right,
        real_inner_comm (f' (x i)) (u - x_j), inner_sub_right, inner_sub_right, inner_sub_right]
      ring
    rw [innerₗ_apply_apply]; linarith
  have hns : -z_j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) x_j :=
    (eq_proximalOp_iff_mem_subdifferential_proxRegularizer hh hlam x₀ z_j x_j).mp
      (by rwa [dualGradNeg_def] at hx_j)
  exact ⟨hs, hns, isMin_pdcpModelVal_of_subdiff' hs hns⟩

/-- Section 3.3 Theorem (`subsec: new CG`): primal-dual convergence rate for any CG variant dual
to a GBM implementation of PDCP with `\tau_j = j / (j + 2)` under `‖x_0 - x_0^*‖ ≤ 3 d_0`. -/
theorem cg_gbmVariant_converge {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ} {x₀ xStar : H}
    {Γ : ℕ → H → EReal} {x tx z : ℕ → H} (ho : IsCncoOracle f h f' M)
    (hr : IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx z) (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x₀ - xStar‖ ≤ 3 * d₀) {j : ℕ} (hj : 1 ≤ j) :
    (proxObjective f h lam x₀ (tx j)).toReal + (dualObjective f h lam x₀ (z j)).toReal ≤
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) +
        16 * lam * M ^ 2 / ((j : ℝ) + 1) := by
  have hpd := toReal_pdcp_primalDualGap_le ho hr hj
  have hdual := toReal_dualObjective ho.closedConvex_f ho.closedConvex_h hr.lam_pos x₀ (z j)
    (pdcp_fenchelConjugate_ne_top hr hj).1
  rw [dualSmoothPart_def] at hdual
  have hgap := pdcp_gap_le ho hr hj
  have ht1 := (hr.first_gap_le_of_dist_le ho hxStar_dom hxStar_opt hdist).2
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
  have hterm : 2 * pdcpGap f h lam x₀ (Γ 1) (x 1) (tx 1) / ((j : ℝ) * ((j : ℝ) + 1)) ≤
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) :=
    div_le_div_of_nonneg_right (by linarith) (by positivity)
  linarith

omit [CompleteSpace H] in
private lemma isClosedConvex_sup_finset_affine {I : Finset ℕ} (hI : I.Nonempty)
    (c : ℕ → ℝ) (z : ℕ → H) :
    IsClosedConvex (fun u : H ↦ ((I.sup' hI (fun i ↦ c i + ⟪z i, u⟫) : ℝ) : EReal)) := by
  rw [isClosedConvex_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
  · intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_fst, Prod.smul_snd, Prod.fst_add, Prod.snd_add,
      smul_eq_mul, EReal.coe_le_coe_iff] at hp hq ⊢
    refine Finset.sup'_le hI _ fun i hi ↦ ?_
    have hp_i := (Finset.le_sup' (fun k ↦ c k + ⟪z k, p.1⟫) hi).trans hp
    have hq_i := (Finset.le_sup' (fun k ↦ c k + ⟪z k, q.1⟫) hi).trans hq
    rw [inner_add_right, inner_smul_right, inner_smul_right]
    have h1 := mul_le_mul_of_nonneg_left hp_i ha
    have h2 := mul_le_mul_of_nonneg_left hq_i hb
    have h3 : a * c i + b * c i = c i := by rw [← add_mul, hab, one_mul]
    linarith
  · have hcont : Continuous (fun u : H ↦ I.sup' hI (fun i ↦ c i + ⟪z i, u⟫)) := by
      have haux : ∀ (S : Finset ℕ) (hS : S.Nonempty),
          Continuous (fun u : H ↦ S.sup' hS (fun i ↦ c i + ⟪z i, u⟫)) := by
        intro S
        refine Finset.induction_on S (fun hS ↦ absurd hS (by simp)) fun a s ha ih _ ↦ ?_
        by_cases hs : s.Nonempty
        · have heq : (fun u : H ↦ (insert a s).sup' (Finset.insert_nonempty a s)
              (fun i ↦ c i + ⟪z i, u⟫)) =
            fun u ↦ max (c a + ⟪z a, u⟫) (s.sup' hs (fun i ↦ c i + ⟪z i, u⟫)) := by
            ext u; exact Finset.sup'_insert hs _
          rw [heq]
          exact (continuous_const.add (innerSL ℝ (z a)).continuous).max (ih hs)
        · rw [Finset.not_nonempty_iff_eq_empty] at hs
          subst hs
          have hsing : (fun u : H ↦ (insert a (∅ : Finset ℕ)).sup' (Finset.insert_nonempty a ∅)
              (fun i ↦ c i + ⟪z i, u⟫)) = fun u ↦ c a + ⟪z a, u⟫ := by
            ext u
            exact Finset.sup'_singleton (f := fun i ↦ c i + ⟪z i, u⟫)
          rw [hsing]
          exact continuous_const.add (innerSL ℝ (z a)).continuous
      exact haux I hI
    exact (EReal.continuous_coe_iff.mpr hcont).lowerSemicontinuous

omit [CompleteSpace H] in
private lemma isClosedConvex_twoCut_affine {f : H → EReal} {f' : H → H} (c : ℝ) (z x_prev : H) :
    IsClosedConvex (twoCutModel (fun u ↦ ((c + ⟪z, u⟫ : ℝ) : EReal)) f f' x_prev) := by
  have heq : twoCutModel (fun u ↦ ((c + ⟪z, u⟫ : ℝ) : EReal)) f f' x_prev =
      fun u ↦ (((({0, 1} : Finset ℕ).sup' (by simp)
        (fun i ↦ (if i = 0 then c else (f x_prev).toReal - ⟪f' x_prev, x_prev⟫) +
          ⟪if i = 0 then z else f' x_prev, u⟫) : ℝ) : EReal)) := by
    ext u
    rw [twoCutModel_def, erealLinearization_def, linearization_def, ← coe_max_ereal']
    rw [Finset.sup'_insert (Finset.singleton_nonempty 1), Finset.sup'_singleton]
    simp only [↓reduceIte, one_ne_zero, inner_sub_right, EReal.coe_eq_coe_iff]
    congr 1; ring
  rw [heq]; exact isClosedConvex_sup_finset_affine (by simp) _ _

/-- Execution trace of the Section 3.3 two-cuts CG variant (`subsec: new CG`, `eq:tc`, `eq:tc-bar`,
`eq:require`): at step `j ≥ 1`, `\theta_j \in [0, 1]` minimizes the two-cut dual objective over
`[0, 1]`, updating `z_{j+1} = \theta_j z_j + (1 - \theta_j) \bar z_j`, `\bar c_{j+1} = \theta_j
\bar c_j + (1 - \theta_j) ((f x_j).\mathrm{toReal} - \langle \bar z_j, x_j \rangle)`,
`x_{j+1} = \nabla (h^\lambda)^*(-z_{j+1})`, and `\bar z_{j+1} = f'(x_{j+1})`. -/
def IsTwoCutCgRun (f h : H → EReal) (f' : H → H) (lam : ℝ) (x₀ : H)
    (θ c : ℕ → ℝ) (z zbar x tx : ℕ → H) : Prop :=
  0 < lam ∧ h x₀ ≠ ⊤ ∧
    z 1 = f' x₀ ∧ c 1 = (f x₀).toReal - ⟪f' x₀, x₀⟫ ∧
    x 1 = dualGradNeg h lam x₀ (z 1) ∧ tx 1 = x 1 ∧
    ∀ j ≥ 1,
      zbar j = f' (x j) ∧ θ j ∈ Icc (0 : ℝ) 1 ∧
      (∀ θ' ∈ Icc (0 : ℝ) 1,
        -(θ j * c j + (1 - θ j) * ((f (x j)).toReal - ⟪zbar j, x j⟫)) +
            dualSmoothPart h lam x₀ (θ j • z j + (1 - θ j) • zbar j) ≤
          -(θ' * c j + (1 - θ') * ((f (x j)).toReal - ⟪zbar j, x j⟫)) +
            dualSmoothPart h lam x₀ (θ' • z j + (1 - θ') • zbar j)) ∧
      z (j + 1) = θ j • z j + (1 - θ j) • zbar j ∧
      c (j + 1) = θ j * c j + (1 - θ j) * ((f (x j)).toReal - ⟪zbar j, x j⟫) ∧
      x (j + 1) = dualGradNeg h lam x₀ (z (j + 1)) ∧
      h (tx (j + 1)) ≠ ⊤ ∧
      (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
        pdcpWeight j * (proxObjective f h lam x₀ (tx j)).toReal +
          (1 - pdcpWeight j) * (proxObjective f h lam x₀ (x (j + 1))).toReal

omit [CompleteSpace H] in
/-- Defining formula for `IsTwoCutCgRun`. -/
theorem isTwoCutCgRun_def (f h : H → EReal) (f' : H → H) (lam : ℝ) (x₀ : H)
    (θ c : ℕ → ℝ) (z zbar x tx : ℕ → H) :
    IsTwoCutCgRun f h f' lam x₀ θ c z zbar x tx =
      (0 < lam ∧ h x₀ ≠ ⊤ ∧
        z 1 = f' x₀ ∧ c 1 = (f x₀).toReal - ⟪f' x₀, x₀⟫ ∧
        x 1 = dualGradNeg h lam x₀ (z 1) ∧ tx 1 = x 1 ∧
        ∀ j ≥ 1,
          zbar j = f' (x j) ∧ θ j ∈ Icc (0 : ℝ) 1 ∧
          (∀ θ' ∈ Icc (0 : ℝ) 1,
            -(θ j * c j + (1 - θ j) * ((f (x j)).toReal - ⟪zbar j, x j⟫)) +
                dualSmoothPart h lam x₀ (θ j • z j + (1 - θ j) • zbar j) ≤
              -(θ' * c j + (1 - θ') * ((f (x j)).toReal - ⟪zbar j, x j⟫)) +
                dualSmoothPart h lam x₀ (θ' • z j + (1 - θ') • zbar j)) ∧
          z (j + 1) = θ j • z j + (1 - θ j) • zbar j ∧
          c (j + 1) = θ j * c j + (1 - θ j) * ((f (x j)).toReal - ⟪zbar j, x j⟫) ∧
          x (j + 1) = dualGradNeg h lam x₀ (z (j + 1)) ∧
          h (tx (j + 1)) ≠ ⊤ ∧
          (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
            pdcpWeight j * (proxObjective f h lam x₀ (tx j)).toReal +
              (1 - pdcpWeight j) * (proxObjective f h lam x₀ (x (j + 1))).toReal) := by rfl

/-- Full trajectory duality for the Section 3.3 two-cuts CG variant (`subsec: new CG`, `eq:tc`,
`eq:require`): every `IsTwoCutCgRun` produces a valid two-cuts `IsPdcpRun` with
`\bar\Gamma_j(u) = c_j + \langle z_j, u \rangle`, `\Gamma_1 = \ell_f(\cdot; x_0)`, and
`\Gamma_{j+1} = \max\{\bar\Gamma_j, \ell_f(\cdot; x_j)\}`, deriving complementary slackness
directly from dual optimality over `\theta_j \in [0, 1]`. -/
theorem twoCut_cg_duality_isPdcpRun {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {θ c : ℕ → ℝ} {z zbar x tx : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hr : IsTwoCutCgRun f h f' lam x₀ θ c z zbar x tx) :
    let Γbar : ℕ → H → EReal := fun j u ↦ ((c j + ⟪z j, u⟫ : ℝ) : EReal)
    let Γ : ℕ → H → EReal := fun j ↦
      if j ≤ 1 then erealLinearization f f' x₀ else twoCutModel (Γbar (j - 1)) f f' (x (j - 1))
    IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx z ∧
      ∀ j ≥ 1,
        (∀ w : H, ((-⟪x j, zbar j⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≤
          ((-⟪x j, w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f w) ∧
        θ j * (Γbar j (x (j + 1))).toReal + (1 - θ j) * linearization f f' (x j) (x (j + 1)) =
          (Γ (j + 1) (x (j + 1))).toReal := by
  intro Γbar Γ
  rw [isTwoCutCgRun_def] at hr
  obtain ⟨hlam, hx₀, hz₁, hc₁, hx₁, htx₁, hstep⟩ := hr
  have hx_h : ∀ j ≥ 1, h (x j) ≠ ⊤ := fun j hj ↦ by
    cases j with
    | zero => omega
    | succ k =>
      cases k with
      | zero => rw [hx₁]; exact h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ (z 1)
      | succ m =>
        rw [(hstep (m + 1) (Nat.succ_pos m)).2.2.2.2.2.1]
        exact h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ (z (m + 2))
  have hΓbar_le : ∀ j ≥ 1, ∀ u : H, Γbar j u ≤ f u := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base =>
      intro u
      have heq : Γbar 1 u = erealLinearization f f' x₀ u := by
        dsimp only [Γbar]; rw [hc₁, hz₁, erealLinearization_def, linearization_def, inner_sub_right]
        congr 1; ring
      rw [heq]; exact erealLinearization_le (ho.subgrad hx₀) u
    | succ k hk ih =>
      intro u
      rcases eq_or_ne (f u) ⊤ with hfu | hfu
      · rw [hfu]; exact le_top
      · obtain ⟨hzbar_k, hθ_k, _, hz_succ, hc_succ, _, _, _⟩ := hstep k hk
        have h1 : c k + ⟪z k, u⟫ ≤ (f u).toReal := by
          have hk_le := ih u
          dsimp only [Γbar] at hk_le
          rwa [← EReal.coe_toReal hfu (ho.closedConvex_f.ne_bot u), EReal.coe_le_coe_iff] at hk_le
        have h2 := linearization_le_toReal (ho.subgrad (hx_h k hk)) hfu
        rw [linearization_def, inner_sub_right] at h2
        dsimp only [Γbar]
        rw [hc_succ, hz_succ, hzbar_k, inner_add_left, inner_smul_left, inner_smul_left,
          ← EReal.coe_toReal hfu (ho.closedConvex_f.ne_bot u), EReal.coe_le_coe_iff]
        simp only [conj_trivial]
        nlinarith [hθ_k.1, sub_nonneg.mpr hθ_k.2]
  have hcs_all : ∀ j ≥ 1,
      θ j * (Γbar j (x (j + 1))).toReal + (1 - θ j) * linearization f f' (x j) (x (j + 1)) =
        (Γ (j + 1) (x (j + 1))).toReal := by
    intro j hj
    obtain ⟨hzbar_j, hθ_j, hmin_j, hz_succ, _, hx_succ, _, _⟩ := hstep j hj
    have hcs := twoCut_dual_opt_implies_cs (c₁ := c j)
      (c₂ := (f (x j)).toReal - ⟪zbar j, x j⟫) (x₀ := x₀) (z₁ := z j) (z₂ := zbar j)
      ho.closedConvex_h hlam hθ_j hmin_j
    dsimp only at hcs
    rw [← hz_succ, ← hx_succ] at hcs
    have hΓj1 : Γ (j + 1) (x (j + 1)) =
        ((max (c j + ⟪z j, x (j + 1)⟫) (linearization f f' (x j) (x (j + 1))) : ℝ) : EReal) := by
      have hnot : ¬ j + 1 ≤ 1 := by omega
      simp only [Γ, Γbar, hnot, ↓reduceIte, Nat.add_sub_cancel, twoCutModel_def,
        erealLinearization_def, coe_max_ereal']
    have hlin_eq : ((f (x j)).toReal - ⟪zbar j, x j⟫) + ⟪zbar j, x (j + 1)⟫ =
        linearization f f' (x j) (x (j + 1)) := by
      rw [hzbar_j, linearization_def, inner_sub_right]; ring
    rw [hΓj1, EReal.toReal_coe, EReal.toReal_coe]
    rwa [hlin_eq] at hcs
  have hΓ_kkt : ∀ j ≥ 1,
      IsClosedConvex (Γ j) ∧ (∀ u, Γ j u ≤ f u) ∧
        z j ∈ TauCeti.subdifferential (innerₗ H) (Γ j) (x j) ∧
        -z j ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) (x j) ∧
        (∀ u, pdcpModelVal (Γ j) h lam x₀ (x j) ≤ pdcpModelVal (Γ j) h lam x₀ u) ∧
        Γbar j (x j) = Γ j (x j) ∧
        (∀ u, Γbar j (x j) + proxRegularizer h lam x₀ (x j) ≤
          Γbar j u + proxRegularizer h lam x₀ u) := by
    intro j hj
    cases j with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        have hΓ1 : Γ 1 = erealLinearization f f' x₀ := by ext u; simp [Γ]
        have hΓbar1 : Γbar 1 = erealLinearization f f' x₀ := by
          ext u; dsimp only [Γbar]
          rw [hc₁, hz₁, erealLinearization_def, linearization_def, inner_sub_right]; congr 1; ring
        have hs1 : z 1 ∈ TauCeti.subdifferential (innerₗ H) (Γ 1) (x 1) := by
          rw [hΓ1, mem_subdifferential_erealLinearization_iff, hz₁]
        have hns1 : -z 1 ∈ TauCeti.subdifferential (innerₗ H) (proxRegularizer h lam x₀) (x 1) :=
          (eq_proximalOp_iff_mem_subdifferential_proxRegularizer ho.closedConvex_h hlam x₀
            (z 1) (x 1)).mp (by rwa [dualGradNeg_def] at hx₁)
        have hmin1 := isMin_pdcpModelVal_of_subdiff' hs1 hns1
        refine ⟨by rw [hΓ1]; exact isClosedConvex_erealLinearization f f' x₀,
          fun u ↦ by rw [hΓ1]; exact erealLinearization_le (ho.subgrad hx₀) u,
          hs1, hns1, hmin1, by rw [hΓbar1, hΓ1], fun u ↦ by
            have hu := hmin1 u; rw [pdcpModelVal_def, pdcpModelVal_def] at hu
            rwa [hΓbar1, ← hΓ1]⟩
      | succ m =>
        set k := m + 1
        have hk : 1 ≤ k := Nat.succ_pos m
        obtain ⟨hzbar_k, hθ_k, _, hz_succ, hc_succ, hx_succ, _, _⟩ := hstep k hk
        have hΓ_eq : Γ (k + 1) = twoCutModel (Γbar k) f f' (x k) := by
          ext u
          have hnot : ¬ k + 1 ≤ 1 := by omega
          simp [Γ, hnot]
        have hcs_k := hcs_all k hk
        rw [hΓ_eq] at hcs_k
        have hd := twoCut_cg_duality ho.closedConvex_h hlam ⟨c k, fun _ ↦ rfl⟩ hθ_k
          (by rw [hz_succ, hzbar_k]) hx_succ hcs_k
        have hΓbar_eq : Γbar (k + 1) (x (k + 1)) = Γ (k + 1) (x (k + 1)) := by
          have hval_bar : (Γbar (k + 1) (x (k + 1))).toReal =
              θ k * (Γbar k (x (k + 1))).toReal +
                (1 - θ k) * linearization f f' (x k) (x (k + 1)) := by
            dsimp only [Γbar]
            rw [EReal.toReal_coe, EReal.toReal_coe, hc_succ, hz_succ, hzbar_k, linearization_def,
              inner_add_left, inner_smul_left, inner_smul_left, inner_sub_right]
            simp only [conj_trivial]; ring
          have hΓ_top : Γ (k + 1) (x (k + 1)) ≠ ⊤ := by
            rw [hΓ_eq, twoCutModel_def, erealLinearization_def]
            dsimp only [Γbar]; rw [← coe_max_ereal']; exact EReal.coe_ne_top _
          have hΓ_bot : Γ (k + 1) (x (k + 1)) ≠ ⊥ := by
            rw [hΓ_eq, twoCutModel_def, erealLinearization_def]
            dsimp only [Γbar]; rw [← coe_max_ereal']; exact EReal.coe_ne_bot _
          rw [← EReal.coe_toReal hΓ_top hΓ_bot, ← hcs_all k hk, ← hval_bar]
          dsimp only [Γbar]; rw [EReal.toReal_coe]
        have hΓbar_min : ∀ u, Γbar (k + 1) (x (k + 1)) + proxRegularizer h lam x₀ (x (k + 1)) ≤
            Γbar (k + 1) u + proxRegularizer h lam x₀ u := fun u ↦ by
          have hu := isMin_pdcpModelVal_of_subdiff'
            ((mem_subdifferential_affine_iff' (c (k + 1)) (z (k + 1)) (x (k + 1)) (z (k + 1))).mpr
              rfl)
            hd.2.1 u
          rwa [pdcpModelVal_def, pdcpModelVal_def] at hu
        refine ⟨by rw [hΓ_eq]; exact isClosedConvex_twoCut_affine (c k) (z k) (x k),
          fun u ↦ by
            rw [hΓ_eq, twoCutModel_def]
            exact max_le (hΓbar_le k hk u) (erealLinearization_le (ho.subgrad (hx_h k hk)) u),
          by rw [hΓ_eq]; exact hd.1, hd.2.1, fun u ↦ by rw [hΓ_eq]; exact hd.2.2 u,
          hΓbar_eq, hΓbar_min⟩
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [isPdcpRun_def]
    refine ⟨hlam, hx₀, by ext u; simp [Γ], htx₁, fun j hj ↦ ?_⟩
    obtain ⟨hcc_j, hle_j, hs_j, hns_j, hmin_j, hbar_eq_j, hbar_min_j⟩ := hΓ_kkt j hj
    obtain ⟨hcc_n, hle_n, _, _, _, _, _⟩ := hΓ_kkt (j + 1) (by omega)
    have htx_h : h (tx j) ≠ ⊤ := by
      cases j with
      | zero => omega
      | succ k =>
        cases k with
        | zero => rw [htx₁]; exact hx_h 1 le_rfl
        | succ m => exact (hstep (m + 1) (Nat.succ_pos m)).2.2.2.2.2.2.1
    have hgbm : IsGbmStep f h f' lam (pdcpWeight j) x₀ (x j) (Γ j) (Γ (j + 1)) := by
      rw [isGbmStep_def]
      refine ⟨hlam, pdcpWeight_mem_Icc j, hcc_j, hle_j, hcc_n, hle_n, Γbar j,
        isClosedConvex_affine' (c j) (z j), hΓbar_le j hj, hbar_eq_j, hbar_min_j, fun u ↦ ?_⟩
      have hΓn : Γ (j + 1) u =
          ((max (c j + ⟪z j, u⟫) (linearization f f' (x j) u) : ℝ) : EReal) := by
        have hnot : ¬ j + 1 ≤ 1 := by omega
        simp only [Γ, Γbar, hnot, ↓reduceIte, Nat.add_sub_cancel, twoCutModel_def,
          erealLinearization_def, coe_max_ereal']
      rw [hΓn, erealLinearization_def]
      dsimp only [Γbar]
      rw [← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add, EReal.coe_le_coe_iff]
      have hτ := pdcpWeight_mem_Icc j
      have ha := hτ.1; have hb := sub_nonneg.mpr hτ.2
      nlinarith [le_max_left (c j + ⟪z j, u⟫) (linearization f f' (x j) u),
        le_max_right (c j + ⟪z j, u⟫) (linearization f f' (x j) u)]
    exact ⟨hcc_j, hle_j, hx_h j hj, htx_h, hmin_j, hs_j, hns_j, hgbm,
      (hstep j hj).2.2.2.2.2.2.2⟩
  · have hzbar_j := (hstep j hj).1
    have hcg_min := (f_subgrad_isMin_cgSubproblem ho hlam (x₀ := x₀) (z_j := z j)).1.2
    have hx_eq : x j = dualGradNeg h lam x₀ (z j) := by
      cases j with
      | zero => omega
      | succ k =>
        cases k with
        | zero => exact hx₁
        | succ m => exact (hstep (m + 1) (Nat.succ_pos m)).2.2.2.2.2.1
    rw [← hx_eq, ← hzbar_j] at hcg_min
    exact ⟨hcg_min, hcs_all j hj⟩

/-- Section 3.3 Theorem (`subsec: new CG`) for the two-cuts CG variant: primal-dual convergence
rate `(\phi^\lambda(\tilde x_j) + \psi(z_j))` directly for any `IsTwoCutCgRun`. -/
theorem twoCut_cg_converge {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ} {x₀ xStar : H}
    {θ c : ℕ → ℝ} {z zbar x tx : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hr : IsTwoCutCgRun f h f' lam x₀ θ c z zbar x tx)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x₀ - xStar‖ ≤ 3 * d₀) {j : ℕ} (hj : 1 ≤ j) :
    (proxObjective f h lam x₀ (tx j)).toReal + (dualObjective f h lam x₀ (z j)).toReal ≤
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) +
        16 * lam * M ^ 2 / ((j : ℝ) + 1) :=
  cg_gbmVariant_converge ho (twoCut_cg_duality_isPdcpRun ho hr).1 hxStar_dom hxStar_opt hdist hj

/-- Execution trace of the Section 3.3 multi-cuts CG variant (`subsec: new CG`, `eq:mc`,
`eq:MC-min`, `eq:zjtheta`): starting from `I_1 = \{0\}`, `\bar z_0 = f'(x_0)`, at step `j ≥ 1`,
`\theta_j \in \Delta(I_j)` minimizes the multi-cut dual simplex objective, updating
`z_j = \sum_{i \in I_j} \theta_j^i \bar z_i`, `x_j = \nabla (h^\lambda)^*(-z_j)`,
`\bar z_j = f'(x_j)`, and `I_{j+1} = \{i \in I_j : \theta_j^i > 0\} \cup \{j\}`. -/
def IsMultiCutCgRun (f h : H → EReal) (f' : H → H) (lam : ℝ) (x₀ : H)
    (I : ℕ → Finset ℕ) (θ : ℕ → ℕ → ℝ) (z zbar x tx : ℕ → H) : Prop :=
  0 < lam ∧ h x₀ ≠ ⊤ ∧ x 0 = x₀ ∧ zbar 0 = f' x₀ ∧ I 1 = {0} ∧ tx 1 = x 1 ∧
    ∀ j ≥ 1,
      (I j).Nonempty ∧ (∀ i ∈ I j, i < j) ∧
      (∀ i ∈ I j, 0 ≤ θ j i) ∧ (∑ i ∈ I j, θ j i = 1) ∧
      (∀ θ' : ℕ → ℝ, (∀ i ∈ I j, 0 ≤ θ' i) → (∑ i ∈ I j, θ' i = 1) →
        -(∑ i ∈ I j, θ j i * ((f (x i)).toReal - ⟪zbar i, x i⟫)) +
            dualSmoothPart h lam x₀ (∑ i ∈ I j, θ j i • zbar i) ≤
          -(∑ i ∈ I j, θ' i * ((f (x i)).toReal - ⟪zbar i, x i⟫)) +
            dualSmoothPart h lam x₀ (∑ i ∈ I j, θ' i • zbar i)) ∧
      z j = ∑ i ∈ I j, θ j i • zbar i ∧
      x j = dualGradNeg h lam x₀ (z j) ∧
      zbar j = f' (x j) ∧
      I (j + 1) = insert j ((I j).filter (fun i ↦ 0 < θ j i)) ∧
      h (tx (j + 1)) ≠ ⊤ ∧
      (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
        pdcpWeight j * (proxObjective f h lam x₀ (tx j)).toReal +
          (1 - pdcpWeight j) * (proxObjective f h lam x₀ (x (j + 1))).toReal

omit [CompleteSpace H] in
/-- Defining formula for `IsMultiCutCgRun`. -/
theorem isMultiCutCgRun_def (f h : H → EReal) (f' : H → H) (lam : ℝ) (x₀ : H)
    (I : ℕ → Finset ℕ) (θ : ℕ → ℕ → ℝ) (z zbar x tx : ℕ → H) :
    IsMultiCutCgRun f h f' lam x₀ I θ z zbar x tx =
      (0 < lam ∧ h x₀ ≠ ⊤ ∧ x 0 = x₀ ∧ zbar 0 = f' x₀ ∧ I 1 = {0} ∧ tx 1 = x 1 ∧
        ∀ j ≥ 1,
          (I j).Nonempty ∧ (∀ i ∈ I j, i < j) ∧
          (∀ i ∈ I j, 0 ≤ θ j i) ∧ (∑ i ∈ I j, θ j i = 1) ∧
          (∀ θ' : ℕ → ℝ, (∀ i ∈ I j, 0 ≤ θ' i) → (∑ i ∈ I j, θ' i = 1) →
            -(∑ i ∈ I j, θ j i * ((f (x i)).toReal - ⟪zbar i, x i⟫)) +
                dualSmoothPart h lam x₀ (∑ i ∈ I j, θ j i • zbar i) ≤
              -(∑ i ∈ I j, θ' i * ((f (x i)).toReal - ⟪zbar i, x i⟫)) +
                dualSmoothPart h lam x₀ (∑ i ∈ I j, θ' i • zbar i)) ∧
          z j = ∑ i ∈ I j, θ j i • zbar i ∧
          x j = dualGradNeg h lam x₀ (z j) ∧
          zbar j = f' (x j) ∧
          I (j + 1) = insert j ((I j).filter (fun i ↦ 0 < θ j i)) ∧
          h (tx (j + 1)) ≠ ⊤ ∧
          (proxObjective f h lam x₀ (tx (j + 1))).toReal ≤
            pdcpWeight j * (proxObjective f h lam x₀ (tx j)).toReal +
              (1 - pdcpWeight j) * (proxObjective f h lam x₀ (x (j + 1))).toReal) := by rfl

/-- Full trajectory duality for the Section 3.3 multi-cuts CG variant (`subsec: new CG`, `eq:mc`,
`eq:zjtheta`): every `IsMultiCutCgRun` produces a valid multi-cuts `IsPdcpRun` with
`\Gamma_j = \max_{i \in I_j} \ell_f(\cdot; x_i)` and `\bar\Gamma_j = \max_{i \in \bar I_{j+1}}
\ell_f(\cdot; x_i)`, deriving complementary slackness directly from dual simplex optimality. -/
theorem multiCut_cg_duality_isPdcpRun {f h : H → EReal} {f' : H → H} {M lam : ℝ} {x₀ : H}
    {I : ℕ → Finset ℕ} {θ : ℕ → ℕ → ℝ} {z zbar x tx : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hr : IsMultiCutCgRun f h f' lam x₀ I θ z zbar x tx) :
    let Γ : ℕ → H → EReal := fun j ↦ multiCutModel f f' (I j) x
    IsPdcpRun f h f' lam x₀ pdcpWeight Γ x tx z ∧
      ∀ j ≥ 1,
        (∀ w : H, ((-⟪x j, zbar j⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f (zbar j) ≤
          ((-⟪x j, w⟫ : ℝ) : EReal) + TauCeti.fenchelConjugate (innerₗ H) f w) ∧
        ∑ i ∈ I j, θ j i * linearization f f' (x i) (x j) = (Γ j (x j)).toReal := by
  intro Γ
  classical
  rw [isMultiCutCgRun_def] at hr
  obtain ⟨hlam, hx₀, hx0, hzbar0, hI1, htx₁, hstep⟩ := hr
  have hx_h : ∀ i : ℕ, h (x i) ≠ ⊤ := fun i ↦ by
    cases i with
    | zero => rw [hx0]; exact hx₀
    | succ k =>
      rw [(hstep (k + 1) (Nat.succ_pos k)).2.2.2.2.2.2.1]
      exact h_dualGradNeg_ne_top ho.closedConvex_h hlam x₀ (z (k + 1))
  have hzbar_eq : ∀ i : ℕ, zbar i = f' (x i) := fun i ↦ by
    cases i with
    | zero => rw [hx0, hzbar0]
    | succ k => exact (hstep (k + 1) (Nat.succ_pos k)).2.2.2.2.2.2.2.1
  have hlin_c : ∀ i : ℕ, ∀ u : H,
      ((f (x i)).toReal - ⟪zbar i, x i⟫) + ⟪zbar i, u⟫ = linearization f f' (x i) u := fun i u ↦ by
    rw [hzbar_eq i, linearization_def, inner_sub_right]; ring
  have hmulti_cc : ∀ (S : Finset ℕ) (hS : S.Nonempty), IsClosedConvex (multiCutModel f f' S x) := by
    intro S hS
    have heq : multiCutModel f f' S x =
        fun u ↦ ((S.sup' hS (fun i ↦ ((f (x i)).toReal - ⟪zbar i, x i⟫) + ⟪zbar i, u⟫) : ℝ) :
          EReal) := by
      ext u; rw [multiCutModel_eq_coe_sup' f f' hS x u]
      congr 1; exact Finset.sup'_congr hS rfl fun i _ ↦ (hlin_c i u).symm
    rw [heq]; exact isClosedConvex_sup_finset_affine hS _ _
  have hmulti_le : ∀ (S : Finset ℕ) (hS : S.Nonempty), ∀ u, multiCutModel f f' S x u ≤ f u := by
    intro S hS u
    rw [multiCutModel_def]
    exact iSup₂_le fun i _ ↦ erealLinearization_le (ho.subgrad (hx_h i)) u
  have hcs_all : ∀ j ≥ 1,
      ∑ i ∈ I j, θ j i * linearization f f' (x i) (x j) = (Γ j (x j)).toReal := by
    intro j hj
    obtain ⟨hIj, _, hθ_nn, hθ_sum, hmin, hz_j, hx_j, _, _, _, _⟩ := hstep j hj
    have hcs := multiCut_dual_opt_implies_cs
      (c := fun i ↦ (f (x i)).toReal - ⟪zbar i, x i⟫) (z := zbar) (x₀ := x₀)
      ho.closedConvex_h hlam hIj hθ_nn hθ_sum hmin
    dsimp only at hcs
    rw [← hz_j, ← hx_j] at hcs
    dsimp only [Γ]
    rw [multiCutModel_eq_coe_sup' f f' hIj x (x j), EReal.toReal_coe]
    calc ∑ i ∈ I j, θ j i * linearization f f' (x i) (x j)
        = ∑ i ∈ I j, θ j i * (((f (x i)).toReal - ⟪zbar i, x i⟫) + ⟪zbar i, x j⟫) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hlin_c i (x j)]
      _ = (I j).sup' hIj (fun i ↦ ((f (x i)).toReal - ⟪zbar i, x i⟫) + ⟪zbar i, x j⟫) := hcs
      _ = (I j).sup' hIj (fun i ↦ linearization f f' (x i) (x j)) :=
          Finset.sup'_congr hIj rfl fun i _ ↦ hlin_c i (x j)
  refine ⟨?_, fun j hj ↦ ?_⟩
  · rw [isPdcpRun_def]
    have hΓ1 : Γ 1 = erealLinearization f f' x₀ := by
      ext u; dsimp only [Γ]; rw [hI1, multiCutModel_def]; simp [hx0]
    refine ⟨hlam, hx₀, hΓ1, htx₁, fun j hj ↦ ?_⟩
    obtain ⟨hIj, _, hθ_nn, hθ_sum, _, hz_j, hx_j, _, hI_succ, _, htx_rec⟩ := hstep j hj
    obtain ⟨hIj1, _, _, _, _, _, _, _, _, _, _⟩ := hstep (j + 1) (by omega)
    have htx_h : h (tx j) ≠ ⊤ := by
      cases j with
      | zero => omega
      | succ k =>
        cases k with
        | zero => rw [htx₁]; exact hx_h 1
        | succ m => exact (hstep (m + 1) (Nat.succ_pos m)).2.2.2.2.2.2.2.2.2.1
    have hz_f' : z j = ∑ i ∈ I j, θ j i • f' (x i) := by
      rw [hz_j]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hzbar_eq i]
    have hd := multiCut_cg_duality ho.closedConvex_h hlam hIj hθ_nn hθ_sum hz_f' hx_j (hcs_all j hj)
    set Ibar := (I j).filter (fun i ↦ 0 < θ j i)
    have hIbar_ne : Ibar.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      have hzero : ∑ i ∈ I j, θ j i = 0 := Finset.sum_eq_zero fun i hi ↦ by
        have hle : ¬ 0 < θ j i := fun hpos ↦ by
          have : i ∈ Ibar := Finset.mem_filter.mpr ⟨hi, hpos⟩
          rw [hempty] at this; exact Finset.notMem_empty i this
        linarith [hθ_nn i hi]
      linarith
    have hθ_bar_sum : ∑ i ∈ Ibar, θ j i = 1 := by
      rw [← hθ_sum]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
      have hle : ¬ 0 < θ j i := fun hpos ↦ hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)
      linarith [hθ_nn i hi]
    have hz_bar : z j = ∑ i ∈ Ibar, θ j i • f' (x i) := by
      rw [hz_f']; symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
      have hle : ¬ 0 < θ j i := fun hpos ↦ hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)
      have h0 : θ j i = 0 := by linarith [hθ_nn i hi]
      rw [h0, zero_smul]
    have hsum_bar_eq : ∑ i ∈ Ibar, θ j i * linearization f f' (x i) (x j) =
        ∑ i ∈ I j, θ j i * linearization f f' (x i) (x j) := by
      refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi hni ↦ ?_
      have hle : ¬ 0 < θ j i := fun hpos ↦ hni (Finset.mem_filter.mpr ⟨hi, hpos⟩)
      have h0 : θ j i = 0 := by linarith [hθ_nn i hi]
      rw [h0, zero_mul]
    have hbar_cs_eq : multiCutModel f f' Ibar x (x j) = Γ j (x j) := by
      dsimp only [Γ]
      rw [multiCutModel_eq_coe_sup' f f' hIbar_ne x (x j),
        multiCutModel_eq_coe_sup' f f' hIj x (x j), EReal.coe_eq_coe_iff]
      apply le_antisymm
      · exact Finset.sup'_le hIbar_ne _ fun i hi ↦
          Finset.le_sup' (fun k ↦ linearization f f' (x k) (x j)) (Finset.mem_filter.mp hi).1
      · have hcs_j := hcs_all j hj
        dsimp only [Γ] at hcs_j
        rw [multiCutModel_eq_coe_sup' f f' hIj x (x j), EReal.toReal_coe] at hcs_j
        rw [← hcs_j, ← hsum_bar_eq]
        calc ∑ i ∈ Ibar, θ j i * linearization f f' (x i) (x j)
            ≤ ∑ i ∈ Ibar, θ j i * Ibar.sup' hIbar_ne (fun k ↦ linearization f f' (x k) (x j)) :=
              Finset.sum_le_sum fun i hi ↦ mul_le_mul_of_nonneg_left
                (Finset.le_sup' (fun k ↦ linearization f f' (x k) (x j)) hi)
                (hθ_nn i (Finset.mem_filter.mp hi).1)
          _ = (∑ i ∈ Ibar, θ j i) * Ibar.sup' hIbar_ne (fun k ↦ linearization f f' (x k) (x j)) :=
              (Finset.sum_mul _ _ _).symm
          _ = Ibar.sup' hIbar_ne (fun k ↦ linearization f f' (x k) (x j)) := by
              rw [hθ_bar_sum, one_mul]
    have hbar_cs : ∑ i ∈ Ibar, θ j i * linearization f f' (x i) (x j) =
        (multiCutModel f f' Ibar x (x j)).toReal := by
      rw [hbar_cs_eq, ← hcs_all j hj, hsum_bar_eq]
    have hbar_min : ∀ u,
        multiCutModel f f' Ibar x (x j) + proxRegularizer h lam x₀ (x j) ≤
          multiCutModel f f' Ibar x u + proxRegularizer h lam x₀ u := fun u ↦ by
      have hu := (multiCut_cg_duality ho.closedConvex_h hlam hIbar_ne
        (fun i hi ↦ hθ_nn i (Finset.mem_filter.mp hi).1) hθ_bar_sum hz_bar hx_j hbar_cs).2.2 u
      rwa [pdcpModelVal_def, pdcpModelVal_def] at hu
    have hgbm : IsGbmStep f h f' lam (pdcpWeight j) x₀ (x j) (Γ j) (Γ (j + 1)) := by
      rw [isGbmStep_def]
      refine ⟨hlam, pdcpWeight_mem_Icc j, hmulti_cc (I j) hIj, hmulti_le (I j) hIj,
        hmulti_cc (I (j + 1)) hIj1, hmulti_le (I (j + 1)) hIj1,
        multiCutModel f f' Ibar x, hmulti_cc Ibar hIbar_ne, hmulti_le Ibar hIbar_ne,
        hbar_cs_eq, hbar_min, fun u ↦ ?_⟩
      dsimp only [Γ]
      rw [multiCutModel_eq_coe_sup' f f' hIbar_ne x u, multiCutModel_eq_coe_sup' f f' hIj1 x u,
        erealLinearization_def, ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      have hτ := pdcpWeight_mem_Icc j
      have h1 : Ibar.sup' hIbar_ne (fun i ↦ linearization f f' (x i) u) ≤
          (I (j + 1)).sup' hIj1 (fun i ↦ linearization f f' (x i) u) :=
        Finset.sup'_le hIbar_ne _ fun i hi ↦
          Finset.le_sup' (fun k ↦ linearization f f' (x k) u)
            (by rw [hI_succ]; exact Finset.mem_insert_of_mem hi)
      have h2 : linearization f f' (x j) u ≤
          (I (j + 1)).sup' hIj1 (fun i ↦ linearization f f' (x i) u) :=
        Finset.le_sup' (fun k ↦ linearization f f' (x k) u)
          (by rw [hI_succ]; exact Finset.mem_insert_self j Ibar)
      nlinarith [hτ.1, sub_nonneg.mpr hτ.2]
    exact ⟨hmulti_cc (I j) hIj, hmulti_le (I j) hIj, hx_h j, htx_h, hd.2.2, hd.1, hd.2.1,
      hgbm, htx_rec⟩
  · have hx_j := (hstep j hj).2.2.2.2.2.2.1
    have hcg_min := (f_subgrad_isMin_cgSubproblem ho hlam (x₀ := x₀) (z_j := z j)).1.2
    rw [← hx_j, ← hzbar_eq j] at hcg_min
    exact ⟨hcg_min, hcs_all j hj⟩

/-- Section 3.3 Theorem (`subsec: new CG`) for the multi-cuts CG variant: primal-dual convergence
rate `(\phi^\lambda(\tilde x_j) + \psi(z_j))` directly for any `IsMultiCutCgRun`. -/
theorem multiCut_cg_converge {f h : H → EReal} {f' : H → H} {M lam d₀ : ℝ} {x₀ xStar : H}
    {I : ℕ → Finset ℕ} {θ : ℕ → ℕ → ℝ} {z zbar x tx : ℕ → H}
    (ho : IsCncoOracle f h f' M) (hr : IsMultiCutCgRun f h f' lam x₀ I θ z zbar x tx)
    (hxStar_dom : h xStar ≠ ⊤)
    (hxStar_opt : ∀ u, h u ≠ ⊤ → (f xStar + h xStar).toReal ≤ (f u + h u).toReal)
    (hdist : ‖x₀ - xStar‖ ≤ 3 * d₀) {j : ℕ} (hj : 1 ≤ j) :
    (proxObjective f h lam x₀ (tx j)).toReal + (dualObjective f h lam x₀ (z j)).toReal ≤
      8 * M * (3 * d₀ + lam * M) / ((j : ℝ) * ((j : ℝ) + 1)) +
        16 * lam * M ^ 2 / ((j : ℝ) + 1) :=
  cg_gbmVariant_converge ho (multiCut_cg_duality_isPdcpRun ho hr).1 hxStar_dom hxStar_opt hdist hj

end CompleteHilbert

end Papers.arxiv_2412_00585
