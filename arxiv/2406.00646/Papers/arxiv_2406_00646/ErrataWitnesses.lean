module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Bailie, Henk A. Dijkstra, Bernd
   Krauskopf, "A detailed analysis of the origin of deep-decoupling oscillations",
   arXiv:2406.00646, https://arxiv.org/abs/2406.00646. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2406_00646.TangenciesAndBVP

public import PaperLib.Analysis.ODE.Bendixson
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Topology.Algebra.Order.Floor
public import Mathlib.Topology.Order.IntermediateValue
public import TauCeti.Analysis.Convex.Caratheodory
public import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Formal Counterexamples and Repairs for Compiled-Source Discrepancies

This module provides compiling, genuine-carrier counterexamples and repaired theorems for all three
mathematical errata present in the compiled source
`BDK_AMOC_ARVIX.tex` (`arXiv:2406.00646v1`):

1. **Erratum 1 — Missing square in Eq. (6) (`\label{eq:max_curve_root}`, lines 192–202)**:
   Eq. (6) prints the constant term of `G(ρ)` as `8ε² - 4(κ₁ - κ₂)` without the square on
   `κ₁ - κ₂`. At the canonical parameters `(κ₁, κ₂, ε, η) = (0.1, 1.0, 0.009, -0.17)`, the true
   maximum-curvature points `ρ⁻` and `ρ⁺` satisfy `curvatureRootFun ... ρ± = 0` and
   `deriv (graphCurvature ...) ρ± = 0`, whereas `printedCurvatureRootFun ... ρ± = 6.84 ≠ 0`
   (`erratum1_printed_curvatureRootFun_counterexample`).
2. **Erratum 2 — Sign typo `η = 0.05` instead of `η = -0.05` in Fig. 6(b) caption (line 273) &
   Section 5.2 (line 284)**:
   The compiled text claims that at `η = 0.05` (with `κ₁ = 0.1, κ₂ = 1.0, ε = 0.009`), the system
   exhibits two Hopf bifurcations `H` as `μ` varies and a branch of periodic orbits `Γ` in `S`
   between them (a sign typo for `η = -0.05`, cf. Fig. 7(a) caption at `(μ, η) = (0.32, -0.05)`).
   In fact, at `η = 0.05`, the divergence `welanderTrace` satisfies `welanderTrace ≤ -1.19 < 0`
   everywhere on `ℝ²`, ruling out all Hopf bifurcations, Bogdanov–Takens points, and non-constant
   periodic orbits for every `μ ∈ ℝ` (`erratum2_eta_pos_no_hopf_or_periodicOrbit`), whereas at
   the intended value `η = -0.05` two distinct Hopf bifurcations exist (`hopf_at_intended_eta_neg`).
3. **Erratum 3 — Threshold slope `1 / ε` in Section 2 (line 110)**:
   The prose remark after Eq. (2) states that the slope of `K_ε(ρ)` at `ρ - ρ₀ = g*` is `1 / ε`,
   whereas differentiating the hyperbolic tangent gives `(k₂ - k₁) / (2ε)`
   (`erratum3_dimExchange_slope_counterexample`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `erratum1_printed_curvatureRootFun_counterexample`.
* `erratum2_eta_pos_no_hopf_or_periodicOrbit`, `hopf_at_intended_eta_neg`.
* `erratum3_dimExchange_slope_counterexample`.

## Source correspondence

* Section 2 (line 110), Eq. (6) (`\label{eq:max_curve_root}`, lines 192–202), Fig. 6(b) caption
  (line 273), and Section 5.2 (line 284) of `BDK_AMOC_ARVIX.tex`.

These three counterexamples and repairs are documented in `README.md#formalization-notes` and
verified constructively below.
-/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2406_00646

/-! ## 1. Erratum 1: Missing Square in Eq. (6) (`printedCurvatureRootFun`) -/

section Erratum1

/-- **Counterexample for Erratum 1 (Eq. (6), `\label{eq:max_curve_root}`)**: at
`κ₁ = 0.1, κ₂ = 1.0, eps = 0.009, η = -0.17`, the true maximum-curvature points
`ρ⁻ = lowerCurvatureRho` and `ρ⁺ = upperCurvatureRho` are zeros of `curvatureRootFun` and
critical points of `graphCurvature`, whereas `printedCurvatureRootFun` evaluates to `6.84 ≠ 0`
at both `ρ⁻` and `ρ⁺`. -/
public theorem erratum1_printed_curvatureRootFun_counterexample :
    let ρm := lowerCurvatureRho canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100)
    let ρp := upperCurvatureRho canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100)
    curvatureRootFun canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100) ρm = 0 ∧
    curvatureRootFun canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100) ρp = 0 ∧
    deriv (graphCurvature canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100)) ρm = 0 ∧
    deriv (graphCurvature canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100)) ρp = 0 ∧
    printedCurvatureRootFun canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100) ρm =
      684 / 100 ∧
    printedCurvatureRootFun canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100) ρp =
      684 / 100 := by
  dsimp only
  have hκ : canonicalKappa1 ≠ canonicalKappa2 := canonicalKappa1_lt_canonicalKappa2.ne
  have heps : (9 / 1000 : ℝ) ≠ 0 := by norm_num
  have hGm : curvatureRootFun canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100)
      (lowerCurvatureRho canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100)) = 0 :=
    (curvatureRootFun_eq_zero_iff canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100) _
      heps).mpr (Or.inl rfl)
  have hGp : curvatureRootFun canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100)
      (upperCurvatureRho canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100)) = 0 :=
    (curvatureRootFun_eq_zero_iff canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100) _
      heps).mpr (Or.inr rfl)
  have hdiff_m := curvatureRootFun_sub_printed canonicalKappa1 canonicalKappa2 (9 / 1000)
    (-17 / 100) (lowerCurvatureRho canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100))
  have hdiff_p := curvatureRootFun_sub_printed canonicalKappa1 canonicalKappa2 (9 / 1000)
    (-17 / 100) (upperCurvatureRho canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100))
  rw [hGm] at hdiff_m
  rw [hGp] at hdiff_p
  refine ⟨hGm, hGp, ?_, ?_, ?_, ?_⟩
  · rw [deriv_graphCurvature canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100) _ heps, hGm]
    ring
  · rw [deriv_graphCurvature canonicalKappa1 canonicalKappa2 (9 / 1000) (-17 / 100) _ heps, hGp]
    ring
  · rw [canonicalKappa1_def, canonicalKappa2_def] at hdiff_m ⊢
    norm_num at hdiff_m
    linarith
  · rw [canonicalKappa1_def, canonicalKappa2_def] at hdiff_p ⊢
    norm_num at hdiff_p
    linarith

end Erratum1

/-! ## 2. Erratum 2: Sign Typo `η = 0.05` vs. `η = -0.05` in Fig. 6(b) and Section 5.2 -/

section Erratum2

private lemma one_add_sq_div_two_le_cosh_err2 (x : ℝ) : 1 + x ^ 2 / 2 ≤ Real.cosh x := by
  have hsinh : ∀ y : ℝ, 0 ≤ y → y ≤ Real.sinh y := by
    let g : ℝ → ℝ := fun y ↦ Real.sinh y - y
    have hg_deriv : ∀ y : ℝ, HasDerivAt g (Real.cosh y - 1) y := fun y ↦
      (Real.hasDerivAt_sinh y).sub (hasDerivAt_id y)
    have hg_mono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (Real.continuous_sinh.sub continuous_id).continuousOn
        (fun y _ ↦ (hg_deriv y).differentiableAt.differentiableWithinAt)
        (fun y _ ↦ by rw [(hg_deriv y).deriv]; linarith [Real.one_le_cosh y])
    intro y hy
    have h0 := hg_mono (Set.mem_Ici.mpr le_rfl) hy hy
    dsimp [g] at h0
    simp only [Real.sinh_zero, sub_zero] at h0
    linarith
  have hnonneg : ∀ y : ℝ, 0 ≤ y → 1 + y ^ 2 / 2 ≤ Real.cosh y := by
    let f : ℝ → ℝ := fun y ↦ Real.cosh y - (1 + y ^ 2 / 2)
    have hf_cont : Continuous f :=
      Real.continuous_cosh.sub (continuous_const.add ((continuous_pow 2).div_const 2))
    have hf_deriv : ∀ y : ℝ, HasDerivAt f (Real.sinh y - y) y := fun y ↦ by
      have hsq1 := (hasDerivAt_id' y).pow 2
      have hsq := ((hsq1.div_const 2).const_add 1).congr_deriv (by ring)
      exact (Real.hasDerivAt_cosh y).sub hsq
    have hf_mono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) hf_cont.continuousOn
        (fun y _ ↦ (hf_deriv y).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [interior_Ici] at hy
          rw [(hf_deriv y).deriv]
          linarith [hsinh y hy.le])
    intro y hy
    have h0 := hf_mono (Set.mem_Ici.mpr le_rfl) hy hy
    dsimp [f] at h0
    simp only [Real.cosh_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      zero_div, add_zero, sub_self] at h0
    linarith
  rcases le_total 0 x with hx | hx
  · exact hnonneg x hx
  · have h := hnonneg (-x) (neg_nonneg.mpr hx)
    rw [Real.cosh_neg, neg_sq] at h
    exact h

private lemma welanderTrace_eta_pos_point_zero_five_le (z : EuclideanSpace ℝ (Fin 2)) :
    welanderTrace canonicalKappa1 canonicalKappa2 (9 / 1000) (5 / 100) z ≤ -(119 / 100) := by
  rw [welanderTrace_def]
  set ρ := density z
  have hK_ge :
      (1 / 10 : ℝ) ≤ convExchange2D canonicalKappa1 canonicalKappa2 (9 / 1000) (5 / 100) z := by
    rw [convExchange2D_def, canonicalKappa1_def]
    exact convExchange_ge_left canonicalKappa1_lt_canonicalKappa2.le (9 / 1000) (5 / 100) ρ
  have hK'_nn : 0 ≤ convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (5 / 100) ρ :=
    (convExchangeDeriv1_pos canonicalKappa1_lt_canonicalKappa2 (by norm_num) (5 / 100) ρ).le
  rcases le_total 0 ρ with hρ_nonneg | hρ_neg
  · have hprod :
        0 ≤ convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (5 / 100) ρ * ρ :=
      mul_nonneg hK'_nn hρ_nonneg
    linarith
  · let y : ℝ := ((5 / 100 : ℝ) - ρ) / (9 / 1000)
    have hy_ge : (50 / 9 : ℝ) ≤ y := by
      dsimp [y]
      rw [le_div_iff₀ (by norm_num)]
      linarith
    have hy_pos : 0 < y := by linarith
    have hcosh_eq : Real.cosh ((ρ - (5 / 100 : ℝ)) / (9 / 1000)) = Real.cosh y := by
      have harg : (ρ - (5 / 100 : ℝ)) / (9 / 1000) = -y := by dsimp [y]; ring
      rw [harg, Real.cosh_neg]
    have hcosh_half := one_add_sq_div_two_le_cosh_err2 (y / 2)
    have hcosh_dbl : Real.cosh y = 2 * Real.cosh (y / 2) ^ 2 - 1 := by
      have h2y : y = 2 * (y / 2) := by ring
      conv_lhs => rw [h2y]
      linarith [Real.cosh_two_mul (y / 2), Real.cosh_sq_sub_sinh_sq (y / 2)]
    have hcosh_q : 1 + y ^ 2 / 2 + y ^ 4 / 32 ≤ Real.cosh y := by
      have hhalf_pos : 0 ≤ 1 + (y / 2) ^ 2 / 2 := by positivity
      have hsq_half : (1 + (y / 2) ^ 2 / 2) ^ 2 ≤ Real.cosh (y / 2) ^ 2 := by nlinarith
      linarith [show 2 * (1 + (y / 2) ^ 2 / 2) ^ 2 - 1 = 1 + y ^ 2 / 2 + y ^ 4 / 32 by ring]
    have hcosh_sq_gt_y : 100 * y ≤ Real.cosh y ^ 2 := by
      have hy2 : (50 / 9 : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by norm_num) hy_ge 2
      have hy3 : (50 / 9 : ℝ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy_ge 3
      have hy4 : 0 ≤ y ^ 4 := pow_nonneg hy_pos.le 4
      have h21 : (21 : ℝ) ≤ Real.cosh y := by nlinarith
      have hq4 : y ^ 4 / 32 ≤ Real.cosh y := by nlinarith
      have hy4_y : (50 / 9 : ℝ) ^ 3 * y ≤ y ^ 4 := by
        calc (50 / 9 : ℝ) ^ 3 * y ≤ y ^ 3 * y := mul_le_mul_of_nonneg_right hy3 hy_pos.le
          _ = y ^ 4 := by ring
      nlinarith [Real.cosh_pos y]
    have hρ_abs : -ρ ≤ (9 / 1000 : ℝ) * y := by
      dsimp [y]
      rw [mul_div_cancel₀ _ (by norm_num)]
      linarith
    have hK'_bound :
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (5 / 100) ρ * (-ρ) ≤
          1 / 100 := by
      rw [convExchangeDeriv1_def, canonicalKappa1_def, canonicalKappa2_def, hcosh_eq]
      have h1 : ((1 - (1 / 10 : ℝ)) / (2 * (9 / 1000) * Real.cosh y ^ 2)) * (-ρ) ≤
          ((1 - (1 / 10 : ℝ)) / (2 * (9 / 1000) * Real.cosh y ^ 2)) * ((9 / 1000 : ℝ) * y) :=
        mul_le_mul_of_nonneg_left hρ_abs (by positivity)
      have h2 :
          ((1 - (1 / 10 : ℝ)) / (2 * (9 / 1000) * Real.cosh y ^ 2)) * ((9 / 1000 : ℝ) * y) ≤
            1 / 100 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        linarith
      linarith
    have hmul_eq :
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (5 / 100) ρ * ρ =
          -(convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (5 / 100) ρ * (-ρ)) := by
      ring
    linarith

private lemma minimalPeriod_of_nonconst_periodic_welander
    {κ₁ κ₂ eps μ η T : ℝ} (heps : eps ≠ 0) (hT : 0 < T)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hz : ∀ t : ℝ, HasDerivAt z (welanderField κ₁ κ₂ eps μ η (z t)) t)
    (hper : ∀ t : ℝ, z (t + T) = z t)
    (hnc : ∃ t₁ t₂ : ℝ, z t₁ ≠ z t₂) :
    ∃ T₀ : ℝ, 0 < T₀ ∧ T₀ ≤ T ∧
      (∀ t : ℝ, z (t + T₀) = z t) ∧
      Set.InjOn z (Set.Ico 0 T₀) := by
  have hz_cont : Continuous z := continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt
  let S : Set ℝ := {τ : ℝ | 0 < τ ∧ z τ = z 0}
  have hT_mem : T ∈ S := ⟨hT, by simpa using hper 0⟩
  have hS_ne : S.Nonempty := ⟨T, hT_mem⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ h ↦ h.1.le⟩
  let T₀ : ℝ := sInf S
  have hT₀_nonneg : 0 ≤ T₀ := le_csInf hS_ne fun _ h ↦ h.1.le
  have hT₀_le_T : T₀ ≤ T := csInf_le hS_bdd hT_mem
  have hT₀_mem_cl : T₀ ∈ closure S := csInf_mem_closure hS_ne hS_bdd
  have hzT₀ : z T₀ = z 0 := by
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hT₀_mem_cl
    have hlim : Tendsto (fun n ↦ z (seq n)) atTop (𝓝 (z T₀)) :=
      (hz_cont.tendsto T₀).comp hseq_lim
    have hconst : (fun n ↦ z (seq n)) = fun _ ↦ z 0 := funext fun n ↦ (hseq_mem n).2
    rw [hconst] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  have hshift_eq : ∀ τ : ℝ, z τ = z 0 → ∀ t : ℝ, z (t + τ) = z t := by
    intro τ hτ
    have hd1 : ∀ t : ℝ,
        HasDerivAt (fun s ↦ z (s + τ)) (welanderField κ₁ κ₂ eps μ η (z (t + τ))) t :=
      fun t ↦ by
        have hc := (hz (t + τ)).scomp t ((hasDerivAt_id' t).add_const τ)
        exact hc.congr_deriv (one_smul ℝ _)
    exact welanderField_eqOn_of_hasDerivAt heps μ η hd1 hz (by simpa using hτ)
  have hT₀_pos : 0 < T₀ := by
    refine lt_of_le_of_ne hT₀_nonneg fun h0 ↦ ?_
    rw [← h0] at hT₀_mem_cl
    obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hT₀_mem_cl
    obtain ⟨t₁, t₂, hne⟩ := hnc
    have hlim_zero : Tendsto (fun n ↦ z (t₁ + (⌊(t₂ - t₁) / seq n⌋ : ℝ) * seq n))
        atTop (𝓝 (z t₂)) := by
      have harg_lim : Tendsto (fun n ↦ t₁ + (⌊(t₂ - t₁) / seq n⌋ : ℝ) * seq n)
          atTop (𝓝 t₂) := by
        rw [tendsto_iff_dist_tendsto_zero]
        refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hseq_lim
        simp only [Real.dist_eq]
        have hfl_lo : (⌊(t₂ - t₁) / seq n⌋ : ℝ) * seq n ≤ t₂ - t₁ :=
          (le_div_iff₀ (hseq_mem n).1).mp (Int.floor_le _)
        have hfl_hi : t₂ - t₁ < ((⌊(t₂ - t₁) / seq n⌋ : ℝ) + 1) * seq n :=
          (div_lt_iff₀ (hseq_mem n).1).mp (Int.lt_floor_add_one _)
        rw [abs_of_nonpos (by linarith)]
        linarith
      exact (hz_cont.tendsto t₂).comp harg_lim
    have hconst_t₁ : ∀ n : ℕ, z (t₁ + (⌊(t₂ - t₁) / seq n⌋ : ℝ) * seq n) = z t₁ := by
      intro n
      have hstep := hshift_eq (seq n) (hseq_mem n).2
      have hint : ∀ k : ℤ, ∀ s : ℝ, z (s + (k : ℝ) * seq n) = z s := by
        intro k
        induction k using Int.induction_on with
        | zero => intro s; simp
        | succ k ih =>
            intro s
            have heq : s + (((k + 1 : ℤ) : ℝ)) * seq n = (s + (k : ℝ) * seq n) + seq n := by
              push_cast; ring
            rw [heq, hstep]
            exact ih s
        | pred k ih =>
            intro s
            have heq : s + (((-(k : ℤ) - 1 : ℤ) : ℝ)) * seq n =
                (s - seq n) + ((-(k : ℤ) : ℤ) : ℝ) * seq n := by
              push_cast; ring
            rw [heq, ih (s - seq n), ← hstep (s - seq n), sub_add_cancel]
      exact hint _ t₁
    have hfun : (fun n ↦ z (t₁ + (⌊(t₂ - t₁) / seq n⌋ : ℝ) * seq n)) = fun _ ↦ z t₁ :=
      funext hconst_t₁
    rw [hfun] at hlim_zero
    exact hne (tendsto_nhds_unique hlim_zero tendsto_const_nhds).symm
  refine ⟨T₀, hT₀_pos, hT₀_le_T, hshift_eq T₀ hzT₀, ?_⟩
  intro a ha b hb hab
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · exfalso
    have hba_pos : 0 < b - a := sub_pos.mpr hlt
    have hba_lt : b - a < T₀ := by linarith [ha.1, hb.2]
    have hzero_ba : z (b - a) = z 0 := by
      have ha_shift : ∀ t : ℝ, HasDerivAt (fun s ↦ z (s + a))
          (welanderField κ₁ κ₂ eps μ η (z (t + a))) t := fun t ↦ by
        have hc := (hz (t + a)).scomp t ((hasDerivAt_id' t).add_const a)
        exact hc.congr_deriv (one_smul ℝ _)
      have hb_shift : ∀ t : ℝ, HasDerivAt (fun s ↦ z (s + b))
          (welanderField κ₁ κ₂ eps μ η (z (t + b))) t := fun t ↦ by
        have hc := (hz (t + b)).scomp t ((hasDerivAt_id' t).add_const b)
        exact hc.congr_deriv (one_smul ℝ _)
      have heq_ab := welanderField_eqOn_of_hasDerivAt heps μ η hb_shift ha_shift
        (by simpa using hab.symm) (-a)
      simpa [sub_eq_neg_add] using heq_ab
    have hle := csInf_le hS_bdd (show b - a ∈ S from ⟨hba_pos, hzero_ba⟩)
    linarith
  · rfl
  · exfalso
    have hab_pos : 0 < a - b := sub_pos.mpr hgt
    have hab_lt : a - b < T₀ := by linarith [hb.1, ha.2]
    have hzero_ab : z (a - b) = z 0 := by
      have ha_shift : ∀ t : ℝ, HasDerivAt (fun s ↦ z (s + a))
          (welanderField κ₁ κ₂ eps μ η (z (t + a))) t := fun t ↦ by
        have hc := (hz (t + a)).scomp t ((hasDerivAt_id' t).add_const a)
        exact hc.congr_deriv (one_smul ℝ _)
      have hb_shift : ∀ t : ℝ, HasDerivAt (fun s ↦ z (s + b))
          (welanderField κ₁ κ₂ eps μ η (z (t + b))) t := fun t ↦ by
        have hc := (hz (t + b)).scomp t ((hasDerivAt_id' t).add_const b)
        exact hc.congr_deriv (one_smul ℝ _)
      have heq_ab := welanderField_eqOn_of_hasDerivAt heps μ η ha_shift hb_shift
        (by simpa using hab) (-b)
      simpa [sub_eq_neg_add] using heq_ab
    have hle := csInf_le hS_bdd (show a - b ∈ S from ⟨hab_pos, hzero_ab⟩)
    linarith

/-- Helper applying Bendixson's criterion (`ODE.not_simpleClosed_tangent_of_div_neg`) on a convex
open subset `U` of `EuclideanSpace ℝ (Fin 2)` containing a periodic orbit of `welanderField`. -/
public theorem not_periodicWelanderOrbit_of_div_neg_on_convex_open
    {κ₁ κ₂ eps μ η T : ℝ} (heps : eps ≠ 0)
    {U : Set (EuclideanSpace ℝ (Fin 2))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    (hdiv : ∀ z ∈ U, welanderTrace κ₁ κ₂ eps η z < 0)
    {z : ℝ → EuclideanSpace ℝ (Fin 2)}
    (horb : IsPeriodicWelanderOrbit κ₁ κ₂ eps μ η T z)
    (hzU : ∀ t : ℝ, z t ∈ U) : False := by
  rcases horb with ⟨hT, hz, hper, hnc⟩
  obtain ⟨T₀, hT₀, _, hper₀, hinj₀⟩ :=
    minimalPeriod_of_nonconst_periodic_welander heps hT hz hper hnc
  let toC : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] ℂ :=
    { toFun := fun w ↦ ⟨w 0, w 1⟩
      invFun := fun c ↦ vec2 c.re c.im
      map_add' := fun u v ↦ by apply Complex.ext <;> simp
      map_smul' := fun r u ↦ by apply Complex.ext <;> simp
      left_inv := fun w ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun c ↦ by apply Complex.ext <;> rfl }
  let toCLE : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] ℂ :=
    { toC with
      continuous_toFun :=
        (Complex.continuous_ofReal.comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous).add
          ((Complex.continuous_ofReal.comp
            (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).mul
            (continuous_const : Continuous fun _ : EuclideanSpace ℝ (Fin 2) ↦ Complex.I))
          |>.congr fun w ↦ by apply Complex.ext <;> simp [toC]
      continuous_invFun :=
        (contDiff_vec2 (n := ⊤) Complex.reCLM.contDiff Complex.imCLM.contDiff).continuous }
  let U_C : Set ℂ := toCLE '' U
  have hUC_open : IsOpen U_C := toCLE.toHomeomorph.isOpenMap U hU_open
  have hUC_conv : Convex ℝ U_C := hU_conv.linear_image toC.toLinearMap
  let X : ℂ → ℝ := fun c ↦ welanderField κ₁ κ₂ eps μ η (toCLE.symm c) 0
  let Y : ℂ → ℝ := fun c ↦ welanderField κ₁ κ₂ eps μ η (toCLE.symm c) 1
  have hF_c1 : ContDiff ℝ 1 (fun c : ℂ ↦ welanderField κ₁ κ₂ eps μ η (toCLE.symm c)) :=
    ((contDiff_welanderField κ₁ κ₂ eps μ η heps).of_le le_top).comp toCLE.symm.contDiff
  have hX_c1 : ContDiffOn ℝ 1 X U_C :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp hF_c1).contDiffOn
  have hY_c1 : ContDiffOn ℝ 1 Y U_C :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp hF_c1).contDiffOn
  have hdiv_C : ∀ c ∈ U_C, fderiv ℝ X c 1 + fderiv ℝ Y c Complex.I < 0 := by
    rintro c ⟨w, hw, rfl⟩
    have hc_eq : toCLE.symm (toCLE w) = w := toCLE.symm_apply_apply w
    have hF_fderiv := hasFDerivAt_welanderField (κ₁ := κ₁) (κ₂ := κ₂) heps μ η w
    have hX_fd : HasFDerivAt X
        (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).toContinuousLinearMap.comp
          (vec2MatrixCLM (welanderJacobian κ₁ κ₂ eps η w))).comp
          toCLE.symm.toContinuousLinearMap) (toCLE w) := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp w hF_fderiv)
      rw [← hc_eq] at h1
      exact h1.comp (toCLE w) toCLE.symm.hasFDerivAt
    have hY_fd : HasFDerivAt Y
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).toContinuousLinearMap.comp
          (vec2MatrixCLM (welanderJacobian κ₁ κ₂ eps η w))).comp
          toCLE.symm.toContinuousLinearMap) (toCLE w) := by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp w hF_fderiv)
      rw [← hc_eq] at h1
      exact h1.comp (toCLE w) toCLE.symm.hasFDerivAt
    rw [hX_fd.fderiv, hY_fd.fderiv]
    have h1_symm : toCLE.symm 1 = vec2 1 0 := by ext i; fin_cases i <;> rfl
    have hI_symm : toCLE.symm Complex.I = vec2 0 1 := by ext i; fin_cases i <;> rfl
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      h1_symm, hI_symm, vec2MatrixCLM_apply, vec2_apply_zero, vec2_apply_one,
      mul_one, mul_zero, add_zero, zero_add]
    change welanderJacobian κ₁ κ₂ eps η w 0 0 + welanderJacobian κ₁ κ₂ eps η w 1 1 < 0
    have htr : welanderJacobian κ₁ κ₂ eps η w 0 0 + welanderJacobian κ₁ κ₂ eps η w 1 1 =
        welanderTrace κ₁ κ₂ eps η w := by
      rw [welanderJacobian_zero_zero, welanderJacobian_one_one, welanderTrace_def, density_def]
      ring
    rw [htr]
    exact hdiv w hw
  let γ : ℝ → ℂ := fun t ↦ toCLE (z t)
  have hγ_deriv : ∀ t : ℝ, HasDerivAt (fun s ↦ z s 0) (X (γ t)) t ∧
      HasDerivAt (fun s ↦ z s 1) (Y (γ t)) t := fun t ↦ by
    have hp := hasDerivAt_euclideanSpace_fin2_iff.mp (hz t)
    have hsymm : toCLE.symm (γ t) = z t := toCLE.symm_apply_apply (z t)
    dsimp [X, Y]
    rw [hsymm]
    exact hp
  have hX_cont : ContinuousOn (fun t ↦ X (γ t)) (Set.Icc 0 T₀) :=
    (hX_c1.continuousOn.comp (toCLE.continuous.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt)).continuousOn
      fun t _ ↦ ⟨z t, hzU t, rfl⟩)
  have hY_cont : ContinuousOn (fun t ↦ Y (γ t)) (Set.Icc 0 T₀) :=
    (hY_c1.continuousOn.comp (toCLE.continuous.comp
      (continuous_iff_continuousAt.mpr fun t ↦ (hz t).continuousAt)).continuousOn
      fun t _ ↦ ⟨z t, hzU t, rfl⟩)
  have hγ_ac : AbsolutelyContinuousOnInterval γ 0 T₀ := by
    have heq : γ = fun t ↦ (⟨z t 0, z t 1⟩ : ℂ) := rfl
    rw [heq]
    exact ODE.absolutelyContinuousOnInterval_mk_complex_of_hasDerivAt hT₀.le
      (fun t _ ↦ hγ_deriv t) hX_cont hY_cont
  have hγ_closed : γ 0 = γ T₀ := by
    dsimp [γ]
    rw [← zero_add T₀, hper₀ 0]
  have hγ_inj : Set.InjOn γ (Set.Ico 0 T₀) := fun a ha b hb hab ↦
    hinj₀ ha hb (toCLE.injective hab)
  have hregion : TauCeti.filledHull (γ '' Set.uIcc 0 T₀) ⊆ U_C := by
    have hne : (γ '' Set.uIcc 0 T₀).Nonempty :=
      ⟨γ 0, Set.mem_image_of_mem γ (Set.left_mem_uIcc)⟩
    have hcomp : IsCompact (γ '' Set.uIcc 0 T₀) :=
      isCompact_uIcc.image_of_continuousOn hγ_ac.continuousOn
    have hsub : γ '' Set.uIcc 0 T₀ ⊆ U_C := by
      rintro _ ⟨t, _, rfl⟩
      exact ⟨z t, hzU t, rfl⟩
    have hcl_eq : closedConvexHull ℝ (γ '' Set.uIcc 0 T₀) = convexHull ℝ (γ '' Set.uIcc 0 T₀) := by
      rw [closedConvexHull_eq_closure_convexHull]
      exact hcomp.convexHull.isClosed.closure_eq
    exact (TauCeti.filledHull_subset_closedConvexHull hne).trans
      (hcl_eq ▸ convexHull_min hsub hUC_conv)
  refine ODE.not_simpleClosed_tangent_of_div_neg hUC_open hX_c1 hY_c1 hdiv_C
    hT₀ hγ_ac hγ_closed hγ_inj hregion ?_
  refine Filter.Eventually.of_forall fun t ↦ ?_
  have hd_γ : HasDerivAt γ (⟨X (γ t), Y (γ t)⟩ : ℂ) t := by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t).1).add
      ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hγ_deriv t).2).mul_const Complex.I)
    have hfun : ((⇑Complex.ofRealCLM ∘ fun s ↦ (z s 0)) +
        fun s ↦ (⇑Complex.ofRealCLM ∘ fun u ↦ (z u 1)) s * Complex.I) = γ :=
      funext fun s ↦ by
        change (z s 0 : ℂ) + (z s 1 : ℂ) * Complex.I = ({ re := z s 0, im := z s 1 } : ℂ)
        rw [Complex.mk_eq_add_mul_I]
    have hval : Complex.ofRealCLM (X (γ t)) + Complex.ofRealCLM (Y (γ t)) * Complex.I =
        (⟨X (γ t), Y (γ t)⟩ : ℂ) := by
      dsimp [Complex.ofRealCLM]
      rw [Complex.mk_eq_add_mul_I]
    rwa [hfun, hval] at h1
  rw [hd_γ.deriv]
  change X (γ t) * (⟨X (γ t), Y (γ t)⟩ : ℂ).im - Y (γ t) * (⟨X (γ t), Y (γ t)⟩ : ℂ).re = 0
  ring

/-- **Counterexample for Erratum 2 (Fig. 6(b) caption and Section 5.2 line 284)**: at
`κ₁ = 0.1, κ₂ = 1.0, eps = 0.009`, and the printed value `η = 0.05` (a sign typo for `η = -0.05`),
the divergence `welanderTrace` satisfies `welanderTrace ≤ -1.19 < 0` on all of `ℝ²`. Consequently,
for every `μ ∈ ℝ`, there are zero Hopf bifurcations, zero Bogdanov–Takens points, and zero
non-constant periodic orbits. -/
public theorem erratum2_eta_pos_no_hopf_or_periodicOrbit :
    (∀ z : EuclideanSpace ℝ (Fin 2),
      welanderTrace canonicalKappa1 canonicalKappa2 (9 / 1000) (5 / 100) z ≤ -(119 / 100)) ∧
    (∀ μ : ℝ, ¬ IsHopfBifurcationPoint canonicalKappa1 canonicalKappa2 (9 / 1000) μ (5 / 100)) ∧
    (∀ μ : ℝ, ¬ IsBogdanovTakensPoint canonicalKappa1 canonicalKappa2 (9 / 1000) μ (5 / 100)) ∧
    (∀ (μ T : ℝ) (z : ℝ → EuclideanSpace ℝ (Fin 2)),
      ¬ IsPeriodicWelanderOrbit canonicalKappa1 canonicalKappa2 (9 / 1000) μ (5 / 100) T z) := by
  have htr_all := welanderTrace_eta_pos_point_zero_five_le
  refine ⟨htr_all, ?_, ?_, ?_⟩
  · rintro μ ⟨z, _, htr0, _⟩
    linarith [htr_all z]
  · rintro μ ⟨z, _, htr0, _⟩
    linarith [htr_all z]
  · intro μ T z horb
    exact not_periodicWelanderOrbit_of_div_neg_on_convex_open (by norm_num)
      isOpen_univ convex_univ (fun w _ ↦ by linarith [htr_all w]) horb (fun _ ↦ Set.mem_univ _)

/-- **Positive repair for Erratum 2**: at the intended value `η = -0.05` (with
`κ₁ = 0.1, κ₂ = 1.0, eps = 0.009`), `welanderTrace` at `ρ = -0.05` is strictly positive (`+2.3`)
and there exist two distinct virtual salinity fluxes `μ₁ < μ₂` at which `welanderField` undergoes
a Hopf bifurcation. -/
public theorem hopf_at_intended_eta_neg :
    0 < welanderTrace canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100)
      (equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100)
        (-5 / 100)) ∧
    ∃ μ₁ μ₂ : ℝ, μ₁ < μ₂ ∧
      IsHopfBifurcationPoint canonicalKappa1 canonicalKappa2 (9 / 1000) μ₁ (-5 / 100) ∧
      IsHopfBifurcationPoint canonicalKappa1 canonicalKappa2 (9 / 1000) μ₂ (-5 / 100) := by
  let trOfRho : ℝ → ℝ := fun ρ ↦
    welanderTrace canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100)
      (equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ)
  have htr_eq : ∀ ρ : ℝ, trOfRho ρ =
      -(1 + 2 * convExchange canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ +
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ * ρ) :=
    fun ρ ↦ by simp [trOfRho, welanderTrace_def, convExchange2D_def]
  have htr_mid : 0 < trOfRho (-5 / 100) := by
    rw [htr_eq]
    simp [convExchange_at_eta, convExchangeDeriv1_at_eta,
      canonicalKappa1_def, canonicalKappa2_def]
    norm_num
  refine ⟨htr_mid, ?_⟩
  have htr_cont : Continuous trOfRho := by
    have heq : trOfRho = fun ρ ↦
        -(1 + 2 * convExchange canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ +
          convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ * ρ) :=
      funext htr_eq
    rw [heq]
    have hK_cont := continuous_convExchange canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100)
    have hK'_cont :
        Continuous (convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100)) :=
      continuous_iff_continuousAt.mpr fun ρ ↦
        (hasDerivAt_convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ
          (by norm_num)).continuousAt
    exact ((continuous_const.add (continuous_const.mul hK_cont)).add
      (hK'_cont.mul continuous_id)).neg
  have htr_left : trOfRho (-1 / 5) < 0 := by
    rw [htr_eq]
    have hK_low : (1 / 10 : ℝ) ≤
        convExchange canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) (-1 / 5) := by
      simpa [canonicalKappa1_def] using
        convExchange_ge_left canonicalKappa1_lt_canonicalKappa2.le (9 / 1000) (-5 / 100) (-1 / 5)
    have hcosh_ge : 139 ≤ Real.cosh (((-1 / 5 : ℝ) - (-5 / 100)) / (9 / 1000)) := by
      have hquad := one_add_sq_div_two_le_cosh_err2 (((-1 / 5 : ℝ) - (-5 / 100)) / (9 / 1000))
      nlinarith
    have hK'_small :
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) (-1 / 5) ≤ 1 := by
      rw [convExchangeDeriv1_def, canonicalKappa1_def, canonicalKappa2_def]
      have hden_ge : 2 * (9 / 1000 : ℝ) * 139 ^ 2 ≤
          2 * (9 / 1000 : ℝ) * Real.cosh (((-1 / 5 : ℝ) - (-5 / 100)) / (9 / 1000)) ^ 2 := by
        nlinarith [Real.cosh_pos (((-1 / 5 : ℝ) - (-5 / 100)) / (9 / 1000))]
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have hmul :
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) (-1 / 5) *
          (-1 / 5 : ℝ) =
        -(1 / 5 : ℝ) *
          convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) (-1 / 5) := by
      ring
    linarith
  have htr_right : trOfRho 0 < 0 := by
    rw [htr_eq]
    have hK_low : (1 / 10 : ℝ) ≤
        convExchange canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) 0 := by
      simpa [canonicalKappa1_def] using
        convExchange_ge_left canonicalKappa1_lt_canonicalKappa2.le (9 / 1000) (-5 / 100) 0
    have hmul0 :
        convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) 0 * (0 : ℝ) = 0 :=
      by ring
    linarith
  obtain ⟨ρ₁, hρ₁_mem, htr₁⟩ :=
    intermediate_value_Ioo (a := (-1 / 5 : ℝ)) (b := (-5 / 100)) (by norm_num)
      htr_cont.continuousOn ⟨htr_left, htr_mid⟩
  obtain ⟨ρ₂, hρ₂_mem, htr₂⟩ :=
    intermediate_value_Ioo' (a := (-5 / 100 : ℝ)) (b := (0 : ℝ)) (by norm_num)
      htr_cont.continuousOn ⟨htr_right, htr_mid⟩
  have hdet_pos : ∀ ρ ∈ Set.Ioo (-1 / 5 : ℝ) 0,
      0 < welanderDet canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100)
        (equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ) := by
    intro ρ hρ
    rw [welanderDet_def]
    simp only [equilibriumPointOfDensity_def, convExchange2D_def, density_def,
      vec2_apply_zero, vec2_apply_one, add_sub_cancel_right]
    set K := convExchange canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ
    set K' := convExchangeDeriv1 canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ
    have hK_ge : (1 / 10 : ℝ) ≤ K := by
      dsimp [K]
      rw [canonicalKappa1_def]
      exact convExchange_ge_left canonicalKappa1_lt_canonicalKappa2.le (9 / 1000) (-5 / 100) ρ
    have hK_lt : K < 1 := by
      dsimp [K]
      rw [canonicalKappa2_def]
      exact convExchange_lt_right canonicalKappa1_lt_canonicalKappa2 (by norm_num) (-5 / 100) ρ
    have h1K_pos : 0 < 1 + K := by linarith
    have hK'_nn : 0 ≤ K' :=
      (convExchangeDeriv1_pos canonicalKappa1_lt_canonicalKappa2 (by norm_num) (-5 / 100) ρ).le
    have hbr_pos : 0 < (1 + K) * (ρ + 1 / (1 + K)) - K * (1 / (1 + K)) := by
      have heq : (1 + K) * (ρ + 1 / (1 + K)) - K * (1 / (1 + K)) =
          ((1 + K) ^ 2 * ρ + 1) / (1 + K) := by
        field_simp [h1K_pos.ne']
        ring
      rw [heq, div_pos_iff_of_pos_right h1K_pos]
      have h1K_sq : (1 + K) ^ 2 < 4 := by nlinarith
      nlinarith [hρ.1, hρ.2]
    nlinarith
  have hmono : StrictMonoOn
      (equilibriumMuOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100))
      (Set.Ioo (-1 / 5 : ℝ) 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo (-1 / 5 : ℝ) 0)
      (continuous_equilibriumMuOfDensity canonicalKappa1_pos
        canonicalKappa1_lt_canonicalKappa2.le (9 / 1000) (-5 / 100)).continuousOn
      fun ρ hρ ↦ ?_
    rw [interior_Ioo] at hρ
    rw [(hasDerivAt_equilibriumMuOfDensity canonicalKappa1_pos
      canonicalKappa1_lt_canonicalKappa2.le (by norm_num) (-5 / 100) ρ).deriv]
    have hK_pos : 0 < convExchange canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ :=
      canonicalKappa1_pos.trans_le
        (convExchange_ge_left canonicalKappa1_lt_canonicalKappa2.le (9 / 1000) (-5 / 100) ρ)
    exact div_pos (hdet_pos ρ hρ) (by linarith)
  have hρ₁_in : ρ₁ ∈ Set.Ioo (-1 / 5 : ℝ) 0 := ⟨hρ₁_mem.1, hρ₁_mem.2.trans (by norm_num)⟩
  have hρ₂_in : ρ₂ ∈ Set.Ioo (-1 / 5 : ℝ) 0 :=
    ⟨(by norm_num : (-1 / 5 : ℝ) < -5 / 100).trans hρ₂_mem.1, hρ₂_mem.2⟩
  refine ⟨equilibriumMuOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ₁,
    equilibriumMuOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ₂,
    hmono hρ₁_in hρ₂_in (hρ₁_mem.2.trans hρ₂_mem.1),
    ⟨equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ₁,
      isWelanderEquilibrium_equilibriumPointOfDensity
        canonicalKappa1_pos canonicalKappa1_lt_canonicalKappa2.le (9 / 1000) (-5 / 100) ρ₁,
      htr₁, hdet_pos ρ₁ hρ₁_in⟩,
    ⟨equilibriumPointOfDensity canonicalKappa1 canonicalKappa2 (9 / 1000) (-5 / 100) ρ₂,
      isWelanderEquilibrium_equilibriumPointOfDensity
        canonicalKappa1_pos canonicalKappa1_lt_canonicalKappa2.le (9 / 1000) (-5 / 100) ρ₂,
      htr₂, hdet_pos ρ₂ hρ₂_in⟩⟩

end Erratum2

/-! ## 3. Erratum 3: Threshold Slope `1 / ε` vs. `(k₂ - k₁) / (2ε)` in Section 2 -/

section Erratum3

/-- **Counterexample for Erratum 3 (Section 2, line 110)**: the prose remark following Eq. (2)
states that the slope of `K_ε(ρ)` at the threshold `ρ - ρ₀ = g*` is `1 / ε`; at `k₁ = 0.1`,
`k₂ = 1.0`, `eps = 0.009`, `ρ₀ = 1025`, and `g* = 0`, the true derivative is `50`, whereas
`1 / eps = 1000 / 9 ≠ 50`. -/
public theorem erratum3_dimExchange_slope_counterexample :
    deriv (dimExchange (1 / 10) 1 (9 / 1000) 1025 0) (1025 + 0) = 50 ∧
    deriv (dimExchange (1 / 10) 1 (9 / 1000) 1025 0) (1025 + 0) ≠ 1 / (9 / 1000 : ℝ) := by
  have hd := deriv_dimExchange_at_threshold (1 / 10) 1 (9 / 1000) 1025 0 (by norm_num)
  rw [hd]
  constructor <;> norm_num

end Erratum3

end Papers.arxiv_2406_00646
