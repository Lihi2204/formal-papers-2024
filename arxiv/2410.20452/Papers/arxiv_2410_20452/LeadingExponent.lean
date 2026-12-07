module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Spencer Locke and Dmitry E. Pelinovsky, "Peaked Stokes waves as solutions of Babenko's equation",
arXiv:2410.20452 (v1), https://arxiv.org/abs/2410.20452v1 (Applied Mathematics Letters, 2024).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_20452.PeriodicDtNBounds

/-!
# Leading Peaked Stokes Exponent (`β = 2 / 3`) and Fixed-Point Reduction

This module establishes the crest-deviation fixed-point reduction for deep-water Babenko solutions
with periodic conormal crest expansions, local `periodicDtN` linearity/decomposition lemmas near
$u = 0$, and Theorem 1 (`theorem_1_peaked_stokes_exponent`) together with Remark 1
(`theorem_1_excludes_corner_exponent_one`) of Locke and Pelinovsky (`arXiv:2410.20452v1`).
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20452.eq_deepWaterFixedPointOp_of_rem`,
  `Papers.arxiv_2410_20452.eventually_periodicDtN_smul_of_rem`,
  `Papers.arxiv_2410_20452.eventually_periodicDtN_add_of_rem`,
  `Papers.arxiv_2410_20452.eventually_periodicDtN_periodicSymmExt_abs_rpow`,
  `Papers.arxiv_2410_20452.eventually_periodicDtN_periodicSymmExt_abs`:
  crest-deviation fixed-point reduction and punctured-neighborhood `periodicDtN` decomposition
  lemmas for `IsConormalPeriodicRem` and periodic power kernels.
* `Papers.arxiv_2410_20452.theorem_1_peaked_stokes_exponent`: any $2\pi$-periodic deep-water
  Babenko solution with conormal crest expansion $\eta(u) = \frac{c^2}{2} - A |u|^\beta + R(u)$
  ($\beta \in (0, 1]$, $A > 0$, `IsConormalPeriodicRem R β`) satisfies $\beta = \frac{2}{3}$.
* `Papers.arxiv_2410_20452.theorem_1_excludes_corner_exponent_one`: exclusion of the corner-point
  exponent $\beta = 1$ in the deep-water Babenko equation.
* `Papers.arxiv_2410_20452.exists_babenko_subcritical_expansion_witness`: concrete non-vacuity
  witness for $2\pi$-periodic conormal crest expansions at $\beta = 2 / 3$ and $\beta = 1$.

## Source correspondence

* `main.tex` (`arXiv:2410.20452v1`):
  - Theorem 1, Eq. (17)–(22):
    `Papers.arxiv_2410_20452.theorem_1_peaked_stokes_exponent`.
  - Remark 1: `Papers.arxiv_2410_20452.theorem_1_excludes_corner_exponent_one`.

## Formalization Notes

- The remainder term in Theorem 1 ($\eta(u) = c^2 / 2 - A |u|^\beta - R(u)$ on $(-\pi, \pi)$) is
  rigorized via `IsConormalPeriodicRem R β` ($2\pi$-periodicity, continuity at $0$, $C^1$ on
  $(-\pi, \pi) \setminus \{0\}$, $L^1(-\pi, \pi)$ derivative, boundedness, and $C^2$-conormal
  bounds `HasConormalOrder R β`), which is needed for $K_\infty = -\mathcal{H}\partial_u$ to act
  soundly and match the paper's termwise differentiation.
- Theorem 1 and Remark 1 use the pointwise principal-value operator `periodicDtN` (covering also
  subcritical exponents $\beta \in (0, 1/2]$ outside $H^1_{\mathrm{per}}$); see
  `DeepWaterBridge.lean` for the formal bridge identifying `periodicDtN` with
  `babenkoDeepWaterCLM`.
-/

public section

namespace Papers.arxiv_2410_20452

open scoped Topology
open MeasureTheory PaperLib.MeasureTheory Filter Set Asymptotics

/-! ### 1. Symmetric Averages, Fixed-Point Reduction, and `periodicDtN` Splitting -/

section AsymptoticReduction

private lemma tendsto_neg_nhdsNE_zero : Tendsto (fun u : ℝ ↦ -u) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : Tendsto (fun u : ℝ ↦ -u) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  · exact Eventually.mono self_mem_nhdsWithin fun _ hu ↦ neg_ne_zero.mpr hu

private noncomputable def symmAvg (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / 2) * (f u + f (-u))

private lemma symmAvg_eq_zero_of_eq_zero {f : ℝ → ℝ} (hf : f =ᶠ[𝓝[≠] 0] 0) :
    symmAvg f =ᶠ[𝓝[≠] 0] 0 := by
  filter_upwards [hf, hf.comp_tendsto tendsto_neg_nhdsNE_zero] with u hu hnu
  change f u = 0 at hu
  change f (-u) = 0 at hnu
  change (1 / 2 : ℝ) * (f u + f (-u)) = 0
  rw [hu, hnu]; ring

private lemma symmAvg_isLittleO_of_even {f g : ℝ → ℝ} (hf : f =o[𝓝[≠] 0] g)
    (hg : ∀ u : ℝ, g (-u) = g u) : symmAvg f =o[𝓝[≠] 0] g := by
  have hneg : (fun u : ℝ ↦ f (-u)) =o[𝓝[≠] 0] g := by
    have hcomp := hf.comp_tendsto tendsto_neg_nhdsNE_zero
    exact hcomp.congr' EventuallyEq.rfl (Eventually.of_forall hg)
  exact ((hf.add hneg).const_mul_left (1 / 2)).congr'
    (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl

private lemma isBigO_one_of_contDiffOn_Ioo {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-Real.pi) Real.pi)) :
    F =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
  have hcont : ContinuousAt F 0 :=
    hF.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩)
  refine IsBigO.of_bound (|F 0| + 1) ?_
  filter_upwards [(Metric.tendsto_nhds.mp hcont.tendsto 1 zero_lt_one).filter_mono
    nhdsWithin_le_nhds] with u hu
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
  have h1 : |F u - F 0| < 1 := by simpa [Real.dist_eq] using hu
  linarith [abs_sub_abs_le_abs_sub (F u) (F 0)]

private lemma symmAvg_sub_zero_isBigO_sq {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-Real.pi) Real.pi)) :
    (fun u : ℝ ↦ symmAvg F u - F 0) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 : ℝ) :=
  symm_sub_zero_isBigO_sq_of_contDiffOn Real.pi_pos (hF.of_le (WithTop.coe_le_coe.mpr le_top))

private lemma rpow_add_eq_even_mul {p q : ℝ} :
    (fun u : ℝ ↦ |u| ^ p * |u| ^ q) =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (p + q) := by
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  exact (Real.rpow_add (abs_pos.mpr hu) p q).symm

private lemma periodicSymmExt_abs_rpow_mul_eqOn {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    EqOn (fun x : ℝ ↦
        periodicSymmExt (fun y : ℝ ↦ |y| ^ α) x * periodicSymmExt (fun y : ℝ ↦ |y| ^ β) x)
      (periodicSymmExt fun y : ℝ ↦ |y| ^ (α + β)) (Ioo (-Real.pi) Real.pi) := by
  intro x hx
  dsimp only
  rw [periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ |y| ^ α) hx,
    periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ |y| ^ β) hx,
    periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ |y| ^ (α + β)) hx]
  by_cases hx0 : x = 0
  · subst hx0; simp [hα.ne', hβ.ne', (add_pos hα hβ).ne']
  · exact (Real.rpow_add (abs_pos.mpr hx0) α β).symm

private lemma periodicSymmExt_abs_rpow_sq_eqOn {β : ℝ} (hβ : 0 < β) :
    EqOn (fun x : ℝ ↦ periodicSymmExt (fun y : ℝ ↦ |y| ^ β) x ^ 2)
      (periodicSymmExt fun y : ℝ ↦ |y| ^ (2 * β)) (Ioo (-Real.pi) Real.pi) := by
  intro x hx
  dsimp only
  rw [sq, two_mul]
  exact periodicSymmExt_abs_rpow_mul_eqOn hβ hβ hx

/-- Near `u = 0` (`u ≠ 0`), `periodicDtN` scales linearly on `IsConormalPeriodicRem` functions. -/
theorem eventually_periodicDtN_smul_of_rem {f : ℝ → ℝ} (c : ℝ) {α : ℝ} (hα : 0 < α)
    (hf : IsConormalPeriodicRem f α) :
    (fun u : ℝ ↦ periodicDtN (fun x : ℝ ↦ c * f x) u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ c * periodicDtN f u := by
  obtain ⟨δ, hδ, hEx⟩ := exists_hasPeriodicDtN_of_isConormalPeriodicRem hα hf
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hδ] with u hu
  obtain ⟨L, hL⟩ := hEx u hu
  rw [hL.periodicDtN_eq, (hL.smul c).periodicDtN_eq]

/-- Near `u = 0` (`u ≠ 0`), `periodicDtN` distributes over sums of `IsConormalPeriodicRem`
functions. -/
theorem eventually_periodicDtN_add_of_rem {f g : ℝ → ℝ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hf : IsConormalPeriodicRem f α) (hg : IsConormalPeriodicRem g β) :
    (fun u : ℝ ↦ periodicDtN (fun x : ℝ ↦ f x + g x) u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ periodicDtN f u + periodicDtN g u := by
  obtain ⟨δ₁, hδ₁, hEx₁⟩ := exists_hasPeriodicDtN_of_isConormalPeriodicRem hα hf
  obtain ⟨δ₂, hδ₂, hEx₂⟩ := exists_hasPeriodicDtN_of_isConormalPeriodicRem hβ hg
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero (lt_min hδ₁ hδ₂)] with u hu
  obtain ⟨L₁, hL₁⟩ := hEx₁ u ⟨Ioo_subset_Ioo (neg_le_neg (min_le_left _ _))
    (min_le_left _ _) hu.1, hu.2⟩
  obtain ⟨L₂, hL₂⟩ := hEx₂ u ⟨Ioo_subset_Ioo (neg_le_neg (min_le_right _ _))
    (min_le_right _ _) hu.1, hu.2⟩
  rw [hL₁.periodicDtN_eq, hL₂.periodicDtN_eq,
    (hasPeriodicDtN_add_of_rem hf hg hL₁ hL₂).periodicDtN_eq]

/-- Near `u = 0` (`u ≠ 0`), `periodicDtN` on `periodicSymmExt (fun y ↦ |y| ^ β)` for
`β ∈ (0, 3) \ {1}` matches its explicit singular term plus `-β * periodicOddPowerRem β`. -/
theorem eventually_periodicDtN_periodicSymmExt_abs_rpow {β : ℝ} (hβ : β ∈ Ioo (0 : ℝ) 3)
    (hβ1 : β ≠ 1) :
    (fun u : ℝ ↦ periodicDtN (periodicSymmExt fun y : ℝ ↦ |y| ^ β) u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦
        -β * Real.tan (Real.pi * β / 2) * |u| ^ (β - 1) - β * periodicOddPowerRem β u := by
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos] with u hu
  exact periodicDtN_periodicSymmExt_abs_rpow hβ hβ1 hu.1 hu.2

/-- Near `u = 0` (`u ≠ 0`), `periodicDtN (periodicSymmExt abs) u` equals
`(2 / π) * log |u| - periodicSignRem u`. -/
theorem eventually_periodicDtN_periodicSymmExt_abs :
    (fun u : ℝ ↦ periodicDtN (periodicSymmExt abs) u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ (2 / Real.pi) * Real.log |u| - periodicSignRem u := by
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos] with u hu
  exact periodicDtN_periodicSymmExt_abs hu.1 hu.2

/-- Fixed-point reduction near the crest: if `η` is `2π`-periodic, agrees on `(-π, π)` with
`c ^ 2 / 2 - W` where `IsConormalPeriodicRem W α` (`0 < α`), and solves Babenko's deep-water
equation `deepWaterBabenkoResidual c periodicDtN η u = 0` on a punctured neighborhood of `0`, then
`W` satisfies `c ^ 2 / 2 + (1 / 2) * periodicDtN (W ^ 2) u + W u * periodicDtN W u - W u = 0`
eventually on `𝓝[≠] 0`. -/
theorem eq_deepWaterFixedPointOp_of_rem {η W : ℝ → ℝ} {c α : ℝ} (hα : 0 < α)
    (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - W u) (Ioo (-Real.pi) Real.pi))
    (hW_rem : IsConormalPeriodicRem W α)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) :
    (fun u : ℝ ↦
      c ^ 2 / 2 + (1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u +
        W u * periodicDtN W u - W u) =ᶠ[𝓝[≠] 0] 0 := by
  rcases hsol with ⟨δ, hδ, hres⟩
  have hW_per : Function.Periodic W (2 * Real.pi) := (isConormalPeriodicRem_iff W α).mp hW_rem |>.1
  obtain ⟨δ₁, hδ₁, hEx₁⟩ := exists_hasPeriodicDtN_of_isConormalPeriodicRem hα hW_rem
  obtain ⟨δ₂, hδ₂, hEx₂⟩ :=
    exists_hasPeriodicDtN_of_isConormalPeriodicRem (by positivity : 0 < 2 * α) hW_rem.sq
  set δ₀ := min δ (min δ₁ (min δ₂ Real.pi))
  have hδ₀ : 0 < δ₀ := lt_min hδ (lt_min hδ₁ (lt_min hδ₂ Real.pi_pos))
  filter_upwards [mem_nhdsNE_Ioo_sdiff_zero hδ₀] with u hu
  have hu_δ : u ∈ Ioo (-δ) δ \ {0} :=
    ⟨Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _) hu.1, hu.2⟩
  have hu_δ₁ : u ∈ Ioo (-δ₁) δ₁ \ {0} :=
    ⟨Ioo_subset_Ioo (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans (min_le_left _ _)) hu.1, hu.2⟩
  have hu_δ₂ : u ∈ Ioo (-δ₂) δ₂ \ {0} :=
    ⟨Ioo_subset_Ioo (neg_le_neg ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _)))) ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_left _ _))) hu.1, hu.2⟩
  have hu_pi : u ∈ Ioo (-Real.pi) Real.pi :=
    Ioo_subset_Ioo (neg_le_neg ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _)))) ((min_le_right _ _).trans ((min_le_right _ _).trans
      (min_le_right _ _))) hu.1
  obtain ⟨L₁, hL₁⟩ := hEx₁ u hu_δ₁
  obtain ⟨L₂, hL₂⟩ := hEx₂ u hu_δ₂
  have hdev_per : Function.Periodic (babenkoDeviation c η) (2 * Real.pi) := fun x ↦ by
    simp only [babenkoDeviation_apply, hη_per x]
  have hdev_eq : EqOn (babenkoDeviation c η) W (Ioo (-Real.pi) Real.pi) := fun x hx ↦ by
    simp only [babenkoDeviation_apply, hη_eq hx]; ring
  have hK_dev : periodicDtN (babenkoDeviation c η) u = periodicDtN W u :=
    periodicDtN_congr_periodic_eqOn hdev_per hW_per hdev_eq u
  have hK_dev_sq : periodicDtN (fun x ↦ babenkoDeviation c η x ^ 2) u =
      periodicDtN (fun x ↦ W x ^ 2) u :=
    periodicDtN_congr_periodic_eqOn (fun x ↦ by rw [hdev_per x])
      (fun x ↦ by rw [hW_per x])
      (fun x hx ↦ by rw [hdev_eq hx]) u
  have hK_lin : periodicDtN η u = -periodicDtN (babenkoDeviation c η) u := by
    have hη_neg_eq : EqOn η (fun x ↦ c ^ 2 / 2 + (-W x)) (Ioo (-Real.pi) Real.pi) := fun x hx ↦ by
      dsimp only; rw [hη_eq hx]; ring
    rw [periodicDtN_congr_periodic_eqOn hη_per (fun x ↦ by rw [hW_per x]) hη_neg_eq u,
      periodicDtN_const_add, hL₁.neg.periodicDtN_eq, hK_dev, hL₁.periodicDtN_eq]
  have hK_sq : periodicDtN (fun x ↦ η x ^ 2) u =
      -c ^ 2 * periodicDtN (babenkoDeviation c η) u +
        periodicDtN (fun x ↦ babenkoDeviation c η x ^ 2) u := by
    have hη_sq_eq : EqOn (fun x ↦ η x ^ 2)
        (fun x ↦ c ^ 4 / 4 + ((-c ^ 2) * W x + W x ^ 2)) (Ioo (-Real.pi) Real.pi) :=
      fun x hx ↦ by dsimp only; rw [hη_eq hx]; ring
    have hsum_L := hasPeriodicDtN_add_of_rem (hW_rem.smul (-c ^ 2)) hW_rem.sq
      (hL₁.smul (-c ^ 2)) hL₂
    rw [periodicDtN_congr_periodic_eqOn (fun x ↦ by rw [hη_per x])
        (fun x ↦ by rw [hW_per x]) hη_sq_eq u,
      periodicDtN_const_add, hsum_L.periodicDtN_eq, hK_dev, hK_dev_sq,
      hL₁.periodicDtN_eq, hL₂.periodicDtN_eq]
  have hfp := (deepWaterBabenkoEq_iff_fixedPoint c periodicDtN η u hK_lin hK_sq).mp (hres u hu_δ)
  rw [deepWaterFixedPointOp_def, hK_dev, hK_dev_sq, hdev_eq hu_pi] at hfp
  change _ = 0
  linarith

end AsymptoticReduction

/-! ### 2. Proof of Theorem 1 and Remark 1 (`β = 2 / 3`) -/

section TheoremOne

private lemma theorem_1_lt_one_product {R : ℝ → ℝ} {A β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hR : IsConormalPeriodicRem R β) :
    let φ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ β
    let W : ℝ → ℝ := fun x : ℝ ↦ A * φ x + R x
    (fun u : ℝ ↦
      W u * periodicDtN W u -
        (-(A ^ 2 * β * Real.tan (Real.pi * β / 2))) * |u| ^ (2 * β - 1))
      =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
  intro φ W
  have hφ_rem : IsConormalPeriodicRem φ (β / 2) :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by linarith [hβ.1]) hβ.1
  have hR_half : IsConormalPeriodicRem R (β / 2) := hR.of_le (by linarith [hβ.1])
  have hKW_split := eventually_periodicDtN_add_of_rem (by linarith [hβ.1]) (by linarith [hβ.1])
    (hφ_rem.smul A) hR_half
  have hKW_smul := eventually_periodicDtN_smul_of_rem A (by linarith [hβ.1]) hφ_rem
  have hKφ := eventually_periodicDtN_periodicSymmExt_abs_rpow
    ⟨hβ.1, by linarith [hβ.2]⟩ hβ.2.ne
  obtain ⟨_, _, _, _, _, _, _, hcon_R⟩ := (isConormalPeriodicRem_iff R β).mp hR
  obtain ⟨_, _, _, hR_0, _, _⟩ := (hasConormalOrder_def R β).mp hcon_R
  obtain ⟨_, _, _, hKR_o⟩ := hasPeriodicDtN_and_isLittleO_of_rem_lt_one hβ hR
  have hrem_Kφ : (fun u : ℝ ↦ -(A * β) * periodicOddPowerRem β u) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (β - 1) := by
    have hcont : ContDiffOn ℝ (⊤ : ℕ∞) (periodicOddPowerRem β) (Ioo (-Real.pi) Real.pi) :=
      contDiffOn_periodicOddPowerRem ⟨hβ.1, by linarith [hβ.2]⟩ hβ.2.ne
    exact ((isBigO_one_of_contDiffOn_Ioo hcont).const_mul_left (-(A * β))).trans_isLittleO
      (isLittleO_one_abs_rpow_of_neg (by linarith [hβ.2]))
  set r₁ : ℝ → ℝ := fun u ↦ -(A * β) * periodicOddPowerRem β u + periodicDtN R u
  have hr₁ : r₁ =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (β - 1) := hrem_Kφ.add hKR_o
  have hKW_eq : (fun u : ℝ ↦ periodicDtN W u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ -(A * β * Real.tan (Real.pi * β / 2)) * |u| ^ (β - 1) + r₁ u := by
    filter_upwards [hKW_split, hKW_smul, hKφ] with u h1 h2 h3
    dsimp only [W, r₁] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    ring
  have hKW_bigO : periodicDtN W =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (β - 1) :=
    ((isBigO_const_mul_self _ _ _).add hr₁.isBigO).congr' hKW_eq.symm EventuallyEq.rfl
  have hW_eq : W =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ A * |u| ^ β + R u := by
    filter_upwards [mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos] with u hu
    dsimp only [W, φ]
    rw [periodicSymmExt_of_mem_Ioo hu.1]
  have ht1 : (fun u : ℝ ↦ A * |u| ^ β * r₁ u) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
    have h := ((isBigO_refl (fun u : ℝ ↦ |u| ^ β) (𝓝[≠] 0)).mul_isLittleO hr₁).const_mul_left A
    refine h.congr' (Eventually.of_forall fun u ↦ by ring) ?_
    exact (rpow_add_eq_even_mul (p := β) (q := β - 1)).mono fun _ heq ↦ by
      rw [heq, show β + (β - 1) = 2 * β - 1 by ring]
  have ht2 : (fun u : ℝ ↦ R u * periodicDtN W u) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
    refine (hR_0.mul_isBigO hKW_bigO).congr' EventuallyEq.rfl ?_
    exact (rpow_add_eq_even_mul (p := β) (q := β - 1)).mono fun _ heq ↦ by
      rw [heq, show β + (β - 1) = 2 * β - 1 by ring]
  refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
  filter_upwards [hW_eq, hKW_eq, self_mem_nhdsWithin] with u hWu hKWu (hu0 : u ≠ 0)
  have hpow : |u| ^ β * |u| ^ (β - 1) = |u| ^ (2 * β - 1) := by
    rw [← Real.rpow_add (abs_pos.mpr hu0), show β + (β - 1) = 2 * β - 1 by ring]
  rw [hWu, hKWu, ← hpow]
  ring

private lemma theorem_1_lt_one_setup {η R : ℝ → ℝ} {c A β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) 1) (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ β - R u) (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R β)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) :
    let φ₁ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ β
    let φ₂ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (2 * β)
    let W : ℝ → ℝ := fun x : ℝ ↦ A * φ₁ x + R x
    let Q : ℝ → ℝ := fun x : ℝ ↦ 2 * A * (φ₁ x * R x) + R x ^ 2
    IsConormalPeriodicRem Q (2 * β) ∧
    (fun u : ℝ ↦
      c ^ 2 / 2 + (1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u + W u * periodicDtN W u - W u)
      =ᶠ[𝓝[≠] 0] 0 ∧
    (fun u : ℝ ↦ periodicDtN (fun x ↦ W x ^ 2) u) =ᶠ[𝓝[≠] 0]
      (fun u : ℝ ↦ A ^ 2 * periodicDtN φ₂ u + periodicDtN Q u) ∧
    (fun u : ℝ ↦
      W u * periodicDtN W u - (-(A ^ 2 * β * Real.tan (Real.pi * β / 2))) * |u| ^ (2 * β - 1))
      =o[𝓝[≠] 0] (fun u : ℝ ↦ |u| ^ (2 * β - 1)) ∧
    (W =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ A * |u| ^ β + R u) := by
  intro φ₁ φ₂ W Q
  have hφ₁_rem : IsConormalPeriodicRem φ₁ (β / 2) :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by linarith [hβ.1]) hβ.1
  have hφ₂_rem : IsConormalPeriodicRem φ₂ β :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by linarith [hβ.1]) (by linarith [hβ.1])
  have hW_rem : IsConormalPeriodicRem W (β / 2) :=
    (hφ₁_rem.smul A).add (hR.of_le (by linarith [hβ.1]))
  have hQ_rem : IsConormalPeriodicRem Q (2 * β) := by
    have hmul := (hR.mul_periodicSymmExt_abs_rpow hβ.1).smul (2 * A)
    rw [show β + β = 2 * β by ring] at hmul
    exact hmul.add hR.sq
  have hW_eqOn : EqOn η (fun u ↦ c ^ 2 / 2 - W u) (Ioo (-Real.pi) Real.pi) := fun x hx ↦ by
    dsimp only [W, φ₁]; rw [hη_eq hx, periodicSymmExt_of_mem_Ioo hx]; ring
  have hfp := eq_deepWaterFixedPointOp_of_rem (by linarith [hβ.1]) hη_per hW_eqOn hW_rem hsol
  have hW_per : Function.Periodic W (2 * Real.pi) := (isConormalPeriodicRem_iff W _).mp hW_rem |>.1
  have hQ_per : Function.Periodic Q (2 * Real.pi) := (isConormalPeriodicRem_iff Q _).mp hQ_rem |>.1
  have hW2_eqOn : EqOn (fun x ↦ W x ^ 2) (fun x ↦ A ^ 2 * φ₂ x + Q x) (Ioo (-Real.pi) Real.pi) :=
    fun x hx ↦ by
      dsimp only [W, Q, φ₂]
      rw [← periodicSymmExt_abs_rpow_sq_eqOn hβ.1 hx]
      ring
  have hKW2_eq : (fun u : ℝ ↦ periodicDtN (fun x ↦ W x ^ 2) u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ A ^ 2 * periodicDtN φ₂ u + periodicDtN Q u := by
    have h1 : ∀ u, periodicDtN (fun x ↦ W x ^ 2) u = periodicDtN (fun x ↦ A ^ 2 * φ₂ x + Q x) u :=
      periodicDtN_congr_periodic_eqOn (fun x ↦ by rw [hW_per x])
        (fun x ↦ by dsimp only [φ₂]; rw [periodic_periodicSymmExt _ x, hQ_per x]) hW2_eqOn
    filter_upwards [eventually_periodicDtN_add_of_rem hβ.1 (by linarith [hβ.1])
        (hφ₂_rem.smul (A ^ 2)) hQ_rem,
      eventually_periodicDtN_smul_of_rem (A ^ 2) hβ.1 hφ₂_rem] with u ha hs
    rw [h1 u, ha, hs]
  have hW_eq : W =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ A * |u| ^ β + R u := by
    filter_upwards [mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos] with u hu
    dsimp only [W, φ₁]; rw [periodicSymmExt_of_mem_Ioo hu.1]
  exact ⟨hQ_rem, hfp, hKW2_eq, theorem_1_lt_one_product hβ hR, hW_eq⟩

private lemma theorem_1_case_subhalf {η R : ℝ → ℝ} {c A β : ℝ}
    (hβ : β ∈ Ioo (0 : ℝ) (1 / 2)) (hA : 0 < A)
    (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ β - R u) (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R β)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) : False := by
  have hβ_mem : β ∈ Ioo (0 : ℝ) 1 := ⟨hβ.1, by linarith [hβ.2]⟩
  have h2β : 2 * β ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  obtain ⟨hQ_rem, hfp, hKW2_eq, hprod_o, hW_eq⟩ :=
    theorem_1_lt_one_setup hβ_mem hη_per hη_eq hR hsol
  set φ₁ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ β
  set φ₂ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (2 * β)
  set W : ℝ → ℝ := fun x : ℝ ↦ A * φ₁ x + R x
  set Q : ℝ → ℝ := fun x : ℝ ↦ 2 * A * (φ₁ x * R x) + R x ^ 2
  have hKφ₂ := eventually_periodicDtN_periodicSymmExt_abs_rpow
    ⟨h2β.1, by linarith [h2β.2]⟩ h2β.2.ne
  obtain ⟨_, _, _, hKQ_o⟩ := hasPeriodicDtN_and_isLittleO_of_rem_lt_one h2β hQ_rem
  have hrem_Kφ₂ : (fun u : ℝ ↦ -((1 / 2) * A ^ 2 * (2 * β)) * periodicOddPowerRem (2 * β) u)
      =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) :=
    ((isBigO_one_of_contDiffOn_Ioo (contDiffOn_periodicOddPowerRem
      ⟨h2β.1, by linarith [h2β.2]⟩ h2β.2.ne)).const_mul_left _).trans_isLittleO
        (isLittleO_one_abs_rpow_of_neg (by linarith [h2β.2]))
  have hKW2_o : (fun u : ℝ ↦
      (1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u -
        (-(1 / 2 * (2 * β) * Real.tan (Real.pi * β)) * A ^ 2) * |u| ^ (2 * β - 1)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
    refine (hrem_Kφ₂.add (hKQ_o.const_mul_left (1 / 2))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hKW2_eq, hKφ₂] with u h1 h2
    rw [h1, h2, show Real.pi * (2 * β) / 2 = Real.pi * β by ring]
    ring
  obtain ⟨_, _, _, _, _, _, _, hcon_R⟩ := (isConormalPeriodicRem_iff R β).mp hR
  obtain ⟨_, _, _, hR_o, _, _⟩ := (hasConormalOrder_def R β).mp hcon_R
  have hW_o : (fun u : ℝ ↦ c ^ 2 / 2 - W u) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
    have hW_dom : W =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
      have hpow_o : (fun u : ℝ ↦ A * |u| ^ β) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) :=
        (isLittleO_abs_rpow_of_lt (by linarith [hβ_mem.2])).const_mul_left A
      have hRo : R =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) :=
        hR_o.trans (isLittleO_abs_rpow_of_lt (by linarith [hβ_mem.2]))
      exact (hpow_o.add hRo).congr' hW_eq.symm EventuallyEq.rfl
    exact (((isLittleO_one_abs_rpow_of_neg (by linarith [h2β.2])).const_mul_left
      (c ^ 2 / 2)).sub hW_dom).congr' (Eventually.of_forall fun _ ↦ by ring) EventuallyEq.rfl
  set coeff := -(A ^ 2 * β * (Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2)))
  set rem : ℝ → ℝ := fun u ↦
    ((1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u -
      (-(1 / 2 * (2 * β) * Real.tan (Real.pi * β)) * A ^ 2) * |u| ^ (2 * β - 1)) +
    (W u * periodicDtN W u -
      (-(A ^ 2 * β * Real.tan (Real.pi * β / 2))) * |u| ^ (2 * β - 1)) +
    (c ^ 2 / 2 - W u)
  have hrem : rem =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := (hKW2_o.add hprod_o).add hW_o
  have heq_zero : (fun u : ℝ ↦ coeff * |u| ^ (2 * β - 1) + rem u) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [hfp] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢
    have hid := leading_singular_coeff_identity A β
    dsimp only [coeff, rem]
    linarith
  have hcoeff0 : coeff = 0 := eq_zero_of_mul_abs_rpow_add_isLittleO heq_zero hrem
  dsimp only [coeff] at hcoeff0
  rw [neg_eq_zero, mul_eq_zero, mul_eq_zero] at hcoeff0
  rcases hcoeff0 with (hA0 | hβ0) | htan0
  · exact (pow_ne_zero 2 hA.ne') hA0
  · exact hβ.1.ne' hβ0
  · exact tan_pi_mul_add_tan_pi_half_mul_ne_zero_of_lt_half hβ htan0

private lemma theorem_1_case_half {η R : ℝ → ℝ} {c A : ℝ}
    (hA : 0 < A) (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (1 / 2 : ℝ) - R u) (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R (1 / 2))
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) : False := by
  have hhalf_mem : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  obtain ⟨hQ_rem, hfp, hKW2_eq, hprod, hW_eq⟩ :=
    theorem_1_lt_one_setup hhalf_mem hη_per hη_eq hR hsol
  set φ₁ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (1 / 2 : ℝ)
  set φ₂ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (2 * (1 / 2 : ℝ))
  set W : ℝ → ℝ := fun x : ℝ ↦ A * φ₁ x + R x
  set Q : ℝ → ℝ := fun x : ℝ ↦ 2 * A * (φ₁ x * R x) + R x ^ 2
  have hQ_rem1 : IsConormalPeriodicRem Q 1 := by
    simpa only [show (2 : ℝ) * (1 / 2) = 1 by norm_num] using hQ_rem
  have hφ₂_abs : φ₂ = periodicSymmExt abs := by
    dsimp only [φ₂]
    congr 1; funext y; simp
  obtain ⟨_, _, _, hKQ_o⟩ := hasPeriodicDtN_and_isLittleO_log_of_rem_one hQ_rem1
  have hsign_o : (fun u : ℝ ↦ -(1 / 2) * A ^ 2 * periodicSignRem u) =o[𝓝[≠] 0]
      fun u : ℝ ↦ Real.log |u| :=
    ((isBigO_one_of_contDiffOn_Ioo contDiffOn_periodicSignRem).const_mul_left _).trans_isLittleO
      isLittleO_one_log_abs
  have hKW2_o : (fun u : ℝ ↦
      (1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u - (A ^ 2 / Real.pi) * Real.log |u|) =o[𝓝[≠] 0]
      fun u : ℝ ↦ Real.log |u| := by
    refine (hsign_o.add (hKQ_o.const_mul_left (1 / 2))).congr' ?_ EventuallyEq.rfl
    filter_upwards [hKW2_eq, hφ₂_abs ▸ eventually_periodicDtN_periodicSymmExt_abs] with u h1 h2
    rw [h1, h2]
    ring
  have hprod_log : (fun u : ℝ ↦ W u * periodicDtN W u) =o[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u| := by
    have hbigO : (fun u : ℝ ↦ W u * periodicDtN W u) =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
      have hmain : (fun u : ℝ ↦ -(A ^ 2 * (1 / 2) * Real.tan (Real.pi * (1 / 2) / 2)) *
          |u| ^ (2 * (1 / 2 : ℝ) - 1)) =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
        refine IsBigO.of_bound |-(A ^ 2 * (1 / 2) * Real.tan (Real.pi * (1 / 2) / 2))| ?_
        filter_upwards with u
        rw [show (2 : ℝ) * (1 / 2 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero, mul_one,
          Real.norm_eq_abs, Real.norm_eq_abs, abs_one, mul_one]
      have hprod' : (fun u : ℝ ↦
          W u * periodicDtN W u - -(A ^ 2 * (1 / 2) * Real.tan (Real.pi * (1 / 2) / 2)) *
            |u| ^ (2 * (1 / 2 : ℝ) - 1)) =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
        refine hprod.isBigO.congr' EventuallyEq.rfl ?_
        filter_upwards with u
        rw [show (2 : ℝ) * (1 / 2 : ℝ) - 1 = 0 by norm_num, Real.rpow_zero]
      simpa using hprod'.add hmain
    exact hbigO.trans_isLittleO isLittleO_one_log_abs
  obtain ⟨_, _, _, _, _, _, _, hcon_R⟩ := (isConormalPeriodicRem_iff R (1 / 2)).mp hR
  obtain ⟨_, _, _, hR_o, _, _⟩ := (hasConormalOrder_def R (1 / 2)).mp hcon_R
  have hW_log : (fun u : ℝ ↦ c ^ 2 / 2 - W u) =o[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u| := by
    have hW_o1 : W =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
      have h1 : (fun u : ℝ ↦ A * |u| ^ (1 / 2 : ℝ)) =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) :=
        (isLittleO_abs_rpow_one_of_pos (by norm_num)).const_mul_left A
      have h2 : R =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) :=
        hR_o.trans (isLittleO_abs_rpow_one_of_pos (by norm_num))
      exact (h1.add h2).congr' hW_eq.symm EventuallyEq.rfl
    exact ((isLittleO_one_log_abs.const_mul_left (c ^ 2 / 2)).sub
      (hW_o1.trans isLittleO_one_log_abs)).congr' (Eventually.of_forall fun _ ↦ by ring)
      EventuallyEq.rfl
  set rem : ℝ → ℝ := fun u ↦
    ((1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u - (A ^ 2 / Real.pi) * Real.log |u|) +
    W u * periodicDtN W u + (c ^ 2 / 2 - W u)
  have hrem : rem =o[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u| := (hKW2_o.add hprod_log).add hW_log
  have heq_zero : (fun u : ℝ ↦ (A ^ 2 / Real.pi) * Real.log |u| + rem u) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [hfp] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢
    dsimp only [rem]; linarith
  exact div_ne_zero (pow_ne_zero 2 hA.ne') Real.pi_ne_zero
    (eq_zero_of_mul_log_add_isLittleO heq_zero hrem)

private lemma theorem_1_case_superhalf {η R : ℝ → ℝ} {c A β : ℝ}
    (hβ : β ∈ Ioo (1 / 2 : ℝ) 1) (hA : 0 < A)
    (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ β - R u) (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R β)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) : β = 2 / 3 := by
  have hβ_mem : β ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hβ.1], hβ.2⟩
  have h2β_mem : 2 * β ∈ Ioo (1 : ℝ) 3 := ⟨by linarith [hβ.1], by linarith [hβ.2]⟩
  obtain ⟨hQ_rem, hfp, hKW2_eq, hprod_o, hW_eq⟩ :=
    theorem_1_lt_one_setup hβ_mem hη_per hη_eq hR hsol
  set φ₁ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ β
  set W : ℝ → ℝ := fun x : ℝ ↦ A * φ₁ x + R x
  set Q : ℝ → ℝ := fun x : ℝ ↦ 2 * A * (φ₁ x * R x) + R x ^ 2
  have hfp_symm : symmAvg (fun u : ℝ ↦
      c ^ 2 / 2 + (1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u +
        W u * periodicDtN W u - W u) =ᶠ[𝓝[≠] 0] 0 :=
    symmAvg_eq_zero_of_eq_zero hfp
  have hKφ₂ := eventually_periodicDtN_periodicSymmExt_abs_rpow
    ⟨by linarith [h2β_mem.1], h2β_mem.2⟩ h2β_mem.1.ne'
  obtain ⟨_, _, hKQ_symm⟩ := hasPeriodicDtN_and_symm_isLittleO_of_rem_Ioo h2β_mem hQ_rem
  have hrem_smooth : (fun u : ℝ ↦
      symmAvg (periodicOddPowerRem (2 * β)) u - periodicOddPowerRem (2 * β) 0) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (2 * β - 1) :=
    (symmAvg_sub_zero_isBigO_sq (contDiffOn_periodicOddPowerRem
      ⟨by linarith [h2β_mem.1], h2β_mem.2⟩ h2β_mem.1.ne')).trans_isLittleO
      (isLittleO_abs_rpow_of_lt (by linarith [hβ.2]))
  have hKW2_symm_o : (fun u : ℝ ↦
      symmAvg (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) u -
        ((-(A ^ 2 * β * periodicOddPowerRem (2 * β) 0) + (1 / 2) * periodicDtN Q 0) +
          (-(1 / 2 * (2 * β) * Real.tan (Real.pi * β)) * A ^ 2) * |u| ^ (2 * β - 1)))
      =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
    have hsm : symmAvg (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) =ᶠ[𝓝[≠] 0]
        fun u : ℝ ↦
          (-(1 / 2 * (2 * β) * Real.tan (Real.pi * β)) * A ^ 2) * |u| ^ (2 * β - 1) -
            (A ^ 2 * β) * symmAvg (periodicOddPowerRem (2 * β)) u +
            (1 / 2) * ((1 / 2) * (periodicDtN Q u + periodicDtN Q (-u))) := by
      filter_upwards [hKW2_eq, hKφ₂, hKW2_eq.comp_tendsto tendsto_neg_nhdsNE_zero,
        hKφ₂.comp_tendsto tendsto_neg_nhdsNE_zero] with u h1 h2 h1n h2n
      dsimp only [symmAvg, Function.comp_apply] at h1n h2n ⊢
      rw [h1, h2, h1n, h2n, abs_neg, show Real.pi * (2 * β) / 2 = Real.pi * β by ring]
      ring
    have hKQ_symm' : (fun u : ℝ ↦
        (1 / 2) * ((1 / 2) * (periodicDtN Q u + periodicDtN Q (-u)) - periodicDtN Q 0))
        =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
      simpa only [show (2 * β - 1 : ℝ) = 2 * β - 1 from rfl] using hKQ_symm.const_mul_left (1 / 2)
    refine ((hrem_smooth.const_mul_left (-(A ^ 2 * β))).add hKQ_symm').congr' ?_ EventuallyEq.rfl
    filter_upwards [hsm] with u hu
    rw [hu]; ring
  have hprod_symm_o : (fun u : ℝ ↦
      symmAvg (fun x ↦ W x * periodicDtN W x) u -
        (-(A ^ 2 * β * Real.tan (Real.pi * β / 2))) * |u| ^ (2 * β - 1)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
    have hprod := symmAvg_isLittleO_of_even hprod_o (fun u ↦ by rw [abs_neg])
    refine hprod.congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    dsimp only [symmAvg]; rw [abs_neg]; ring
  obtain ⟨_, _, _, _, _, _, _, hcon_R⟩ := (isConormalPeriodicRem_iff R β).mp hR
  obtain ⟨_, _, _, hR_o, _, _⟩ := (hasConormalOrder_def R β).mp hcon_R
  have hW_symm_o : symmAvg W =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
    have hW_o : W =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) := by
      have h1 : (fun u : ℝ ↦ A * |u| ^ β) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) :=
        (isLittleO_abs_rpow_of_lt (by linarith [hβ.2])).const_mul_left A
      have h2 : R =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) :=
        hR_o.trans (isLittleO_abs_rpow_of_lt (by linarith [hβ.2]))
      exact (h1.add h2).congr' hW_eq.symm EventuallyEq.rfl
    exact symmAvg_isLittleO_of_even hW_o (fun u ↦ by rw [abs_neg])
  set C₀ : ℝ := c ^ 2 / 2 - (A ^ 2 * β * periodicOddPowerRem (2 * β) 0) + (1 / 2) * periodicDtN Q 0
  set coeff : ℝ := -(A ^ 2 * β * (Real.tan (Real.pi * β) + Real.tan (Real.pi * β / 2)))
  set rem : ℝ → ℝ := fun u ↦
    (symmAvg (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) u -
      ((-(A ^ 2 * β * periodicOddPowerRem (2 * β) 0) + (1 / 2) * periodicDtN Q 0) +
        (-(1 / 2 * (2 * β) * Real.tan (Real.pi * β)) * A ^ 2) * |u| ^ (2 * β - 1))) +
    (symmAvg (fun x ↦ W x * periodicDtN W x) u -
      (-(A ^ 2 * β * Real.tan (Real.pi * β / 2))) * |u| ^ (2 * β - 1)) - symmAvg W u
  have hrem : rem =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 * β - 1) :=
    (hKW2_symm_o.add hprod_symm_o).sub hW_symm_o
  have heq_zero : (fun u : ℝ ↦ C₀ + (coeff * |u| ^ (2 * β - 1) + rem u)) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [hfp_symm] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢
    have hid := leading_singular_coeff_identity A β
    dsimp only [C₀, coeff, rem, symmAvg] at hu ⊢
    linarith
  have hC0 : C₀ = 0 := by
    have htail : (fun u : ℝ ↦ coeff * |u| ^ (2 * β - 1) + rem u) =o[𝓝[≠] 0]
        fun _ : ℝ ↦ (1 : ℝ) :=
      ((isLittleO_abs_rpow_one_of_pos (by linarith [hβ.1])).const_mul_left coeff).add
        (hrem.trans (isLittleO_abs_rpow_one_of_pos (by linarith [hβ.1])))
    exact eq_zero_of_const_add_isLittleO heq_zero htail
  have heq_zero' : (fun u : ℝ ↦ coeff * |u| ^ (2 * β - 1) + rem u) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [heq_zero] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢; linarith [hC0]
  have hcoeff0 : coeff = 0 := eq_zero_of_mul_abs_rpow_add_isLittleO heq_zero' hrem
  dsimp only [coeff] at hcoeff0
  rw [neg_eq_zero, mul_eq_zero, mul_eq_zero] at hcoeff0
  rcases hcoeff0 with (hA0 | hβ0) | htan0
  · exact absurd hA0 (pow_ne_zero 2 hA.ne')
  · exact absurd hβ0 hβ_mem.1.ne'
  · exact eq_two_thirds_of_tan_pi_mul_add_tan_pi_half_mul_eq_zero hβ_mem hβ.1.ne' htan0

private lemma theorem_1_case_one {η R : ℝ → ℝ} {c A : ℝ}
    (hA : 0 < A) (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| - R u) (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R 1)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) : False := by
  set φ₁ : ℝ → ℝ := periodicSymmExt abs
  set φ₂ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ y ^ 2
  set W : ℝ → ℝ := fun x : ℝ ↦ A * φ₁ x + R x
  set Q : ℝ → ℝ := fun x : ℝ ↦ 2 * A * (φ₁ x * R x) + R x ^ 2
  have hφ₁_rem : IsConormalPeriodicRem φ₁ (1 / 2) := by
    have heq : φ₁ = periodicSymmExt fun y : ℝ ↦ |y| ^ (1 : ℝ) := by
      dsimp only [φ₁]; congr 1; funext y; simp
    rw [heq]
    exact IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by norm_num) zero_lt_one
  have hφ₂_rem : IsConormalPeriodicRem φ₂ 1 := by
    have heq : φ₂ = periodicSymmExt fun y : ℝ ↦ |y| ^ (2 : ℝ) := by
      dsimp only [φ₂]; congr 1; funext y; simp [sq_abs]
    rw [heq]
    exact IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by norm_num) (by norm_num)
  have hW_rem : IsConormalPeriodicRem W (1 / 2) :=
    (hφ₁_rem.smul A).add (hR.of_le (by norm_num))
  have hQ_rem : IsConormalPeriodicRem Q 2 := by
    have heq1 : (fun u ↦ φ₁ u * R u) =
        fun u ↦ periodicSymmExt (fun y : ℝ ↦ |y| ^ (1 : ℝ)) u * R u := by
      funext u; dsimp only [φ₁]; simp
    have hmul := hR.mul_periodicSymmExt_abs_rpow zero_lt_one
    rw [← heq1, show (1 : ℝ) + 1 = 2 by norm_num] at hmul
    have hsq := hR.sq
    rw [show (2 : ℝ) * 1 = 2 by norm_num] at hsq
    exact (hmul.smul (2 * A)).add hsq
  have hW_eqOn : EqOn η (fun u ↦ c ^ 2 / 2 - W u) (Ioo (-Real.pi) Real.pi) := fun x hx ↦ by
    dsimp only [W, φ₁]; rw [hη_eq hx, periodicSymmExt_of_mem_Ioo hx]; ring
  have hfp := eq_deepWaterFixedPointOp_of_rem (by norm_num) hη_per hW_eqOn hW_rem hsol
  have hfp_symm : symmAvg (fun u : ℝ ↦
      c ^ 2 / 2 + (1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u +
        W u * periodicDtN W u - W u) =ᶠ[𝓝[≠] 0] 0 :=
    symmAvg_eq_zero_of_eq_zero hfp
  have hKW_split := eventually_periodicDtN_add_of_rem (by norm_num) zero_lt_one
    (hφ₁_rem.smul A) hR
  have hKW_smul := eventually_periodicDtN_smul_of_rem A (by norm_num) hφ₁_rem
  obtain ⟨_, _, _, _, _, _, _, hcon_R⟩ := (isConormalPeriodicRem_iff R 1).mp hR
  obtain ⟨_, _, _, hR_o, _, _⟩ := (hasConormalOrder_def R 1).mp hcon_R
  obtain ⟨_, _, _, hKR_o⟩ := hasPeriodicDtN_and_isLittleO_log_of_rem_one hR
  have hsign_o : (fun u : ℝ ↦ -A * periodicSignRem u) =o[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u| :=
    ((isBigO_one_of_contDiffOn_Ioo contDiffOn_periodicSignRem).const_mul_left (-A)).trans_isLittleO
      isLittleO_one_log_abs
  set r₁ : ℝ → ℝ := fun u ↦ -A * periodicSignRem u + periodicDtN R u
  have hr₁ : r₁ =o[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u| := hsign_o.add hKR_o
  have hKW_eq : (fun u : ℝ ↦ periodicDtN W u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ (2 * A / Real.pi) * Real.log |u| + r₁ u := by
    filter_upwards [hKW_split, hKW_smul, eventually_periodicDtN_periodicSymmExt_abs]
      with u h1 h2 h3
    dsimp only [W, r₁] at h1 h2 h3 ⊢
    rw [h1, h2, h3]; ring
  have hKW_bigO : periodicDtN W =O[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u| :=
    ((isBigO_const_mul_self _ _ _).add hr₁.isBigO).congr' hKW_eq.symm EventuallyEq.rfl
  have hW_eq : W =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ A * |u| + R u := by
    filter_upwards [mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos] with u hu
    dsimp only [W, φ₁]; rw [periodicSymmExt_of_mem_Ioo hu.1]
  have hprod_o : (fun u : ℝ ↦
      W u * periodicDtN W u - (2 * A ^ 2 / Real.pi) * (|u| * Real.log |u|)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| * Real.log |u| := by
    have ht1 : (fun u : ℝ ↦ A * |u| * r₁ u) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| * Real.log |u| :=
      ((isBigO_refl (fun u : ℝ ↦ |u|) (𝓝[≠] 0)).mul_isLittleO hr₁).const_mul_left A |>.congr'
        (Eventually.of_forall fun u ↦ by ring) EventuallyEq.rfl
    have ht2 : (fun u : ℝ ↦ R u * periodicDtN W u) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| * Real.log |u| := by
      have hR_o' : R =o[𝓝[≠] 0] fun u : ℝ ↦ |u| := by
        simpa [Real.rpow_one] using hR_o
      exact hR_o'.mul_isBigO hKW_bigO
    refine (ht1.add ht2).congr' ?_ EventuallyEq.rfl
    filter_upwards [hW_eq, hKW_eq] with u hWu hKWu
    rw [hWu, hKWu]; ring
  have hprod_symm_o : (fun u : ℝ ↦
      symmAvg (fun x ↦ W x * periodicDtN W x) u -
        (2 * A ^ 2 / Real.pi) * (|u| * Real.log |u|)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| * Real.log |u| := by
    have hs := symmAvg_isLittleO_of_even hprod_o (fun u ↦ by rw [abs_neg])
    refine hs.congr' (Eventually.of_forall fun u ↦ ?_) EventuallyEq.rfl
    dsimp only [symmAvg]; rw [abs_neg]; ring
  obtain ⟨F, hF_smooth, hF_dtn⟩ := contDiffOn_periodicDtN_periodicSymmExt_sq
  have hKφ₂_eq : (fun u : ℝ ↦ periodicDtN φ₂ u) =ᶠ[𝓝[≠] 0] F := by
    filter_upwards [mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos] with u hu
    exact (hF_dtn u hu.1).periodicDtN_eq
  have hW_per : Function.Periodic W (2 * Real.pi) := (isConormalPeriodicRem_iff W _).mp hW_rem |>.1
  have hQ_per : Function.Periodic Q (2 * Real.pi) := (isConormalPeriodicRem_iff Q _).mp hQ_rem |>.1
  have hW2_eqOn : EqOn (fun x ↦ W x ^ 2) (fun x ↦ A ^ 2 * φ₂ x + Q x) (Ioo (-Real.pi) Real.pi) :=
    fun x hx ↦ by
      dsimp only [W, Q, φ₁, φ₂]
      rw [periodicSymmExt_of_mem_Ioo (g := abs) hx,
        periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ y ^ 2) hx, ← sq_abs x]
      ring
  have hKW2_eq : (fun u : ℝ ↦ periodicDtN (fun x ↦ W x ^ 2) u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ A ^ 2 * F u + periodicDtN Q u := by
    have h1 : ∀ u, periodicDtN (fun x ↦ W x ^ 2) u = periodicDtN (fun x ↦ A ^ 2 * φ₂ x + Q x) u :=
      periodicDtN_congr_periodic_eqOn (fun x ↦ by rw [hW_per x])
        (fun x ↦ by dsimp only [φ₂]; rw [periodic_periodicSymmExt _ x, hQ_per x]) hW2_eqOn
    filter_upwards [eventually_periodicDtN_add_of_rem zero_lt_one (by norm_num)
        (hφ₂_rem.smul (A ^ 2)) hQ_rem,
      eventually_periodicDtN_smul_of_rem (A ^ 2) zero_lt_one hφ₂_rem, hKφ₂_eq] with u ha hs hF
    rw [h1 u, ha, hs, hF]
  obtain ⟨_, _, hKQ_symm⟩ :=
    hasPeriodicDtN_and_symm_isLittleO_of_rem_Ioo ⟨by norm_num, by norm_num⟩ hQ_rem
  have hlog_1 : (fun u : ℝ ↦ |u| ^ (1 : ℝ) * Real.log |u|) = fun u : ℝ ↦ |u| * Real.log |u| :=
    funext fun u ↦ by rw [Real.rpow_one]
  have hKW2_symm_o : (fun u : ℝ ↦
      symmAvg (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) u -
        ((1 / 2) * A ^ 2 * F 0 + (1 / 2) * periodicDtN Q 0)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| * Real.log |u| := by
    have hF_o : (fun u : ℝ ↦ (1 / 2) * A ^ 2 * (symmAvg F u - F 0)) =o[𝓝[≠] 0]
        fun u : ℝ ↦ |u| * Real.log |u| := by
      have h1 := ((symmAvg_sub_zero_isBigO_sq hF_smooth).const_mul_left
        ((1 / 2) * A ^ 2)).trans_isLittleO
          (isLittleO_abs_rpow_mul_log_of_lt (by norm_num : (1 : ℝ) < 2))
      rwa [hlog_1] at h1
    have hQ_o : (fun u : ℝ ↦
        (1 / 2) * ((1 / 2) * (periodicDtN Q u + periodicDtN Q (-u)) - periodicDtN Q 0))
        =o[𝓝[≠] 0] fun u : ℝ ↦ |u| * Real.log |u| := by
      have h1 : (fun u : ℝ ↦ (1 / 2) * (periodicDtN Q u + periodicDtN Q (-u)) - periodicDtN Q 0)
          =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (1 : ℝ) := by
        simpa [show (2 : ℝ) - 1 = 1 by norm_num] using hKQ_symm
      have h2 := (h1.const_mul_left (1 / 2)).trans (isLittleO_abs_rpow_self_mul_log 1)
      rwa [hlog_1] at h2
    refine (hF_o.add hQ_o).congr' ?_ EventuallyEq.rfl
    filter_upwards [hKW2_eq, hKW2_eq.comp_tendsto tendsto_neg_nhdsNE_zero] with u h1 h1n
    dsimp only [symmAvg, Function.comp_apply] at h1n ⊢
    rw [h1, h1n]; ring
  have hW_symm_o : symmAvg W =o[𝓝[≠] 0] fun u : ℝ ↦ |u| * Real.log |u| := by
    have hW_o : W =o[𝓝[≠] 0] fun u : ℝ ↦ |u| * Real.log |u| := by
      have h1 : (fun u : ℝ ↦ A * |u| ^ (1 : ℝ)) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| * Real.log |u| := by
        have h := (isLittleO_abs_rpow_self_mul_log 1).const_mul_left A
        rwa [hlog_1] at h
      have h2 : R =o[𝓝[≠] 0] fun u : ℝ ↦ |u| * Real.log |u| := by
        have h := hR_o.trans (isLittleO_abs_rpow_self_mul_log 1)
        rwa [hlog_1] at h
      refine (h1.add h2).congr' ?_ EventuallyEq.rfl
      filter_upwards [mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos] with u hu
      dsimp only [W, φ₁]; rw [periodicSymmExt_of_mem_Ioo hu.1, Real.rpow_one]
    exact symmAvg_isLittleO_of_even hW_o (fun u ↦ by rw [abs_neg])
  set C₀ : ℝ := c ^ 2 / 2 + (1 / 2) * A ^ 2 * F 0 + (1 / 2) * periodicDtN Q 0
  set rem : ℝ → ℝ := fun u ↦
    (symmAvg (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) u -
      ((1 / 2) * A ^ 2 * F 0 + (1 / 2) * periodicDtN Q 0)) +
    (symmAvg (fun x ↦ W x * periodicDtN W x) u -
      (2 * A ^ 2 / Real.pi) * (|u| * Real.log |u|)) - symmAvg W u
  have hrem : rem =o[𝓝[≠] 0] fun u : ℝ ↦ |u| * Real.log |u| :=
    (hKW2_symm_o.add hprod_symm_o).sub hW_symm_o
  have heq_zero : (fun u : ℝ ↦ C₀ + ((2 * A ^ 2 / Real.pi) * (|u| * Real.log |u|) + rem u))
      =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [hfp_symm] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢
    dsimp only [C₀, rem, symmAvg] at hu ⊢
    linarith
  have hC0 : C₀ = 0 := by
    have hulo : (fun u : ℝ ↦ |u| * Real.log |u|) =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
      have h := isLittleO_abs_rpow_mul_log_one_of_pos zero_lt_one
      rwa [hlog_1] at h
    exact eq_zero_of_const_add_isLittleO heq_zero ((hulo.const_mul_left _).add (hrem.trans hulo))
  have heq_zero' : (fun u : ℝ ↦ (2 * A ^ 2 / Real.pi) * (|u| ^ (1 : ℝ) * Real.log |u|) + rem u)
      =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [heq_zero] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢
    rw [Real.rpow_one]; linarith [hC0]
  have hrem' : rem =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (1 : ℝ) * Real.log |u| := by
    rw [hlog_1]; exact hrem
  have hcoeff0 := eq_zero_of_mul_abs_rpow_mul_log_add_isLittleO heq_zero' hrem'
  exact (div_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hA.ne')) Real.pi_ne_zero) hcoeff0

/-- Theorem 1: any $2\pi$-periodic solution `η` of Babenko's deep-water
equation satisfying $\eta(u) = \frac{c^2}{2} - A |u|^\beta - R(u)$ on $(-\pi, \pi)$ with
`β ∈ (0, 1]`, `A > 0`, and `IsConormalPeriodicRem R β` must have leading singularity exponent
`β = 2 / 3`. -/
theorem theorem_1_peaked_stokes_exponent {η R : ℝ → ℝ} {c A β : ℝ}
    (hβ : β ∈ Ioc (0 : ℝ) 1) (hA : 0 < A)
    (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ β - R u) (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R β)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) : β = 2 / 3 := by
  rcases eq_or_lt_of_le hβ.2 with rfl | hlt1
  · exact absurd hR (fun hR' ↦ theorem_1_case_one hA hη_per
      (fun x hx ↦ by simpa [Real.rpow_one] using hη_eq hx) hR' hsol)
  · rcases lt_trichotomy β (1 / 2) with hlt_half | rfl | hgt_half
    · exact False.elim (theorem_1_case_subhalf ⟨hβ.1, hlt_half⟩ hA hη_per hη_eq hR hsol)
    · exact False.elim (theorem_1_case_half hA hη_per hη_eq hR hsol)
    · exact theorem_1_case_superhalf ⟨hgt_half, hlt1⟩ hA hη_per hη_eq hR hsol

/-- Remark 1: the corner-point singularity exponent `β = 1` obtained in the local shallow-water
model is impossible for solutions of the deep-water Babenko equation. -/
theorem theorem_1_excludes_corner_exponent_one {η R : ℝ → ℝ} {c A : ℝ}
    (hA : 0 < A) (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| - R u) (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R 1)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) : False := by
  have h := theorem_1_peaked_stokes_exponent (c := c) (A := A) (β := 1)
    ⟨zero_lt_one, le_rfl⟩ hA hη_per (fun x hx ↦ by simpa [Real.rpow_one] using hη_eq hx) hR hsol
  norm_num at h

end TheoremOne

/-! ### 3. Concrete Non-Vacuity Witness for Theorem 1 Crest Expansions -/

section Witnesses

/-- Concrete non-vacuity witness showing that the $2\pi$-periodic conormal crest-expansion
hypotheses of Theorem 1 (`β = 2 / 3` and `β = 1`, without claiming a global Babenko solution) are
inhabited by genuine nontrivial profiles on `ℝ`. -/
theorem exists_babenko_subcritical_expansion_witness :
    ∃ (η₁ R₁ η₂ R₂ : ℝ → ℝ),
      Function.Periodic η₁ (2 * Real.pi) ∧
      EqOn η₁ (fun u ↦ (2 : ℝ) ^ 2 / 2 - 1 * |u| ^ (2 / 3 : ℝ) - R₁ u)
        (Ioo (-Real.pi) Real.pi) ∧
      IsConormalPeriodicRem R₁ (2 / 3) ∧
      η₁ 0 = 2 ∧
      Function.Periodic η₂ (2 * Real.pi) ∧
      EqOn η₂ (fun u ↦ (2 : ℝ) ^ 2 / 2 - 1 * |u| - R₂ u) (Ioo (-Real.pi) Real.pi) ∧
      IsConormalPeriodicRem R₂ 1 ∧
      η₂ 0 = 2 := by
  let R := periodicSymmExt fun y : ℝ ↦ |y| ^ (3 / 2 : ℝ)
  have hR₁ : IsConormalPeriodicRem R (2 / 3) :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by norm_num) (by norm_num)
  have hR₂ : IsConormalPeriodicRem R 1 :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by norm_num) (by norm_num)
  let η₁ := fun u : ℝ ↦ (2 : ℝ) ^ 2 / 2 - periodicSymmExt (fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)) u - R u
  let η₂ := fun u : ℝ ↦ (2 : ℝ) ^ 2 / 2 - periodicSymmExt abs u - R u
  have hper₁ : Function.Periodic η₁ (2 * Real.pi) := fun x ↦ by
    dsimp only [η₁, R]; rw [periodic_periodicSymmExt _ x, periodic_periodicSymmExt _ x]
  have hper₂ : Function.Periodic η₂ (2 * Real.pi) := fun x ↦ by
    dsimp only [η₂, R]; rw [periodic_periodicSymmExt _ x, periodic_periodicSymmExt _ x]
  have h0_pi : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  refine ⟨η₁, R, η₂, R, hper₁, fun u hu ↦ ?_, hR₁, ?_, hper₂, fun u hu ↦ ?_, hR₂, ?_⟩
  · dsimp only [η₁]; rw [periodicSymmExt_of_mem_Ioo hu, one_mul]
  · simp only [η₁, R, periodicSymmExt_of_mem_Ioo h0_pi]; norm_num
  · dsimp only [η₂]; rw [periodicSymmExt_of_mem_Ioo hu, one_mul]
  · simp only [η₂, R, periodicSymmExt_of_mem_Ioo h0_pi]; norm_num

end Witnesses

end Papers.arxiv_2410_20452
