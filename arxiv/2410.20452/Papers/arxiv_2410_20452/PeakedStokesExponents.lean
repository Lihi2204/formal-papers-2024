module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Spencer Locke and Dmitry E. Pelinovsky, "Peaked Stokes waves as solutions of Babenko's equation",
arXiv:2410.20452 (v1), https://arxiv.org/abs/2410.20452v1 (Applied Mathematics Letters, 2024).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2410_20452.LeadingExponent

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Subleading Singular Exponent and Grant's Transcendental Equation (`Theorem 2` & `Remark 2`)

This module formalizes Theorem 2 and Remark 2 of Spencer Locke and
Dmitry E. Pelinovsky, *"Peaked Stokes waves as solutions of Babenko's equation"*
(`arXiv:2410.20452v1`, Section 2), together with sharpness of the non-degeneracy hypothesis
$B \neq 0$ and concrete non-vacuity witnesses. All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20452.theorem_2_subleading_coeff_vanishing`: unrestricted subleading
  balance for arbitrary $B \in \mathbb{R}$, showing $(\mu = 1 \to B = 0)$,
  $(\mu \neq 1 \to B \cdot \mathrm{grantFn}(\mu) = 0)$, and either $B = 0$ or
  $\mu = \mathrm{grantSecondRoot} \in (17 / 12, 3 / 2)$.
* `Papers.arxiv_2410_20452.theorem_2_subleading_exponent`: Theorem 2 under $B \neq 0$,
  concluding $\mu \neq 1$, $\mathrm{grantFn}(\mu) = 0$, $\mu = \mathrm{grantSecondRoot}$, and
  $17 / 12 < \mu < 3 / 2$.
* `Papers.arxiv_2410_20452.remark_2_subleading_profile_contDiffAt_one`: Remark 2, showing that
  subtracting the leading singularity leaves $u \mapsto \eta(u) + A |u|^{2/3}$ of class $C^1$ on
  $(-\pi, \pi)$ and at the crest $u = 0$.
* `Papers.arxiv_2410_20452.theorem_2_nondegeneracy_sharpness`: conditional re-indexing showing
  why $B \neq 0$ cannot be omitted if one concludes $\mathrm{grantFn}(\mu) = 0$ from the two-term
  expansion alone.
* `Papers.arxiv_2410_20452.exists_babenko_crest_expansion_witness`,
  `Papers.arxiv_2410_20452.exists_deepWaterBabenkoResidual_nonzero_witness`: concrete non-vacuity
  and negative sanity checks.

## Source correspondence

* `main.tex` (`arXiv:2410.20452v1`):
  - Theorem 2, Eq. (11):
    `Papers.arxiv_2410_20452.theorem_2_subleading_coeff_vanishing`,
    `Papers.arxiv_2410_20452.theorem_2_subleading_exponent`.
  - Remark 2: `Papers.arxiv_2410_20452.remark_2_subleading_profile_contDiffAt_one`.

## Formalization Notes

- As in `LeadingExponent.lean`, the subleading remainder in Theorem 2 is rigorized via
  `IsConormalPeriodicRem R μ` so that $K_\infty = -\mathcal{H}\partial_u$ acts soundly, and
  `periodicDtN` is formally bridged to `babenkoDeepWaterCLM` in `DeepWaterBridge.lean`.
- `main.tex` states Theorem 2 with arbitrary $B \in \mathbb{R}$; `theorem_2_nondegeneracy_sharpness`
  shows that re-indexing with $B' = 0$ and $\mu' = 4 / 3$ satisfies all hypotheses while
  `grantFn (4 / 3) ≠ 0`. We formalize both the unrestricted form
  `theorem_2_subleading_coeff_vanishing` and the non-degenerate specialization
  `theorem_2_subleading_exponent` under $B \neq 0$.
- In `remark_2_subleading_profile_contDiffAt_one`, $C^1$ regularity of $\eta(u) + A|u|^{2/3}$ is
  established on $(-\pi, \pi)$ and at $0$ directly from `IsConormalPeriodicRem R μ`.
-/

public section

namespace Papers.arxiv_2410_20452

open scoped Topology
open MeasureTheory PaperLib.MeasureTheory Filter Set Asymptotics

/-! ### 1. Local Asymptotic Helpers and Fixed-Point Decomposition -/

section SubleadingSetup

private lemma tendsto_neg_nhdsNE_zero' : Tendsto (fun u : ℝ ↦ -u) (𝓝[≠] (0 : ℝ)) (𝓝[≠] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · have h0 : Tendsto (fun u : ℝ ↦ -u) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using continuous_neg.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  · exact Eventually.mono self_mem_nhdsWithin fun _ hu ↦ neg_ne_zero.mpr hu

private noncomputable def symmAvg' (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / 2) * (f u + f (-u))

private lemma symmAvg'_eq_zero_of_eq_zero {f : ℝ → ℝ} (hf : f =ᶠ[𝓝[≠] 0] 0) :
    symmAvg' f =ᶠ[𝓝[≠] 0] 0 := by
  filter_upwards [hf, hf.comp_tendsto tendsto_neg_nhdsNE_zero'] with u hu hnu
  change f u = 0 at hu
  change f (-u) = 0 at hnu
  change (1 / 2 : ℝ) * (f u + f (-u)) = 0
  rw [hu, hnu]; ring

private lemma symmAvg'_isLittleO_of_even {f g : ℝ → ℝ} (hf : f =o[𝓝[≠] 0] g)
    (hg : ∀ u : ℝ, g (-u) = g u) : symmAvg' f =o[𝓝[≠] 0] g := by
  have hneg : (fun u : ℝ ↦ f (-u)) =o[𝓝[≠] 0] g :=
    (hf.comp_tendsto tendsto_neg_nhdsNE_zero').congr' EventuallyEq.rfl (Eventually.of_forall hg)
  exact ((hf.add hneg).const_mul_left (1 / 2)).congr'
    (Eventually.of_forall fun _ ↦ rfl) EventuallyEq.rfl

private lemma isBigO_one_of_contDiffOn_Ioo' {F : ℝ → ℝ}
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

private lemma symmAvg'_sub_zero_isBigO_sq {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-Real.pi) Real.pi)) :
    (fun u : ℝ ↦ symmAvg' F u - F 0) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 : ℝ) :=
  symm_sub_zero_isBigO_sq_of_contDiffOn Real.pi_pos (hF.of_le (WithTop.coe_le_coe.mpr le_top))

private lemma rpow_add_eq_even_mul' {p q : ℝ} :
    (fun u : ℝ ↦ |u| ^ p * |u| ^ q) =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (p + q) := by
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  exact (Real.rpow_add (abs_pos.mpr hu) p q).symm

private lemma symmAvg'_smooth_mul_rpow_isLittleO {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-Real.pi) Real.pi)) (c p q : ℝ) (hq : q < p + 2) :
    (fun u : ℝ ↦ symmAvg' (fun x ↦ c * |x| ^ p * F x) u - c * F 0 * |u| ^ p) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ q := by
  have h1 : (fun u : ℝ ↦ c * |u| ^ p * (symmAvg' F u - F 0)) =O[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (p + 2) := by
    have hmul := ((isBigO_refl (fun u : ℝ ↦ |u| ^ p) (𝓝[≠] 0)).mul
      (symmAvg'_sub_zero_isBigO_sq hF)).const_mul_left c
    refine hmul.congr' (Eventually.of_forall fun _ ↦ by ring) ?_
    exact rpow_add_eq_even_mul' (p := p) (q := 2)
  refine (h1.trans_isLittleO (isLittleO_abs_rpow_of_lt hq)).congr' ?_ EventuallyEq.rfl
  filter_upwards with u
  dsimp only [symmAvg']
  rw [abs_neg]
  ring

private lemma symmAvg'_smooth_isLittleO {F : ℝ → ℝ}
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F (Ioo (-Real.pi) Real.pi)) {q : ℝ} (hq : q < 2) :
    (fun u : ℝ ↦ symmAvg' F u - F 0) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ q :=
  (symmAvg'_sub_zero_isBigO_sq hF).trans_isLittleO (isLittleO_abs_rpow_of_lt hq)

private lemma isLittleO_log_abs_rpow_neg {p : ℝ} (hp : p < 0) :
    (fun u : ℝ ↦ Real.log |u|) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ p := by
  have h1 := (isBigO_refl (fun u : ℝ ↦ |u| ^ p) (𝓝[≠] 0)).mul_isLittleO
    (isLittleO_abs_rpow_mul_log_one_of_pos (neg_pos.mpr hp))
  refine h1.congr' ?_ (Eventually.of_forall fun _ ↦ mul_one _)
  filter_upwards [self_mem_nhdsWithin] with u (hu : u ≠ 0)
  rw [← mul_assoc, ← Real.rpow_add (abs_pos.mpr hu), add_neg_cancel, Real.rpow_zero, one_mul]

private lemma periodicSymmExt_abs_rpow_mul_eqOn' {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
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

private lemma theorem_2_fixedPoint_and_Q {η R : ℝ → ℝ} {c A B μ : ℝ}
    (hμ : μ ∈ Ioo (2 / 3 : ℝ) 2) (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ μ - R u)
      (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R μ)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) :
    let φ₁ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)
    let φ₂ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ μ
    let φ₄₃ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (4 / 3 : ℝ)
    let φ_sum : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (μ + 2 / 3)
    let W : ℝ → ℝ := fun x : ℝ ↦ A * φ₁ x + (B * φ₂ x + R x)
    let Q : ℝ → ℝ := fun x : ℝ ↦ 2 * A * (φ₁ x * R x) + (B * φ₂ x + R x) ^ 2
    IsConormalPeriodicRem Q (μ + 2 / 3) ∧
    symmAvg' (fun u : ℝ ↦
      c ^ 2 / 2 + (1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u + W u * periodicDtN W u - W u)
      =ᶠ[𝓝[≠] 0] 0 ∧
    (fun u : ℝ ↦ periodicDtN W u) =ᶠ[𝓝[≠] 0]
      (fun u : ℝ ↦ A * periodicDtN φ₁ u + B * periodicDtN φ₂ u + periodicDtN R u) ∧
    (fun u : ℝ ↦ periodicDtN (fun x ↦ W x ^ 2) u) =ᶠ[𝓝[≠] 0]
      (fun u : ℝ ↦ A ^ 2 * periodicDtN φ₄₃ u + 2 * A * B * periodicDtN φ_sum u +
        periodicDtN Q u) ∧
    (W =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ A * |u| ^ (2 / 3 : ℝ) + B * |u| ^ μ + R u) := by
  intro φ₁ φ₂ φ₄₃ φ_sum W Q
  set α : ℝ := (3 * μ + 2 / 3) / 4
  have hα_pos : 0 < α := by dsimp [α]; linarith [hμ.1]
  have hα_lt_μ : α < μ := by dsimp [α]; linarith [hμ.1]
  have hμ_pos : 0 < μ := by linarith [hμ.1]
  have h2α_ge : μ + 2 / 3 ≤ 2 * α := by dsimp [α]; linarith [hμ.1]
  have hφ₁_rem : IsConormalPeriodicRem φ₁ (1 / 3) :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by norm_num) (by norm_num)
  have hφ₂_rem : IsConormalPeriodicRem φ₂ α :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow hα_lt_μ hμ_pos
  have hφ₄₃_rem : IsConormalPeriodicRem φ₄₃ 1 :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by norm_num) (by norm_num)
  have hφsum_rem : IsConormalPeriodicRem φ_sum 1 :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow (by linarith [hμ.1]) (by positivity)
  have hBR_rem : IsConormalPeriodicRem (fun x ↦ B * φ₂ x + R x) α :=
    (hφ₂_rem.smul B).add (hR.of_le hα_lt_μ.le)
  have hW_rem : IsConormalPeriodicRem W (1 / 3) :=
    (hφ₁_rem.smul A).add (hBR_rem.of_le (by dsimp [α]; linarith [hμ.1]))
  have hQ_rem : IsConormalPeriodicRem Q (μ + 2 / 3) := by
    have hmul := (hR.mul_periodicSymmExt_abs_rpow (by norm_num : (0 : ℝ) < 2 / 3)).smul (2 * A)
    exact hmul.add (hBR_rem.sq.of_le h2α_ge)
  have hW_eqOn : EqOn η (fun u ↦ c ^ 2 / 2 - W u) (Ioo (-Real.pi) Real.pi) := fun x hx ↦ by
    dsimp only [W, φ₁, φ₂]
    rw [hη_eq hx, periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)) hx,
      periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ |y| ^ μ) hx]
    ring
  have hfp := symmAvg'_eq_zero_of_eq_zero
    (eq_deepWaterFixedPointOp_of_rem (by norm_num) hη_per hW_eqOn hW_rem hsol)
  have hKW_eq : (fun u : ℝ ↦ periodicDtN W u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ A * periodicDtN φ₁ u + B * periodicDtN φ₂ u + periodicDtN R u := by
    filter_upwards [eventually_periodicDtN_add_of_rem (by norm_num) hα_pos (hφ₁_rem.smul A) hBR_rem,
      eventually_periodicDtN_add_of_rem hα_pos hα_pos (hφ₂_rem.smul B) (hR.of_le hα_lt_μ.le),
      eventually_periodicDtN_smul_of_rem A (by norm_num) hφ₁_rem,
      eventually_periodicDtN_smul_of_rem B hα_pos hφ₂_rem] with u h1 h2 h3 h4
    dsimp only [W] at h1 ⊢
    rw [h1, h2, h3, h4]
    ring
  have hW_per : Function.Periodic W (2 * Real.pi) := (isConormalPeriodicRem_iff W _).mp hW_rem |>.1
  have hQ_per : Function.Periodic Q (2 * Real.pi) := (isConormalPeriodicRem_iff Q _).mp hQ_rem |>.1
  have hW2_eqOn : EqOn (fun x ↦ W x ^ 2) (fun x ↦ A ^ 2 * φ₄₃ x + (2 * A * B * φ_sum x + Q x))
      (Ioo (-Real.pi) Real.pi) := fun x hx ↦ by
    have h43 : φ₁ x ^ 2 = φ₄₃ x := by
      rw [sq]
      simpa only [show (2 / 3 : ℝ) + 2 / 3 = 4 / 3 by norm_num] using
        periodicSymmExt_abs_rpow_mul_eqOn' (by norm_num : (0 : ℝ) < 2 / 3)
          (by norm_num : (0 : ℝ) < 2 / 3) hx
    have hsum : φ₁ x * φ₂ x = φ_sum x := by
      simpa only [add_comm (2 / 3 : ℝ) μ] using
        periodicSymmExt_abs_rpow_mul_eqOn' (by norm_num : (0 : ℝ) < 2 / 3) hμ_pos hx
    dsimp only [W, Q]
    calc (A * φ₁ x + (B * φ₂ x + R x)) ^ 2
        = A ^ 2 * φ₁ x ^ 2 + 2 * A * B * (φ₁ x * φ₂ x) +
            (2 * A * (φ₁ x * R x) + (B * φ₂ x + R x) ^ 2) := by ring
      _ = A ^ 2 * φ₄₃ x + (2 * A * B * φ_sum x +
            (2 * A * (φ₁ x * R x) + (B * φ₂ x + R x) ^ 2)) := by rw [h43, hsum]; ring
  have hKW2_eq : (fun u : ℝ ↦ periodicDtN (fun x ↦ W x ^ 2) u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ A ^ 2 * periodicDtN φ₄₃ u + 2 * A * B * periodicDtN φ_sum u +
        periodicDtN Q u := by
    have hsum_per : Function.Periodic (fun x ↦ A ^ 2 * φ₄₃ x + (2 * A * B * φ_sum x + Q x))
        (2 * Real.pi) := fun x ↦ by
      dsimp only [φ₄₃, φ_sum]
      rw [periodic_periodicSymmExt _ x, periodic_periodicSymmExt _ x, hQ_per x]
    have h1 : ∀ u, periodicDtN (fun x ↦ W x ^ 2) u =
        periodicDtN (fun x ↦ A ^ 2 * φ₄₃ x + (2 * A * B * φ_sum x + Q x)) u :=
      periodicDtN_congr_periodic_eqOn (fun x ↦ by rw [hW_per x]) hsum_per hW2_eqOn
    have hQ1 : IsConormalPeriodicRem Q 1 := hQ_rem.of_le (by linarith [hμ.1])
    have hSQ : IsConormalPeriodicRem (fun x ↦ 2 * A * B * φ_sum x + Q x) 1 :=
      (hφsum_rem.smul (2 * A * B)).add hQ1
    filter_upwards [eventually_periodicDtN_add_of_rem zero_lt_one zero_lt_one
        (hφ₄₃_rem.smul (A ^ 2)) hSQ,
      eventually_periodicDtN_add_of_rem zero_lt_one zero_lt_one (hφsum_rem.smul (2 * A * B)) hQ1,
      eventually_periodicDtN_smul_of_rem (A ^ 2) zero_lt_one hφ₄₃_rem,
      eventually_periodicDtN_smul_of_rem (2 * A * B) zero_lt_one hφsum_rem] with u ha1 ha2 hs1 hs2
    rw [h1 u, ha1, ha2, hs1, hs2]; ring
  have hW_eq : W =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ A * |u| ^ (2 / 3 : ℝ) + B * |u| ^ μ + R u := by
    filter_upwards [mem_nhdsNE_Ioo_sdiff_zero Real.pi_pos] with u hu
    dsimp only [W, φ₁, φ₂]
    rw [periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)) hu.1,
      periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ |y| ^ μ) hu.1]
    ring
  exact ⟨hQ_rem, hfp, hKW_eq, hKW2_eq, hW_eq⟩

private lemma symmAvg'_fixedPoint_decomp {W R g : ℝ → ℝ} {c A B μ : ℝ}
    (hfp_symm : symmAvg' (fun u : ℝ ↦
      c ^ 2 / 2 + (1 / 2) * periodicDtN (fun x ↦ W x ^ 2) u + W u * periodicDtN W u - W u)
      =ᶠ[𝓝[≠] 0] 0)
    (hKW_eq : (fun u : ℝ ↦ periodicDtN W u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦ A * periodicDtN (periodicSymmExt fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)) u +
        B * periodicDtN (periodicSymmExt fun y : ℝ ↦ |y| ^ μ) u + periodicDtN R u)
    (hg : ∀ u : ℝ, g u = c ^ 2 / 2 +
      symmAvg' (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) u +
      symmAvg' (fun x ↦
        W x * (A * periodicDtN (periodicSymmExt fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)) x)) u +
      symmAvg' (fun x ↦
        W x * (B * periodicDtN (periodicSymmExt fun y : ℝ ↦ |y| ^ μ) x)) u +
      symmAvg' (fun x ↦ W x * periodicDtN R x) u -
      symmAvg' W u) :
    g =ᶠ[𝓝[≠] 0] 0 := by
  filter_upwards [hfp_symm, hKW_eq, hKW_eq.comp_tendsto tendsto_neg_nhdsNE_zero'] with u hu h1 h1n
  dsimp only [Pi.zero_apply] at hu ⊢
  rw [hg u]
  dsimp only [symmAvg', Function.comp_apply] at hu h1n ⊢
  rw [h1, h1n] at hu
  linarith [hu]

private lemma theorem_2_KW2_symm {W Q : ℝ → ℝ} {A B μ : ℝ} (hμ : μ ∈ Ioo (2 / 3 : ℝ) 2)
    (hQ_rem : IsConormalPeriodicRem Q (μ + 2 / 3))
    (hKW2_eq : (fun u : ℝ ↦ periodicDtN (fun x ↦ W x ^ 2) u) =ᶠ[𝓝[≠] 0]
      fun u : ℝ ↦
        A ^ 2 * periodicDtN (periodicSymmExt fun y : ℝ ↦ |y| ^ (4 / 3 : ℝ)) u +
          2 * A * B * periodicDtN (periodicSymmExt fun y : ℝ ↦ |y| ^ (μ + 2 / 3)) u +
          periodicDtN Q u) :
    let C_W2 := -((2 / 3 : ℝ) * A ^ 2 * periodicOddPowerRem (4 / 3) 0) -
      A * B * (μ + 2 / 3) * periodicOddPowerRem (μ + 2 / 3) 0 + (1 / 2) * periodicDtN Q 0
    (fun u : ℝ ↦
      symmAvg' (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) u -
        (C_W2 + (2 / Real.sqrt 3) * A ^ 2 * |u| ^ (1 / 3 : ℝ) -
          A * B * ((μ + 2 / 3) * Real.tan (Real.pi * μ / 2 + Real.pi / 3)) * |u| ^ (μ - 1 / 3)))
      =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
  intro C_W2
  have h43 : (4 / 3 : ℝ) ∈ Ioo (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hsum_mem : μ + 2 / 3 ∈ Ioo (1 : ℝ) 3 := ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hK43 := eventually_periodicDtN_periodicSymmExt_abs_rpow h43 (by norm_num)
  have hKsum := eventually_periodicDtN_periodicSymmExt_abs_rpow
    ⟨by linarith [hsum_mem.1], hsum_mem.2⟩ hsum_mem.1.ne'
  obtain ⟨_, _, hKQ_symm⟩ := hasPeriodicDtN_and_symm_isLittleO_of_rem_Ioo hsum_mem hQ_rem
  have ho1 : (fun u : ℝ ↦
      -(2 / 3 : ℝ) * A ^ 2 * (symmAvg' (periodicOddPowerRem (4 / 3)) u -
        periodicOddPowerRem (4 / 3) 0)) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) :=
    (symmAvg'_smooth_isLittleO (contDiffOn_periodicOddPowerRem h43 (by norm_num))
      (by linarith [hμ.2])).const_mul_left _
  have ho2 : (fun u : ℝ ↦
      -(A * B * (μ + 2 / 3)) * (symmAvg' (periodicOddPowerRem (μ + 2 / 3)) u -
        periodicOddPowerRem (μ + 2 / 3) 0)) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) :=
    (symmAvg'_smooth_isLittleO (contDiffOn_periodicOddPowerRem
      ⟨by linarith [hsum_mem.1], hsum_mem.2⟩ hsum_mem.1.ne')
      (by linarith [hμ.2])).const_mul_left _
  have ho3 : (fun u : ℝ ↦
      (1 / 2) * ((1 / 2) * (periodicDtN Q u + periodicDtN Q (-u)) - periodicDtN Q 0))
      =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
    have hq' := hKQ_symm.const_mul_left (1 / 2)
    rwa [show (μ + 2 / 3) - 1 = μ - 1 / 3 by ring] at hq'
  refine ((ho1.add ho2).add ho3).congr' ?_ EventuallyEq.rfl
  filter_upwards [hKW2_eq, hKW2_eq.comp_tendsto tendsto_neg_nhdsNE_zero',
    hK43, hK43.comp_tendsto tendsto_neg_nhdsNE_zero',
    hKsum, hKsum.comp_tendsto tendsto_neg_nhdsNE_zero'] with u hw hwn h43u h43un hsu hsun
  dsimp only [symmAvg', Function.comp_apply] at hwn h43un hsun ⊢
  rw [hw, hwn, h43u, h43un, hsu, hsun, abs_neg]
  have htan43 : -(4 / 3 : ℝ) * Real.tan (Real.pi * (4 / 3) / 2) = 4 / Real.sqrt 3 := by
    have h23 := two_thirds_sq_coeff_eq 1
    rw [show Real.pi * (2 / 3 : ℝ) = Real.pi * (4 / 3) / 2 by ring] at h23
    norm_num at h23
    calc -(4 / 3 : ℝ) * Real.tan (Real.pi * (4 / 3) / 2)
        = 2 * -(1 / 2 * (4 / 3 * Real.tan (Real.pi * (4 / 3) / 2))) := by ring
      _ = 2 * (2 / Real.sqrt 3) := by rw [h23]
      _ = 4 / Real.sqrt 3 := by ring
  have harg : Real.pi * (μ + 2 / 3) / 2 = Real.pi * μ / 2 + Real.pi / 3 := by ring
  have hexp1 : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
  have hexp2 : μ + 2 / 3 - 1 = μ - 1 / 3 := by ring
  rw [harg, hexp1, hexp2, htan43]
  dsimp only [C_W2]
  ring

private lemma theorem_2_W_Kphi1_symm {W R : ℝ → ℝ} {A B μ : ℝ} (hμ : μ ∈ Ioo (2 / 3 : ℝ) 2)
    (hW_eq : W =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ A * |u| ^ (2 / 3 : ℝ) + B * |u| ^ μ + R u)
    (hR_o : R =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ μ) :
    let φ₁ := periodicSymmExt fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)
    let c₁ := -((2 / 3 : ℝ) * A ^ 2 * periodicOddPowerRem (2 / 3) 0)
    (fun u : ℝ ↦
      symmAvg' (fun x ↦ W x * (A * periodicDtN φ₁ x)) u -
        (-(2 / Real.sqrt 3) * A ^ 2 * |u| ^ (1 / 3 : ℝ) + c₁ * |u| ^ (2 / 3 : ℝ) -
          A * B * (2 / Real.sqrt 3) * |u| ^ (μ - 1 / 3))) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
  intro φ₁ c₁
  have h23 : (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 3 := ⟨by norm_num, by norm_num⟩
  have hKφ₁ := eventually_periodicDtN_periodicSymmExt_abs_rpow h23 (by norm_num)
  have hRem1_o : (fun u : ℝ ↦
      symmAvg' (fun x ↦ -(2 / 3 : ℝ) * A ^ 2 * |x| ^ (2 / 3 : ℝ) *
        periodicOddPowerRem (2 / 3) x) u - c₁ * |u| ^ (2 / 3 : ℝ))
      =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
    have hs := symmAvg'_smooth_mul_rpow_isLittleO (contDiffOn_periodicOddPowerRem h23 (by norm_num))
      (-(2 / 3 : ℝ) * A ^ 2) (2 / 3) (μ - 1 / 3) (by linarith [hμ.2])
    exact hs.congr' (Eventually.of_forall fun _ ↦ by dsimp only [c₁]; ring) EventuallyEq.rfl
  have hB_rem_o : (fun u : ℝ ↦
      B * |u| ^ μ * (-(2 / 3 : ℝ) * A * periodicOddPowerRem (2 / 3) u)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
    have hO : (fun u : ℝ ↦ -(2 / 3 : ℝ) * A * periodicOddPowerRem (2 / 3) u) =O[𝓝[≠] 0]
        fun _ : ℝ ↦ (1 : ℝ) :=
      ((isBigO_one_of_contDiffOn_Ioo' (contDiffOn_periodicOddPowerRem h23 (by norm_num)))
        |>.const_mul_left _)
    have hm : (fun u : ℝ ↦ B * |u| ^ μ * (-(2 / 3 : ℝ) * A * periodicOddPowerRem (2 / 3) u))
        =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ μ :=
      (((isBigO_refl (fun u : ℝ ↦ |u| ^ μ) (𝓝[≠] 0)).mul hO).const_mul_left B).congr'
        (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ mul_one _)
    exact hm.trans_isLittleO (isLittleO_abs_rpow_of_lt (by linarith : μ - 1 / 3 < μ))
  have hAK_bigO : (fun u : ℝ ↦ A * periodicDtN φ₁ u) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (-1 / 3 : ℝ) := by
    have h1 : (fun u : ℝ ↦ -(2 / Real.sqrt 3 : ℝ) * A * |u| ^ (-1 / 3 : ℝ)) =O[𝓝[≠] 0]
        fun u : ℝ ↦ |u| ^ (-1 / 3 : ℝ) := isBigO_const_mul_self _ _ _
    have h2 : (fun u : ℝ ↦ -(2 / 3 : ℝ) * A * periodicOddPowerRem (2 / 3) u) =O[𝓝[≠] 0]
        fun u : ℝ ↦ |u| ^ (-1 / 3 : ℝ) :=
      ((isBigO_one_of_contDiffOn_Ioo'
        (contDiffOn_periodicOddPowerRem h23 (by norm_num))).const_mul_left _).trans
        (isLittleO_one_abs_rpow_of_neg (by norm_num : (-1 / 3 : ℝ) < 0)).isBigO
    refine (h1.add h2).congr' ?_ EventuallyEq.rfl
    filter_upwards [hKφ₁] with u h1u
    have htan : (2 / 3 : ℝ) * Real.tan (Real.pi * (2 / 3) / 2) = 2 / Real.sqrt 3 := by
      rw [show Real.pi * (2 / 3 : ℝ) / 2 = Real.pi / 3 by ring, two_thirds_mul_tan_pi_div_three]
    rw [h1u, show (2 / 3 : ℝ) - 1 = -1 / 3 by norm_num,
      show -(2 / 3 : ℝ) * Real.tan (Real.pi * (2 / 3) / 2) = -(2 / Real.sqrt 3) by linarith [htan]]
    ring
  have hRK_o : (fun u : ℝ ↦ R u * (A * periodicDtN φ₁ u)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (μ - 1 / 3) :=
    (hR_o.mul_isBigO hAK_bigO).congr' EventuallyEq.rfl
      ((rpow_add_eq_even_mul' (p := μ) (q := -1 / 3)).mono fun _ h ↦ by
        rw [h, show μ + -1 / 3 = μ - 1 / 3 by ring])
  have hB_tail_symm := symmAvg'_isLittleO_of_even (hB_rem_o.add hRK_o) (fun u ↦ by rw [abs_neg])
  refine (hRem1_o.add hB_tail_symm).congr' ?_ EventuallyEq.rfl
  filter_upwards [hW_eq, hW_eq.comp_tendsto tendsto_neg_nhdsNE_zero',
    hKφ₁, hKφ₁.comp_tendsto tendsto_neg_nhdsNE_zero', self_mem_nhdsWithin]
    with u hWu hWun hKu hKun (hu0 : u ≠ 0)
  dsimp only [symmAvg', Function.comp_apply] at hWun hKun ⊢
  have htan : -(2 / 3 : ℝ) * Real.tan (Real.pi * (2 / 3) / 2) = -(2 / Real.sqrt 3) := by
    rw [show Real.pi * (2 / 3 : ℝ) / 2 = Real.pi / 3 by ring]
    linarith [two_thirds_mul_tan_pi_div_three]
  have hp1 : |u| ^ (2 / 3 : ℝ) * |u| ^ (-1 / 3 : ℝ) = |u| ^ (1 / 3 : ℝ) := by
    rw [← Real.rpow_add (abs_pos.mpr hu0), show (2 / 3 : ℝ) + (-1 / 3) = 1 / 3 by norm_num]
  have hp2 : |u| ^ μ * |u| ^ (-1 / 3 : ℝ) = |u| ^ (μ - 1 / 3) := by
    rw [← Real.rpow_add (abs_pos.mpr hu0), show μ + (-1 / 3 : ℝ) = μ - 1 / 3 by ring]
  rw [hWu, hWun, hKu, hKun, abs_neg, show (2 / 3 : ℝ) - 1 = -1 / 3 by norm_num, htan]
  calc (1 / 2 * (-(2 / 3) * A ^ 2 * |u| ^ (2 / 3 : ℝ) * periodicOddPowerRem (2 / 3) u +
        -(2 / 3) * A ^ 2 * |u| ^ (2 / 3 : ℝ) * periodicOddPowerRem (2 / 3) (-u)) -
        c₁ * |u| ^ (2 / 3 : ℝ)) +
      (1 / 2 * (B * |u| ^ μ * (-(2 / 3) * A * periodicOddPowerRem (2 / 3) u) +
        R u * (A * (-(2 / Real.sqrt 3) * |u| ^ (-1 / 3 : ℝ) -
          2 / 3 * periodicOddPowerRem (2 / 3) u)) +
        (B * |u| ^ μ * (-(2 / 3) * A * periodicOddPowerRem (2 / 3) (-u)) +
        R (-u) * (A * (-(2 / Real.sqrt 3) * |u| ^ (-1 / 3 : ℝ) -
          2 / 3 * periodicOddPowerRem (2 / 3) (-u))))))
      = (1 / 2) * ((A * |u| ^ (2 / 3 : ℝ) + B * |u| ^ μ + R u) *
          (A * (-(2 / Real.sqrt 3) * |u| ^ (-1 / 3 : ℝ) - 2 / 3 * periodicOddPowerRem (2 / 3) u)) +
          (A * |u| ^ (2 / 3 : ℝ) + B * |u| ^ μ + R (-u)) *
          (A * (-(2 / Real.sqrt 3) * |u| ^ (-1 / 3 : ℝ) -
            2 / 3 * periodicOddPowerRem (2 / 3) (-u)))) -
        (-(2 / Real.sqrt 3) * A ^ 2 * (|u| ^ (2 / 3 : ℝ) * |u| ^ (-1 / 3 : ℝ)) +
          c₁ * |u| ^ (2 / 3 : ℝ) - A * B * (2 / Real.sqrt 3) * (|u| ^ μ * |u| ^ (-1 / 3 : ℝ))) := by
        ring
    _ = _ := by rw [hp1, hp2]

private lemma theorem_2_W_Kphi2_symm {W R : ℝ → ℝ} {A B μ : ℝ} (hμ : μ ∈ Ioo (2 / 3 : ℝ) 2)
    (hμ1 : μ ≠ 1)
    (hW_eq : W =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ A * |u| ^ (2 / 3 : ℝ) + B * |u| ^ μ + R u)
    (hR_o : R =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ μ) :
    let φ₂ := periodicSymmExt fun y : ℝ ↦ |y| ^ μ
    let c₂ := -(A * B * μ * periodicOddPowerRem μ 0)
    (fun u : ℝ ↦
      symmAvg' (fun x ↦ W x * (B * periodicDtN φ₂ x)) u -
        (c₂ * |u| ^ (2 / 3 : ℝ) - A * B * (μ * Real.tan (Real.pi * μ / 2)) * |u| ^ (μ - 1 / 3)))
      =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
  intro φ₂ c₂
  have hμ3 : μ ∈ Ioo (0 : ℝ) 3 := ⟨by linarith [hμ.1], by linarith [hμ.2]⟩
  have hKφ₂ := eventually_periodicDtN_periodicSymmExt_abs_rpow hμ3 hμ1
  have hRem2_o : (fun u : ℝ ↦
      symmAvg' (fun x ↦ -(A * B * μ) * |x| ^ (2 / 3 : ℝ) * periodicOddPowerRem μ x) u -
        c₂ * |u| ^ (2 / 3 : ℝ)) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
    have hs := symmAvg'_smooth_mul_rpow_isLittleO (contDiffOn_periodicOddPowerRem hμ3 hμ1)
      (-(A * B * μ)) (2 / 3) (μ - 1 / 3) (by linarith [hμ.2])
    exact hs.congr' (Eventually.of_forall fun _ ↦ by dsimp only [c₂]; ring) EventuallyEq.rfl
  have hBR_bigO : (fun u : ℝ ↦ B * |u| ^ μ + R u) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ μ :=
    (isBigO_const_mul_self B _ _).add hR_o.isBigO
  have htail_o : (fun u : ℝ ↦ (B * |u| ^ μ + R u) * (B * periodicDtN φ₂ u)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
    rcases lt_or_gt_of_ne hμ1 with hlt | hgt
    · have hK2_bigO : (fun u : ℝ ↦ B * periodicDtN φ₂ u) =O[𝓝[≠] 0]
          fun u : ℝ ↦ |u| ^ (μ - 1) := by
        have h1 : (fun u : ℝ ↦ -(B * μ * Real.tan (Real.pi * μ / 2)) * |u| ^ (μ - 1))
            =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1) := isBigO_const_mul_self _ _ _
        have h2 : (fun u : ℝ ↦ -(B * μ) * periodicOddPowerRem μ u) =O[𝓝[≠] 0]
            fun u : ℝ ↦ |u| ^ (μ - 1) :=
          ((isBigO_one_of_contDiffOn_Ioo' (contDiffOn_periodicOddPowerRem hμ3 hμ1)).const_mul_left
            _).trans (isLittleO_one_abs_rpow_of_neg (by linarith)).isBigO
        refine (h1.add h2).congr' ?_ EventuallyEq.rfl
        filter_upwards [hKφ₂] with u hu
        rw [hu]; ring
      have hm := hBR_bigO.mul hK2_bigO
      have hm' := hm.congr' EventuallyEq.rfl (rpow_add_eq_even_mul' (p := μ) (q := μ - 1))
      exact hm'.trans_isLittleO (isLittleO_abs_rpow_of_lt (by linarith [hμ.1]))
    · have hK2_bigO : (fun u : ℝ ↦ B * periodicDtN φ₂ u) =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
        have h1 : (fun u : ℝ ↦ -(B * μ * Real.tan (Real.pi * μ / 2)) * |u| ^ (μ - 1))
            =O[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) :=
          ((isLittleO_abs_rpow_one_of_pos (by linarith)).const_mul_left _).isBigO
        have h2 : (fun u : ℝ ↦ -(B * μ) * periodicOddPowerRem μ u) =O[𝓝[≠] 0]
            fun _ : ℝ ↦ (1 : ℝ) :=
          (isBigO_one_of_contDiffOn_Ioo' (contDiffOn_periodicOddPowerRem hμ3 hμ1)).const_mul_left _
        refine (h1.add h2).congr' ?_ EventuallyEq.rfl
        filter_upwards [hKφ₂] with u hu
        rw [hu]; ring
      have hm := (hBR_bigO.mul hK2_bigO).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ mul_one _)
      exact hm.trans_isLittleO (isLittleO_abs_rpow_of_lt (by linarith : μ - 1 / 3 < μ))
  have htail_symm := symmAvg'_isLittleO_of_even htail_o (fun u ↦ by rw [abs_neg])
  refine (hRem2_o.add htail_symm).congr' ?_ EventuallyEq.rfl
  filter_upwards [hW_eq, hW_eq.comp_tendsto tendsto_neg_nhdsNE_zero',
    hKφ₂, hKφ₂.comp_tendsto tendsto_neg_nhdsNE_zero', self_mem_nhdsWithin]
    with u hWu hWun hKu hKun (hu0 : u ≠ 0)
  dsimp only [symmAvg', Function.comp_apply] at hWun hKun ⊢
  rw [hWu, hWun, hKu, hKun, abs_neg]
  have hp : |u| ^ (2 / 3 : ℝ) * |u| ^ (μ - 1) = |u| ^ (μ - 1 / 3) := by
    rw [← Real.rpow_add (abs_pos.mpr hu0), show (2 / 3 : ℝ) + (μ - 1) = μ - 1 / 3 by ring]
  calc (1 / 2 * (-(A * B * μ) * |u| ^ (2 / 3 : ℝ) * periodicOddPowerRem μ u +
        -(A * B * μ) * |u| ^ (2 / 3 : ℝ) * periodicOddPowerRem μ (-u)) -
        c₂ * |u| ^ (2 / 3 : ℝ)) +
      (1 / 2 * ((B * |u| ^ μ + R u) * (B * (-μ * Real.tan (Real.pi * μ / 2) * |u| ^ (μ - 1) -
          μ * periodicOddPowerRem μ u)) +
        (B * |u| ^ μ + R (-u)) * (B * (-μ * Real.tan (Real.pi * μ / 2) * |u| ^ (μ - 1) -
          μ * periodicOddPowerRem μ (-u)))))
      = (1 / 2) * ((A * |u| ^ (2 / 3 : ℝ) + B * |u| ^ μ + R u) *
          (B * (-μ * Real.tan (Real.pi * μ / 2) * |u| ^ (μ - 1) - μ * periodicOddPowerRem μ u)) +
          (A * |u| ^ (2 / 3 : ℝ) + B * |u| ^ μ + R (-u)) *
          (B * (-μ * Real.tan (Real.pi * μ / 2) * |u| ^ (μ - 1) -
            μ * periodicOddPowerRem μ (-u)))) -
        (c₂ * |u| ^ (2 / 3 : ℝ) -
          A * B * (μ * Real.tan (Real.pi * μ / 2)) * (|u| ^ (2 / 3 : ℝ) * |u| ^ (μ - 1))) := by
        ring
    _ = _ := by rw [hp]

end SubleadingSetup

/-! ### 2. Proof of Theorem 2, Remark 2, and Non-Degeneracy Sharpness -/

section TheoremTwo

private lemma theorem_2_W_isBigO {W R : ℝ → ℝ} {A B μ : ℝ} (hμ : 2 / 3 < μ)
    (hW_eq : W =ᶠ[𝓝[≠] 0] fun u : ℝ ↦ A * |u| ^ (2 / 3 : ℝ) + B * |u| ^ μ + R u)
    (hR_o : R =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ μ) :
    W =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) := by
  have h1 : (fun u : ℝ ↦ A * |u| ^ (2 / 3 : ℝ)) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) :=
    isBigO_const_mul_self _ _ _
  have h2 : (fun u : ℝ ↦ B * |u| ^ μ) =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) :=
    ((isLittleO_abs_rpow_of_lt hμ).const_mul_left B).isBigO
  have h3 : R =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) :=
    (hR_o.trans (isLittleO_abs_rpow_of_lt hμ)).isBigO
  exact ((h1.add h2).add h3).congr' hW_eq.symm EventuallyEq.rfl

private lemma theorem_2_case_lt_one {η R : ℝ → ℝ} {c A B μ : ℝ}
    (hμ : μ ∈ Ioo (2 / 3 : ℝ) 1) (hA : 0 < A) (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ μ - R u)
      (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R μ)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) : B = 0 := by
  have hμ_mem : μ ∈ Ioo (2 / 3 : ℝ) 2 := ⟨hμ.1, by linarith [hμ.2]⟩
  let φ₁ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)
  let φ₂ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ μ
  let W : ℝ → ℝ := fun x : ℝ ↦ A * φ₁ x + (B * φ₂ x + R x)
  let Q : ℝ → ℝ := fun x : ℝ ↦ 2 * A * (φ₁ x * R x) + (B * φ₂ x + R x) ^ 2
  obtain ⟨hQ_rem, hfp_symm, hKW_eq, hKW2_eq, hW_eq⟩ :=
    theorem_2_fixedPoint_and_Q hμ_mem hη_per hη_eq hR hsol
  obtain ⟨_, _, _, _, _, _, _, hcon_R⟩ := (isConormalPeriodicRem_iff R μ).mp hR
  obtain ⟨_, _, _, hR_o, _, _⟩ := (hasConormalOrder_def R μ).mp hcon_R
  obtain ⟨_, _, _, hKR_o⟩ :=
    hasPeriodicDtN_and_isLittleO_of_rem_lt_one ⟨by linarith [hμ.1], hμ.2⟩ hR
  have hKW2_symm := theorem_2_KW2_symm hμ_mem hQ_rem hKW2_eq
  have hW_Kphi1 := theorem_2_W_Kphi1_symm hμ_mem hW_eq hR_o
  have hW_Kphi2 := theorem_2_W_Kphi2_symm hμ_mem hμ.2.ne hW_eq hR_o
  have hW_bigO : W =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) :=
    theorem_2_W_isBigO hμ.1 hW_eq hR_o
  have hW_KR_symm : (fun u : ℝ ↦ symmAvg' (fun x ↦ W x * periodicDtN R x) u) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
    have h1 := (hW_bigO.mul_isLittleO hKR_o).congr' EventuallyEq.rfl
      ((rpow_add_eq_even_mul' (p := 2 / 3) (q := μ - 1)).mono fun _ h ↦ by
        rw [h, show (2 / 3 : ℝ) + (μ - 1) = μ - 1 / 3 by ring])
    exact symmAvg'_isLittleO_of_even h1 (fun u ↦ by rw [abs_neg])
  have hW_symm_o : symmAvg' W =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) :=
    symmAvg'_isLittleO_of_even
      (hW_bigO.trans_isLittleO (isLittleO_abs_rpow_of_lt (by linarith [hμ.2])))
      (fun u ↦ by rw [abs_neg])
  set C_W2 := -((2 / 3 : ℝ) * A ^ 2 * periodicOddPowerRem (4 / 3) 0) -
    A * B * (μ + 2 / 3) * periodicOddPowerRem (μ + 2 / 3) 0 + (1 / 2) * periodicDtN Q 0
  set c₁ := -((2 / 3 : ℝ) * A ^ 2 * periodicOddPowerRem (2 / 3) 0)
  set c₂ := -(A * B * μ * periodicOddPowerRem μ 0)
  have hc12 : (fun u : ℝ ↦ (c₁ + c₂) * |u| ^ (2 / 3 : ℝ)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (μ - 1 / 3) :=
    (isLittleO_abs_rpow_of_lt (by linarith [hμ.2])).const_mul_left (c₁ + c₂)
  set C₀ : ℝ := c ^ 2 / 2 + C_W2
  set coeff : ℝ := -(A * B * grantFn μ)
  set rem : ℝ → ℝ := fun u ↦
    (symmAvg' (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) u -
      (C_W2 + (2 / Real.sqrt 3) * A ^ 2 * |u| ^ (1 / 3 : ℝ) -
        A * B * ((μ + 2 / 3) * Real.tan (Real.pi * μ / 2 + Real.pi / 3)) * |u| ^ (μ - 1 / 3))) +
    (symmAvg' (fun x ↦ W x * (A * periodicDtN φ₁ x)) u -
      (-(2 / Real.sqrt 3) * A ^ 2 * |u| ^ (1 / 3 : ℝ) + c₁ * |u| ^ (2 / 3 : ℝ) -
        A * B * (2 / Real.sqrt 3) * |u| ^ (μ - 1 / 3))) +
    (symmAvg' (fun x ↦ W x * (B * periodicDtN φ₂ x)) u -
      (c₂ * |u| ^ (2 / 3 : ℝ) - A * B * (μ * Real.tan (Real.pi * μ / 2)) * |u| ^ (μ - 1 / 3))) +
    symmAvg' (fun x ↦ W x * periodicDtN R x) u - symmAvg' W u + (c₁ + c₂) * |u| ^ (2 / 3 : ℝ)
  have hrem : rem =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) :=
    ((((hKW2_symm.add hW_Kphi1).add hW_Kphi2).add hW_KR_symm).sub hW_symm_o).add hc12
  have heq_zero : (fun u : ℝ ↦ C₀ + (coeff * |u| ^ (μ - 1 / 3) + rem u)) =ᶠ[𝓝[≠] 0] 0 :=
    symmAvg'_fixedPoint_decomp hfp_symm hKW_eq fun u ↦ by
      have hid := subleading_singular_coeff_identity A B μ
      dsimp only [C₀, coeff, rem]; rw [← hid]; ring
  have hC0 : C₀ = 0 := by
    have htail : (fun u : ℝ ↦ coeff * |u| ^ (μ - 1 / 3) + rem u) =o[𝓝[≠] 0]
        fun _ : ℝ ↦ (1 : ℝ) :=
      ((isLittleO_abs_rpow_one_of_pos (by linarith [hμ.1])).const_mul_left coeff).add
        (hrem.trans (isLittleO_abs_rpow_one_of_pos (by linarith [hμ.1])))
    exact eq_zero_of_const_add_isLittleO heq_zero htail
  have heq_zero' : (fun u : ℝ ↦ coeff * |u| ^ (μ - 1 / 3) + rem u) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [heq_zero] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢; linarith [hC0]
  have hcoeff0 : coeff = 0 := eq_zero_of_mul_abs_rpow_add_isLittleO heq_zero' hrem
  dsimp only [coeff] at hcoeff0
  rw [neg_eq_zero, mul_eq_zero, mul_eq_zero] at hcoeff0
  rcases hcoeff0 with (hA0 | rfl) | hg0
  · exact absurd hA0 hA.ne'
  · rfl
  · exact absurd hg0 (grantFn_pos_of_mem_Ioo_two_thirds_one hμ).ne'

private lemma theorem_2_case_one {η R : ℝ → ℝ} {c A B : ℝ}
    (hA : 0 < A) (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ (1 : ℝ) - R u)
      (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R 1)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) : B = 0 := by
  have hμ_mem : (1 : ℝ) ∈ Ioo (2 / 3 : ℝ) 2 := ⟨by norm_num, by norm_num⟩
  let φ₁ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)
  let φ₂ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (1 : ℝ)
  let W : ℝ → ℝ := fun x : ℝ ↦ A * φ₁ x + (B * φ₂ x + R x)
  let Q : ℝ → ℝ := fun x : ℝ ↦ 2 * A * (φ₁ x * R x) + (B * φ₂ x + R x) ^ 2
  obtain ⟨hQ_rem, hfp_symm, hKW_eq, hKW2_eq, hW_eq⟩ :=
    theorem_2_fixedPoint_and_Q hμ_mem hη_per hη_eq hR hsol
  obtain ⟨_, _, _, _, _, _, _, hcon_R⟩ := (isConormalPeriodicRem_iff R 1).mp hR
  obtain ⟨_, _, _, hR_o, _, _⟩ := (hasConormalOrder_def R 1).mp hcon_R
  obtain ⟨_, _, _, hKR_o⟩ := hasPeriodicDtN_and_isLittleO_log_of_rem_one hR
  have hlog23 : (fun u : ℝ ↦ |u| ^ ((1 : ℝ) - 1 / 3)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) * Real.log |u| :=
    (isLittleO_abs_rpow_self_mul_log (2 / 3)).congr'
      (Eventually.of_forall fun u ↦ by rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num])
      EventuallyEq.rfl
  have hKW2_symm := (theorem_2_KW2_symm hμ_mem hQ_rem hKW2_eq).trans hlog23
  have hW_Kphi1 := (theorem_2_W_Kphi1_symm hμ_mem hW_eq hR_o).trans hlog23
  have hφ₂_abs : φ₂ = periodicSymmExt abs := by
    dsimp only [φ₂]; congr 1; funext y; simp
  have hKφ₂ := hφ₂_abs ▸ eventually_periodicDtN_periodicSymmExt_abs
  have hW_bigO : W =O[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) :=
    theorem_2_W_isBigO (by norm_num) hW_eq hR_o
  have hW_Kphi2_symm : (fun u : ℝ ↦
      symmAvg' (fun x ↦ W x * (B * periodicDtN φ₂ x)) u -
        (2 * A * B / Real.pi) * (|u| ^ (2 / 3 : ℝ) * Real.log |u|)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) * Real.log |u| := by
    have ht1 : (fun u : ℝ ↦ -(A * B) * |u| ^ (2 / 3 : ℝ) * periodicSignRem u) =o[𝓝[≠] 0]
        fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) * Real.log |u| := by
      have hm : (fun u : ℝ ↦ -(A * B) * |u| ^ (2 / 3 : ℝ) * periodicSignRem u) =O[𝓝[≠] 0]
          fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) :=
        ((isBigO_refl (fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ)) (𝓝[≠] 0)).mul
          ((isBigO_one_of_contDiffOn_Ioo' contDiffOn_periodicSignRem).const_mul_left
            (-(A * B)))).congr'
          (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ mul_one _)
      exact hm.trans_isLittleO (isLittleO_abs_rpow_self_mul_log (2 / 3))
    have ht2 : (fun u : ℝ ↦ (B * |u| ^ (1 : ℝ) + R u) * (B * periodicDtN φ₂ u)) =o[𝓝[≠] 0]
        fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) * Real.log |u| := by
      have hBR_o : (fun u : ℝ ↦ B * |u| ^ (1 : ℝ) + R u) =o[𝓝[≠] 0]
          fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) :=
        ((isLittleO_abs_rpow_of_lt (by norm_num : (2 / 3 : ℝ) < 1)).const_mul_left B).add
          (hR_o.trans (isLittleO_abs_rpow_of_lt (by norm_num : (2 / 3 : ℝ) < 1)))
      have hK2_bigO : (fun u : ℝ ↦ B * periodicDtN φ₂ u) =O[𝓝[≠] 0]
          fun u : ℝ ↦ Real.log |u| := by
        have h1 : (fun u : ℝ ↦ (2 * B / Real.pi) * Real.log |u|) =O[𝓝[≠] 0]
            fun u : ℝ ↦ Real.log |u| := isBigO_const_mul_self _ _ _
        have h2 : (fun u : ℝ ↦ -B * periodicSignRem u) =O[𝓝[≠] 0] fun u : ℝ ↦ Real.log |u| :=
          ((isBigO_one_of_contDiffOn_Ioo' contDiffOn_periodicSignRem).const_mul_left (-B)).trans
            isLittleO_one_log_abs.isBigO
        refine (h1.add h2).congr' ?_ EventuallyEq.rfl
        filter_upwards [hKφ₂] with u hu
        rw [hu]; ring
      exact hBR_o.mul_isBigO hK2_bigO
    have hs := symmAvg'_isLittleO_of_even (ht1.add ht2) (fun u ↦ by rw [abs_neg])
    refine hs.congr' ?_ EventuallyEq.rfl
    filter_upwards [hW_eq, hW_eq.comp_tendsto tendsto_neg_nhdsNE_zero',
      hKφ₂, hKφ₂.comp_tendsto tendsto_neg_nhdsNE_zero'] with u hWu hWun hKu hKun
    dsimp only [W, φ₂, symmAvg', Function.comp_apply] at hWun hKun ⊢
    rw [hWu, hWun, hKu, hKun, abs_neg]
    ring
  have hW_KR_symm : (fun u : ℝ ↦ symmAvg' (fun x ↦ W x * periodicDtN R x) u) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) * Real.log |u| :=
    symmAvg'_isLittleO_of_even (hW_bigO.mul_isLittleO hKR_o) (fun u ↦ by rw [abs_neg])
  have hW_symm_o : symmAvg' W =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) * Real.log |u| :=
    symmAvg'_isLittleO_of_even (hW_bigO.trans_isLittleO (isLittleO_abs_rpow_self_mul_log (2 / 3)))
      (fun u ↦ by rw [abs_neg])
  set C_W2 := -((2 / 3 : ℝ) * A ^ 2 * periodicOddPowerRem (4 / 3) 0) -
    A * B * ((1 : ℝ) + 2 / 3) * periodicOddPowerRem ((1 : ℝ) + 2 / 3) 0 +
    (1 / 2) * periodicDtN Q 0
  set c₁ := -((2 / 3 : ℝ) * A ^ 2 * periodicOddPowerRem (2 / 3) 0)
  set extr_o : ℝ → ℝ := fun u ↦
    c₁ * |u| ^ (2 / 3 : ℝ) -
      A * B * ((1 + 2 / 3) * Real.tan (Real.pi * 1 / 2 + Real.pi / 3) + 2 / Real.sqrt 3) *
        |u| ^ (2 / 3 : ℝ)
  have hextr_o : extr_o =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) * Real.log |u| :=
    ((isLittleO_abs_rpow_self_mul_log (2 / 3)).const_mul_left _).sub
      ((isLittleO_abs_rpow_self_mul_log (2 / 3)).const_mul_left _)
  set C₀ : ℝ := c ^ 2 / 2 + C_W2
  set rem : ℝ → ℝ := fun u ↦
    (symmAvg' (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) u -
      (C_W2 + (2 / Real.sqrt 3) * A ^ 2 * |u| ^ (1 / 3 : ℝ) -
        A * B * (((1 : ℝ) + 2 / 3) * Real.tan (Real.pi * 1 / 2 + Real.pi / 3)) *
          |u| ^ ((1 : ℝ) - 1 / 3))) +
    (symmAvg' (fun x ↦ W x * (A * periodicDtN φ₁ x)) u -
      (-(2 / Real.sqrt 3) * A ^ 2 * |u| ^ (1 / 3 : ℝ) + c₁ * |u| ^ (2 / 3 : ℝ) -
        A * B * (2 / Real.sqrt 3) * |u| ^ ((1 : ℝ) - 1 / 3))) +
    (symmAvg' (fun x ↦ W x * (B * periodicDtN φ₂ x)) u -
      (2 * A * B / Real.pi) * (|u| ^ (2 / 3 : ℝ) * Real.log |u|)) +
    symmAvg' (fun x ↦ W x * periodicDtN R x) u - symmAvg' W u + extr_o u
  have hrem : rem =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) * Real.log |u| :=
    ((((hKW2_symm.add hW_Kphi1).add hW_Kphi2_symm).add hW_KR_symm).sub hW_symm_o).add hextr_o
  have heq_zero : (fun u : ℝ ↦ C₀ + ((2 * A * B / Real.pi) * (|u| ^ (2 / 3 : ℝ) * Real.log |u|) +
      rem u)) =ᶠ[𝓝[≠] 0] 0 :=
    symmAvg'_fixedPoint_decomp hfp_symm hKW_eq fun u ↦ by
      dsimp only [C₀, rem, extr_o]; rw [show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]; ring
  have hC0 : C₀ = 0 := by
    have hulo := isLittleO_abs_rpow_mul_log_one_of_pos (by norm_num : (0 : ℝ) < 2 / 3)
    exact eq_zero_of_const_add_isLittleO heq_zero ((hulo.const_mul_left _).add (hrem.trans hulo))
  have heq_zero' : (fun u : ℝ ↦ (2 * A * B / Real.pi) * (|u| ^ (2 / 3 : ℝ) * Real.log |u|) +
      rem u) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [heq_zero] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢; linarith [hC0]
  have hcoeff0 := eq_zero_of_mul_abs_rpow_mul_log_add_isLittleO heq_zero' hrem
  rw [div_eq_zero_iff, mul_eq_zero, mul_eq_zero] at hcoeff0
  rcases hcoeff0 with ((h2 | hA0) | hB0) | hpi
  · norm_num at h2
  · exact absurd hA0 hA.ne'
  · exact hB0
  · exact absurd hpi Real.pi_ne_zero

private lemma theorem_2_case_gt_one {η R : ℝ → ℝ} {c A B μ : ℝ}
    (hμ : μ ∈ Ioo (1 : ℝ) 2) (hA : 0 < A) (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ μ - R u)
      (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R μ)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) : B * grantFn μ = 0 := by
  have hμ_mem : μ ∈ Ioo (2 / 3 : ℝ) 2 := ⟨by linarith [hμ.1], hμ.2⟩
  let φ₁ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)
  let φ₂ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ μ
  let W : ℝ → ℝ := fun x : ℝ ↦ A * φ₁ x + (B * φ₂ x + R x)
  let Q : ℝ → ℝ := fun x : ℝ ↦ 2 * A * (φ₁ x * R x) + (B * φ₂ x + R x) ^ 2
  obtain ⟨hQ_rem, hfp_symm, hKW_eq, hKW2_eq, hW_eq⟩ :=
    theorem_2_fixedPoint_and_Q hμ_mem hη_per hη_eq hR hsol
  obtain ⟨_, _, _, _, _, _, _, hcon_R⟩ := (isConormalPeriodicRem_iff R μ).mp hR
  obtain ⟨_, _, _, hR_o, _, _⟩ := (hasConormalOrder_def R μ).mp hcon_R
  obtain ⟨_, _, hKR_symm⟩ :=
    hasPeriodicDtN_and_symm_isLittleO_of_rem_Ioo ⟨hμ.1, by linarith [hμ.2]⟩ hR
  have hKR_bigO := periodicDtN_isBigO_one_of_isConormalPeriodicRem hμ.1 hR
  have hKW2_symm := theorem_2_KW2_symm hμ_mem hQ_rem hKW2_eq
  have hW_Kphi1 := theorem_2_W_Kphi1_symm hμ_mem hW_eq hR_o
  have hW_Kphi2 := theorem_2_W_Kphi2_symm hμ_mem hμ.1.ne' hW_eq hR_o
  have hW_KR_symm : (fun u : ℝ ↦
      symmAvg' (fun x ↦ W x * periodicDtN R x) u - A * periodicDtN R 0 * |u| ^ (2 / 3 : ℝ))
      =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
    have h1 : (fun u : ℝ ↦
        A * |u| ^ (2 / 3 : ℝ) * (symmAvg' (periodicDtN R) u - periodicDtN R 0)) =o[𝓝[≠] 0]
        fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
      have hm := ((isBigO_refl (fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ)) (𝓝[≠] 0)).mul_isLittleO
        hKR_symm).const_mul_left A
      refine hm.congr' (Eventually.of_forall fun _ ↦ by dsimp [symmAvg']; ring) ?_
      exact (rpow_add_eq_even_mul' (p := 2 / 3) (q := μ - 1)).mono fun _ h ↦ by
        rw [h, show (2 / 3 : ℝ) + (μ - 1) = μ - 1 / 3 by ring]
    have h2 : (fun u : ℝ ↦ (B * |u| ^ μ + R u) * periodicDtN R u) =o[𝓝[≠] 0]
        fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
      have hBR_o : (fun u : ℝ ↦ B * |u| ^ μ + R u) =o[𝓝[≠] 0]
          fun u : ℝ ↦ |u| ^ (μ - 1 / 3) :=
        ((isLittleO_abs_rpow_of_lt (by linarith : μ - 1 / 3 < μ)).const_mul_left B).add
          (hR_o.trans (isLittleO_abs_rpow_of_lt (by linarith : μ - 1 / 3 < μ)))
      exact (hBR_o.mul_isBigO hKR_bigO).congr' EventuallyEq.rfl
        (Eventually.of_forall fun _ ↦ mul_one _)
    have h2_symm := symmAvg'_isLittleO_of_even h2 (fun u ↦ by rw [abs_neg])
    refine (h1.add h2_symm).congr' ?_ EventuallyEq.rfl
    filter_upwards [hW_eq, hW_eq.comp_tendsto tendsto_neg_nhdsNE_zero'] with u hWu hWun
    dsimp only [W, symmAvg', Function.comp_apply] at hWun ⊢
    rw [hWu, hWun, abs_neg]
    ring
  have hW_tail_o : (fun u : ℝ ↦ symmAvg' W u - A * |u| ^ (2 / 3 : ℝ)) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (μ - 1 / 3) := by
    have h0 : (fun u : ℝ ↦ B * |u| ^ μ + R u) =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) :=
      ((isLittleO_abs_rpow_of_lt (by linarith : μ - 1 / 3 < μ)).const_mul_left B).add
        (hR_o.trans (isLittleO_abs_rpow_of_lt (by linarith : μ - 1 / 3 < μ)))
    have hs := symmAvg'_isLittleO_of_even h0 (fun u ↦ by rw [abs_neg])
    refine hs.congr' ?_ EventuallyEq.rfl
    filter_upwards [hW_eq, hW_eq.comp_tendsto tendsto_neg_nhdsNE_zero'] with u hWu hWun
    dsimp only [W, symmAvg', Function.comp_apply] at hWun ⊢
    rw [hWu, hWun, abs_neg]
    ring
  set C_W2 := -((2 / 3 : ℝ) * A ^ 2 * periodicOddPowerRem (4 / 3) 0) -
    A * B * (μ + 2 / 3) * periodicOddPowerRem (μ + 2 / 3) 0 + (1 / 2) * periodicDtN Q 0
  set c₁ := -((2 / 3 : ℝ) * A ^ 2 * periodicOddPowerRem (2 / 3) 0)
  set c₂ := -(A * B * μ * periodicOddPowerRem μ 0)
  set C₀ : ℝ := c ^ 2 / 2 + C_W2
  set C₁ : ℝ := c₁ + c₂ + A * periodicDtN R 0 - A
  set coeff : ℝ := -(A * B * grantFn μ)
  set rem : ℝ → ℝ := fun u ↦
    (symmAvg' (fun x ↦ (1 / 2) * periodicDtN (fun y ↦ W y ^ 2) x) u -
      (C_W2 + (2 / Real.sqrt 3) * A ^ 2 * |u| ^ (1 / 3 : ℝ) -
        A * B * ((μ + 2 / 3) * Real.tan (Real.pi * μ / 2 + Real.pi / 3)) * |u| ^ (μ - 1 / 3))) +
    (symmAvg' (fun x ↦ W x * (A * periodicDtN φ₁ x)) u -
      (-(2 / Real.sqrt 3) * A ^ 2 * |u| ^ (1 / 3 : ℝ) + c₁ * |u| ^ (2 / 3 : ℝ) -
        A * B * (2 / Real.sqrt 3) * |u| ^ (μ - 1 / 3))) +
    (symmAvg' (fun x ↦ W x * (B * periodicDtN φ₂ x)) u -
      (c₂ * |u| ^ (2 / 3 : ℝ) - A * B * (μ * Real.tan (Real.pi * μ / 2)) * |u| ^ (μ - 1 / 3))) +
    (symmAvg' (fun x ↦ W x * periodicDtN R x) u - A * periodicDtN R 0 * |u| ^ (2 / 3 : ℝ)) -
    (symmAvg' W u - A * |u| ^ (2 / 3 : ℝ))
  have hrem : rem =o[𝓝[≠] 0] fun u : ℝ ↦ |u| ^ (μ - 1 / 3) :=
    ((((hKW2_symm.add hW_Kphi1).add hW_Kphi2).add hW_KR_symm).sub hW_tail_o)
  have heq_zero : (fun u : ℝ ↦ C₀ + (C₁ * |u| ^ (2 / 3 : ℝ) + (coeff * |u| ^ (μ - 1 / 3) +
      rem u))) =ᶠ[𝓝[≠] 0] 0 :=
    symmAvg'_fixedPoint_decomp hfp_symm hKW_eq fun u ↦ by
      have hid := subleading_singular_coeff_identity A B μ
      dsimp only [C₀, C₁, coeff, rem]; rw [← hid]; ring
  have htail0 : (fun u : ℝ ↦ C₁ * |u| ^ (2 / 3 : ℝ) + (coeff * |u| ^ (μ - 1 / 3) + rem u))
      =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) := by
    have h23 : (fun u : ℝ ↦ C₁ * |u| ^ (2 / 3 : ℝ)) =o[𝓝[≠] 0] fun _ : ℝ ↦ (1 : ℝ) :=
      (isLittleO_abs_rpow_one_of_pos (by norm_num)).const_mul_left C₁
    have hmu : (fun u : ℝ ↦ coeff * |u| ^ (μ - 1 / 3) + rem u) =o[𝓝[≠] 0]
        fun _ : ℝ ↦ (1 : ℝ) :=
      ((isLittleO_abs_rpow_one_of_pos (by linarith [hμ.1])).const_mul_left coeff).add
        (hrem.trans (isLittleO_abs_rpow_one_of_pos (by linarith [hμ.1])))
    exact h23.add hmu
  have hC0 : C₀ = 0 := eq_zero_of_const_add_isLittleO heq_zero htail0
  have heq_zero1 : (fun u : ℝ ↦ C₁ * |u| ^ (2 / 3 : ℝ) + (coeff * |u| ^ (μ - 1 / 3) + rem u))
      =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [heq_zero] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢; linarith [hC0]
  have htail1 : (fun u : ℝ ↦ coeff * |u| ^ (μ - 1 / 3) + rem u) =o[𝓝[≠] 0]
      fun u : ℝ ↦ |u| ^ (2 / 3 : ℝ) :=
    ((isLittleO_abs_rpow_of_lt (by linarith [hμ.1])).const_mul_left coeff).add
      (hrem.trans (isLittleO_abs_rpow_of_lt (by linarith [hμ.1])))
  have hC1 : C₁ = 0 := eq_zero_of_mul_abs_rpow_add_isLittleO heq_zero1 htail1
  have heq_zero2 : (fun u : ℝ ↦ coeff * |u| ^ (μ - 1 / 3) + rem u) =ᶠ[𝓝[≠] 0] 0 := by
    filter_upwards [heq_zero1] with u hu
    dsimp only [Pi.zero_apply] at hu ⊢
    rwa [hC1, zero_mul, zero_add] at hu
  have hcoeff0 : coeff = 0 := eq_zero_of_mul_abs_rpow_add_isLittleO heq_zero2 hrem
  dsimp only [coeff] at hcoeff0
  rw [neg_eq_zero, mul_eq_zero, mul_eq_zero] at hcoeff0
  rcases hcoeff0 with (hA0 | rfl) | hg0
  · exact absurd hA0 hA.ne'
  · exact zero_mul _
  · simp [hg0]

/-- Theorem 2, unrestricted form for arbitrary $B \in \mathbb{R}$:
if a $2\pi$-periodic solution `η` of Babenko's deep-water equation satisfies
$\eta(u) = \frac{c^2}{2} - A |u|^{2/3} - B |u|^\mu - R(u)$ on $(-\pi, \pi)$ with $\mu \in (2/3, 2)$,
$A > 0$, $B \in \mathbb{R}$, and `IsConormalPeriodicRem R μ`, then $\mu = 1$ forces $B = 0$,
$\mu \neq 1$ forces $B \cdot \mathrm{grantFn}(\mu) = 0$, and either $B = 0$ or $\mu$ is the unique
second root `grantSecondRoot` in $(17 / 12, 3 / 2)$ of Grant's transcendental equation. -/
theorem theorem_2_subleading_coeff_vanishing {η R : ℝ → ℝ} {c A B μ : ℝ}
    (hμ : μ ∈ Ioo (2 / 3 : ℝ) 2) (hA : 0 < A)
    (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ μ - R u)
      (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R μ)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) :
    (μ = 1 → B = 0) ∧
    (μ ≠ 1 → B * grantFn μ = 0) ∧
    (B = 0 ∨ (μ ≠ 1 ∧ μ = grantSecondRoot ∧ 17 / 12 < μ ∧ μ < 3 / 2)) := by
  rcases lt_trichotomy μ 1 with hlt | rfl | hgt
  · have hB0 := theorem_2_case_lt_one ⟨hμ.1, hlt⟩ hA hη_per hη_eq hR hsol
    refine ⟨fun h1 ↦ absurd h1 hlt.ne, fun _ ↦ by simp [hB0], Or.inl hB0⟩
  · have hη_eq' : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ (1 : ℝ) - R u)
        (Ioo (-Real.pi) Real.pi) := hη_eq
    have hB0 := theorem_2_case_one hA hη_per hη_eq' hR hsol
    refine ⟨fun _ ↦ hB0, fun hne ↦ absurd rfl hne, Or.inl hB0⟩
  · have hBg := theorem_2_case_gt_one ⟨hgt, hμ.2⟩ hA hη_per hη_eq hR hsol
    refine ⟨fun h1 ↦ absurd h1 hgt.ne', fun _ ↦ hBg, ?_⟩
    rcases eq_or_ne B 0 with rfl | hB
    · exact Or.inl rfl
    · have hg0 : grantFn μ = 0 := (mul_eq_zero.mp hBg).resolve_left hB
      have hroot : μ = grantSecondRoot := grantSecondRoot_unique ⟨hgt, hμ.2⟩ hg0
      subst hroot
      exact Or.inr ⟨hgt.ne', rfl, seventeen_twelfths_lt_grantSecondRoot,
        grantSecondRoot_lt_three_halves⟩

/-- Theorem 2 under the non-degeneracy hypothesis `B ≠ 0`: any
$2\pi$-periodic deep-water Babenko solution with two-term crest expansion
$\eta(u) = \frac{c^2}{2} - A |u|^{2/3} - B |u|^\mu - R(u)$ ($\mu \in (2/3, 2)$, $A > 0$, $B \neq 0$,
`IsConormalPeriodicRem R μ`) satisfies $\mu \neq 1$, $\mathrm{grantFn}(\mu) = 0$,
$\mu = \mathrm{grantSecondRoot}$, and $17 / 12 < \mu < 3 / 2$. -/
theorem theorem_2_subleading_exponent {η R : ℝ → ℝ} {c A B μ : ℝ}
    (hμ : μ ∈ Ioo (2 / 3 : ℝ) 2) (hA : 0 < A) (hB : B ≠ 0)
    (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ μ - R u)
      (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R μ)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) :
    μ ≠ 1 ∧ grantFn μ = 0 ∧ μ = grantSecondRoot ∧ 17 / 12 < μ ∧ μ < 3 / 2 := by
  obtain ⟨_, hBg, hdisj⟩ := theorem_2_subleading_coeff_vanishing hμ hA hη_per hη_eq hR hsol
  obtain ⟨hmu1, rfl, hlo, hhi⟩ := hdisj.resolve_left hB
  exact ⟨hmu1, (mul_eq_zero.mp (hBg hmu1)).resolve_left hB, rfl, hlo, hhi⟩

/-- Remark 2: subtracting the leading singularity $-A |u|^{2/3}$ from a two-term Babenko solution
with $B \neq 0$ yields a profile $u \mapsto \eta(u) + A |u|^{2/3}$ that is of class $C^1$ on
$(-\pi, \pi)$ and at $u = 0$. -/
theorem remark_2_subleading_profile_contDiffAt_one {η R : ℝ → ℝ} {c A B μ : ℝ}
    (hμ : μ ∈ Ioo (2 / 3 : ℝ) 2) (hA : 0 < A) (hB : B ≠ 0)
    (hη_per : Function.Periodic η (2 * Real.pi))
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ μ - R u)
      (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R μ)
    (hsol : ∃ δ > 0, ∀ u ∈ Ioo (-δ) δ \ {0},
      deepWaterBabenkoResidual c periodicDtN η u = 0) :
    ContDiffOn ℝ 1 (fun u : ℝ ↦ η u + A * |u| ^ (2 / 3 : ℝ)) (Ioo (-Real.pi) Real.pi) ∧
      ContDiffAt ℝ 1 (fun u : ℝ ↦ η u + A * |u| ^ (2 / 3 : ℝ)) 0 := by
  have ⟨_, _, _, h17, _⟩ := theorem_2_subleading_exponent hμ hA hB hη_per hη_eq hR hsol
  have h1μ : 1 < μ := lt_trans (by norm_num) h17
  set α : ℝ := (1 + μ) / 2
  have h1α : 1 < α := by dsimp [α]; linarith
  have hαμ : α < μ := by dsimp [α]; linarith
  let φ₂ : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ μ
  let h : ℝ → ℝ := fun u ↦ -(B * φ₂ u + R u)
  have hφ₂_rem : IsConormalPeriodicRem φ₂ α :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow hαμ (by linarith)
  have h_rem : IsConormalPeriodicRem h α :=
    ((hφ₂_rem.smul B).add (hR.of_le hαμ.le)).neg
  rcases (isConormalPeriodicRem_iff h α).mp h_rem with
    ⟨_, hh0, _, _, _, _, _, hh_con⟩
  have hh_at0 : ContDiffAt ℝ 1 h 0 :=
    (hh_con.contDiffAt_one_of_one_lt h1α hh0).1
  let g : ℝ → ℝ := fun u ↦ c ^ 2 / 2 - B * |u| ^ μ - R u
  have hg_eq : EqOn (fun u ↦ η u + A * |u| ^ (2 / 3 : ℝ)) g (Ioo (-Real.pi) Real.pi) :=
    fun u hu ↦ by dsimp only [g]; rw [hη_eq hu]; ring
  have h0_pi : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  have hg_at0 : ContDiffAt ℝ 1 g 0 := by
    have hev : g =ᶠ[𝓝 (0 : ℝ)] fun u ↦ c ^ 2 / 2 + h u :=
      Filter.Eventually.mono (isOpen_Ioo.mem_nhds h0_pi) fun u hu ↦ by
        dsimp only [g, h, φ₂]; rw [periodicSymmExt_of_mem_Ioo hu]; ring
    exact (contDiffAt_const.add hh_at0).congr_of_eventuallyEq hev
  rcases (isConormalPeriodicRem_iff R μ).mp hR with ⟨_, _, _, hR_cd1, _, _, _, _⟩
  have hg_cd : ContDiffOn ℝ 1 g (Ioo (-Real.pi) Real.pi) := by
    intro u hu
    rcases eq_or_ne u 0 with rfl | hu0
    · exact hg_at0.contDiffWithinAt
    · have hU : IsOpen (Ioo (-Real.pi) Real.pi \ {0}) := isOpen_Ioo.sdiff isClosed_singleton
      have hR_at : ContDiffAt ℝ 1 R u :=
        (hR_cd1 u ⟨hu, hu0⟩).contDiffAt (hU.mem_nhds ⟨hu, hu0⟩)
      have hpow_at : ContDiffAt ℝ 1 (fun x : ℝ ↦ |x| ^ μ) u := by
        rcases lt_or_gt_of_ne hu0 with hlt | hgt
        · have hev : (fun x : ℝ ↦ |x| ^ μ) =ᶠ[𝓝 u] fun x : ℝ ↦ (-x) ^ μ :=
            Filter.Eventually.mono (isOpen_Iio.mem_nhds hlt) fun x (hx : x < 0) ↦ by
              dsimp only; rw [abs_of_neg hx]
          exact (((Real.contDiffAt_rpow_const_of_ne (neg_pos.mpr hlt).ne').comp u
            contDiff_neg.contDiffAt).of_le (WithTop.coe_le_coe.mpr le_top)).congr_of_eventuallyEq
            hev
        · have hev : (fun x : ℝ ↦ |x| ^ μ) =ᶠ[𝓝 u] fun x : ℝ ↦ x ^ μ :=
            Filter.Eventually.mono (isOpen_Ioi.mem_nhds hgt) fun x (hx : 0 < x) ↦ by
              dsimp only; rw [abs_of_pos hx]
          exact ((Real.contDiffAt_rpow_const_of_ne hgt.ne').of_le
            (WithTop.coe_le_coe.mpr le_top)).congr_of_eventuallyEq hev
      exact ((contDiffAt_const.sub (contDiffAt_const.mul hpow_at)).sub hR_at).contDiffWithinAt
  have hsum_cd : ContDiffOn ℝ 1 (fun u : ℝ ↦ η u + A * |u| ^ (2 / 3 : ℝ))
      (Ioo (-Real.pi) Real.pi) := hg_cd.congr hg_eq
  exact ⟨hsum_cd, hsum_cd.contDiffAt (isOpen_Ioo.mem_nhds h0_pi)⟩

/-- Sharpness of the non-degeneracy hypothesis `B ≠ 0` in Theorem 2: any solution satisfying the
expansion at `grantSecondRoot` can be re-indexed with `B' = 0`, `μ' = 4 / 3`, and shifted conormal
remainder `R'` so that all hypotheses of Theorem 2 except `B' ≠ 0` hold while
`grantFn (4 / 3) ≠ 0`. -/
theorem theorem_2_nondegeneracy_sharpness {η R : ℝ → ℝ} {c A B : ℝ}
    (hη_eq : EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ grantSecondRoot - R u)
      (Ioo (-Real.pi) Real.pi))
    (hR : IsConormalPeriodicRem R grantSecondRoot) :
    ∃ (B' μ' : ℝ) (R' : ℝ → ℝ),
      B' = 0 ∧
      μ' = 4 / 3 ∧
      μ' ∈ Ioo (2 / 3 : ℝ) 2 ∧
      EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B' * |u| ^ μ' - R' u)
        (Ioo (-Real.pi) Real.pi) ∧
      IsConormalPeriodicRem R' μ' ∧
      grantFn μ' ≠ 0 := by
  let R' : ℝ → ℝ := fun u ↦ B * periodicSymmExt (fun y : ℝ ↦ |y| ^ grantSecondRoot) u + R u
  have h43_lt : (4 / 3 : ℝ) < grantSecondRoot := four_thirds_lt_grantSecondRoot
  have hφ_rem : IsConormalPeriodicRem (periodicSymmExt fun y : ℝ ↦ |y| ^ grantSecondRoot) (4 / 3) :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow h43_lt
      (by linarith [grantSecondRoot_mem_Ioo.1])
  have hR' : IsConormalPeriodicRem R' (4 / 3) :=
    (hφ_rem.smul B).add (hR.of_le h43_lt.le)
  refine ⟨0, 4 / 3, R', rfl, rfl, ⟨by norm_num, by norm_num⟩, ?_, hR', grantFn_four_thirds_neg.ne⟩
  intro u hu
  dsimp only [R']
  rw [hη_eq hu, periodicSymmExt_of_mem_Ioo hu]
  ring

end TheoremTwo

/-! ### 3. Concrete Non-Vacuity and Residual Sanity Witnesses -/

section Witnesses

/-- Concrete non-vacuity witness showing that the two-term `2π`-periodic conormal crest-expansion
hypotheses of Theorem 2 at `μ = grantSecondRoot`, `c = 2`, `A = 1`, `B = 1 / 2` (without claiming a
global Babenko solution) are inhabited by a genuine nontrivial profile on `ℝ`. -/
theorem exists_babenko_crest_expansion_witness :
    ∃ (η R : ℝ → ℝ) (c A B μ : ℝ),
      μ = grantSecondRoot ∧
      μ ∈ Ioo (2 / 3 : ℝ) 2 ∧
      0 < A ∧
      B ≠ 0 ∧
      Function.Periodic η (2 * Real.pi) ∧
      EqOn η (fun u ↦ c ^ 2 / 2 - A * |u| ^ (2 / 3 : ℝ) - B * |u| ^ μ - R u)
        (Ioo (-Real.pi) Real.pi) ∧
      IsConormalPeriodicRem R μ ∧
      η 0 = c ^ 2 / 2 := by
  let μ := grantSecondRoot
  have hμ_mem : μ ∈ Ioo (2 / 3 : ℝ) 2 :=
    ⟨by linarith [grantSecondRoot_mem_Ioo.1], grantSecondRoot_mem_Ioo.2⟩
  let R : ℝ → ℝ := periodicSymmExt fun y : ℝ ↦ |y| ^ (2 : ℝ)
  have hR : IsConormalPeriodicRem R μ :=
    IsConormalPeriodicRem.periodicSymmExt_abs_rpow grantSecondRoot_mem_Ioo.2 (by norm_num)
  let η : ℝ → ℝ := fun u ↦ (2 : ℝ) ^ 2 / 2 -
    periodicSymmExt (fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)) u -
    (1 / 2 : ℝ) * periodicSymmExt (fun y : ℝ ↦ |y| ^ μ) u - R u
  have hper : Function.Periodic η (2 * Real.pi) := fun x ↦ by
    dsimp only [η, R]
    rw [periodic_periodicSymmExt _ x, periodic_periodicSymmExt _ x, periodic_periodicSymmExt _ x]
  have h0_pi : (0 : ℝ) ∈ Ioo (-Real.pi) Real.pi := ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos⟩
  refine ⟨η, R, 2, 1, 1 / 2, μ, rfl, hμ_mem, zero_lt_one, by norm_num, hper, ?_, hR, ?_⟩
  · intro u hu
    dsimp only [η]
    rw [periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ |y| ^ (2 / 3 : ℝ)) hu,
      periodicSymmExt_of_mem_Ioo (g := fun y : ℝ ↦ |y| ^ μ) hu, one_mul]
  · simp only [η, R, periodicSymmExt_of_mem_Ioo h0_pi]
    have hμ0 : μ ≠ 0 := by linarith [hμ_mem.1]
    simp [hμ0]

/-- Concrete negative sanity check showing that `deepWaterBabenkoResidual 1 periodicDtN Real.cos`
does not vanish identically: at `u = 0` it evaluates to `-3 / 2 ≠ 0`. -/
theorem exists_deepWaterBabenkoResidual_nonzero_witness :
    deepWaterBabenkoResidual 1 periodicDtN Real.cos 0 = -3 / 2 ∧
      deepWaterBabenkoResidual 1 periodicDtN Real.cos 0 ≠ 0 := by
  have hcos1 : periodicDtN Real.cos 0 = 1 := by
    have h := periodicDtN_cos_mul (n := 1) le_rfl 0
    simpa using h
  have hcos_sq : periodicDtN (fun x : ℝ ↦ Real.cos x ^ 2) 0 = 1 := by
    have hfun : (fun x : ℝ ↦ Real.cos x ^ 2) =
        fun x : ℝ ↦ (1 / 2 : ℝ) + (1 / 2 : ℝ) * Real.cos ((2 : ℕ) * x) := by
      funext x
      have h2 := Real.cos_two_mul x
      push_cast
      linarith
    have hsm := ((hasPeriodicDtN_cos_mul (n := 2) (by norm_num) 0).smul (1 / 2)).periodicDtN_eq
    rw [hfun, periodicDtN_const_add, hsm]
    norm_num
  have hval : deepWaterBabenkoResidual 1 periodicDtN Real.cos 0 = -3 / 2 := by
    rw [deepWaterBabenkoResidual_def, hcos1, hcos_sq, Real.cos_zero]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

end Witnesses

end Papers.arxiv_2410_20452
