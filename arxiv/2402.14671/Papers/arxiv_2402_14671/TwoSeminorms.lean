module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. Chalendar, L. Oger, J.R. Partington,
   "Linear isometries of Hol(D)", arXiv:2402.14671, https://arxiv.org/abs/2402.14671, DOI:
   https://doi.org/10.1016/j.jmaa.2024.128619. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_14671.Basic

import PaperLib.Analysis.Complex.BlaschkeCharacterization
import Mathlib.Analysis.Complex.AbsMax

/-!
# Characterization of Linear Isometries of $\mathrm{Hol}(\mathbb{D})$ via Two Seminorms

Formalization of Section 2 of Chalendar--Oger--Partington,
*Linear isometries of $\mathrm{Hol}(\mathbb{D})$* (`arXiv:2402.14671`,
`main.tex`):
- Every continuous linear endomorphism of $\mathrm{Hol}(\mathbb{D})$ preserving two distinct
  closed-disk supremum seminorms $\lVert \cdot \rVert_{\infty, r_1}$ and
  $\lVert \cdot \rVert_{\infty, r_2}$ ($0 < r_1 < r_2 < 1$) is a canonical rotation-weighted
  composition operator $T_{\alpha, \beta}$ (`rotIsoOp α β`).
- Consequently, a linear endomorphism of $\mathrm{Hol}(\mathbb{D})$ is an isometry for either
  standard Fréchet metric (`frechetMinDistOne` or `frechetQuotDistOne`, without assuming
  continuity a priori) or satisfies `IsHolIsometry` if and only if it has the form `rotIsoOp α β`,
  and every `IsHolIsometry` is invertible (`IsUnit`).
- Concrete positive and single-seminorm sharpness witnesses demonstrating joint non-vacuity and
  that preserving a single seminorm $\lVert \cdot \rVert_{\infty, 1/2}$ is insufficient.

## Main declarations

- `Papers.arxiv_2402_14671.eq_rotIsoOp_of_preserves_two_discSeminorm`
- `Papers.arxiv_2402_14671.isHolIsometry_iff_exists_rotIsoOp`
- `Papers.arxiv_2402_14671.isometry_holMinDist_iff_exists_rotIsoOp`
- `Papers.arxiv_2402_14671.isometry_holQuotDist_iff_exists_rotIsoOp`
- `Papers.arxiv_2402_14671.IsHolIsometry.isUnit`
- `Papers.arxiv_2402_14671.rotIsoOp_I_neg_one_two_discSeminorm_witness`
- `Papers.arxiv_2402_14671.mulOp_two_monom_one_single_discSeminorm_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2402.14671`):
  - `\label{Thm - 2 semi-normes}`:
    `Papers.arxiv_2402_14671.eq_rotIsoOp_of_preserves_two_discSeminorm`.
  - Corollary 2.2 (`main.tex` lines 526--528):
    `Papers.arxiv_2402_14671.isHolIsometry_iff_exists_rotIsoOp`,
    `Papers.arxiv_2402_14671.isometry_holMinDist_iff_exists_rotIsoOp`,
    `Papers.arxiv_2402_14671.isometry_holQuotDist_iff_exists_rotIsoOp`,
    `Papers.arxiv_2402_14671.IsHolIsometry.isUnit`.
  - Section 2 non-vacuity and single-seminorm sharpness witnesses:
    `Papers.arxiv_2402_14671.rotIsoOp_I_neg_one_two_discSeminorm_witness`,
    `Papers.arxiv_2402_14671.mulOp_two_monom_one_single_discSeminorm_counterexample`.

## Formalization Notes

- In `main.tex` Step 3 (lines 429--436), pairing individual Blaschke zeros with poles via
  $\alpha_i r_1 = \beta_j r_2$ and $r_1 / \overline{\alpha_i} = r_2 / \overline{\beta_j}$ reuses
  the same indices $i, j$ without justification (a priori a zero $r_1 \alpha_i$ could match
  $r_2 \beta_j$ while the pole $r_1 / \overline{\alpha_i}$ matches $r_2 / \overline{\beta_{j'}}$
  for $j' \ne j$). Step 3 below closes this gap rigorously by extending the cleared-denominator
  Blaschke identity to all of $\mathbb{C}$ via analytic continuation and deriving a contradiction
  on a nonzero element of $A_2$ of minimal modulus.
-/

public section

namespace Papers.arxiv_2402_14671

open Complex Filter Metric Set Topology
open scoped ComplexConjugate

/-! ### Auxiliary lemmas on sphere attainment and triangle-inequality rigidity -/

private lemma discSeminorm_le_iff_sphere {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (f : HolOpenDisk r) {M : ℝ} :
    discSeminorm hs.le hsr f ≤ M ↔ ∀ z ∈ sphere (0 : ℂ) s, ‖extendDisc f z‖ ≤ M := by
  rw [discSeminorm_le_iff hs.le hsr]
  refine ⟨fun h z hz ↦ h z (sphere_subset_closedBall hz), fun h z hz ↦ ?_⟩
  have hcl : DiffContOnCl ℂ (extendDisc f) (ball (0 : ℂ) s) := by
    have hsub : closure (ball (0 : ℂ) s) ⊆ ball (0 : ℂ) r := by
      rw [closure_ball 0 hs.ne']
      exact closedBall_subset_ball hsr
    exact ((differentiableOn_extendDisc f).mono hsub).diffContOnCl
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hcl (fun ξ hξ ↦ ?_)
    (by rw [closure_ball 0 hs.ne']; exact hz)
  rw [frontier_ball 0 hs.ne'] at hξ
  exact h ξ hξ

private lemma exists_mem_sphere_norm_eq_discSeminorm {r s : ℝ} (hs : 0 < s) (hsr : s < r)
    (f : HolOpenDisk r) :
    ∃ z₀ ∈ sphere (0 : ℂ) s, ‖extendDisc f z₀‖ = discSeminorm hs.le hsr f := by
  have hne : (sphere (0 : ℂ) s).Nonempty :=
    ⟨(s : ℂ), by simp [abs_of_pos hs]⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖extendDisc f z‖) (sphere (0 : ℂ) s) :=
    continuous_norm.comp_continuousOn <|
      (differentiableOn_extendDisc f).continuousOn.mono
        (sphere_subset_closedBall.trans (closedBall_subset_ball hsr))
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_sphere (0 : ℂ) s).exists_isMaxOn hne hcont
  refine ⟨z₀, hz₀, le_antisymm ?_ ?_⟩
  · exact norm_apply_le_discSeminorm hs.le hsr f (sphere_subset_closedBall hz₀)
  · rw [discSeminorm_le_iff_sphere hs hsr]
    exact fun z hz ↦ hmax hz

private lemma exists_mem_closedBall_norm_eq_discSeminorm {r s : ℝ} (hs0 : 0 ≤ s) (hsr : s < r)
    (f : HolOpenDisk r) :
    ∃ z₀ ∈ closedBall (0 : ℂ) s, ‖extendDisc f z₀‖ = discSeminorm hs0 hsr f := by
  have hne : (closedBall (0 : ℂ) s).Nonempty := ⟨0, mem_closedBall_self hs0⟩
  have hcont : ContinuousOn (fun z : ℂ ↦ ‖extendDisc f z‖) (closedBall (0 : ℂ) s) :=
    continuous_norm.comp_continuousOn <|
      (differentiableOn_extendDisc f).continuousOn.mono (closedBall_subset_ball hsr)
  obtain ⟨z₀, hz₀, hmax⟩ := (isCompact_closedBall (0 : ℂ) s).exists_isMaxOn hne hcont
  refine ⟨z₀, hz₀, le_antisymm ?_ ?_⟩
  · exact norm_apply_le_discSeminorm hs0 hsr f hz₀
  · rw [discSeminorm_le_iff hs0 hsr]
    exact fun z hz ↦ hmax hz

private lemma eq_ofReal_of_le_norm_one_add {s : ℝ} {u : ℂ}
    (hu : ‖u‖ ≤ s) (h1u : 1 + s ≤ ‖1 + u‖) : u = (s : ℂ) := by
  have h1u_le : ‖1 + u‖ ≤ 1 + s := (norm_add_le 1 u).trans (by rw [norm_one]; linarith)
  have h1u_eq : ‖1 + u‖ = 1 + s := le_antisymm h1u_le h1u
  have hu_ge : s ≤ ‖u‖ := by
    have htri := norm_add_le (1 : ℂ) u
    rw [norm_one, h1u_eq] at htri
    linarith
  have hu_eq : ‖u‖ = s := le_antisymm hu hu_ge
  have hsq1 : (1 + u.re) ^ 2 + u.im ^ 2 = (1 + s) ^ 2 := by
    have h := congrArg (· ^ 2) h1u_eq
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simpa [sq] using h
  have hsq2 : u.re ^ 2 + u.im ^ 2 = s ^ 2 := by
    have h := congrArg (· ^ 2) hu_eq
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at h
    simpa [sq] using h
  have hre : u.re = s := by linarith
  have him : u.im = 0 := by nlinarith
  exact Complex.ext (by simp [hre]) (by simp [him])

private lemma infinite_unitSphere : (sphere (0 : ℂ) 1).Infinite := by
  have hinj : InjOn (fun t : ℝ ↦ (Circle.exp t : ℂ)) (Icc 0 Real.pi) := by
    intro x hx y hy hxy
    exact Circle.exp_injOn_Icc (by linarith [Real.pi_pos]) hx hy (Circle.coe_inj.mp hxy)
  have himg : (fun t : ℝ ↦ (Circle.exp t : ℂ)) '' Icc 0 Real.pi ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨t, -, rfl⟩
    exact mem_sphere_zero_iff_norm.mpr (Circle.norm_coe _)
  exact ((Icc_infinite Real.pi_pos).image hinj).mono himg

/-! ### Step 1: Image of the constant function `1` -/

private lemma exists_circle_map_one_eq {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂)
    (hr₂ : r₂ < 1) (T : HolUnitDisc →L[ℂ] HolUnitDisc)
    (h₁ : discSeminorm hr₁.le (hr₁₂.trans hr₂) (T 1) =
      discSeminorm hr₁.le (hr₁₂.trans hr₂) 1)
    (h₂ : discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ (T 1) =
      discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ 1) :
    ∃ α : Circle, T 1 = (α : ℂ) • (1 : HolUnitDisc) := by
  rw [discSeminorm_one] at h₁ h₂
  obtain ⟨z₀, hz₀_sph, hz₀_norm⟩ :=
    exists_mem_sphere_norm_eq_discSeminorm hr₁ (hr₁₂.trans hr₂) (T 1)
  rw [h₁] at hz₀_norm
  have hz₀_ball2 : z₀ ∈ ball (0 : ℂ) r₂ := by
    rw [mem_ball_zero_iff, mem_sphere_zero_iff_norm.mp hz₀_sph]
    exact hr₁₂
  have hisMax : IsMaxOn (norm ∘ extendDisc (T 1)) (ball (0 : ℂ) r₂) z₀ := fun w hw ↦ by
    have hw_le := norm_apply_le_discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ (T 1)
      (ball_subset_closedBall hw)
    simpa [Function.comp_apply, hz₀_norm, h₂] using hw_le
  have hconst := Complex.eqOn_of_isPreconnected_of_isMaxOn_norm
    (convex_ball 0 r₂).isPreconnected isOpen_ball
    ((differentiableOn_extendDisc (T 1)).mono (ball_subset_ball hr₂.le)) hz₀_ball2 hisMax
  let α : Circle := ⟨extendDisc (T 1) z₀, mem_sphere_zero_iff_norm.mpr hz₀_norm⟩
  refine ⟨α, eq_of_eventuallyEq_ball (mem_ball_self zero_lt_one) ?_⟩
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
  filter_upwards [ball_mem_nhds (0 : ℂ) hr₂_pos] with w hw
  rw [hconst hw, Function.const_apply, extendDisc_smul, extendDisc_one (ball_subset_ball hr₂.le hw),
    mul_one]

/-! ### Step 2: Boundary surjectivity and finite Blaschke product representation -/

private lemma sphere_pow_subset_image_closedBall {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {T : HolUnitDisc →L[ℂ] HolUnitDisc} (hT1 : T 1 = 1)
    (hTr : ∀ f : HolUnitDisc, discSeminorm hr.le hr1 (T f) = discSeminorm hr.le hr1 f)
    {n : ℕ} (hn : 1 ≤ n) :
    sphere (0 : ℂ) (r ^ n) ⊆ extendDisc (T (monom 1 n)) '' closedBall (0 : ℂ) r := by
  intro ξ hξ
  have hrn_pos : 0 < r ^ n := pow_pos hr n
  have hξ_norm : ‖ξ‖ = r ^ n := mem_sphere_zero_iff_norm.mp hξ
  let uξ : Circle := ⟨ξ / ((r ^ n : ℝ) : ℂ), mem_sphere_zero_iff_norm.mpr <| by
    rw [norm_div, hξ_norm, Complex.norm_of_nonneg hrn_pos.le, div_self hrn_pos.ne']⟩
  have hξ_eq : ξ = ((r ^ n : ℝ) : ℂ) * (uξ : ℂ) := by
    change ξ = ((r ^ n : ℝ) : ℂ) * (ξ / ((r ^ n : ℝ) : ℂ))
    have hrn_ne : ((r ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
    exact (mul_div_cancel₀ ξ hrn_ne).symm
  let v : Circle := Circle.exp (Complex.arg (uξ : ℂ) / (n : ℝ))
  have hvn : v ^ n = uξ := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← Circle.exp_natCast_mul, mul_div_cancel₀ _ hn_ne, Circle.exp_arg]
  let c : ℂ := (uξ : ℂ)⁻¹
  let h : HolUnitDisc := 1 + c • monom 1 n
  have hh_ge : 1 + r ^ n ≤ discSeminorm hr.le hr1 h := by
    let z₁ : ℂ := (r : ℂ) * (v : ℂ)
    have hz₁_cb : z₁ ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff]
      simp [z₁, abs_of_pos hr]
    have hz₁_ball : z₁ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz₁_cb
    have hz₁_pow : c * z₁ ^ n = ((r ^ n : ℝ) : ℂ) := by
      calc c * z₁ ^ n = (uξ : ℂ)⁻¹ * ((r : ℂ) ^ n * (v : ℂ) ^ n) := by simp [c, z₁, mul_pow]
        _ = (uξ : ℂ)⁻¹ * ((r : ℂ) ^ n * (uξ : ℂ)) := by rw [← Circle.coe_pow, hvn]
        _ = ((uξ : ℂ)⁻¹ * (uξ : ℂ)) * (r : ℂ) ^ n := by ring
        _ = ((r ^ n : ℝ) : ℂ) := by
          rw [inv_mul_cancel₀ (Circle.coe_ne_zero uξ), one_mul, Complex.ofReal_pow]
    have hval : ‖extendDisc h z₁‖ = 1 + r ^ n := by
      rw [extendDisc_add, extendDisc_one hz₁_ball, extendDisc_smul, extendDisc_monom n hz₁_ball,
        hz₁_pow, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_of_nonneg (by positivity)]
    rw [← hval]
    exact norm_apply_le_discSeminorm hr.le hr1 h hz₁_cb
  have hTh : T h = 1 + c • T (monom 1 n) := by rw [map_add, hT1, map_smul]
  obtain ⟨z₀, hz₀_cb, hz₀_eq⟩ :=
    exists_mem_closedBall_norm_eq_discSeminorm hr.le hr1 (T h)
  have hz₀_ball : z₀ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hz₀_cb
  have h1u_ge : 1 + r ^ n ≤ ‖1 + c * extendDisc (T (monom 1 n)) z₀‖ := by
    have hle : 1 + r ^ n ≤ ‖extendDisc (T h) z₀‖ := by
      rw [hz₀_eq, hTr h]
      exact hh_ge
    rwa [hTh, extendDisc_add, extendDisc_one hz₀_ball, extendDisc_smul] at hle
  have hu_le : ‖c * extendDisc (T (monom 1 n)) z₀‖ ≤ r ^ n := by
    dsimp [c]
    rw [norm_mul, norm_inv, Circle.norm_coe, inv_one, one_mul]
    have hle := norm_apply_le_discSeminorm hr.le hr1 (T (monom 1 n)) hz₀_cb
    rwa [hTr (monom 1 n), discSeminorm_monom] at hle
  have hu_eq := eq_ofReal_of_le_norm_one_add hu_le h1u_ge
  refine ⟨z₀, hz₀_cb, ?_⟩
  calc extendDisc (T (monom 1 n)) z₀
      = (uξ : ℂ) * (c * extendDisc (T (monom 1 n)) z₀) := by
        dsimp [c]
        rw [← mul_assoc, mul_inv_cancel₀ (Circle.coe_ne_zero uξ), one_mul]
    _ = ξ := by rw [hu_eq, hξ_eq, mul_comm]

private lemma mapsTo_sphere_of_surjOn_sphere {g : ℂ → ℂ} {ε : ℝ}
    (hε : 0 < ε) (hg : DifferentiableOn ℂ g (ball (0 : ℂ) (1 + ε)))
    (hclosed : MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1))
    (hsurj : sphere (0 : ℂ) 1 ⊆ g '' closedBall (0 : ℂ) 1) :
    MapsTo g (sphere (0 : ℂ) 1) (sphere (0 : ℂ) 1) := by
  have hnot_const : ¬ ∃ c : ℂ, ∀ z ∈ closedBall (0 : ℂ) 1, g z = c := by
    rintro ⟨c, hc⟩
    obtain ⟨z₁, hz₁, h1⟩ := hsurj (by simp : (1 : ℂ) ∈ sphere (0 : ℂ) 1)
    obtain ⟨z₂, hz₂, h2⟩ := hsurj (by simp : (-1 : ℂ) ∈ sphere (0 : ℂ) 1)
    have heq : (1 : ℂ) = -1 := h1.symm.trans ((hc z₁ hz₁).trans ((hc z₂ hz₂).symm.trans h2))
    norm_num at heq
  have hball_lt : ∀ z ∈ ball (0 : ℂ) 1, ‖g z‖ < 1 := fun z hz ↦ by
    have hle : ‖g z‖ ≤ 1 := mem_closedBall_zero_iff.mp (hclosed (ball_subset_closedBall hz))
    refine lt_of_le_of_ne hle fun heq ↦ hnot_const ?_
    have hdiff : DiffContOnCl ℂ g (ball (0 : ℂ) 1) := by
      have hsub : closure (ball (0 : ℂ) 1) ⊆ ball (0 : ℂ) (1 + ε) := by
        rw [closure_ball 0 one_ne_zero]
        exact closedBall_subset_ball (by linarith)
      exact (hg.mono hsub).diffContOnCl
    have hisMax : IsMaxOn (norm ∘ g) (ball (0 : ℂ) 1) z := fun w hw ↦ by
      have hw1 : ‖g w‖ ≤ 1 := mem_closedBall_zero_iff.mp (hclosed (ball_subset_closedBall hw))
      simpa [Function.comp_apply, heq] using hw1
    have hconst_cl := Complex.eqOn_closure_of_isPreconnected_of_isMaxOn_norm
      (convex_ball 0 1).isPreconnected isOpen_ball hdiff hz hisMax
    rw [closure_ball 0 one_ne_zero] at hconst_cl
    exact ⟨g z, fun w hw ↦ hconst_cl hw⟩
  have hsph_sub : sphere (0 : ℂ) 1 ⊆ g '' {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1} := by
    intro w hw
    obtain ⟨z, hz_cb, rfl⟩ := hsurj hw
    refine ⟨z, ⟨mem_sphere_zero_iff_norm.mpr ?_, mem_sphere_zero_iff_norm.mp hw⟩, rfl⟩
    refine le_antisymm (mem_closedBall_zero_iff.mp hz_cb) ?_
    by_contra hlt
    push Not at hlt
    have h1 := hball_lt z (mem_ball_zero_iff.mpr hlt)
    rw [mem_sphere_zero_iff_norm.mp hw] at h1
    exact lt_irrefl 1 h1
  have hinf : {ξ ∈ sphere (0 : ℂ) 1 | ‖g ξ‖ = 1}.Infinite := fun hfin ↦
    infinite_unitSphere ((hfin.image g).subset hsph_sub)
  have heq :=
    (Complex.finite_or_eq_sphere_of_differentiableOn_ball hε hg hclosed).resolve_left hinf
  intro ξ hξ
  rw [← heq] at hξ
  exact mem_sphere_zero_iff_norm.mpr hξ.2

private lemma exists_cleared_blaschke_on_unitBall {r : ℝ} (hr : 0 < r) (hr1 : r < 1)
    {T : HolUnitDisc →L[ℂ] HolUnitDisc} (hT1 : T 1 = 1)
    (hTr : ∀ f : HolUnitDisc, discSeminorm hr.le hr1 (T f) = discSeminorm hr.le hr1 f)
    {n : ℕ} (hn : 1 ≤ n) :
    ∃ (u : Circle) (A : Multiset ℂ),
      IsUnitDiscBlaschkeZeros A ∧
      ∀ w ∈ ball (0 : ℂ) 1,
        extendDisc (T (monom 1 n)) w *
            (A.map fun a ↦ 1 - starRingEnd ℂ a * (w / (r : ℂ))).prod =
          (r : ℂ) ^ n * (u : ℂ) * (A.map fun a ↦ w / (r : ℂ) - a).prod := by
  let fn : HolUnitDisc := T (monom 1 n)
  let g : ℂ → ℂ := fun z ↦ (((r ^ n : ℝ) : ℂ))⁻¹ * extendDisc fn ((r : ℂ) * z)
  let ε : ℝ := r⁻¹ - 1
  have hr_inv_gt1 : 1 < r⁻¹ := (one_lt_inv₀ hr).mpr hr1
  have hε : 0 < ε := sub_pos.mpr hr_inv_gt1
  have h1ε : 1 + ε = r⁻¹ := add_sub_cancel 1 r⁻¹
  have hrn_pos : 0 < r ^ n := pow_pos hr n
  have hg_diff : DifferentiableOn ℂ g (ball (0 : ℂ) (1 + ε)) := by
    have hmaps_mul : MapsTo (fun z : ℂ ↦ (r : ℂ) * z) (ball (0 : ℂ) (1 + ε)) (ball (0 : ℂ) 1) := by
      intro z hz
      rw [mem_ball_zero_iff] at hz ⊢
      rw [h1ε] at hz
      rw [norm_mul, Complex.norm_of_nonneg hr.le]
      calc r * ‖z‖ < r * r⁻¹ := mul_lt_mul_of_pos_left hz hr
        _ = 1 := mul_inv_cancel₀ hr.ne'
    exact ((differentiableOn_extendDisc fn).comp
      (differentiable_id.const_mul (r : ℂ)).differentiableOn hmaps_mul).const_mul _
  have hclosed : MapsTo g (closedBall (0 : ℂ) 1) (closedBall (0 : ℂ) 1) := by
    intro z hz
    rw [mem_closedBall_zero_iff] at hz ⊢
    have hrz : (r : ℂ) * z ∈ closedBall (0 : ℂ) r := by
      rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le hz
    have hfn_le : ‖extendDisc fn ((r : ℂ) * z)‖ ≤ r ^ n := by
      have hle := norm_apply_le_discSeminorm hr.le hr1 fn hrz
      rwa [hTr (monom 1 n), discSeminorm_monom] at hle
    dsimp [g]
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg hrn_pos.le]
    exact inv_mul_le_one_of_le₀ hfn_le hrn_pos.le
  have hsurj : sphere (0 : ℂ) 1 ⊆ g '' closedBall (0 : ℂ) 1 := by
    intro η hη
    have hrη : ((r ^ n : ℝ) : ℂ) * η ∈ sphere (0 : ℂ) (r ^ n) := by
      rw [mem_sphere_zero_iff_norm, norm_mul, Complex.norm_of_nonneg hrn_pos.le,
        mem_sphere_zero_iff_norm.mp hη, mul_one]
    obtain ⟨w, hw_cb, hw_eq⟩ :=
      sphere_pow_subset_image_closedBall hr hr1 hT1 hTr hn hrη
    refine ⟨w / (r : ℂ), ?_, ?_⟩
    · rw [mem_closedBall_zero_iff, norm_div, Complex.norm_of_nonneg hr.le]
      exact div_le_one_of_le₀ (mem_closedBall_zero_iff.mp hw_cb) hr.le
    · have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
      have hrn_ne : ((r ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
      dsimp [g]
      rw [mul_div_cancel₀ _ hr_ne, hw_eq, inv_mul_cancel_left₀ hrn_ne]
  have hsph := mapsTo_sphere_of_surjOn_sphere hε hg_diff hclosed hsurj
  obtain ⟨u, A, hA_unit, -, hprod, -⟩ :=
    Complex.exists_blaschkeProduct_of_mapsTo_closedBall_of_mapsTo_sphere hε hg_diff hclosed hsph
  refine ⟨u, A, hA_unit, fun w hw ↦ ?_⟩
  have hw_div : w / (r : ℂ) ∈ ball (0 : ℂ) (1 + ε) := by
    rw [mem_ball_zero_iff, h1ε, norm_div, Complex.norm_of_nonneg hr.le, ← one_div]
    exact div_lt_div_of_pos_right (mem_ball_zero_iff.mp hw) hr
  have hid := congrArg (((r ^ n : ℝ) : ℂ) * ·) (hprod (w / (r : ℂ)) hw_div)
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrn_ne : ((r ^ n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hrn_pos.ne'
  dsimp [g] at hid
  rw [mul_div_cancel₀ _ hr_ne] at hid
  calc extendDisc fn w * (A.map fun a ↦ 1 - starRingEnd ℂ a * (w / (r : ℂ))).prod
      = ((r ^ n : ℝ) : ℂ) * ((((r ^ n : ℝ) : ℂ))⁻¹ * extendDisc fn w *
          (A.map fun a ↦ 1 - starRingEnd ℂ a * (w / (r : ℂ))).prod) := by
        rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hrn_ne, one_mul]
    _ = ((r ^ n : ℝ) : ℂ) * ((u : ℂ) * (A.map fun a ↦ w / (r : ℂ) - a).prod) := hid
    _ = (r : ℂ) ^ n * (u : ℂ) * (A.map fun a ↦ w / (r : ℂ) - a).prod := by
        rw [Complex.ofReal_pow, mul_assoc]

/-! ### Step 3: Entire cleared-denominator identity and minimal-modulus contradiction -/

private lemma analyticOnNhd_prod_div_sub (r : ℝ) (A : Multiset ℂ) :
    AnalyticOnNhd ℂ (fun z : ℂ ↦ (A.map fun a ↦ z / (r : ℂ) - a).prod) univ := by
  induction A using Multiset.induction_on with
  | empty =>
    have heq : (fun z : ℂ ↦ ((0 : Multiset ℂ).map fun a ↦ z / (r : ℂ) - a).prod) = fun _ ↦ 1 := by
      funext z; simp
    rw [heq]; exact analyticOnNhd_const
  | cons a s ih =>
    have heq : (fun z : ℂ ↦ ((a ::ₘ s).map fun b ↦ z / (r : ℂ) - b).prod) =
        (fun z : ℂ ↦ z * ((r : ℂ)⁻¹) - a) *
          fun z : ℂ ↦ (s.map fun b ↦ z / (r : ℂ) - b).prod := by
      funext z; simp [div_eq_mul_inv]
    rw [heq]
    exact ((analyticOnNhd_id.mul analyticOnNhd_const).sub analyticOnNhd_const).mul ih

private lemma analyticOnNhd_prod_one_sub_conj_div (r : ℝ) (A : Multiset ℂ) :
    AnalyticOnNhd ℂ
      (fun z : ℂ ↦ (A.map fun a ↦ 1 - starRingEnd ℂ a * (z / (r : ℂ))).prod) univ := by
  induction A using Multiset.induction_on with
  | empty =>
    have heq : (fun z : ℂ ↦
        ((0 : Multiset ℂ).map fun a ↦ 1 - starRingEnd ℂ a * (z / (r : ℂ))).prod) =
        fun _ ↦ 1 := by
      funext z; simp
    rw [heq]; exact analyticOnNhd_const
  | cons a s ih =>
    have heq : (fun z : ℂ ↦
        ((a ::ₘ s).map fun b ↦ 1 - starRingEnd ℂ b * (z / (r : ℂ))).prod) =
        (fun z : ℂ ↦ 1 - starRingEnd ℂ a * (z * (r : ℂ)⁻¹)) *
          fun z : ℂ ↦ (s.map fun b ↦ 1 - starRingEnd ℂ b * (z / (r : ℂ))).prod := by
      funext z; simp [div_eq_mul_inv]
    rw [heq]
    exact (analyticOnNhd_const.sub
      (analyticOnNhd_const.mul (analyticOnNhd_id.mul analyticOnNhd_const))).mul ih

private lemma zero_transfer_left_to_right {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {n : ℕ} {u₁ u₂ : Circle} {A₁ A₂ : Multiset ℂ}
    (hA₁ : IsUnitDiscBlaschkeZeros A₁)
    (hid : ∀ z : ℂ,
      (r₁ : ℂ) ^ n * (u₁ : ℂ) * (A₁.map fun a ↦ z / (r₁ : ℂ) - a).prod *
          (A₂.map fun b ↦ 1 - starRingEnd ℂ b * (z / (r₂ : ℂ))).prod =
        (r₂ : ℂ) ^ n * (u₂ : ℂ) * (A₂.map fun b ↦ z / (r₂ : ℂ) - b).prod *
          (A₁.map fun a ↦ 1 - starRingEnd ℂ a * (z / (r₁ : ℂ))).prod)
    {a : ℂ} (ha : a ∈ A₁) (ha0 : a ≠ 0) :
    ∃ b ∈ A₂, b ≠ 0 ∧ ‖b‖ = (r₁ / r₂) * ‖a‖ := by
  let z : ℂ := (r₁ : ℂ) * a
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  have hlhs0 : (A₁.map fun a' ↦ z / (r₁ : ℂ) - a').prod = 0 := by
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map]
    exact ⟨a, ha, by simp [z, mul_div_cancel_left₀ a hr₁_ne]⟩
  have hrhs0 := (hid z).symm
  rw [hlhs0, mul_zero, zero_mul] at hrhs0
  have hden_ne : (A₁.map fun a' ↦ 1 - starRingEnd ℂ a' * (z / (r₁ : ℂ))).prod ≠ 0 := by
    intro h0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨a', ha', ha'0⟩ := h0
    rw [show z / (r₁ : ℂ) = a from mul_div_cancel_left₀ a hr₁_ne, sub_eq_zero] at ha'0
    have hnorm1 : ‖starRingEnd ℂ a' * a‖ = 1 := by rw [← ha'0, norm_one]
    rw [norm_mul, norm_conj] at hnorm1
    have hlt1 : ‖a'‖ * ‖a‖ < 1 :=
      (mul_le_of_le_one_right (norm_nonneg a') (hA₁ a ha).le).trans_lt (hA₁ a' ha')
    linarith
  have hcoeff_ne : (r₂ : ℂ) ^ n * (u₂ : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n hr₂_ne) (Circle.coe_ne_zero u₂)
  have hprod2_zero : (A₂.map fun b ↦ z / (r₂ : ℂ) - b).prod = 0 := by
    rcases mul_eq_zero.mp hrhs0 with hleft | hright
    · exact (mul_eq_zero.mp hleft).resolve_left hcoeff_ne
    · exact absurd hright hden_ne
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hprod2_zero
  obtain ⟨b, hb, hbz⟩ := hprod2_zero
  have hb_eq : b = z / (r₂ : ℂ) := (sub_eq_zero.mp hbz).symm
  refine ⟨b, hb, ?_, ?_⟩
  · rw [hb_eq]
    exact div_ne_zero (mul_ne_zero hr₁_ne ha0) hr₂_ne
  · rw [hb_eq]
    dsimp [z]
    rw [norm_div, norm_mul, Complex.norm_of_nonneg hr₁.le, Complex.norm_of_nonneg hr₂.le]
    ring

private lemma pole_transfer_right_to_left {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    {n : ℕ} {u₁ u₂ : Circle} {A₁ A₂ : Multiset ℂ}
    (hA₂ : IsUnitDiscBlaschkeZeros A₂)
    (hid : ∀ z : ℂ,
      (r₁ : ℂ) ^ n * (u₁ : ℂ) * (A₁.map fun a ↦ z / (r₁ : ℂ) - a).prod *
          (A₂.map fun b ↦ 1 - starRingEnd ℂ b * (z / (r₂ : ℂ))).prod =
        (r₂ : ℂ) ^ n * (u₂ : ℂ) * (A₂.map fun b ↦ z / (r₂ : ℂ) - b).prod *
          (A₁.map fun a ↦ 1 - starRingEnd ℂ a * (z / (r₁ : ℂ))).prod)
    {b₀ : ℂ} (hb₀ : b₀ ∈ A₂) (hb₀0 : b₀ ≠ 0) :
    ∃ a ∈ A₁, a ≠ 0 ∧ ‖a‖ = (r₁ / r₂) * ‖b₀‖ := by
  let z₀ : ℂ := (r₂ : ℂ) / starRingEnd ℂ b₀
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂.ne'
  have hb₀_pos : 0 < ‖b₀‖ := norm_pos_iff.mpr hb₀0
  have hb₀_conj_ne : starRingEnd ℂ b₀ ≠ 0 := (map_ne_zero (starRingEnd ℂ)).mpr hb₀0
  have hz₀_div : z₀ / (r₂ : ℂ) = (starRingEnd ℂ b₀)⁻¹ := by
    dsimp [z₀]; field_simp [hr₂_ne, hb₀_conj_ne]
  have hlhs0 : (A₂.map fun b ↦ 1 - starRingEnd ℂ b * (z₀ / (r₂ : ℂ))).prod = 0 := by
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map]
    exact ⟨b₀, hb₀, by rw [hz₀_div, mul_inv_cancel₀ hb₀_conj_ne, sub_self]⟩
  have hrhs0 := (hid z₀).symm
  rw [hlhs0, mul_zero] at hrhs0
  have hz₀_norm : ‖z₀‖ = r₂ / ‖b₀‖ := by
    dsimp [z₀]
    rw [norm_div, Complex.norm_of_nonneg hr₂.le, norm_conj]
  have hnum2_ne : (A₂.map fun b ↦ z₀ / (r₂ : ℂ) - b).prod ≠ 0 := by
    intro h0
    rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at h0
    obtain ⟨b, hb, hbz⟩ := h0
    have hbeq : z₀ / (r₂ : ℂ) = b := sub_eq_zero.mp hbz
    have hnorm_eq : ‖z₀ / (r₂ : ℂ)‖ = ‖b‖ := congrArg norm hbeq
    rw [hz₀_div, norm_inv, norm_conj] at hnorm_eq
    have hgt1 : 1 < ‖b₀‖⁻¹ := (one_lt_inv₀ hb₀_pos).mpr (hA₂ b₀ hb₀)
    have hlt1 : ‖b‖ < 1 := hA₂ b hb
    linarith
  have hcoeff_ne : (r₂ : ℂ) ^ n * (u₂ : ℂ) ≠ 0 :=
    mul_ne_zero (pow_ne_zero n hr₂_ne) (Circle.coe_ne_zero u₂)
  have hden1_zero : (A₁.map fun a ↦ 1 - starRingEnd ℂ a * (z₀ / (r₁ : ℂ))).prod = 0 := by
    rcases mul_eq_zero.mp hrhs0 with hleft | hright
    · exact absurd hleft (mul_ne_zero hcoeff_ne hnum2_ne)
    · exact hright
  rw [Multiset.prod_eq_zero_iff, Multiset.mem_map] at hden1_zero
  obtain ⟨a, ha, haz⟩ := hden1_zero
  have hamul : starRingEnd ℂ a * (z₀ / (r₁ : ℂ)) = 1 := by
    rw [sub_eq_zero] at haz; exact haz.symm
  have ha0 : a ≠ 0 := fun h0 ↦ by simp [h0] at hamul
  refine ⟨a, ha, ha0, ?_⟩
  have hnorm1 : ‖starRingEnd ℂ a * (z₀ / (r₁ : ℂ))‖ = 1 := by rw [hamul, norm_one]
  rw [norm_mul, norm_conj, norm_div, hz₀_norm, Complex.norm_of_nonneg hr₁.le] at hnorm1
  have hrel : ‖a‖ * r₂ = r₁ * ‖b₀‖ := by
    field_simp [hb₀_pos.ne', hr₁.ne'] at hnorm1
    linarith
  calc ‖a‖ = (‖a‖ * r₂) / r₂ := by rw [mul_div_cancel_right₀ _ hr₂.ne']
    _ = (r₁ / r₂) * ‖b₀‖ := by rw [hrel]; ring

private lemma eq_zero_of_mem_blaschke_multisets {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {n : ℕ} {u₁ u₂ : Circle} {A₁ A₂ : Multiset ℂ}
    (hA₁ : IsUnitDiscBlaschkeZeros A₁) (hA₂ : IsUnitDiscBlaschkeZeros A₂)
    (hid : ∀ z : ℂ,
      (r₁ : ℂ) ^ n * (u₁ : ℂ) * (A₁.map fun a ↦ z / (r₁ : ℂ) - a).prod *
          (A₂.map fun b ↦ 1 - starRingEnd ℂ b * (z / (r₂ : ℂ))).prod =
        (r₂ : ℂ) ^ n * (u₂ : ℂ) * (A₂.map fun b ↦ z / (r₂ : ℂ) - b).prod *
          (A₁.map fun a ↦ 1 - starRingEnd ℂ a * (z / (r₁ : ℂ))).prod) :
    (∀ a ∈ A₁, a = 0) ∧ (∀ b ∈ A₂, b = 0) := by
  classical
  have hr₂ : 0 < r₂ := hr₁.trans hr₁₂
  have hA₂_zero : ∀ b ∈ A₂, b = 0 := by
    by_contra hnot
    push Not at hnot
    obtain ⟨b_wit, hb_wit, hb_ne⟩ := hnot
    let S : Finset ℂ := A₂.toFinset.filter (· ≠ 0)
    have hSne : S.Nonempty :=
      ⟨b_wit, Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hb_wit, hb_ne⟩⟩
    obtain ⟨b₀, hb₀S, hb₀_min⟩ := S.exists_min_image norm hSne
    obtain ⟨hb₀_tf, hb₀_ne⟩ := Finset.mem_filter.mp hb₀S
    have hb₀_mem : b₀ ∈ A₂ := Multiset.mem_toFinset.mp hb₀_tf
    obtain ⟨a, ha_mem, ha_ne, ha_norm⟩ :=
      pole_transfer_right_to_left hr₁ hr₂ hA₂ hid hb₀_mem hb₀_ne
    obtain ⟨b₁, hb₁_mem, hb₁_ne, hb₁_norm⟩ :=
      zero_transfer_left_to_right hr₁ hr₂ hA₁ hid ha_mem ha_ne
    have hb₁S : b₁ ∈ S := Finset.mem_filter.mpr ⟨Multiset.mem_toFinset.mpr hb₁_mem, hb₁_ne⟩
    have hmin_le : ‖b₀‖ ≤ ‖b₁‖ := hb₀_min b₁ hb₁S
    have hratio_lt1 : r₁ / r₂ < 1 := (div_lt_one hr₂).mpr hr₁₂
    have hratio_pos : 0 < r₁ / r₂ := div_pos hr₁ hr₂
    have hb₀_pos : 0 < ‖b₀‖ := norm_pos_iff.mpr hb₀_ne
    have hsq_lt1 : (r₁ / r₂) * (r₁ / r₂) < 1 :=
      (mul_lt_of_lt_one_right hratio_pos hratio_lt1).trans hratio_lt1
    have hstrict : ‖b₁‖ < ‖b₀‖ := by
      rw [hb₁_norm, ha_norm, ← mul_assoc]
      exact mul_lt_of_lt_one_left hb₀_pos hsq_lt1
    linarith
  refine ⟨fun a ha ↦ ?_, hA₂_zero⟩
  by_contra ha_ne
  obtain ⟨b, hb_mem, hb_ne, -⟩ := zero_transfer_left_to_right hr₁ hr₂ hA₁ hid ha ha_ne
  exact hb_ne (hA₂_zero b hb_mem)

/-! ### Step 4: Monomial image under normalized two-seminorm preservation -/

private lemma exists_circle_map_monom_eq {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1)
    {T : HolUnitDisc →L[ℂ] HolUnitDisc} (hT1 : T 1 = 1)
    (h₁ : ∀ f : HolUnitDisc,
      discSeminorm hr₁.le (hr₁₂.trans hr₂) (T f) = discSeminorm hr₁.le (hr₁₂.trans hr₂) f)
    (h₂ : ∀ f : HolUnitDisc,
      discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ (T f) =
        discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ f)
    (n : ℕ) :
    ∃ δ : Circle, T (monom 1 n) = (δ : ℂ) • monom 1 n := by
  rcases eq_or_ne n 0 with rfl | hn0
  · refine ⟨1, ?_⟩
    rw [monom_zero, hT1, Circle.coe_one, one_smul]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hr₂_pos : 0 < r₂ := hr₁.trans hr₁₂
  obtain ⟨u₁, A₁, hA₁, hid₁⟩ :=
    exists_cleared_blaschke_on_unitBall hr₁ (hr₁₂.trans hr₂) hT1 h₁ hn
  obtain ⟨u₂, A₂, hA₂, hid₂⟩ :=
    exists_cleared_blaschke_on_unitBall hr₂_pos hr₂ hT1 h₂ hn
  set LHS : ℂ → ℂ := fun z ↦
    (r₁ : ℂ) ^ n * (u₁ : ℂ) * (A₁.map fun a ↦ z / (r₁ : ℂ) - a).prod *
      (A₂.map fun b ↦ 1 - starRingEnd ℂ b * (z / (r₂ : ℂ))).prod
  set RHS : ℂ → ℂ := fun z ↦
    (r₂ : ℂ) ^ n * (u₂ : ℂ) * (A₂.map fun b ↦ z / (r₂ : ℂ) - b).prod *
      (A₁.map fun a ↦ 1 - starRingEnd ℂ a * (z / (r₁ : ℂ))).prod
  have hLHS_an : AnalyticOnNhd ℂ LHS univ :=
    (analyticOnNhd_const.mul (analyticOnNhd_prod_div_sub r₁ A₁)).mul
      (analyticOnNhd_prod_one_sub_conj_div r₂ A₂)
  have hRHS_an : AnalyticOnNhd ℂ RHS univ :=
    (analyticOnNhd_const.mul (analyticOnNhd_prod_div_sub r₂ A₂)).mul
      (analyticOnNhd_prod_one_sub_conj_div r₁ A₁)
  have heq_ball : ∀ w ∈ ball (0 : ℂ) 1, LHS w = RHS w := fun w hw ↦ by
    dsimp [LHS, RHS]
    rw [← hid₁ w hw, ← hid₂ w hw]
    ring
  have hid_all : ∀ z : ℂ, LHS z = RHS z := fun z ↦
    hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an convex_univ.isPreconnected
      (mem_univ (0 : ℂ))
      (Filter.eventually_of_mem (ball_mem_nhds (0 : ℂ) zero_lt_one) heq_ball) (mem_univ z)
  obtain ⟨hA₁_zero, hA₂_zero⟩ :=
    eq_zero_of_mem_blaschke_multisets hr₁ hr₁₂ hA₁ hA₂ hid_all
  have hA₁_rep : A₁ = Multiset.replicate A₁.card 0 := Multiset.eq_replicate_card.mpr hA₁_zero
  have hA₂_rep : A₂ = Multiset.replicate A₂.card 0 := Multiset.eq_replicate_card.mpr hA₂_zero
  have hfn₁ : ∀ w ∈ ball (0 : ℂ) 1,
      extendDisc (T (monom 1 n)) w =
        (r₁ : ℂ) ^ n * (u₁ : ℂ) * (w / (r₁ : ℂ)) ^ A₁.card := fun w hw ↦ by
    have h := hid₁ w hw
    rw [hA₁_rep] at h
    simpa using h
  have hfn₂ : ∀ w ∈ ball (0 : ℂ) 1,
      extendDisc (T (monom 1 n)) w =
        (r₂ : ℂ) ^ n * (u₂ : ℂ) * (w / (r₂ : ℂ)) ^ A₂.card := fun w hw ↦ by
    have h := hid₂ w hw
    rw [hA₂_rep] at h
    simpa using h
  have hr₂_ball : (r₂ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_of_nonneg hr₂_pos.le]
    exact hr₂
  have hr₂_ne : (r₂ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₂_pos.ne'
  have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁.ne'
  have heval_r₂ : (r₁ : ℂ) ^ n * (u₁ : ℂ) * ((r₂ : ℂ) / (r₁ : ℂ)) ^ A₁.card =
      (r₂ : ℂ) ^ n * (u₂ : ℂ) := by
    have h := (hfn₁ (r₂ : ℂ) hr₂_ball).symm.trans (hfn₂ (r₂ : ℂ) hr₂_ball)
    simpa [div_self hr₂_ne] using h
  have hnorm_r₂ := congrArg norm heval_r₂
  simp only [norm_mul, norm_pow, norm_div, Circle.norm_coe, mul_one,
    Complex.norm_of_nonneg hr₁.le, Complex.norm_of_nonneg hr₂_pos.le] at hnorm_r₂
  have hpow_eq : (r₂ / r₁) ^ A₁.card = (r₂ / r₁) ^ n := by
    apply mul_left_cancel₀ (pow_pos hr₁ n).ne'
    rw [hnorm_r₂, div_pow, mul_div_cancel₀ _ (pow_pos hr₁ n).ne']
  have hcard_eq : A₁.card = n :=
    (pow_right_strictMono₀ ((one_lt_div hr₁).mpr hr₁₂)).injective hpow_eq
  refine ⟨u₁, HolOpenDisk.ext_ball fun w hw ↦ ?_⟩
  rw [hfn₁ w hw, hcard_eq, extendDisc_smul, extendDisc_monom n hw, div_pow,
    mul_comm ((r₁ : ℂ) ^ n) (u₁ : ℂ), mul_assoc,
    mul_div_cancel₀ _ (pow_ne_zero n hr₁_ne)]

/-! ### Steps 5 and 6: Three-monomial phase relation and induction -/

private lemma phase_mul_succ_succ_eq_sq {r₁ : ℝ} (hr₁ : 0 < r₁) (hr₁_lt1 : r₁ < 1)
    {T : HolUnitDisc →L[ℂ] HolUnitDisc}
    (h₁ : ∀ f : HolUnitDisc, discSeminorm hr₁.le hr₁_lt1 (T f) = discSeminorm hr₁.le hr₁_lt1 f)
    {δ : ℕ → Circle} (hδ : ∀ m : ℕ, T (monom 1 m) = (δ m : ℂ) • monom 1 m) (k : ℕ) :
    δ k * δ (k + 2) = δ (k + 1) ^ 2 := by
  let f : HolUnitDisc := monom 1 k + monom 1 (k + 1) + monom 1 (k + 2)
  have hf_ge : r₁ ^ k * (1 + r₁ + r₁ ^ 2) ≤ discSeminorm hr₁.le hr₁_lt1 f := by
    have hr₁_cb : (r₁ : ℂ) ∈ closedBall (0 : ℂ) r₁ := by
      rw [mem_closedBall_zero_iff, Complex.norm_of_nonneg hr₁.le]
    have hr₁_ball : (r₁ : ℂ) ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr₁_lt1 hr₁_cb
    have hval : ‖extendDisc f (r₁ : ℂ)‖ = r₁ ^ k * (1 + r₁ + r₁ ^ 2) := by
      have hexp : extendDisc f (r₁ : ℂ) = ((r₁ ^ k * (1 + r₁ + r₁ ^ 2) : ℝ) : ℂ) := by
        simp only [f, extendDisc_add, extendDisc_monom _ hr₁_ball]
        push_cast
        ring
      rw [hexp, Complex.norm_of_nonneg (by positivity)]
    rw [← hval]
    exact norm_apply_le_discSeminorm hr₁.le hr₁_lt1 f hr₁_cb
  obtain ⟨z, hz_sph, hz_eq⟩ := exists_mem_sphere_norm_eq_discSeminorm hr₁ hr₁_lt1 (T f)
  have hz_norm : ‖z‖ = r₁ := mem_sphere_zero_iff_norm.mp hz_sph
  have hz_ball : z ∈ ball (0 : ℂ) 1 :=
    closedBall_subset_ball hr₁_lt1 (sphere_subset_closedBall hz_sph)
  let u : ℂ := ((δ (k + 1) / δ k : Circle) : ℂ) * z
  let v : ℂ := ((δ (k + 2) / δ k : Circle) : ℂ) * z ^ 2
  have hTf_eval : extendDisc (T f) z = (δ k : ℂ) * z ^ k * (1 + u + v) := by
    have hTf : T f = (δ k : ℂ) • monom 1 k + (δ (k + 1) : ℂ) • monom 1 (k + 1) +
        (δ (k + 2) : ℂ) • monom 1 (k + 2) := by
      simp only [f, map_add, hδ]
    rw [hTf]
    simp only [extendDisc_add, extendDisc_smul, extendDisc_monom _ hz_ball, u, v, Circle.coe_div]
    have hδk_ne : (δ k : ℂ) ≠ 0 := Circle.coe_ne_zero (δ k)
    field_simp [hδk_ne]
    ring
  have hnorm_Tf : ‖extendDisc (T f) z‖ = r₁ ^ k * ‖1 + u + v‖ := by
    rw [hTf_eval, norm_mul, norm_mul, Circle.norm_coe, one_mul, norm_pow, hz_norm]
  have h1uv_ge : 1 + r₁ + r₁ ^ 2 ≤ ‖1 + u + v‖ := by
    have hle : r₁ ^ k * (1 + r₁ + r₁ ^ 2) ≤ r₁ ^ k * ‖1 + u + v‖ := by
      rw [← hnorm_Tf, hz_eq, h₁ f]
      exact hf_ge
    exact le_of_mul_le_mul_left hle (pow_pos hr₁ k)
  have hu_norm : ‖u‖ = r₁ := by simp [u, hz_norm]
  have hv_norm : ‖v‖ = r₁ ^ 2 := by simp [v, hz_norm]
  have h1u_ge : 1 + r₁ ≤ ‖1 + u‖ := by
    have htri := norm_add_le (1 + u) v
    rw [hv_norm] at htri
    linarith
  have h1v_ge : 1 + r₁ ^ 2 ≤ ‖1 + v‖ := by
    have htri := norm_add_le (1 + v) u
    have heq : 1 + v + u = 1 + u + v := by ring
    rw [heq, hu_norm] at htri
    linarith
  have hu_eq : u = (r₁ : ℂ) := eq_ofReal_of_le_norm_one_add hu_norm.le h1u_ge
  have hv_eq : v = ((r₁ ^ 2 : ℝ) : ℂ) := eq_ofReal_of_le_norm_one_add hv_norm.le h1v_ge
  have huv : u ^ 2 = v := by rw [hu_eq, hv_eq, Complex.ofReal_pow]
  have hz_ne : z ≠ 0 := norm_pos_iff.mp (hz_norm.symm ▸ hr₁)
  have hquot_eq : ((δ (k + 1) / δ k : Circle) : ℂ) ^ 2 = ((δ (k + 2) / δ k : Circle) : ℂ) := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hz_ne)
    calc ((δ (k + 1) / δ k : Circle) : ℂ) ^ 2 * z ^ 2 = u ^ 2 := by simp [u, mul_pow]
      _ = v := huv
      _ = ((δ (k + 2) / δ k : Circle) : ℂ) * z ^ 2 := rfl
  have hcircle_div : (δ (k + 1) / δ k) ^ 2 = δ (k + 2) / δ k :=
    Circle.ext (by simpa [Circle.coe_pow] using hquot_eq)
  apply Circle.ext
  have hδk_ne : (δ k : ℂ) ≠ 0 := Circle.coe_ne_zero (δ k)
  have hcoe := congrArg (fun x : Circle ↦ (x : ℂ)) hcircle_div
  simp only [Circle.coe_pow, Circle.coe_div, Circle.coe_mul] at hcoe ⊢
  field_simp [hδk_ne] at hcoe
  linear_combination -hcoe

private lemma phase_eq_pow_one {δ : ℕ → Circle} (hδ0 : δ 0 = 1)
    (hrec : ∀ k : ℕ, δ k * δ (k + 2) = δ (k + 1) ^ 2) (n : ℕ) :
    δ n = δ 1 ^ n := by
  suffices hpair : δ n = δ 1 ^ n ∧ δ (n + 1) = δ 1 ^ (n + 1) from hpair.1
  induction n with
  | zero => exact ⟨by simp [hδ0], by simp⟩
  | succ n ih =>
    refine ⟨ih.2, mul_left_cancel (a := δ n) ?_⟩
    rw [hrec n, ih.1, ih.2]
    calc (δ 1 ^ (n + 1)) ^ 2 = δ 1 ^ ((n + 1) * 2) := (pow_mul (δ 1) (n + 1) 2).symm
      _ = δ 1 ^ (n + (n + 2)) := by congr 1; omega
      _ = δ 1 ^ n * δ 1 ^ (n + 2) := pow_add (δ 1) n (n + 2)

/-! ### Main two-seminorm theorem and Fréchet isometry corollaries -/

/-- Every continuous `ℂ`-linear endomorphism of `HolUnitDisc` preserving two distinct closed-disk
supremum seminorms (`0 < r₁ < r₂ < 1`) is a canonical rotation-weighted composition operator
`rotIsoOp α β`. -/
theorem eq_rotIsoOp_of_preserves_two_discSeminorm {r₁ r₂ : ℝ}
    (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) (hr₂ : r₂ < 1)
    (T : HolUnitDisc →L[ℂ] HolUnitDisc)
    (h₁ : ∀ f : HolUnitDisc,
      discSeminorm hr₁.le (hr₁₂.trans hr₂) (T f) =
        discSeminorm hr₁.le (hr₁₂.trans hr₂) f)
    (h₂ : ∀ f : HolUnitDisc,
      discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ (T f) =
        discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ f) :
    ∃ α β : Circle, T = rotIsoOp α β := by
  classical
  obtain ⟨α, hT1⟩ := exists_circle_map_one_eq hr₁ hr₁₂ hr₂ T (h₁ 1) (h₂ 1)
  let Ttilde : HolUnitDisc →L[ℂ] HolUnitDisc := (α : ℂ)⁻¹ • T
  have hTtilde1 : Ttilde 1 = 1 := by
    change (α : ℂ)⁻¹ • T 1 = 1
    rw [hT1, smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero α), one_smul]
  have hTtilde₁ : ∀ f : HolUnitDisc,
      discSeminorm hr₁.le (hr₁₂.trans hr₂) (Ttilde f) =
        discSeminorm hr₁.le (hr₁₂.trans hr₂) f := fun f ↦ by
    change discSeminorm hr₁.le (hr₁₂.trans hr₂) ((α : ℂ)⁻¹ • T f) = _
    rw [map_smul_eq_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, h₁ f]
  have hTtilde₂ : ∀ f : HolUnitDisc,
      discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ (Ttilde f) =
        discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ f := fun f ↦ by
    change discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ ((α : ℂ)⁻¹ • T f) = _
    rw [map_smul_eq_mul, norm_inv, Circle.norm_coe, inv_one, one_mul, h₂ f]
  have hex_monom : ∀ n : ℕ, ∃ δ : Circle, Ttilde (monom 1 n) = (δ : ℂ) • monom 1 n :=
    exists_circle_map_monom_eq hr₁ hr₁₂ hr₂ hTtilde1 hTtilde₁ hTtilde₂
  let δ : ℕ → Circle := fun n ↦ if n = 0 then 1 else (hex_monom n).choose
  have hδ0 : δ 0 = 1 := by simp [δ]
  have hδ : ∀ n : ℕ, Ttilde (monom 1 n) = (δ n : ℂ) • monom 1 n := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      simp [hδ0, hTtilde1]
    · simpa [δ, hn] using (hex_monom n).choose_spec
  have hrec : ∀ k : ℕ, δ k * δ (k + 2) = δ (k + 1) ^ 2 :=
    phase_mul_succ_succ_eq_sq hr₁ (hr₁₂.trans hr₂) hTtilde₁ hδ
  let β : Circle := δ 1
  have hδ_pow : ∀ n : ℕ, δ n = β ^ n := phase_eq_pow_one hδ0 hrec
  have hmon : ∀ n : ℕ, Ttilde (monom 1 n) = (Ttilde (monom 1 1)) ^ n := fun n ↦ by
    rw [hδ n, hδ 1, hδ_pow n, Circle.coe_pow, smul_pow, monom_pow, one_mul]
  obtain ⟨φ, hmaps, hcomp⟩ := (isCompOp_iff_map_monom Ttilde).mpr hmon
  have hφ_eq : φ = (β : ℂ) • monom 1 1 := by
    have hval := congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ L (monom 1 1)) hcomp
    have h1 : compOp φ hmaps (monom 1 1) = φ :=
      HolOpenDisk.ext_ball fun z hz ↦ by
        rw [compOp_apply φ hmaps (monom 1 1) hz, extendDisc_monom 1 (hmaps hz), pow_one]
    rw [h1, hδ 1] at hval
    exact hval.symm
  refine ⟨α, β, ContinuousLinearMap.ext fun f ↦ HolOpenDisk.ext_ball fun z hz ↦ ?_⟩
  have hTf : T f = (α : ℂ) • Ttilde f := by
    change T f = (α : ℂ) • ((α : ℂ)⁻¹ • T f)
    rw [smul_smul, mul_inv_cancel₀ (Circle.coe_ne_zero α), one_smul]
  rw [hTf, extendDisc_smul, hcomp, compOp_apply φ hmaps f hz, hφ_eq, extendDisc_smul,
    extendDisc_monom 1 hz, pow_one, rotIsoOp_apply]

/-- A continuous `ℂ`-linear endomorphism of `HolUnitDisc` satisfies `IsHolIsometry` if and only if
it is of the form `rotIsoOp α β` for some `α, β : Circle`. -/
theorem isHolIsometry_iff_exists_rotIsoOp (T : HolUnitDisc →L[ℂ] HolUnitDisc) :
    IsHolIsometry T ↔ ∃ α β : Circle, T = rotIsoOp α β := by
  refine ⟨fun hT ↦ ?_, ?_⟩
  · have hr₁ : 0 < discExhaustionRadius 2 := by
      rw [discExhaustionRadius_def]; norm_num
    have hr₁₂ : discExhaustionRadius 2 < discExhaustionRadius 3 := by
      rw [discExhaustionRadius_def, discExhaustionRadius_def]; norm_num
    exact eq_rotIsoOp_of_preserves_two_discSeminorm hr₁ hr₁₂ (discExhaustionRadius_lt_one 3) T
      (fun f ↦ hT f 2) (fun f ↦ hT f 3)
  · rintro ⟨α, β, rfl⟩
    exact IsHolIsometry.rotIsoOp α β

/-- A `ℂ`-linear endomorphism of `HolUnitDisc` (not assumed continuous a priori) is an isometry for
`frechetMinDistOne discExhaustionSeminorm` if and only if it agrees with `rotIsoOp α β` for some
`α, β : Circle`. -/
theorem isometry_holMinDist_iff_exists_rotIsoOp (T : HolUnitDisc →ₗ[ℂ] HolUnitDisc) :
    (∀ f g, Seminorm.frechetMinDistOne discExhaustionSeminorm (T f) (T g) =
      Seminorm.frechetMinDistOne discExhaustionSeminorm f g) ↔
    ∃ α β : Circle, ⇑T = ⇑(rotIsoOp α β) := by
  refine ⟨fun hiso ↦ ?_, ?_⟩
  · let Tc : HolUnitDisc →L[ℂ] HolUnitDisc :=
      { toLinearMap := T, cont := continuous_of_frechetMinDistOne_isometry T hiso }
    obtain ⟨α, β, hTc⟩ :=
      (isHolIsometry_iff_exists_rotIsoOp Tc).mp
        ((isHolIsometry_iff_frechetMinDistOne Tc).mpr hiso)
    exact ⟨α, β, by rw [← hTc]; rfl⟩
  · rintro ⟨α, β, hT⟩ f g
    have hf : T f = rotIsoOp α β f := congrFun hT f
    have hg : T g = rotIsoOp α β g := congrFun hT g
    rw [hf, hg]
    exact frechetMinDistOne_rotIsoOp α β f g

/-- A `ℂ`-linear endomorphism of `HolUnitDisc` (not assumed continuous a priori) is an isometry for
`frechetQuotDistOne discExhaustionSeminorm` if and only if it agrees with `rotIsoOp α β` for some
`α, β : Circle`. -/
theorem isometry_holQuotDist_iff_exists_rotIsoOp (T : HolUnitDisc →ₗ[ℂ] HolUnitDisc) :
    (∀ f g, Seminorm.frechetQuotDistOne discExhaustionSeminorm (T f) (T g) =
      Seminorm.frechetQuotDistOne discExhaustionSeminorm f g) ↔
    ∃ α β : Circle, ⇑T = ⇑(rotIsoOp α β) := by
  refine ⟨fun hiso ↦ ?_, ?_⟩
  · let Tc : HolUnitDisc →L[ℂ] HolUnitDisc :=
      { toLinearMap := T, cont := continuous_of_frechetQuotDistOne_isometry T hiso }
    obtain ⟨α, β, hTc⟩ :=
      (isHolIsometry_iff_exists_rotIsoOp Tc).mp
        ((isHolIsometry_iff_frechetQuotDistOne Tc).mpr hiso)
    exact ⟨α, β, by rw [← hTc]; rfl⟩
  · rintro ⟨α, β, hT⟩ f g
    have hf : T f = rotIsoOp α β f := congrFun hT f
    have hg : T g = rotIsoOp α β g := congrFun hT g
    rw [hf, hg]
    exact frechetQuotDistOne_rotIsoOp α β f g

/-- Every Fréchet isometry of `HolUnitDisc` is an invertible continuous linear operator. -/
theorem IsHolIsometry.isUnit {T : HolUnitDisc →L[ℂ] HolUnitDisc} (hT : IsHolIsometry T) :
    IsUnit T := by
  obtain ⟨α, β, rfl⟩ := (isHolIsometry_iff_exists_rotIsoOp T).mp hT
  exact rotIsoOp_isUnit α β

/-! ### Concrete non-vacuity and single-seminorm sharpness witnesses -/

/-- **Positive two-seminorm witness**: the nontrivial rotation-weighted composition operator
`rotIsoOp ⟨Complex.I, _⟩ (-1)` satisfies all hypotheses of
`eq_rotIsoOp_of_preserves_two_discSeminorm` at radii `r₁ = 1 / 3` and `r₂ = 2 / 3` while being
distinct from `ContinuousLinearMap.id ℂ HolUnitDisc`. -/
theorem rotIsoOp_I_neg_one_two_discSeminorm_witness :
    let αI : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
    let T : HolUnitDisc →L[ℂ] HolUnitDisc := rotIsoOp αI (-1 : Circle)
    let hr₁ : (0 : ℝ) < 1 / 3 := by norm_num
    let hr₁₂ : (1 / 3 : ℝ) < 2 / 3 := by norm_num
    let hr₂ : (2 / 3 : ℝ) < 1 := by norm_num
    (∀ f : HolUnitDisc,
      discSeminorm hr₁.le (hr₁₂.trans hr₂) (T f) =
        discSeminorm hr₁.le (hr₁₂.trans hr₂) f) ∧
    (∀ f : HolUnitDisc,
      discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ (T f) =
        discSeminorm (hr₁.le.trans hr₁₂.le) hr₂ f) ∧
    T ≠ ContinuousLinearMap.id ℂ HolUnitDisc := by
  intro αI T hr₁ hr₁₂ hr₂
  refine ⟨discSeminorm_rotIsoOp _ _ αI (-1), discSeminorm_rotIsoOp _ _ αI (-1), fun h_id ↦ ?_⟩
  have h1 := congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ extendDisc (L 1) 0) h_id
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
  simp only [T, rotIsoOp_apply, mul_zero, extendDisc_one h0, mul_one,
    ContinuousLinearMap.id_apply] at h1
  have him := congrArg Complex.im h1
  simp [αI] at him

/-- **Single-seminorm sharpness counterexample**: the multiplication operator
`T(f)(z) = (2 z) f(z)` (`mulOp ((2 : ℂ) • monom 1 1)`) preserves `discSeminorm` at radius
`r = 1 / 2` (by the maximum modulus principle, since `‖2 z‖ = 1` on `sphere 0 (1 / 2)`), yet fails
to preserve `discSeminorm` at radius `s = 3 / 4` and is not of the form `rotIsoOp α β`. -/
theorem mulOp_two_monom_one_single_discSeminorm_counterexample :
    let T : HolUnitDisc →L[ℂ] HolUnitDisc := mulOp ((2 : ℂ) • monom 1 1)
    (∀ f : HolUnitDisc,
      discSeminorm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) (T f) =
        discSeminorm (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) f) ∧
    ¬ (∀ f : HolUnitDisc,
      discSeminorm (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) (T f) =
        discSeminorm (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num : (3 / 4 : ℝ) < 1) f) ∧
    ¬ ∃ α β : Circle, T = rotIsoOp α β := by
  intro T
  refine ⟨fun f ↦ ?_, fun h34 ↦ ?_, ?_⟩
  · have hs : (0 : ℝ) < 1 / 2 := by norm_num
    have hsr : (1 / 2 : ℝ) < 1 := by norm_num
    have hsph_eq : ∀ z ∈ sphere (0 : ℂ) (1 / 2), ‖extendDisc (T f) z‖ = ‖extendDisc f z‖ := by
      intro z hz
      have hzb : z ∈ ball (0 : ℂ) 1 :=
        closedBall_subset_ball hsr (sphere_subset_closedBall hz)
      have hzn : ‖z‖ = 1 / 2 := mem_sphere_zero_iff_norm.mp hz
      simp only [T, mulOp_apply, extendDisc_mul, extendDisc_smul, extendDisc_monom 1 hzb,
        pow_one, norm_mul, hzn]
      norm_num
    refine le_antisymm ?_ ?_
    · rw [discSeminorm_le_iff_sphere hs hsr]
      intro z hz
      rw [hsph_eq z hz]
      exact norm_apply_le_discSeminorm hs.le hsr f (sphere_subset_closedBall hz)
    · rw [discSeminorm_le_iff_sphere hs hsr]
      intro z hz
      rw [← hsph_eq z hz]
      exact norm_apply_le_discSeminorm hs.le hsr (T f) (sphere_subset_closedBall hz)
  · have h1 := h34 1
    have hT1 : T 1 = (2 : ℂ) • monom 1 1 := by simp [T]
    rw [hT1, map_smul_eq_mul, discSeminorm_monom, discSeminorm_one] at h1
    norm_num at h1
  · rintro ⟨α, β, hrot⟩
    have h0_eq := congrArg (fun L : HolUnitDisc →L[ℂ] HolUnitDisc ↦ extendDisc (L 1) 0) hrot
    have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self zero_lt_one
    simp only [T, mulOp_apply, mul_one, extendDisc_smul, extendDisc_monom 1 h0, pow_one,
      mul_zero, rotIsoOp_apply, extendDisc_one h0] at h0_eq
    exact Circle.coe_ne_zero α h0_eq.symm

end Papers.arxiv_2402_14671

end
