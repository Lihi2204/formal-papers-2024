module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Václav Kryštof, "Functions on a convex set which are both ω-semiconvex and ω-semiconcave II",
arXiv:2403.14901 (v1), https://arxiv.org/abs/2403.14901v1. Original paper copyright (c) 2024 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2403_14901.Defs
public import Papers.arxiv_2403_14901.ModulusEta
public import Papers.arxiv_2403_14901.Semiconvex

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.LeftRight
import Papers.arxiv_2403_14901.Envelope

/-!
# Planar Counterexample Domain and Profile Construction

Planar construction on domains `G_η = {(x, y) ∈ ℝ² | 0 < x ∧ |y| < η(x)}` bounded by a positive
concave profile `η : (0, ∞) → (0, ∞)`:

1. **Planar `η`-domain**: `planarEtaDomain`, openness (`isOpen_planarEtaDomain`),
   and convexity (`Papers.arxiv_2403_14901.convex_planarEtaDomain`).
2. **Semiconvexity criterion for `(x, y) ↦ g(x) y`**:
   `Papers.arxiv_2403_14901.isOmegaSemiconvex_and_semiconcave_mul_snd`.
3. **Existence of planar counterexample functions**:
   `exists_semiconvex_semiconcave_planarEtaDomain` constructs a strictly positive concave
   `C¹` profile `g` via dyadic piecewise-affine interpolation of the right derivative of
   `omegaEtaEnvelope η ω`, giving `f(x, y) = g(x) y` both `ω`-semiconvex and `ω`-semiconcave on
   `G_η` with `f ∉ C^{1,φ}(G_η)` whenever `liminf_{x → ∞} φ(x) / ω_η(x) = 0`.
4. **Ray transfer into `𝒢_2(ω)`**: `Papers.arxiv_2403_14901.inCalG_of_ray_subset_planarEtaDomain`.

## Main declarations

* `planarEtaDomain`, `planarEtaDomain_def`, `mem_planarEtaDomain_iff`,
  `isOpen_planarEtaDomain`, `convex_planarEtaDomain`.
* `Papers.arxiv_2403_14901.isOmegaSemiconvex_and_semiconcave_mul_snd`.
* `Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_planarEtaDomain`.
* `Papers.arxiv_2403_14901.inCalG_of_ray_subset_planarEtaDomain`.

## Source correspondence

Read against `main.tex` (`arXiv:2403.14901v1`):
* Section 4, `\label{le_g1}` (lines 427–481): `Papers.arxiv_2403_14901.planarEtaDomain`,
  `isOpen_planarEtaDomain`, `convex_planarEtaDomain`,
  `Papers.arxiv_2403_14901.isOmegaSemiconvex_and_semiconcave_mul_snd`.
* Section 4, `\label{pr_main}` (lines 594–756):
  `Papers.arxiv_2403_14901.exists_semiconvex_semiconcave_planarEtaDomain`.
* Section 5, proof of `\label{th_main}` Case (a) / `\label{eq_set}` (lines 897–902):
  `Papers.arxiv_2403_14901.inCalG_of_ray_subset_planarEtaDomain`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2403_14901

/-! ### Planar Domain `G_η` -/

section PlanarDomain

/-- The open planar domain `G_η = {(x, y) ∈ ℝ² | 0 < x ∧ |y| < η(x)}`. -/
def planarEtaDomain (η : ℝ → ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ |p 1| < η (p 0)}

/-- Definitional unfolding of `planarEtaDomain`. -/
theorem planarEtaDomain_def (η : ℝ → ℝ) :
    planarEtaDomain η = {p : EuclideanSpace ℝ (Fin 2) | 0 < p 0 ∧ |p 1| < η (p 0)} := by rfl

@[simp, grind =]
theorem mem_planarEtaDomain_iff {η : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ planarEtaDomain η ↔ 0 < p 0 ∧ |p 1| < η (p 0) := Iff.rfl

/-- If `η` is concave on `(0, ∞)`, then `planarEtaDomain η` is open in `ℝ²`. -/
theorem isOpen_planarEtaDomain {η : ℝ → ℝ} (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) :
    IsOpen (planarEtaDomain η) := by
  rw [isOpen_iff_mem_nhds]; intro p hp; rw [mem_planarEtaDomain_iff] at hp
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hη_contAt : ContinuousAt η (p₀ p) :=
    (hη_conc.continuousOn isOpen_Ioi).continuousAt (isOpen_Ioi.mem_nhds hp.1)
  have hcont_gap : ContinuousAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ η (p₀ q) - |p₁ q|) p :=
    (hη_contAt.comp p₀.continuous.continuousAt).sub p₁.continuous.abs.continuousAt
  filter_upwards [p₀.continuous.continuousAt.tendsto (Ioi_mem_nhds hp.1),
    hcont_gap.tendsto (Ioi_mem_nhds (sub_pos.mpr hp.2))] with q hq0 hq_gap
  exact ⟨hq0, sub_pos.mp hq_gap⟩

/-- If `η` is concave on `(0, ∞)`, then `planarEtaDomain η` is convex. -/
theorem convex_planarEtaDomain {η : ℝ → ℝ} (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) :
    Convex ℝ (planarEtaDomain η) := by
  intro p hp q hq a b ha hb hab; rw [mem_planarEtaDomain_iff] at hp hq ⊢
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hq
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · have ha1 : a = 1 := by linarith
    subst ha1; simpa using hp
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  refine ⟨add_pos (mul_pos ha_pos hp.1) (mul_pos hb_pos hq.1), ?_⟩
  have habs : |a * p 1 + b * q 1| ≤ a * |p 1| + b * |q 1| :=
    (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_pos ha_pos, abs_of_pos hb_pos])
  have hconc := hη_conc.2 hp.1 hq.1 ha hb hab; simp only [smul_eq_mul] at hconc
  exact habs.trans_lt ((add_lt_add (mul_lt_mul_of_pos_left hp.2 ha_pos)
    (mul_lt_mul_of_pos_left hq.2 hb_pos)).trans_le hconc)

end PlanarDomain

/-! ### Semiconvexity Criterion for `(x, y) ↦ g(x) y` -/

section MulSndSemiconvex

private lemma hasFDerivAt_mul_snd {g : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g (p 0)) :
    HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 0) * q 1)
      ((deriv g (p 0) * p 1) • (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
        + g (p 0) • (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) p := by
  let p₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let p₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)
  have hg_comp : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 0))
      (deriv g (p 0) • p₀) p := hg.hasDerivAt.comp_hasFDerivAt p p₀.hasFDerivAt
  have h1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1) p₁ p := p₁.hasFDerivAt
  have hmul := hg_comp.mul h1
  rwa [show g (p 0) • p₁ + p 1 • (deriv g (p 0) • p₀) =
      (deriv g (p 0) * p 1) • p₀ + g (p 0) • p₁ by
    ext v; simp only [add_apply, smul_apply, smul_eq_mul]; ring] at hmul

private lemma fderiv_mul_snd_apply {g : ℝ → ℝ} {p : EuclideanSpace ℝ (Fin 2)}
    (hg : DifferentiableAt ℝ g (p 0)) (v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 0) * q 1) p v =
      (deriv g (p 0) * p 1) * v 0 + g (p 0) * v 1 := by
  rw [(hasFDerivAt_mul_snd hg).fderiv]; rfl

private lemma fderiv_mul_snd_single_zero {g : ℝ → ℝ} {x : ℝ} (hg : DifferentiableAt ℝ g x) :
    fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 0) * q 1)
      (EuclideanSpace.single (0 : Fin 2) x) (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) = g x := by
  have hx0 : (EuclideanSpace.single (0 : Fin 2) x) 0 = x := by simp [EuclideanSpace.single]
  have hx1 : (EuclideanSpace.single (0 : Fin 2) x) 1 = 0 := by simp [EuclideanSpace.single]
  have he0 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 0 = 0 := by simp [EuclideanSpace.single]
  have he1 : (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) 1 = 1 := by simp [EuclideanSpace.single]
  rw [fderiv_mul_snd_apply (hx0.symm ▸ hg), hx0, hx1, he0, he1]; ring

private lemma fderiv_mul_snd_sub_le_of_nonneg {η ω g : ℝ → ℝ} {C : ℝ}
    (hη : ∀ x > 0, 0 < η x) (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η)
    (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x) (hC : 0 < C)
    (hg1 : ∀ x > 0, ∀ h > 0, |g (x + h) - g x| ≤ C * max 1 (h / η (x + h)) * ω h)
    (hg2 : ∀ x > 0, η x * |deriv g x| ≤ C * ω (η x))
    (hg3 : ∀ x > 0, ∀ h > 0, η x * |deriv g x - deriv g (x + h)| ≤ C * ω h)
    {p v : EuclideanSpace ℝ (Fin 2)} (hp : p ∈ planarEtaDomain η)
    (hpv : p + v ∈ planarEtaDomain η) (hv0 : 0 ≤ v 0) :
    |fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 0) * q 1) (p + v) v -
      fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 0) * q 1) p v| ≤
        5 * C * ‖v‖ * ω ‖v‖ := by
  rw [mem_planarEtaDomain_iff] at hp hpv
  set x : ℝ := p 0; set y : ℝ := p 1; set h : ℝ := v 0; set k : ℝ := v 1
  have hxh_eq : (p + v) 0 = x + h := by simp [x, h]
  have hyk_eq : (p + v) 1 = y + k := by simp [y, k]
  have hxh_pos : 0 < x + h := hxh_eq ▸ hpv.1
  have hyk_lt : |y + k| < η (x + h) := by have h2 := hpv.2; rwa [hxh_eq, hyk_eq] at h2
  have hη_mono := concaveOn_Ioi_monotoneOn hη_conc (fun t ht ↦ (hη t ht).le)
  have hω_anti := concaveOn_Ici_div_antitoneOn hω_conc (fun t ht ↦ hω.nonneg ht)
  have hh_le_norm : h ≤ ‖v‖ := by
    have h1 : |h| ≤ ‖v‖ := by simpa [h, Real.norm_eq_abs] using PiLp.norm_apply_le v (0 : Fin 2)
    rwa [abs_of_nonneg hv0] at h1
  have hk_le_norm : |k| ≤ ‖v‖ := by
    simpa [k, Real.norm_eq_abs] using PiLp.norm_apply_le v (1 : Fin 2)
  have hωh_le : ω h ≤ ω ‖v‖ := hω.mono hv0 (norm_nonneg v) hh_le_norm
  have hωk_le : ω |k| ≤ ω ‖v‖ := hω.mono (abs_nonneg k) (norm_nonneg v) hk_le_norm
  have hk_le_two_η : |k| ≤ 2 * η (x + h) := by
    have htri : |k| ≤ |y + k| + |y| := by simpa only [add_sub_cancel_left] using abs_sub (y + k) y
    linarith [hp.2, hη_mono hp.1 hxh_pos (by linarith)]
  have hηxh_pos : 0 < η (x + h) := hη (x + h) hxh_pos
  have hterm_k_deriv : |k| * |deriv g (x + h)| ≤ 2 * C * ω |k| := by
    rcases eq_or_ne k 0 with hk0 | hk_ne
    · simp [hk0, hω.map_zero]
    · have hk_pos : 0 < |k| := abs_pos.mpr hk_ne
      have hg2_step : |deriv g (x + h)| ≤ C * (ω (η (x + h)) / η (x + h)) := by
        have hm := hg2 (x + h) hxh_pos; rw [mul_comm] at hm
        linarith [(le_div_iff₀ hηxh_pos).mpr hm,
          show C * ω (η (x + h)) / η (x + h) = C * (ω (η (x + h)) / η (x + h)) by ring]
      have hratio := hω_anti (half_pos hk_pos) hηxh_pos (by linarith)
      calc
        |k| * |deriv g (x + h)| ≤ |k| * (C * (ω (|k| / 2) / (|k| / 2))) :=
          mul_le_mul_of_nonneg_left (hg2_step.trans (mul_le_mul_of_nonneg_left hratio hC.le))
            hk_pos.le
        _ = 2 * C * ω (|k| / 2) := by field_simp [hk_pos.ne']
        _ ≤ 2 * C * ω |k| := mul_le_mul_of_nonneg_left
          (hω.mono (half_pos hk_pos).le hk_pos.le (by linarith)) (by positivity)
  have hterm_y_deriv : |y| * |deriv g (x + h) - deriv g x| ≤ C * ω h := by
    rcases eq_or_lt_of_le hv0 with hh0 | hh_pos
    · simp [← hh0, hω.map_zero]
    · rw [abs_sub_comm]
      exact (mul_le_mul_of_nonneg_right hp.2.le (abs_nonneg _)).trans (hg3 x hp.1 h hh_pos)
  have hpart_x : h * |deriv g (x + h) * (y + k) - deriv g x * y| ≤ 3 * C * ‖v‖ * ω ‖v‖ := by
    have habs_le : |deriv g (x + h) * (y + k) - deriv g x * y| ≤ 3 * C * ω ‖v‖ := by
      rw [show deriv g (x + h) * (y + k) - deriv g x * y =
        y * (deriv g (x + h) - deriv g x) + k * deriv g (x + h) by ring]
      have htri := abs_add_le (y * (deriv g (x + h) - deriv g x)) (k * deriv g (x + h))
      rw [abs_mul, abs_mul] at htri
      linarith [mul_le_mul_of_nonneg_left hωh_le hC.le,
        mul_le_mul_of_nonneg_left hωk_le (show 0 ≤ 2 * C by positivity)]
    exact (mul_le_mul hh_le_norm habs_le (abs_nonneg _) (norm_nonneg v)).trans_eq (by ring)
  have hpart_y : |k| * |g (x + h) - g x| ≤ 2 * C * ‖v‖ * ω ‖v‖ := by
    rcases eq_or_lt_of_le hv0 with hh0 | hh_pos
    · rw [show |k| * |g (x + h) - g x| = 0 by simp [← hh0]]
      exact mul_nonneg (mul_nonneg (by positivity) (norm_nonneg v)) (hω.nonneg (norm_nonneg v))
    · have hk_max : |k| * max 1 (h / η (x + h)) ≤ 2 * ‖v‖ := by
        rw [mul_max_of_nonneg _ _ (abs_nonneg k), mul_one]
        refine max_le (by linarith [norm_nonneg v]) ?_
        have hdiv : |k| / η (x + h) ≤ 2 := (div_le_iff₀ hηxh_pos).mpr (by linarith)
        nlinarith [mul_le_mul_of_nonneg_right hdiv hh_pos.le,
          show |k| * (h / η (x + h)) = (|k| / η (x + h)) * h by ring]
      calc
        |k| * |g (x + h) - g x| ≤ C * (|k| * max 1 (h / η (x + h))) * ω h := by
          linarith [mul_le_mul_of_nonneg_left (hg1 x hp.1 h hh_pos) (abs_nonneg k)]
        _ ≤ C * (2 * ‖v‖) * ω ‖v‖ := mul_le_mul (mul_le_mul_of_nonneg_left hk_max hC.le) hωh_le
          (hω.nonneg hh_pos.le) (mul_nonneg hC.le (by positivity))
        _ = 2 * C * ‖v‖ * ω ‖v‖ := by ring
  rw [fderiv_mul_snd_apply (hg_diff ((p + v) 0) (hxh_eq ▸ hxh_pos)),
    fderiv_mul_snd_apply (hg_diff (p 0) hp.1), hxh_eq, hyk_eq,
    show ((deriv g (x + h) * (y + k)) * h + g (x + h) * k) - ((deriv g x * y) * h + g x * k) =
      h * (deriv g (x + h) * (y + k) - deriv g x * y) + k * (g (x + h) - g x) by ring]
  have htri := abs_add_le (h * (deriv g (x + h) * (y + k) - deriv g x * y)) (k * (g (x + h) - g x))
  rw [abs_mul, abs_mul, abs_of_nonneg hv0] at htri; linarith

/-- If `η : (0, ∞) → (0, ∞)` and a modulus `ω` are concave, `g : (0, ∞) → ℝ` is differentiable,
`C > 0`, and `g` satisfies `|g(x + h) - g(x)| ≤ C * max 1 (h / η(x + h)) * ω(h)`,
`η(x) * |g'(x)| ≤ C * ω(η(x))`, and `η(x) * |g'(x) - g'(x + h)| ≤ C * ω(h)` for all `x, h > 0`,
then `(x, y) ↦ g(x) y` is both `(5 * C * ω)`-semiconvex and `(5 * C * ω)`-semiconcave on
`planarEtaDomain η`. -/
theorem isOmegaSemiconvex_and_semiconcave_mul_snd {η ω g : ℝ → ℝ} {C : ℝ}
    (hη : ∀ x > 0, 0 < η x) (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η)
    (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (hg_diff : ∀ x > 0, DifferentiableAt ℝ g x) (hC : 0 < C)
    (hg1 : ∀ x > 0, ∀ h > 0, |g (x + h) - g x| ≤ C * max 1 (h / η (x + h)) * ω h)
    (hg2 : ∀ x > 0, η x * |deriv g x| ≤ C * ω (η x))
    (hg3 : ∀ x > 0, ∀ h > 0, η x * |deriv g x - deriv g (x + h)| ≤ C * ω h) :
    IsOmegaSemiconvexOn (planarEtaDomain η) (fun t ↦ 5 * C * ω t)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1) ∧
    IsOmegaSemiconcaveOn (planarEtaDomain η) (fun t ↦ 5 * C * ω t)
      (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1) := by
  refine isOmegaSemiconvex_and_semiconcave_of_fderiv_sub_le (convex_planarEtaDomain hη_conc)
    (hω.const_mul (by positivity : 0 ≤ 5 * C))
    (fun p hp ↦ (hasFDerivAt_mul_snd (hg_diff (p 0) hp.1)).differentiableAt) fun p hp v hpv ↦ ?_
  have hgoal :
      |fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 0) * q 1) (p + v) v -
        fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 2) ↦ g (q 0) * q 1) p v| ≤
          5 * C * ‖v‖ * ω ‖v‖ := by
    rcases le_or_gt 0 (v 0) with hv0 | hv0
    · exact fderiv_mul_snd_sub_le_of_nonneg hη hη_conc hω hω_conc hg_diff hC hg1 hg2 hg3 hp hpv hv0
    · have hsym := fderiv_mul_snd_sub_le_of_nonneg hη hη_conc hω hω_conc hg_diff hC hg1 hg2 hg3
        hpv (by simpa using hp) (show 0 ≤ (-v) 0 by simp [hv0.le])
      rw [show (p + v) + (-v) = p by abel, map_neg, map_neg, norm_neg] at hsym
      simpa only [neg_sub_neg] using hsym
  linarith

end MulSndSemiconvex

/-! ### Right Derivative of Concave Moduli and Fundamental Theorem of Calculus -/

section RightDeriv

private noncomputable def rightDeriv (ψ : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup { s : ℝ | ∃ y > x, s = (ψ y - ψ x) / (y - x) }

private lemma secant_le_rightDeriv {ψ : ℝ → ℝ} (hψ_conc : ConcaveOn ℝ (Set.Ici 0) ψ)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    (ψ y - ψ x) / (y - x) ≤ rightDeriv ψ x := by
  refine le_csSup ⟨(ψ x - ψ 0) / (x - 0), ?_⟩ ⟨y, hxy, rfl⟩
  rintro s ⟨z, hz, rfl⟩
  exact hψ_conc.slope_anti_adjacent (le_refl (0 : ℝ)) (by linarith : (0 : ℝ) ≤ z) hx hz

private lemma rightDeriv_le_secant {ψ : ℝ → ℝ} (hψ_conc : ConcaveOn ℝ (Set.Ici 0) ψ)
    {u x : ℝ} (hu : 0 ≤ u) (hux : u < x) :
    rightDeriv ψ x ≤ (ψ x - ψ u) / (x - u) := by
  refine csSup_le ⟨(ψ (x + 1) - ψ x) / ((x + 1) - x), x + 1, by linarith, rfl⟩ ?_
  rintro s ⟨y, hxy, rfl⟩
  exact hψ_conc.slope_anti_adjacent hu (by linarith : (0 : ℝ) ≤ y) hux hxy

private lemma rightDeriv_nonneg {ψ : ℝ → ℝ} (hψ_mod : IsModulus ψ)
    (hψ_conc : ConcaveOn ℝ (Set.Ici 0) ψ) {x : ℝ} (hx : 0 < x) :
    0 ≤ rightDeriv ψ x :=
  (div_nonneg (sub_nonneg.mpr (hψ_mod.mono hx.le (show 0 ≤ x + 1 by linarith) (by linarith)))
    (by linarith)).trans (secant_le_rightDeriv hψ_conc hx (by linarith))

private lemma antitoneOn_rightDeriv {ψ : ℝ → ℝ} (hψ_conc : ConcaveOn ℝ (Set.Ici 0) ψ) :
    AntitoneOn (rightDeriv ψ) (Set.Ioi 0) := fun x hx _ _ hxy ↦ by
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · exact le_rfl
  · exact (rightDeriv_le_secant hψ_conc (mem_Ioi.mp hx).le hlt).trans
      (secant_le_rightDeriv hψ_conc hx hlt)

private lemma sum_range_sub_eq (u : ℕ → ℝ) :
    ∀ n : ℕ, ∑ k ∈ Finset.range n, (u (k + 1) - u k) = u n - u 0
  | 0 => by simp
  | n + 1 => by rw [Finset.sum_range_succ, sum_range_sub_eq u n]; ring

private lemma integral_rightDeriv_eq_sub {ψ : ℝ → ℝ} (hψ_conc : ConcaveOn ℝ (Set.Ici 0) ψ)
    {u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    ∫ t in u..v, rightDeriv ψ t = ψ v - ψ u := by
  rcases eq_or_lt_of_le huv with rfl | hlt
  · simp
  have hd_anti := antitoneOn_rightDeriv hψ_conc
  suffices hzero : |(∫ t in u..v, rightDeriv ψ t) - (ψ v - ψ u)| ≤ 0 by
    linarith [abs_nonpos_iff.mp hzero]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_; rw [zero_add]
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((v - u) * (rightDeriv ψ u - rightDeriv ψ v) / ε)
  let N : ℕ := N₀ + 1; have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let h : ℝ := (v - u) / (N : ℝ); have hh_pos : 0 < h := div_pos (sub_pos.mpr hlt) hN_pos
  let pts : ℕ → ℝ := fun k ↦ u + (k : ℝ) * h
  have hpts_zero : pts 0 = u := by simp [pts]
  have hpts_N : pts N = v := by dsimp only [pts, h]; rw [mul_div_cancel₀ _ hN_pos.ne']; ring
  have hpts_pos : ∀ k : ℕ, 0 < pts k := fun k ↦
    add_pos_of_pos_of_nonneg hu (mul_nonneg (Nat.cast_nonneg k) hh_pos.le)
  have hpts_step : ∀ k : ℕ, pts (k + 1) - pts k = h := fun k ↦ by dsimp only [pts]; push_cast; ring
  have hpts_lt : ∀ k : ℕ, pts k < pts (k + 1) := fun k ↦ by linarith [hpts_step k]
  have hint : ∀ k < N, IntervalIntegrable (rightDeriv ψ) volume (pts k) (pts (k + 1)) := fun k _ ↦
    (hd_anti.mono fun s hs ↦ lt_of_lt_of_le (hpts_pos k)
      ((Set.uIcc_of_le (hpts_lt k).le ▸ hs).1)).intervalIntegrable
  have hsum_int : ∑ k ∈ Finset.range N, ∫ t in (pts k)..(pts (k + 1)), rightDeriv ψ t =
      ∫ t in u..v, rightDeriv ψ t := by
    rw [intervalIntegral.sum_integral_adjacent_intervals hint, hpts_zero, hpts_N]
  have hsum_ψ : ∑ k ∈ Finset.range N, (ψ (pts (k + 1)) - ψ (pts k)) = ψ v - ψ u := by
    rw [sum_range_sub_eq (fun k ↦ ψ (pts k)) N, hpts_N, hpts_zero]
  have hstep_err : ∀ k ∈ Finset.range N,
      |(∫ t in (pts k)..(pts (k + 1)), rightDeriv ψ t) - (ψ (pts (k + 1)) - ψ (pts k))| ≤
        h * ((-rightDeriv ψ (pts (k + 1))) - (-rightDeriv ψ (pts k))) := by
    intro k hk; have hk_lt : k < N := Finset.mem_range.mp hk
    have hψ_lo : h * rightDeriv ψ (pts (k + 1)) ≤ ψ (pts (k + 1)) - ψ (pts k) := by
      have hm := mul_le_mul_of_nonneg_left
        (rightDeriv_le_secant hψ_conc (hpts_pos k).le (hpts_lt k)) hh_pos.le
      rwa [hpts_step k, mul_div_cancel₀ _ hh_pos.ne'] at hm
    have hψ_hi : ψ (pts (k + 1)) - ψ (pts k) ≤ h * rightDeriv ψ (pts k) := by
      have hm := mul_le_mul_of_nonneg_left
        (secant_le_rightDeriv hψ_conc (hpts_pos k) (hpts_lt k)) hh_pos.le
      rwa [hpts_step k, mul_div_cancel₀ _ hh_pos.ne'] at hm
    have hint_lo :
        h * rightDeriv ψ (pts (k + 1)) ≤ ∫ t in (pts k)..(pts (k + 1)), rightDeriv ψ t := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul, hpts_step k] using
        intervalIntegral.integral_mono_on (hpts_lt k).le intervalIntegrable_const (hint k hk_lt)
          fun s hs ↦ hd_anti (lt_of_lt_of_le (hpts_pos k) hs.1) (hpts_pos (k + 1)) hs.2
    have hint_hi :
        ∫ t in (pts k)..(pts (k + 1)), rightDeriv ψ t ≤ h * rightDeriv ψ (pts k) := by
      simpa only [intervalIntegral.integral_const, smul_eq_mul, hpts_step k] using
        intervalIntegral.integral_mono_on (hpts_lt k).le (hint k hk_lt) intervalIntegrable_const
          fun s hs ↦ hd_anti (hpts_pos k) (lt_of_lt_of_le (hpts_pos k) hs.1) hs.1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have htot : |(∫ t in u..v, rightDeriv ψ t) - (ψ v - ψ u)| ≤
      h * (rightDeriv ψ u - rightDeriv ψ v) := by
    rw [← hsum_int, ← hsum_ψ, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep_err).trans_eq ?_)
    rw [← Finset.mul_sum, sum_range_sub_eq (fun k ↦ -rightDeriv ψ (pts k)) N, hpts_zero, hpts_N]
    ring
  have hwidth_lt : h * (rightDeriv ψ u - rightDeriv ψ v) < ε := by
    dsimp only [h]; rw [div_mul_eq_mul_div, div_lt_iff₀ hN_pos]
    have hN₀_lt : (N₀ : ℝ) < (N : ℝ) := by dsimp only [N]; push_cast; linarith
    linarith [(div_lt_iff₀ hε).mp (hN₀.trans hN₀_lt)]
  exact htot.trans hwidth_lt.le

end RightDeriv

/-! ### Dyadic Piecewise-Affine Interpolation -/

section DyadicInterp

private noncomputable def dyadicPiece (d : ℝ → ℝ) (a : ℝ) (k : ℕ) (x : ℝ) : ℝ :=
  d ((2 : ℝ) ^ k * a) -
    ((d ((2 : ℝ) ^ k * a) - d ((2 : ℝ) ^ (k + 1) * a)) / ((2 : ℝ) ^ k * a)) *
      (x - (2 : ℝ) ^ k * a)

private lemma dyadicPiece_continuous (d : ℝ → ℝ) (a : ℝ) (k : ℕ) :
    Continuous (dyadicPiece d a k) := by
  unfold dyadicPiece
  exact continuous_const.sub (continuous_const.mul (continuous_id.sub continuous_const))

private lemma exists_dyadic_upper {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ n : ℕ, x ≤ (2 : ℝ) ^ n * a := by
  refine ⟨⌈max 0 (x / a)⌉₊, ?_⟩
  have hx_le : x / a ≤ (⌈max 0 (x / a)⌉₊ : ℝ) := (le_max_right 0 (x / a)).trans (Nat.le_ceil _)
  have hK_lt : (⌈max 0 (x / a)⌉₊ : ℝ) < (2 : ℝ) ^ ⌈max 0 (x / a)⌉₊ := by
    exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
  have hmul := mul_le_mul_of_nonneg_right (hx_le.trans hK_lt.le) ha.le
  rwa [div_mul_cancel₀ x ha.ne'] at hmul

private lemma exists_dyadic_Ioc {a x : ℝ} (ha : 0 < a) (hx : a < x) :
    ∃ k : ℕ, (2 : ℝ) ^ k * a < x ∧ x ≤ (2 : ℝ) ^ (k + 1) * a := by
  have aux : ∀ n : ℕ, x ≤ (2 : ℝ) ^ n * a →
      ∃ k : ℕ, (2 : ℝ) ^ k * a < x ∧ x ≤ (2 : ℝ) ^ (k + 1) * a := by
    intro n; induction n with
    | zero => intro hle; exact absurd (hx.trans_le (by simpa using hle)) (lt_irrefl a)
    | succ m ih =>
      intro hle; rcases le_or_gt x ((2 : ℝ) ^ m * a) with hm | hm
      · exact ih hm
      · exact ⟨m, hm, hle⟩
  obtain ⟨n, hn⟩ := exists_dyadic_upper ha x; exact aux n hn

private noncomputable def dyadicIndexAux (a x : ℝ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => if x ≤ (2 : ℝ) ^ m * a then dyadicIndexAux a x m else m

private lemma dyadicIndexAux_eq {a x : ℝ} (ha : 0 < a) {k : ℕ}
    (hk1 : (2 : ℝ) ^ k * a < x) (hk2 : x ≤ (2 : ℝ) ^ (k + 1) * a) :
    ∀ n : ℕ, k < n → dyadicIndexAux a x n = k
  | 0, hlt => absurd hlt (Nat.not_lt_zero k)
  | m + 1, hlt => by
      dsimp only [dyadicIndexAux]
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with rfl | hkm
      · exact ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt hk1 hle).elim
      · have hpow : (2 : ℝ) ^ (k + 1) ≤ (2 : ℝ) ^ m :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.succ_le_of_lt hkm)
        rw [ite_eq_left_iff.mpr fun hnot ↦
          (hnot (hk2.trans (mul_le_mul_of_nonneg_right hpow ha.le))).elim]
        exact dyadicIndexAux_eq ha hk1 hk2 m hkm

private noncomputable def dyadicDelta (d : ℝ → ℝ) (a x : ℝ) : ℝ :=
  if x ≤ a then d a else dyadicPiece d a (dyadicIndexAux a x (⌈x / a⌉₊ + 1)) x

private lemma dyadicDelta_of_le (d : ℝ → ℝ) {a x : ℝ} (hx : x ≤ a) :
    dyadicDelta d a x = d a := ite_eq_left_iff.mpr fun hnot ↦ (hnot hx).elim

private lemma dyadicDelta_eq_dyadicPiece (d : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (k : ℕ) {x : ℝ}
    (hx : x ∈ Set.Icc ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ (k + 1) * a)) :
    dyadicDelta d a x = dyadicPiece d a k x := by
  have hIoc : ∀ {m : ℕ} {z : ℝ}, (2 : ℝ) ^ m * a < z → z ≤ (2 : ℝ) ^ (m + 1) * a →
      dyadicDelta d a z = dyadicPiece d a m z := fun {m z} hm1 hm2 ↦ by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    have ha_lt : a < z := lt_of_le_of_lt (by nlinarith) hm1
    have hlt_pow : (m : ℝ) < (2 : ℝ) ^ m := by
      exact_mod_cast Nat.lt_pow_self (by norm_num : 1 < 2)
    have hm_lt_ceil : m < ⌈z / a⌉₊ := by
      exact_mod_cast (hlt_pow.trans ((lt_div_iff₀ ha).mpr hm1)).trans_le (Nat.le_ceil _)
    dsimp only [dyadicDelta]
    rw [ite_eq_right_iff.mpr fun hle ↦ (not_le_of_gt ha_lt hle).elim,
      dyadicIndexAux_eq ha hm1 hm2 _ (by omega)]
  rcases eq_or_lt_of_le hx.1 with hx_eq | hlt
  · subst hx_eq; rcases k with _ | m
    · simp [dyadicPiece, dyadicDelta_of_le d le_rfl]
    · have h2m : 0 < (2 : ℝ) ^ m * a := by positivity
      rw [hIoc (by linarith [show (2 : ℝ) ^ (m + 1) * a = 2 * ((2 : ℝ) ^ m * a) by ring]) le_rfl]
      dsimp only [dyadicPiece]
      rw [show (2 : ℝ) ^ (m + 1) * a - (2 : ℝ) ^ m * a = (2 : ℝ) ^ m * a by ring,
        div_mul_cancel₀ _ h2m.ne']; ring
  · exact hIoc hlt hx.2

private lemma dyadicDelta_breakpoint (d : ℝ → ℝ) {a : ℝ} (ha : 0 < a) (k : ℕ) :
    dyadicDelta d a ((2 : ℝ) ^ k * a) = d ((2 : ℝ) ^ k * a) := by
  have h2ka : 0 < (2 : ℝ) ^ k * a := by positivity
  rw [dyadicDelta_eq_dyadicPiece d ha k
    ⟨le_rfl, by linarith [show (2 : ℝ) ^ (k + 1) * a = 2 * ((2 : ℝ) ^ k * a) by ring]⟩]
  simp [dyadicPiece]

private lemma continuous_dyadicDelta (d : ℝ → ℝ) {a : ℝ} (ha : 0 < a) :
    Continuous (dyadicDelta d a) := by
  rw [continuous_iff_continuousAt]; intro x₀
  rcases lt_trichotomy x₀ a with hx₀ | hx₀_eq | hx₀
  · refine (continuousAt_const (y := d a)).congr ?_
    filter_upwards [Iio_mem_nhds hx₀] with x hx using (dyadicDelta_of_le d hx.le).symm
  · rw [hx₀_eq, continuousAt_iff_continuous_left_right]
    have ha_lt : a < (2 : ℝ) ^ (0 + 1) * a := by simp; linarith
    refine ⟨(continuousWithinAt_const (b := d a)).congr (fun x hx ↦ dyadicDelta_of_le d hx)
      (dyadicDelta_of_le d le_rfl),
      (dyadicPiece_continuous d a 0).continuousWithinAt.congr_of_eventuallyEq ?_
        (dyadicDelta_eq_dyadicPiece d ha 0 ⟨by simp, ha_lt.le⟩)⟩
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds ha_lt)] with x hx1 hx2
    exact dyadicDelta_eq_dyadicPiece d ha 0 ⟨by simpa using hx1, hx2.le⟩
  · obtain ⟨k, hk1, hk2⟩ := exists_dyadic_Ioc ha hx₀
    rcases eq_or_lt_of_le hk2 with rfl | hlt_hi
    · rw [continuousAt_iff_continuous_left_right]
      set bpt : ℝ := (2 : ℝ) ^ (k + 1) * a
      have hbpt_pos : 0 < bpt := by positivity
      have hbpt_lt : bpt < (2 : ℝ) ^ (k + 2) * a := by
        linarith [show (2 : ℝ) ^ (k + 2) * a = 2 * bpt by dsimp only [bpt]; ring]
      refine ⟨(dyadicPiece_continuous d a k).continuousWithinAt.congr_of_eventuallyEq ?_
        (dyadicDelta_eq_dyadicPiece d ha k ⟨hk1.le, le_rfl⟩),
        (dyadicPiece_continuous d a (k + 1)).continuousWithinAt.congr_of_eventuallyEq ?_
          (dyadicDelta_eq_dyadicPiece d ha (k + 1) ⟨le_rfl, hbpt_lt.le⟩)⟩
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hk1)] with x hx1 hx2
        exact dyadicDelta_eq_dyadicPiece d ha k ⟨hx2.le, hx1⟩
      · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hbpt_lt)]
          with x hx1 hx2 using dyadicDelta_eq_dyadicPiece d ha (k + 1) ⟨hx1, hx2.le⟩
    · refine (dyadicPiece_continuous d a k).continuousAt.congr ?_
      filter_upwards [Ioo_mem_nhds hk1 hlt_hi] with x hx
      exact (dyadicDelta_eq_dyadicPiece d ha k ⟨hx.1.le, hx.2.le⟩).symm

private lemma antitone_dyadicDelta {d : ℝ → ℝ} (hd_anti : AntitoneOn d (Set.Ioi 0))
    {a : ℝ} (ha : 0 < a) :
    Antitone (dyadicDelta d a) := by
  have hshell : ∀ k : ℕ,
      AntitoneOn (dyadicDelta d a) (Set.Icc ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ (k + 1) * a)) := by
    intro k u hu v hv huv
    rw [dyadicDelta_eq_dyadicPiece d ha k hu, dyadicDelta_eq_dyadicPiece d ha k hv]
    have h2ka_pos : 0 < (2 : ℝ) ^ k * a := by positivity
    have hd_le := hd_anti h2ka_pos (by positivity : 0 < (2 : ℝ) ^ (k + 1) * a)
      (by linarith [show (2 : ℝ) ^ (k + 1) * a = 2 * ((2 : ℝ) ^ k * a) by ring])
    have hsub : dyadicPiece d a k u - dyadicPiece d a k v =
        ((d ((2 : ℝ) ^ k * a) - d ((2 : ℝ) ^ (k + 1) * a)) / ((2 : ℝ) ^ k * a)) * (v - u) := by
      dsimp only [dyadicPiece]; ring
    linarith [mul_nonneg (div_nonneg (sub_nonneg.mpr hd_le) h2ka_pos.le) (sub_nonneg.mpr huv)]
  have hIic : ∀ n : ℕ, AntitoneOn (dyadicDelta d a) (Set.Iic ((2 : ℝ) ^ n * a)) := by
    intro n; induction n with
    | zero =>
      intro u hu v hv _
      simp only [Set.mem_Iic, pow_zero, one_mul] at hu hv
      rw [dyadicDelta_of_le d hv, dyadicDelta_of_le d hu]
    | succ m ih =>
      intro u hu v hv huv; set mid : ℝ := (2 : ℝ) ^ m * a
      rcases le_total v mid with hvm | hmv
      · exact ih (huv.trans hvm) hvm huv
      · rcases le_total mid u with hmu | hum
        · exact hshell m ⟨hmu, huv.trans hv⟩ ⟨hmv, hv⟩ huv
        · exact (hshell m ⟨le_rfl, hmv.trans hv⟩ ⟨hmv, hv⟩ hmv).trans (ih hum le_rfl hum)
  intro u v huv; obtain ⟨n, hn⟩ := exists_dyadic_upper ha v; exact hIic n (huv.trans hn) hn huv

private lemma dyadicDelta_nonneg {d : ℝ → ℝ} (hd_anti : AntitoneOn d (Set.Ioi 0))
    (hd_nonneg : ∀ s > 0, 0 ≤ d s) {a : ℝ} (ha : 0 < a) (x : ℝ) :
    0 ≤ dyadicDelta d a x := by
  obtain ⟨n, hn⟩ := exists_dyadic_upper ha x
  exact (hd_nonneg _ (by positivity)).trans
    ((dyadicDelta_breakpoint d ha n).symm.trans_le (antitone_dyadicDelta hd_anti ha hn))

private lemma dyadicDelta_bounds {d : ℝ → ℝ} (hd_anti : AntitoneOn d (Set.Ioi 0))
    {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : a ≤ x) :
    d (2 * x) ≤ dyadicDelta d a x ∧ dyadicDelta d a x ≤ d (x / 2) := by
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, x ∈ Set.Icc ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ (k + 1) * a) := by
    rcases eq_or_lt_of_le hx with hx_eq | hlt
    · exact ⟨0, by simp [← hx_eq], by simp [← hx_eq]; linarith⟩
    · obtain ⟨k, h1, h2⟩ := exists_dyadic_Ioc ha hlt; exact ⟨k, h1.le, h2⟩
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx
  have h2ka_pos : 0 < (2 : ℝ) ^ k * a := by positivity
  have h2k1a_pos : 0 < (2 : ℝ) ^ (k + 1) * a := by positivity
  have h2k1_eq : (2 : ℝ) ^ (k + 1) * a = 2 * ((2 : ℝ) ^ k * a) := by ring
  exact ⟨(hd_anti h2k1a_pos (mul_pos zero_lt_two hx_pos) (by linarith)).trans
    ((dyadicDelta_breakpoint d ha (k + 1)).symm.trans_le (antitone_dyadicDelta hd_anti ha hk2)),
    (antitone_dyadicDelta hd_anti ha hk1).trans
      ((dyadicDelta_breakpoint d ha k).trans_le (hd_anti (half_pos hx_pos) h2ka_pos (by linarith)))⟩

end DyadicInterp

/-! ### Planar Profile Construction and Divergence Along Horizontal Rays -/

section ProfileEstimates

private noncomputable def planarProfile (d : ℝ → ℝ) (a b x : ℝ) : ℝ :=
  b⁻¹ * ∫ s in a..(a + x), dyadicDelta d a s

private lemma planarProfile_hasDerivAt {d : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    HasDerivAt (planarProfile d a b) (b⁻¹ * dyadicDelta d a (a + x)) x := by
  have h := (((continuous_dyadicDelta d ha).integral_hasStrictDerivAt a (a + x)).hasDerivAt.comp x
    ((hasDerivAt_id x).const_add a)).const_mul b⁻¹
  rwa [mul_one] at h

private lemma planarProfile_deriv {d : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (b x : ℝ) :
    deriv (planarProfile d a b) x = b⁻¹ * dyadicDelta d a (a + x) :=
  (planarProfile_hasDerivAt ha b x).deriv

private lemma planarProfile_contDiff {d : ℝ → ℝ} {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ContDiff ℝ 1 (planarProfile d a b) := by
  refine contDiff_one_iff_deriv.mpr ⟨fun x ↦ (planarProfile_hasDerivAt ha b x).differentiableAt, ?_⟩
  rw [funext (planarProfile_deriv ha b)]
  exact continuous_const.mul
    ((continuous_dyadicDelta d ha).comp (continuous_const.add continuous_id))

private lemma planarProfile_antitone_deriv {d : ℝ → ℝ} (hd_anti : AntitoneOn d (Set.Ioi 0))
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    Antitone (deriv (planarProfile d a b)) := fun x y hxy ↦ by
  rw [planarProfile_deriv ha b x, planarProfile_deriv ha b y]
  exact mul_le_mul_of_nonneg_left (antitone_dyadicDelta hd_anti ha (by linarith))
    (inv_nonneg.mpr hb.le)

private lemma planarProfile_deriv_nonneg {d : ℝ → ℝ} (hd_anti : AntitoneOn d (Set.Ioi 0))
    (hd_nonneg : ∀ s > 0, 0 ≤ d s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (x : ℝ) :
    0 ≤ deriv (planarProfile d a b) x := by
  rw [planarProfile_deriv ha b x]
  exact mul_nonneg (inv_nonneg.mpr hb.le) (dyadicDelta_nonneg hd_anti hd_nonneg ha (a + x))

private lemma planarProfile_pos {d : ℝ → ℝ} (hd_anti : AntitoneOn d (Set.Ioi 0))
    (hd_nonneg : ∀ s > 0, 0 ≤ d s) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hd4a : 0 < d (4 * a)) {x : ℝ} (hx : 0 < x) :
    0 < planarProfile d a b x := by
  have hδ_cont := continuous_dyadicDelta d ha
  let m : ℝ := min (a + x) (2 * a)
  have ha_lt_m : a < m := lt_min (by linarith) (by linarith)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals
    (hδ_cont.intervalIntegrable (μ := volume) a m)
    (hδ_cont.intervalIntegrable (μ := volume) m (a + x))).symm
  have hm_int := intervalIntegral.integral_mono_on ha_lt_m.le
    (intervalIntegrable_const (μ := volume)) (hδ_cont.intervalIntegrable (μ := volume) a m)
    fun s hs ↦ (hd_anti (show 0 < 2 * s by linarith [hs.1]) (show 0 < 4 * a by positivity)
      (by linarith [hs.2, min_le_right (a + x) (2 * a)])).trans
      (dyadicDelta_bounds hd_anti ha hs.1).1
  have hlo1 : (m - a) * d (4 * a) ≤ ∫ s in a..m, dyadicDelta d a s := by
    simpa only [intervalIntegral.integral_const, smul_eq_mul] using hm_int
  have hlo2 : 0 ≤ ∫ s in m..(a + x), dyadicDelta d a s :=
    intervalIntegral.integral_nonneg (min_le_left _ _)
      fun s _ ↦ dyadicDelta_nonneg hd_anti hd_nonneg ha s
  refine mul_pos (inv_pos.mpr hb) ?_
  rw [hsplit]; linarith [mul_pos (sub_pos.mpr ha_lt_m) hd4a]

variable {η ω : ℝ → ℝ} {a q : ℝ}

private lemma planarProfile_increment_le (hη : ∀ x > 0, 0 < η x)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    {b : ℝ} (ha : 0 < a) (hb : 0 < b) (h8b : 8 / b ≤ 1 / 5) {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    |planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a b (x + h) -
      planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a b x| ≤
        (1 / 5) * max 1 (h / η (x + h)) * ω h := by
  let ψ := omegaEtaEnvelope η ω; let d := rightDeriv ψ
  have hψ_mod := isModulus_omegaEtaEnvelope hη hη_conc hω
  have hψ_conc := concaveOn_omegaEtaEnvelope hη hη_conc hω
  have hd_anti := antitoneOn_rightDeriv hψ_conc
  have hδ_cont := continuous_dyadicDelta d ha
  have hsub_int : planarProfile d a b (x + h) - planarProfile d a b x =
      b⁻¹ * ∫ s in (a + x)..(a + x + h), dyadicDelta d a s := by
    dsimp only [planarProfile]
    rw [← mul_sub, show a + (x + h) = a + x + h by ring,
      intervalIntegral.integral_interval_sub_left
        (hδ_cont.intervalIntegrable a (a + x + h)) (hδ_cont.intervalIntegrable a (a + x))]
  rw [abs_of_nonneg (hsub_int.symm ▸ mul_nonneg (inv_nonneg.mpr hb.le)
    (intervalIntegral.integral_nonneg (by linarith) fun s _ ↦
      dyadicDelta_nonneg hd_anti (fun t ht ↦ rightDeriv_nonneg hψ_mod hψ_conc ht) ha s)), hsub_int]
  have hint_half : IntervalIntegrable (fun s ↦ d (s / 2)) volume (a + x) (a + x + h) := by
    refine AntitoneOn.intervalIntegrable (μ := volume) ?_
    rw [Set.uIcc_of_le (by linarith)]
    exact fun u hu v hv huv ↦
      hd_anti (show 0 < u / 2 by linarith [hu.1]) (show 0 < v / 2 by linarith [hv.1]) (by linarith)
  have hle_ψ : (∫ s in (a + x)..(a + x + h), dyadicDelta d a s) ≤
      2 * (ψ ((a + x + h) / 2) - ψ ((a + x) / 2)) :=
    (intervalIntegral.integral_mono_on (by linarith)
      (hδ_cont.intervalIntegrable (a + x) (a + x + h)) hint_half
      fun s hs ↦ (dyadicDelta_bounds hd_anti ha (by linarith [hs.1])).2).trans_eq
      (by rw [intervalIntegral.integral_comp_div d (by norm_num : (2 : ℝ) ≠ 0), smul_eq_mul,
        integral_rightDeriv_eq_sub hψ_conc (by linarith) (by linarith)])
  have hψ_inc : ψ ((a + x + h) / 2) - ψ ((a + x) / 2) ≤
      4 * max 1 ((h / 2) / η ((a + x + h) / 2)) * ω (h / 2) := by
    simpa only [show (a + x) / 2 + h / 2 = (a + x + h) / 2 by ring] using
      omegaEtaEnvelope_sub_le hη hη_conc hω hω_conc (show 0 < (a + x) / 2 by linarith) (half_pos hh)
  have hη_nonneg : ∀ t > 0, 0 ≤ η t := fun t ht ↦ (hη t ht).le
  have hη_mono := concaveOn_Ioi_monotoneOn hη_conc hη_nonneg
  have hη_half : η (x + h) / 2 ≤ η ((a + x + h) / 2) := by
    have h2 : η (a + x + h) ≤ 2 * η ((a + x + h) / 2) := by
      simpa only [show 2 * ((a + x + h) / 2) = a + x + h by ring] using
        concaveOn_Ioi_mul_le hη_conc hη_nonneg
          (show 0 < (a + x + h) / 2 by linarith) (by norm_num : (1 : ℝ) ≤ 2)
    linarith [hη_mono (add_pos hx hh) (show 0 < a + x + h by linarith) (by linarith)]
  have hηxh_pos : 0 < η (x + h) := hη (x + h) (add_pos hx hh)
  have hdiv_le : (h / 2) / η ((a + x + h) / 2) ≤ h / η (x + h) :=
    (div_le_div_of_nonneg_left (half_pos hh).le (half_pos hηxh_pos) hη_half).trans_eq
      (by field_simp [hηxh_pos.ne'])
  have hmax_ω : max 1 ((h / 2) / η ((a + x + h) / 2)) * ω (h / 2) ≤ max 1 (h / η (x + h)) * ω h :=
    mul_le_mul (max_le_max_left 1 hdiv_le) (hω.mono (half_pos hh).le hh.le (by linarith))
      (hω.nonneg (half_pos hh).le) (zero_le_one.trans (le_max_left 1 _))
  calc
    b⁻¹ * ∫ s in (a + x)..(a + x + h), dyadicDelta d a s
        ≤ b⁻¹ * (2 * (4 * (max 1 (h / η (x + h)) * ω h))) := by
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hb.le)
      linarith [mul_le_mul_of_nonneg_left hmax_ω (by norm_num : (0 : ℝ) ≤ 4)]
    _ = (8 / b) * (max 1 (h / η (x + h)) * ω h) := by ring
    _ ≤ (1 / 5) * max 1 (h / η (x + h)) * ω h := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right h8b
        (mul_nonneg (zero_le_one.trans (le_max_left 1 _)) (hω.nonneg hh.le))

private lemma planarProfile_eta_mul_deriv_le (hη : ∀ x > 0, 0 < η x)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    {b : ℝ} (ha : 0 < a) (hq_ge1 : 1 ≤ q) (hη_qz : ∀ z ≥ a, η z ≤ q * z) (hb : 0 < b)
    {x : ℝ} (hx : 0 < x) :
    η x * deriv (planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a b) x ≤
      (8 * q / b) * ω (η x) := by
  let ψ := omegaEtaEnvelope η ω; let d := rightDeriv ψ
  have hψ_conc := concaveOn_omegaEtaEnvelope hη hη_conc hω
  have hd_anti := antitoneOn_rightDeriv hψ_conc
  have hη_nonneg : ∀ t > 0, 0 ≤ η t := fun t ht ↦ (hη t ht).le
  have hη_mono := concaveOn_Ioi_monotoneOn hη_conc hη_nonneg
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge1
  have hηx_pos : 0 < η x := hη x hx
  let t : ℝ := η x / (2 * q)
  have ht_pos : 0 < t := div_pos hηx_pos (by positivity)
  have ht_lt_mid : t < (a + x) / 2 := by
    have hη_le : η x ≤ q * max a x := by
      rcases lt_or_ge x a with hxa | hax
      · rw [max_eq_left hxa.le]; exact (hη_mono hx ha hxa.le).trans (hη_qz a le_rfl)
      · rw [max_eq_right hax]; exact hη_qz x hax
    have h2 : t ≤ max a x / 2 := by
      dsimp only [t]
      rw [div_le_div_iff₀ (by positivity : 0 < 2 * q) (by norm_num : (0 : ℝ) < 2)]; linarith
    linarith [max_lt (show a < a + x by linarith) (show x < a + x by linarith)]
  have hdiv_le1 : t / η ((a + x) / 2) ≤ 1 := by
    rw [div_le_one (hη _ (by linarith))]
    have h1 : η x ≤ 2 * η (x / 2) := by
      simpa only [show 2 * (x / 2) = x by ring] using
        concaveOn_Ioi_mul_le hη_conc hη_nonneg (half_pos hx) (by norm_num : (1 : ℝ) ≤ 2)
    have h2 := hη_mono (half_pos hx) (show 0 < (a + x) / 2 by linarith) (by linarith)
    dsimp only [t]; rw [div_le_iff₀ (by positivity : 0 < 2 * q)]; nlinarith
  have hd_sec : d ((a + x) / 2) ≤ (ψ ((a + x) / 2) - ψ ((a + x) / 2 - t)) / t := by
    simpa only [sub_sub_cancel] using rightDeriv_le_secant hψ_conc
      (u := (a + x) / 2 - t) (x := (a + x) / 2) (by linarith) (by linarith)
  have hψ_step : ψ ((a + x) / 2) - ψ ((a + x) / 2 - t) ≤ 4 * ω t := by
    have hs := omegaEtaEnvelope_sub_le hη hη_conc hω hω_conc
      (show 0 < (a + x) / 2 - t by linarith) ht_pos
    rwa [sub_add_cancel, max_eq_left hdiv_le1, mul_one] at hs
  rw [planarProfile_deriv ha b x]
  calc
    η x * (b⁻¹ * dyadicDelta d a (a + x))
        ≤ η x * (b⁻¹ * ((ψ ((a + x) / 2) - ψ ((a + x) / 2 - t)) / t)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        ((dyadicDelta_bounds hd_anti ha (by linarith)).2.trans hd_sec) (inv_nonneg.mpr hb.le))
        hηx_pos.le
    _ = (2 * q / b) * (ψ ((a + x) / 2) - ψ ((a + x) / 2 - t)) := by
      dsimp only [t]; field_simp [hηx_pos.ne', hq_pos.ne', hb.ne']
    _ ≤ (2 * q / b) * (4 * ω t) := mul_le_mul_of_nonneg_left hψ_step (by positivity)
    _ = (8 * q / b) * ω t := by ring
    _ ≤ (8 * q / b) * ω (η x) := mul_le_mul_of_nonneg_left
      (hω.mono ht_pos.le hηx_pos.le (div_le_self hηx_pos.le (by linarith))) (by positivity)

private lemma planarProfile_ng_le (hη : ∀ x > 0, 0 < η x)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (ha : 0 < a) (hq_ge1 : 1 ≤ q) (hη_qz : ∀ z ≥ a, η z ≤ q * z)
    {u v : ℝ} (hu : 0 < u) (huv : u < v) (hηu : η u ≤ 4 * q * (v - u)) :
    η u * (deriv (planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a (1280 * q ^ 2)) u -
      deriv (planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a (1280 * q ^ 2)) v) ≤
        (1 / 40) * ω (v - u) := by
  let ψ := omegaEtaEnvelope η ω; let b : ℝ := 1280 * q ^ 2
  have hψ_mod := isModulus_omegaEtaEnvelope hη hη_conc hω
  have hψ_conc := concaveOn_omegaEtaEnvelope hη hη_conc hω
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge1
  have hb_pos : 0 < b := by positivity
  have hderiv_v := planarProfile_deriv_nonneg (antitoneOn_rightDeriv hψ_conc)
    (fun s hs ↦ rightDeriv_nonneg hψ_mod hψ_conc hs) ha hb_pos v
  have hle1 : η u * (deriv (planarProfile (rightDeriv ψ) a b) u -
      deriv (planarProfile (rightDeriv ψ) a b) v) ≤
        η u * deriv (planarProfile (rightDeriv ψ) a b) u :=
    mul_le_mul_of_nonneg_left (by linarith) (hη u hu).le
  have hle := hle1.trans
    (planarProfile_eta_mul_deriv_le hη hη_conc hω hω_conc ha hq_ge1 hη_qz hb_pos hu)
  have hω_mul : ω (η u) ≤ 4 * q * ω (v - u) :=
    (hω.mono (hη u hu).le (show 0 ≤ 4 * q * (v - u) by positivity) hηu).trans
      (concaveOn_Ici_mul_le hω_conc (fun s hs ↦ hω.nonneg hs) (sub_pos.mpr huv) (by linarith))
  calc
    η u * (deriv (planarProfile (rightDeriv ψ) a b) u -
        deriv (planarProfile (rightDeriv ψ) a b) v) ≤ (8 * q / b) * (4 * q * ω (v - u)) :=
      hle.trans (mul_le_mul_of_nonneg_left hω_mul (by positivity))
    _ = (1 / 40) * ω (v - u) := by dsimp only [b]; field_simp [hq_pos.ne']; ring

private lemma planarProfile_shell_deriv_sub_le (hη : ∀ x > 0, 0 < η x)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (ha : 0 < a) (hq_ge1 : 1 ≤ q) (hη_qz : ∀ z ≥ a, η z ≤ q * z) (k : ℕ) {u v : ℝ}
    (hu_mem : u ∈ Set.Icc ((2 : ℝ) ^ k * a - a) ((2 : ℝ) ^ (k + 1) * a - a))
    (hv_mem : v ∈ Set.Icc ((2 : ℝ) ^ k * a - a) ((2 : ℝ) ^ (k + 1) * a - a))
    (hu_pos : 0 < u) (huv : u < v) :
    η u * (deriv (planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a (1280 * q ^ 2)) u -
      deriv (planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a (1280 * q ^ 2)) v) ≤
        (1 / 10) * ω (v - u) := by
  let d := rightDeriv (omegaEtaEnvelope η ω); let b : ℝ := 1280 * q ^ 2
  let g := planarProfile d a b
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge1
  have hη_nonneg : ∀ t > 0, 0 ≤ η t := fun t ht ↦ (hη t ht).le
  have hη_mono := concaveOn_Ioi_monotoneOn hη_conc hη_nonneg
  have hω_anti := concaveOn_Ici_div_antitoneOn hω_conc (fun t ht ↦ hω.nonneg ht)
  let xPt : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ m * a - a
  let slope_k : ℝ :=
    b⁻¹ * ((d ((2 : ℝ) ^ k * a) - d ((2 : ℝ) ^ (k + 1) * a)) / ((2 : ℝ) ^ k * a))
  have h_aff : ∀ {w z : ℝ}, w ∈ Set.Icc (xPt k) (xPt (k + 1)) →
      z ∈ Set.Icc (xPt k) (xPt (k + 1)) → deriv g w - deriv g z = slope_k * (z - w) := by
    intro w z hw hz
    have hw' : a + w ∈ Set.Icc ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ (k + 1) * a) :=
      ⟨by dsimp only [xPt] at hw; linarith [hw.1], by dsimp only [xPt] at hw; linarith [hw.2]⟩
    have hz' : a + z ∈ Set.Icc ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ (k + 1) * a) :=
      ⟨by dsimp only [xPt] at hz; linarith [hz.1], by dsimp only [xPt] at hz; linarith [hz.2]⟩
    rw [planarProfile_deriv ha b w, planarProfile_deriv ha b z, ← mul_sub,
      dyadicDelta_eq_dyadicPiece d ha k hw', dyadicDelta_eq_dyadicPiece d ha k hz']
    dsimp only [dyadicPiece, slope_k]; ring
  let mid : ℝ := (xPt k + xPt (k + 1)) / 2; let Δ : ℝ := xPt (k + 1) - xPt k
  have hΔ_eq : Δ = (2 : ℝ) ^ k * a := by dsimp only [Δ, xPt]; ring
  have hΔ_pos : 0 < Δ := by rw [hΔ_eq]; positivity
  have hxk_nonneg : 0 ≤ xPt k := by
    dsimp only [xPt]; nlinarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)]
  have hxk1_ge_a : a ≤ xPt (k + 1) := by
    dsimp only [xPt]; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
    nlinarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
  have hxk1_pos : 0 < xPt (k + 1) := lt_of_lt_of_le ha hxk1_ge_a
  have hmid_ge_half : xPt (k + 1) / 2 ≤ mid := by dsimp only [mid]; linarith
  have hmid_pos : 0 < mid := lt_of_lt_of_le (half_pos hxk1_pos) hmid_ge_half
  have hsub_mid : xPt (k + 1) - mid = Δ / 2 := by dsimp only [mid, Δ]; ring
  have hmid_lt : mid < xPt (k + 1) := by linarith [half_pos hΔ_pos]
  have hη_xk1_le_2mid : η (xPt (k + 1)) ≤ 2 * η mid := by
    have h1 : η (xPt (k + 1)) ≤ 2 * η (xPt (k + 1) / 2) := by
      simpa only [show 2 * (xPt (k + 1) / 2) = xPt (k + 1) by ring] using
        concaveOn_Ioi_mul_le hη_conc hη_nonneg (half_pos hxk1_pos) (by norm_num : (1 : ℝ) ≤ 2)
    exact h1.trans (mul_le_mul_of_nonneg_left
      (hη_mono (half_pos hxk1_pos) hmid_pos hmid_ge_half) zero_le_two)
  have hη_mid_le_4q : η mid ≤ 4 * q * (xPt (k + 1) - mid) := by
    have h1 := (hη_mono hmid_pos hxk1_pos hmid_lt.le).trans (hη_qz (xPt (k + 1)) hxk1_ge_a)
    have h2 : xPt (k + 1) ≤ 4 * (Δ / 2) := by
      rw [hΔ_eq]; dsimp only [xPt]
      linarith [ha, show (2 : ℝ) ^ (k + 1) * a = 2 * ((2 : ℝ) ^ k * a) by ring]
    rw [hsub_mid]; nlinarith
  have hng_mid := planarProfile_ng_le hη hη_conc hω hω_conc ha hq_ge1 hη_qz hmid_pos hmid_lt
    hη_mid_le_4q
  rw [h_aff ⟨by dsimp only [mid]; linarith [hΔ_pos], hmid_lt.le⟩ ⟨by linarith [hΔ_pos], le_rfl⟩,
    hsub_mid] at hng_mid
  have hηmid_pos : 0 < η mid := hη mid hmid_pos
  have hηxk1_pos : 0 < η (xPt (k + 1)) := hη (xPt (k + 1)) hxk1_pos
  have hslope_bound : slope_k ≤ (1 / (10 * η (xPt (k + 1)))) * (ω Δ / Δ) := by
    have hmul_Δ : slope_k * Δ ≤ (1 / (20 * η mid)) * ω (Δ / 2) := by
      have hm := mul_le_mul_of_nonneg_left hng_mid (div_nonneg zero_le_two hηmid_pos.le)
      have hL : 2 / η mid * (η mid * (slope_k * (Δ / 2))) = slope_k * Δ := by
        field_simp [hηmid_pos.ne']
      have hR : 2 / η mid * (1 / 40 * ω (Δ / 2)) = 1 / (20 * η mid) * ω (Δ / 2) := by
        field_simp [hηmid_pos.ne']; ring
      linarith
    calc
      slope_k ≤ (1 / (20 * η mid)) * (ω (Δ / 2) / Δ) :=
        ((le_div_iff₀ hΔ_pos).mpr hmul_Δ).trans_eq (by ring)
      _ ≤ (1 / (20 * η mid)) * (ω Δ / Δ) := mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right (hω.mono (half_pos hΔ_pos).le hΔ_pos.le (by linarith))
          hΔ_pos.le) (by positivity)
      _ ≤ (1 / (10 * η (xPt (k + 1)))) * (ω Δ / Δ) := mul_le_mul_of_nonneg_right
        (one_div_le_one_div_of_le (by positivity) (by linarith))
        (div_nonneg (hω.nonneg hΔ_pos.le) hΔ_pos.le)
  have hvu_pos : 0 < v - u := sub_pos.mpr huv
  have hratio_ω : ω Δ / Δ ≤ ω (v - u) / (v - u) :=
    hω_anti hvu_pos hΔ_pos (by dsimp only [Δ, xPt]; linarith [hu_mem.1, hv_mem.2])
  rw [h_aff hu_mem hv_mem]
  calc
    η u * (slope_k * (v - u))
        ≤ η u * ((1 / (10 * η (xPt (k + 1)))) * (ω (v - u) / (v - u)) * (v - u)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hslope_bound.trans
        (mul_le_mul_of_nonneg_left hratio_ω (by positivity))) hvu_pos.le) (hη u hu_pos).le
    _ = (η u / η (xPt (k + 1))) * ((1 / 10) * ω (v - u)) := by
      field_simp [hvu_pos.ne', hηxk1_pos.ne']
    _ ≤ (1 / 10) * ω (v - u) := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right
        ((div_le_one hηxk1_pos).mpr (hη_mono hu_pos hxk1_pos hu_mem.2))
        (mul_nonneg (by norm_num) (hω.nonneg hvu_pos.le))

private lemma planarProfile_eta_mul_deriv_sub_le (hη : ∀ x > 0, 0 < η x)
    (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η) (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (ha : 0 < a) (hq_ge1 : 1 ≤ q) (hη_qz : ∀ z ≥ a, η z ≤ q * z)
    {x h : ℝ} (hx : 0 < x) (hh : 0 < h) :
    η x * |deriv (planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a (1280 * q ^ 2)) x -
      deriv (planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a (1280 * q ^ 2)) (x + h)| ≤
        (1 / 5) * ω h := by
  let g := planarProfile (rightDeriv (omegaEtaEnvelope η ω)) a (1280 * q ^ 2)
  have hq_pos : 0 < q := lt_of_lt_of_le zero_lt_one hq_ge1
  have hg'_anti : Antitone (deriv g) :=
    planarProfile_antitone_deriv (antitoneOn_rightDeriv (concaveOn_omegaEtaEnvelope hη hη_conc hω))
      ha (by positivity)
  have hη_mono := concaveOn_Ioi_monotoneOn hη_conc (fun t ht ↦ (hη t ht).le)
  rw [abs_of_nonneg (sub_nonneg.mpr (hg'_anti (by linarith)))]
  let xPt : ℕ → ℝ := fun m ↦ (2 : ℝ) ^ m * a - a
  obtain ⟨k, hk1, hk2⟩ : ∃ k : ℕ, a + x ∈ Set.Icc ((2 : ℝ) ^ k * a) ((2 : ℝ) ^ (k + 1) * a) := by
    obtain ⟨k, h1, h2⟩ := exists_dyadic_Ioc ha (by linarith : a < a + x); exact ⟨k, h1.le, h2⟩
  have hx_mem : x ∈ Set.Icc (xPt k) (xPt (k + 1)) :=
    ⟨by dsimp only [xPt]; linarith, by dsimp only [xPt]; linarith⟩
  by_cases hcase1 : η x ≤ 4 * q * h
  · have h1 := planarProfile_ng_le hη hη_conc hω hω_conc ha hq_ge1 hη_qz hx
      (by linarith : x < x + h) (by simpa only [add_sub_cancel_left] using hcase1)
    rw [add_sub_cancel_left] at h1; linarith [hω.nonneg hh.le]
  · by_cases hcase2 : x + h ≤ xPt (k + 1)
    · have h1 := planarProfile_shell_deriv_sub_le hη hη_conc hω hω_conc ha hq_ge1 hη_qz k
        hx_mem ⟨by linarith [hx_mem.1], hcase2⟩ hx (by linarith)
      rw [add_sub_cancel_left] at h1; linarith [hω.nonneg hh.le]
    · push Not at hcase1 hcase2
      have hxk1_ge_a : a ≤ xPt (k + 1) := by
        dsimp only [xPt]; have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
        nlinarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
      have hxk1_pos : 0 < xPt (k + 1) := lt_of_lt_of_le hx hx_mem.2
      have hηx_le : η x ≤ η (xPt (k + 1)) := hη_mono hx hxk1_pos hx_mem.2
      have hxh_le_xk2 : x + h ≤ xPt (k + 2) := by
        have hh_lt : h < η x / (4 * q) := (lt_div_iff₀ (by positivity)).mpr (by linarith)
        have hηxk1_div : η (xPt (k + 1)) / (4 * q) ≤ xPt (k + 1) / 4 := by
          rw [div_le_div_iff₀ (by positivity : 0 < 4 * q) (by norm_num : (0 : ℝ) < 4)]
          linarith [hη_qz (xPt (k + 1)) hxk1_ge_a]
        have h2xk1 : 2 * xPt (k + 1) ≤ xPt (k + 2) := by
          dsimp only [xPt]
          linarith [ha, show (2 : ℝ) ^ (k + 2) * a = 2 * ((2 : ℝ) ^ (k + 1) * a) by ring]
        linarith [hx_mem.2, div_le_div_of_nonneg_right hηx_le (show 0 ≤ 4 * q by positivity)]
      have hpart1 : η x * (deriv g x - deriv g (xPt (k + 1))) ≤ (1 / 10) * ω h := by
        rcases eq_or_lt_of_le hx_mem.2 with hxeq | hxlt
        · rw [hxeq, sub_self, mul_zero]; exact mul_nonneg (by norm_num) (hω.nonneg hh.le)
        · have hs1 := planarProfile_shell_deriv_sub_le hη hη_conc hω hω_conc ha hq_ge1 hη_qz k
            hx_mem ⟨hx_mem.1.trans hx_mem.2, le_rfl⟩ hx hxlt
          linarith [hω.mono (sub_nonneg.mpr hxlt.le) hh.le (by linarith)]
      have hpart2 :
          η (xPt (k + 1)) * (deriv g (xPt (k + 1)) - deriv g (x + h)) ≤ (1 / 10) * ω h := by
        have hs2 := planarProfile_shell_deriv_sub_le hη hη_conc hω hω_conc ha hq_ge1 hη_qz (k + 1)
          ⟨le_rfl, hcase2.le.trans hxh_le_xk2⟩ ⟨hcase2.le, hxh_le_xk2⟩ hxk1_pos hcase2
        linarith [hω.mono (sub_nonneg.mpr hcase2.le) hh.le (by linarith [hx_mem.2])]
      have hpart2' := mul_le_mul_of_nonneg_right hηx_le (sub_nonneg.mpr (hg'_anti hcase2.le))
      linarith [show η x * (deriv g x - deriv g (x + h)) =
        η x * (deriv g x - deriv g (xPt (k + 1))) + η x * (deriv g (xPt (k + 1)) - deriv g (x + h))
        by ring]

end ProfileEstimates

section PlanarMain

private lemma exists_planar_profile_aux {η ω : ℝ → ℝ}
    (hη : ∀ x > 0, 0 < η x) (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η)
    (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (hω_pos : ∀ x > 0, 0 < ω x) :
    ∃ (g : ℝ → ℝ) (a b : ℝ),
      0 < a ∧ 0 < b ∧ ConcaveOn ℝ (Set.Ioi 0) g ∧ (∀ x > 0, 0 < g x) ∧ ContDiff ℝ 1 g ∧
      IsOmegaSemiconvexOn (planarEtaDomain η) ω
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1) ∧
      IsOmegaSemiconcaveOn (planarEtaDomain η) ω
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1) ∧
      0 < deriv g a ∧
      ∀ {x₁ x : ℝ}, 0 < x₁ → x₁ < x →
        omegaEta η ω x - omegaEtaEnvelope η ω (2 * (a + x₁)) ≤ 2 * b * (g x - g x₁) := by
  let ψ := omegaEtaEnvelope η ω; let d := rightDeriv ψ
  have hψ_mod := isModulus_omegaEtaEnvelope hη hη_conc hω
  have hψ_conc := concaveOn_omegaEtaEnvelope hη hη_conc hω
  have hη_nonneg : ∀ t > 0, 0 ≤ η t := fun t ht ↦ (hη t ht).le
  have hη_mono := concaveOn_Ioi_monotoneOn hη_conc hη_nonneg
  have hη_div_anti := concaveOn_Ioi_div_antitoneOn hη_conc hη_nonneg
  have hψ1_pos : 0 < ψ 1 :=
    (lt_of_lt_of_le (div_pos (mul_pos zero_lt_one (hω_pos (η 1) (hη 1 zero_lt_one)))
      (hη 1 zero_lt_one)) (mul_div_le_omegaEta hη hη_mono hω hω_conc zero_lt_one)).trans_le
      (omegaEta_le_omegaEtaEnvelope hη hη_conc hω zero_le_one)
  have hev_Ioo : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ioi 0), t ∈ Set.Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨x₀, hx₀_Ioo, hx₀_lt_ψ1⟩ :=
    (hev_Ioo.and (hψ_mod.tendsto_zero (Iio_mem_nhds hψ1_pos))).exists
  let a : ℝ := x₀ / 4
  have ha_pos : 0 < a := by dsimp only [a]; linarith [hx₀_Ioo.1]
  have h4a_eq : 4 * a = x₀ := by dsimp only [a]; ring
  have h4a_lt1 : 4 * a < 1 := h4a_eq ▸ hx₀_Ioo.2
  have hd_anti := antitoneOn_rightDeriv hψ_conc
  have hd_nonneg : ∀ s > 0, 0 ≤ d s := fun s hs ↦ rightDeriv_nonneg hψ_mod hψ_conc hs
  have hd_4a_pos : 0 < d (4 * a) :=
    (div_pos (sub_pos.mpr (h4a_eq ▸ hx₀_lt_ψ1)) (sub_pos.mpr h4a_lt1)).trans_le
      (secant_le_rightDeriv hψ_conc (by positivity) h4a_lt1)
  let q : ℝ := max 1 (η a / a)
  have hq_ge1 : 1 ≤ q := le_max_left 1 _
  have hη_qz : ∀ z ≥ a, η z ≤ q * z := fun z hz ↦
    (div_le_iff₀ (lt_of_lt_of_le ha_pos hz)).mp
      ((hη_div_anti ha_pos (lt_of_lt_of_le ha_pos hz) hz).trans (le_max_right 1 _))
  let b : ℝ := 1280 * q ^ 2
  have hb_pos : 0 < b := by positivity
  have h8qb_le : 8 * q / b ≤ 1 / 5 := by
    rw [div_le_div_iff₀ hb_pos (by norm_num : (0 : ℝ) < 5)]; dsimp only [b]; nlinarith [hq_ge1]
  have h8b_le : 8 / b ≤ 1 / 5 :=
    (div_le_div_of_nonneg_right (by linarith : 8 ≤ 8 * q) hb_pos.le).trans h8qb_le
  let g := planarProfile d a b
  have hg_cd := planarProfile_contDiff (d := d) ha_pos b
  have hg_diff := hg_cd.differentiable one_ne_zero
  have hg_conc : ConcaveOn ℝ (Set.Ioi 0) g :=
    ((planarProfile_antitone_deriv hd_anti ha_pos hb_pos).concaveOn_univ_of_deriv hg_diff).subset
      (subset_univ _) (convex_Ioi 0)
  have h_th2 : ∀ x > 0, η x * |deriv g x| ≤ (1 / 5) * ω (η x) := fun x hx ↦ by
    rw [abs_of_nonneg (planarProfile_deriv_nonneg hd_anti hd_nonneg ha_pos hb_pos x)]
    exact (planarProfile_eta_mul_deriv_le hη hη_conc hω hω_conc ha_pos hq_ge1 hη_qz hb_pos
      hx).trans (mul_le_mul_of_nonneg_right h8qb_le (hω.nonneg (hη x hx).le))
  obtain ⟨hcvx5, hcav5⟩ := isOmegaSemiconvex_and_semiconcave_mul_snd hη hη_conc hω hω_conc
    (fun x _ ↦ hg_diff x) (by norm_num : (0 : ℝ) < 1 / 5)
    (fun x hx h hh ↦ planarProfile_increment_le hη hη_conc hω hω_conc ha_pos hb_pos h8b_le hx hh)
    h_th2
    (fun x hx h hh ↦ planarProfile_eta_mul_deriv_sub_le hη hη_conc hω hω_conc ha_pos hq_ge1 hη_qz
      hx hh)
  rw [show (fun t : ℝ ↦ 5 * (1 / 5) * ω t) = ω by ext t; ring] at hcvx5 hcav5
  have hg_deriv_a_pos : 0 < deriv g a := by
    rw [planarProfile_deriv ha_pos b a, show a + a = 2 * a by ring]
    have hδ2a : d (4 * a) ≤ dyadicDelta d a (2 * a) := by
      simpa only [show 2 * (2 * a) = 4 * a by ring] using
        (dyadicDelta_bounds hd_anti ha_pos (show a ≤ 2 * a by linarith)).1
    exact mul_pos (inv_pos.mpr hb_pos) (hd_4a_pos.trans_le hδ2a)
  have h_growth : ∀ {x₁ x : ℝ}, 0 < x₁ → x₁ < x →
      omegaEta η ω x - ψ (2 * (a + x₁)) ≤ 2 * b * (g x - g x₁) := by
    intro x₁ x hx₁ hlt
    have hδ_cont := continuous_dyadicDelta d ha_pos
    have hsub_int : 2 * b * (g x - g x₁) = 2 * ∫ s in (a + x₁)..(a + x), dyadicDelta d a s := by
      dsimp only [g, planarProfile]
      rw [← mul_sub, intervalIntegral.integral_interval_sub_left
        (hδ_cont.intervalIntegrable a (a + x)) (hδ_cont.intervalIntegrable a (a + x₁))]
      field_simp [hb_pos.ne']
    have hint_d2 : IntervalIntegrable (fun s ↦ d (2 * s)) volume (a + x₁) (a + x) := by
      refine AntitoneOn.intervalIntegrable (μ := volume) ?_
      rw [Set.uIcc_of_le (by linarith)]
      exact fun u hu v hv huv ↦
        hd_anti (show 0 < 2 * u by linarith [hu.1]) (show 0 < 2 * v by linarith [hv.1])
          (by linarith)
    have hge_d2 := intervalIntegral.integral_mono_on (by linarith) hint_d2
      (hδ_cont.intervalIntegrable (a + x₁) (a + x))
      fun s hs ↦ (dyadicDelta_bounds hd_anti ha_pos (by linarith [hs.1])).1
    have heq_ψ : 2 * (∫ s in (a + x₁)..(a + x), d (2 * s)) =
        ψ (2 * (a + x)) - ψ (2 * (a + x₁)) := by
      rw [← smul_eq_mul, intervalIntegral.smul_integral_comp_mul_left d 2,
        integral_rightDeriv_eq_sub hψ_conc (by positivity) (by linarith)]
    have hx_pos : 0 < x := hx₁.trans hlt
    have hψ_mono := hψ_mod.mono hx_pos.le (show 0 ≤ 2 * (a + x) by positivity) (by linarith)
    have hωη_le := omegaEta_le_omegaEtaEnvelope hη hη_conc hω hx_pos.le
    rw [hsub_int]; linarith [mul_le_mul_of_nonneg_left hge_d2 zero_le_two]
  exact ⟨g, a, b, ha_pos, hb_pos, hg_conc,
    fun x hx ↦ planarProfile_pos hd_anti hd_nonneg ha_pos hb_pos hd_4a_pos hx,
    hg_cd, hcvx5, hcav5, hg_deriv_a_pos, h_growth⟩

private lemma not_exists_modulus_ray_bound {η ω φ g : ℝ → ℝ} {a b x₁ : ℝ}
    (hη : ∀ x > 0, 0 < η x) (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η)
    (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω) (hω_pos : ∀ x > 0, 0 < ω x)
    (ha_pos : 0 < a) (hb_pos : 0 < b) (hx₁ : 0 < x₁)
    (h_growth : ∀ {x₁' x : ℝ}, 0 < x₁' → x₁' < x →
      omegaEta η ω x - omegaEtaEnvelope η ω (2 * (a + x₁')) ≤ 2 * b * (g x - g x₁'))
    (hφ : IsModulus φ)
    (hliminf : Filter.liminf (fun x : ℝ ↦ ((φ x / omegaEta η ω x : ℝ) : EReal)) Filter.atTop = 0)
    (hφ_pos : ∃ x₀ > 0, 0 < φ x₀) :
    ¬ ∃ C > 0, ∀ x > x₁, g x - g x₁ ≤ C * φ (x - x₁) := by
  rintro ⟨C, hC_pos, hC⟩; obtain ⟨x₀, hx₀_pos, hφx₀_pos⟩ := hφ_pos
  have hη_mono := concaveOn_Ioi_monotoneOn hη_conc (fun t ht ↦ (hη t ht).le)
  have hωη_mod := isModulus_omegaEta hη hη_conc hω
  have hωη_pos : ∀ x > 0, 0 < omegaEta η ω x := fun x hx ↦
    lt_of_lt_of_le (div_pos (mul_pos hx (hω_pos (η x) (hη x hx))) (hη x hx))
      (mul_div_le_omegaEta hη hη_mono hω hω_conc hx)
  have hfreq : ∀ ε > 0, ∀ B : ℝ, ∃ x ≥ B, φ x / omegaEta η ω x < ε := fun ε hε B ↦ by
    have hlt : Filter.liminf (fun x : ℝ ↦ ((φ x / omegaEta η ω x : ℝ) : EReal)) Filter.atTop <
        (ε : EReal) := hliminf ▸ EReal.coe_pos.mpr hε
    obtain ⟨x, hxB, hx_lt⟩ :=
      Filter.frequently_atTop.mp (Filter.frequently_lt_of_liminf_lt (h := hlt)) B
    exact ⟨x, hxB, EReal.coe_lt_coe_iff.mp hx_lt⟩
  let K : ℝ := omegaEtaEnvelope η ω (2 * (a + x₁))
  have hK_nonneg : 0 ≤ K := (isModulus_omegaEtaEnvelope hη hη_conc hω).nonneg (by positivity)
  let M : ℝ := 2 * K + 1; have hM_pos : 0 < M := by positivity
  obtain ⟨X₀, hX₀_ge, hX₀_lt⟩ := hfreq (φ x₀ / M) (div_pos hφx₀_pos hM_pos) (max x₀ 1)
  have hX₀_ge_x₀ : x₀ ≤ X₀ := (le_max_left x₀ 1).trans hX₀_ge
  have hX₀_pos : 0 < X₀ := lt_of_lt_of_le hx₀_pos hX₀_ge_x₀
  have hφX₀_ge : φ x₀ ≤ φ X₀ := hφ.mono hx₀_pos.le hX₀_pos.le hX₀_ge_x₀
  have hωηX₀_gt : M < omegaEta η ω X₀ := by
    have hcross := (div_lt_div_iff₀ (hωη_pos X₀ hX₀_pos) hM_pos).mp hX₀_lt
    exact lt_of_mul_lt_mul_left (by nlinarith : φ x₀ * M < φ x₀ * omegaEta η ω X₀) hφx₀_pos.le
  obtain ⟨x, hx_ge, hx_small⟩ := hfreq (1 / (4 * b * C)) (by positivity) (max X₀ (x₁ + 1))
  have hx_gt_x₁ : x₁ < x := by linarith [(le_max_right X₀ (x₁ + 1)).trans hx_ge]
  have hx_pos : 0 < x := lt_trans hx₁ hx_gt_x₁
  have hωη_x_ge : M ≤ omegaEta η ω x :=
    hωηX₀_gt.le.trans (hωη_mod.mono hX₀_pos.le hx_pos.le ((le_max_left X₀ (x₁ + 1)).trans hx_ge))
  have hgrow := h_growth hx₁ hx_gt_x₁
  have hupper : 2 * b * (g x - g x₁) ≤ 2 * b * C * φ x := by
    have h2 : φ (x - x₁) ≤ φ x := hφ.mono (sub_nonneg.mpr hx_gt_x₁.le) hx_pos.le (by linarith)
    have h3 := (hC x hx_gt_x₁).trans (mul_le_mul_of_nonneg_left h2 hC_pos.le)
    linarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * b by positivity)]
  have hhalf_le : (1 / 2) * omegaEta η ω x ≤ 2 * b * C * φ x := by
    change omegaEta η ω x - K ≤ 2 * b * (g x - g x₁) at hgrow; dsimp only [M] at hωη_x_ge; linarith
  linarith [(div_le_div_iff₀ (by positivity : 0 < 4 * b * C) (hωη_pos x hx_pos)).mpr
    (by linarith : 1 * omegaEta η ω x ≤ φ x * (4 * b * C))]

private lemma single_zero_dist (x y : ℝ) :
    dist (EuclideanSpace.single (0 : Fin 2) x) (EuclideanSpace.single (0 : Fin 2) y) = |x - y| := by
  have hdiff : EuclideanSpace.single (0 : Fin 2) x - EuclideanSpace.single (0 : Fin 2) y =
      (x - y) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    ext i; fin_cases i <;> simp [EuclideanSpace.single]
  rw [dist_eq_norm, hdiff, norm_smul, Real.norm_eq_abs,
    EuclideanSpace.single, PiLp.norm_single, norm_one, mul_one]

/-- If `η : (0, ∞) → (0, ∞)` and a modulus `ω` are concave and `ω(x) > 0` for all `x > 0`, then
there exists a strictly positive concave `g ∈ C¹((0, ∞))` such that `(x, y) ↦ g(x) y` is both
`ω`-semiconvex and `ω`-semiconcave on `planarEtaDomain η`, while for every modulus `φ` satisfying
`liminf_{x → ∞} φ(x) / ω_η(x) = 0`, the partial derivative `∂_y f(x, 0)` fails every Hölder-type
estimate `|∂_y f(x, 0) - ∂_y f(1, 0)| ≤ C * φ(|x - 1|)` on `(0, ∞)` and `f ∉ C^{1,φ}(G_η)`. -/
theorem exists_semiconvex_semiconcave_planarEtaDomain {η ω : ℝ → ℝ}
    (hη : ∀ x > 0, 0 < η x) (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η)
    (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (hω_pos : ∀ x > 0, 0 < ω x) :
    ∃ g : ℝ → ℝ,
      ConcaveOn ℝ (Set.Ioi 0) g ∧
      (∀ x > 0, 0 < g x) ∧
      ContDiffOn ℝ 1 g (Set.Ioi 0) ∧
      IsOmegaSemiconvexOn (planarEtaDomain η) ω
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1) ∧
      IsOmegaSemiconcaveOn (planarEtaDomain η) ω
        (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1) ∧
      ∀ φ : ℝ → ℝ, IsModulus φ →
        Filter.liminf (fun x : ℝ ↦ ((φ x / omegaEta η ω x : ℝ) : EReal)) Filter.atTop = 0 →
        (¬ ∃ C > 0, ∀ x > 0,
          |fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1)
              (EuclideanSpace.single (0 : Fin 2) x)
              (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
            fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1)
              (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
              (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))| ≤ C * φ |x - 1|) ∧
        ¬ MemC1Modulus (planarEtaDomain η) φ
          (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1) := by
  obtain ⟨g, a, b, ha_pos, hb_pos, hg_conc, hg_pos, hg_cd, hcvx, hcav, hg_deriv_a_pos, h_growth⟩ :=
    exists_planar_profile_aux hη hη_conc hω hω_conc hω_pos
  have hg_diff := hg_cd.differentiable one_ne_zero
  refine ⟨g, hg_conc, hg_pos, hg_cd.contDiffOn, hcvx, hcav, fun φ hφ hliminf ↦ ?_⟩
  have hnot_bound :
      ¬ ∃ C > 0, ∀ x > 0,
        |fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1)
            (EuclideanSpace.single (0 : Fin 2) x)
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) -
          fderiv ℝ (fun p : EuclideanSpace ℝ (Fin 2) ↦ g (p 0) * p 1)
            (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
            (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))| ≤ C * φ |x - 1| := by
    rintro ⟨C, hC_pos, hC⟩
    have hC_g : ∀ x > 0, |g x - g 1| ≤ C * φ |x - 1| := fun x hx ↦ by
      have hstep := hC x hx
      rwa [fderiv_mul_snd_single_zero (hg_diff x), fderiv_mul_snd_single_zero (hg_diff 1)] at hstep
    by_cases hφ_all_zero : ∀ x > 0, φ x = 0
    · have hφ_abs_zero : ∀ t : ℝ, φ |t| = 0 := fun t ↦ by
        rcases eq_or_lt_of_le (abs_nonneg t) with ht0 | ht_pos
        · rw [← ht0, hφ.map_zero]
        · exact hφ_all_zero |t| ht_pos
      have hg_const : ∀ x > 0, g x = g 1 := fun x hx ↦ by
        have h1 := hC_g x hx; rw [hφ_abs_zero, mul_zero] at h1; linarith [abs_nonpos_iff.mp h1]
      have hev : g =ᶠ[nhds a] fun _ ↦ g 1 := by
        filter_upwards [Ioi_mem_nhds ha_pos] with x hx using hg_const x hx
      linarith [(hev.hasDerivAt_iff.mpr (hasDerivAt_const a (g 1))).deriv]
    · push Not at hφ_all_zero; obtain ⟨x₀, hx₀_pos, hφx₀_ne⟩ := hφ_all_zero
      refine not_exists_modulus_ray_bound hη hη_conc hω hω_conc hω_pos ha_pos hb_pos zero_lt_one
        h_growth hφ hliminf ⟨x₀, hx₀_pos, lt_of_le_of_ne (hφ.nonneg hx₀_pos.le) (Ne.symm hφx₀_ne)⟩
        ⟨C, hC_pos, fun x hx ↦ ?_⟩
      have hstep := (le_abs_self (g x - g 1)).trans (hC_g x (zero_lt_one.trans hx))
      rwa [abs_of_pos (sub_pos.mpr hx)] at hstep
  refine ⟨hnot_bound, fun hmem ↦ hnot_bound ?_⟩
  obtain ⟨_, C, hC_pos, huc⟩ := (memC1Modulus_iff _ _ _).mp hmem
  refine ⟨C, hC_pos, fun x hx ↦ ?_⟩
  let px : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) x
  let p1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hpx_mem : px ∈ planarEtaDomain η := by
    rw [mem_planarEtaDomain_iff]; simp [px, EuclideanSpace.single, hx, hη x hx]
  have hp1_mem : p1 ∈ planarEtaDomain η := by
    rw [mem_planarEtaDomain_iff]; simp [p1, EuclideanSpace.single, hη 1 zero_lt_one]
  have he1_norm : ‖e1‖ = 1 := by
    dsimp only [e1]; rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ g (p 0) * p 1
  have hstep := (uniformContinuousWithModulusOn_iff _ _ _).mp huc px hpx_mem p1 hp1_mem
  rw [dist_eq_norm, single_zero_dist x 1] at hstep
  have hop := (fderiv ℝ f px - fderiv ℝ f p1).le_opNorm e1
  rw [he1_norm, mul_one, sub_apply, Real.norm_eq_abs] at hop
  exact hop.trans hstep

/-- If `H ⊆ planarEtaDomain η` is an open convex planar set containing the horizontal half-ray
`{(x, 0) | x ≥ x₁}` for some `x₁ > 0`, where `η : (0, ∞) → (0, ∞)` and the modulus `ω` are concave,
`ω(x) > 0` for all `x > 0`, and `liminf_{x → ∞} ω(x) / ω_η(x) = 0`, then `H ∈ 𝒢_2(ω)`. -/
theorem inCalG_of_ray_subset_planarEtaDomain {η ω : ℝ → ℝ}
    {H : Set (EuclideanSpace ℝ (Fin 2))} {x₁ : ℝ}
    (hH_open : IsOpen H) (hH_conv : Convex ℝ H) (hx₁ : 0 < x₁)
    (hη : ∀ x > 0, 0 < η x) (hη_conc : ConcaveOn ℝ (Set.Ioi 0) η)
    (hω : IsModulus ω) (hω_conc : ConcaveOn ℝ (Set.Ici 0) ω)
    (hω_pos : ∀ x > 0, 0 < ω x)
    (hliminf : Filter.liminf (fun x : ℝ ↦ ((ω x / omegaEta η ω x : ℝ) : EReal))
      Filter.atTop = 0)
    (hray : ∀ x ≥ x₁, EuclideanSpace.single (0 : Fin 2) x ∈ H)
    (hsub : H ⊆ planarEtaDomain η) :
    InCalG 2 ω H := by
  obtain ⟨g, a, b, ha_pos, hb_pos, _, _, hg_cd, hcvx, hcav, _, h_growth⟩ :=
    exists_planar_profile_aux hη hη_conc hω hω_conc hω_pos
  have hg_diff := hg_cd.differentiable one_ne_zero
  let aPt : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) x₁
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ g (p 0) * p 1
  have he₀_ne : e₀ ≠ 0 := fun h0 ↦ by
    have h := congrArg (fun p : EuclideanSpace ℝ (Fin 2) ↦ p 0) h0
    simp [e₀, EuclideanSpace.single] at h
  have hray_eq : ∀ l : ℝ, aPt + l • e₀ = EuclideanSpace.single (0 : Fin 2) (x₁ + l) := fun l ↦ by
    ext i; fin_cases i <;> simp [aPt, e₀, EuclideanSpace.single]
  have hnot_uc : ∀ C > 0, ¬ UniformContinuousWithModulusOn (fderiv ℝ f)
      {y | ∃ l : ℝ, 0 ≤ l ∧ y = aPt + l • e₀} (fun t ↦ C * ω t) := by
    intro C hC_pos huc
    refine not_exists_modulus_ray_bound hη hη_conc hω hω_conc hω_pos ha_pos hb_pos hx₁
      h_growth hω hliminf ⟨1, zero_lt_one, hω_pos 1 zero_lt_one⟩ ⟨C, hC_pos, fun x hx ↦ ?_⟩
    have hl_pos : 0 < x - x₁ := sub_pos.mpr hx
    have hpt_eq : aPt + (x - x₁) • e₀ = EuclideanSpace.single (0 : Fin 2) x := by
      rw [hray_eq (x - x₁)]; congr 1; ring
    have hstep := (uniformContinuousWithModulusOn_iff _ _ _).mp huc
      (aPt + (x - x₁) • e₀) ⟨x - x₁, hl_pos.le, rfl⟩ aPt ⟨0, le_rfl, by simp⟩
    have he₁_norm : ‖e₁‖ = 1 := by
      dsimp only [e₁]; rw [EuclideanSpace.single, PiLp.norm_single, norm_one]
    rw [dist_eq_norm, hpt_eq, single_zero_dist x x₁, abs_of_pos hl_pos] at hstep
    have hop := (fderiv ℝ f (EuclideanSpace.single (0 : Fin 2) x) - fderiv ℝ f aPt).le_opNorm e₁
    rw [he₁_norm, mul_one, sub_apply, Real.norm_eq_abs,
      fderiv_mul_snd_single_zero (hg_diff x), fderiv_mul_snd_single_zero (hg_diff x₁)] at hop
    exact (le_abs_self (g x - g x₁)).trans (hop.trans hstep)
  rw [inCalG_iff_without_contDiff hω H]
  exact ⟨hH_open, hH_conv, aPt, e₀, f, hray x₁ le_rfl, he₀_ne,
    hcvx.subset hsub, hcav.subset hsub,
    fun l hl ↦ hray_eq l ▸ hray (x₁ + l) (by linarith), hnot_uc⟩

end PlanarMain

end Papers.arxiv_2403_14901
