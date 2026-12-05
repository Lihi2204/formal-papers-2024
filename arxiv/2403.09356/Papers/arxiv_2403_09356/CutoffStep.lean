module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tongtong Li, Guohuan Qiu, "Very weak
   solutions of the Dirichlet problem for 2-Hessian equation", arXiv:2403.09356,
   https://arxiv.org/abs/2403.09356, DOI: https://doi.org/10.1016/j.jde.2025.113577. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_09356.CutoffProp

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# Section 4 Cut-off Stage Helpers and Mollified Deficit Estimates

Shared gluing, product/cutoff higher-derivative estimates, mollification identities for the stage
deficit `D_q`, positivity and derivative bounds for the cut-off scale `s₁ = \tilde{\psi}_1 -
\delta_2`, and interior symmetry/regularity/smallness bounds for the normalized matrix `M₁` on
`\{x \in \Omega : \psi(x) > \delta_1\}`.

## Main declarations

* `Papers.«arxiv-2403.09356».DomainAssm`, `Papers.«arxiv-2403.09356».StageAssm`: bundled standing
  hypotheses for the cut-off stage induction.
* `Papers.«arxiv-2403.09356».mollify_indicator_derivs`: mollification differentiation and deficit
  expansion on balls contained in `\Omega`.
* `Papers.«arxiv-2403.09356».cutoffStep_s1_props`: smoothness, lower/upper bounds, and square-root
  derivative estimates for `s₁`.
* `Papers.«arxiv-2403.09356».cutoffStep_U1_F_bounds`: symmetry, closeness to the identity, and `C^3`
  rescaled derivative bounds for `M₁` on `\{\psi > \delta_1\}`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2403.09356`), Section 4, Step 3
(`lines 1039–1230`).

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2403_09356

open InnerProductSpace MeasureTheory Metric Set
open scoped ContDiff Matrix NNReal Topology

section SharedGluingAndMollify

/-- Radial bump derivative constant of order `m` in dimension `n`. -/
abbrev bumpPhi (n m : ℕ) : ℝ :=
  MeasureTheory.mollifierDerivConst
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) m
/-- Radial bump quadratic commutator constant of order `m` in dimension `n`. -/
abbrev bumpComm (n m : ℕ) : ℝ :=
  MeasureTheory.mollifierCommutatorConst
    (MeasureTheory.normalizedRadialBump : EuclideanSpace ℝ (Fin n) → ℝ) m
/-- Uniform upper bound on radial bump derivative constants up to order `3`. -/
def bumpCm (n : ℕ) : ℝ :=
  max 1 (max (bumpPhi n 0) (max (bumpPhi n 1) (max (bumpPhi n 2) (bumpPhi n 3))))
/-- Uniform upper bound on radial bump commutator constants up to order `3`. -/
def bumpCcomm (n : ℕ) : ℝ :=
  max 0 (max (bumpComm n 0) (max (bumpComm n 1) (max (bumpComm n 2) (bumpComm n 3))))
/-- Lower bound `1 ≤ bumpCm n`. -/
lemma one_le_bumpCm (n : ℕ) : 1 ≤ bumpCm n := le_max_left _ _
/-- For `k ≤ 3`, `bumpPhi n k ≤ bumpCm n`. -/
lemma bumpPhi_le_bumpCm {n k : ℕ} (hk : k ≤ 3) : bumpPhi n k ≤ bumpCm n := by
  dsimp only [bumpCm]; interval_cases k <;> simp
/-- For `k ≤ 3`, `bumpComm n k ≤ bumpCcomm n`. -/
lemma bumpComm_le_bumpCcomm {n k : ℕ} (hk : k ≤ 3) : bumpComm n k ≤ bumpCcomm n := by
  dsimp only [bumpCcomm]; interval_cases k <;> simp
/-- Nonnegativity `0 ≤ bumpCcomm n`. -/
lemma bumpCcomm_nonneg (n : ℕ) : 0 ≤ bumpCcomm n :=
  (MeasureTheory.mollifierCommutatorConst_nonneg _ 0).trans (bumpComm_le_bumpCcomm (by decide))
/-- Dimension-only constant for `C^3` derivatives of `Real.sqrt ∘ f`. -/
def cSqrt (n : ℕ) : ℝ :=
  (norm_iteratedFDeriv_sqrt_comp_le (E := EuclideanSpace ℝ (Fin n))).choose
/-- Dimension-only constant for `C^3` derivatives of `(·)⁻¹ ∘ f`. -/
def cInv (n : ℕ) : ℝ :=
  (norm_iteratedFDeriv_inv_comp_le (E := EuclideanSpace ℝ (Fin n))).choose
/-- Dimension-only interior third-derivative constant for harmonic functions. -/
def cHarm (n : ℕ) : ℝ := (exists_harm_d3_bound_const n).choose
/-- Specification of `cSqrt n`. -/
lemma cSqrt_spec (n : ℕ) : 1 ≤ cSqrt n ∧ ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {x},
    ContDiffAt ℝ 3 f x → 0 < f x → ∀ {D : ℝ},
    (∀ i, 1 ≤ i → i ≤ 3 → (f x)⁻¹ * ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) → ∀ k ≤ 3,
    ‖iteratedFDeriv ℝ k (fun y ↦ Real.sqrt (f y)) x‖ ≤ cSqrt n * Real.sqrt (f x) * D ^ k :=
  (norm_iteratedFDeriv_sqrt_comp_le (E := EuclideanSpace ℝ (Fin n))).choose_spec
/-- Specification of `cInv n`. -/
lemma cInv_spec (n : ℕ) : 1 ≤ cInv n ∧ ∀ {f : EuclideanSpace ℝ (Fin n) → ℝ} {x},
    ContDiffAt ℝ 3 f x → 0 < f x → ∀ {D : ℝ},
    (∀ i, 1 ≤ i → i ≤ 3 → (f x)⁻¹ * ‖iteratedFDeriv ℝ i f x‖ ≤ D ^ i) → ∀ k ≤ 3,
    ‖iteratedFDeriv ℝ k (fun y ↦ (f y)⁻¹) x‖ ≤ cInv n * (f x)⁻¹ * D ^ k :=
  (norm_iteratedFDeriv_inv_comp_le (E := EuclideanSpace ℝ (Fin n))).choose_spec
/-- Specification of `cHarm n`. -/
lemma cHarm_spec (n : ℕ) : 1 ≤ cHarm n ∧ ∀ {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} {M ρ : ℝ} {x : EuclideanSpace ℝ (Fin n)},
    IsOpen Ω → HarmonicOnNhd u Ω → 0 ≤ M → (∀ y ∈ Ω, ‖iteratedFDeriv ℝ 2 u y‖ ≤ M) →
    0 < ρ → Metric.ball x (2 * ρ) ⊆ Ω → ‖iteratedFDeriv ℝ 3 u x‖ ≤ cHarm n * M / ρ :=
  (exists_harm_d3_bound_const n).choose_spec
/-- Closed-ball containment persists on a neighborhood of the center. -/
lemma closedBall_eventually_subset_of_subset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {Ω : Set E} {x : E} {l : ℝ} (hΩ : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) : ∀ᶠ y in 𝓝 x, Metric.closedBall y l ⊆ Ω := by
  obtain ⟨δ, hδ, hth⟩ := (isCompact_closedBall x l).exists_thickening_subset_open hΩ hball
  exact Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ))
    fun y hy z hz ↦ hth (Metric.mem_thickening_iff.mpr ⟨z - (y - x),
    by simpa [Metric.mem_closedBall, dist_eq_norm, show z - (y - x) - x = z - y by abel] using hz,
    by simpa [dist_eq_norm, sub_sub_cancel_left] using Metric.mem_ball.mp hy⟩)
/-- Local `ContDiffOn` gluing across a two-set open cover. -/
lemma contDiffOn_of_open_union {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {Ω U₁ U₂ : Set E} {f f₁ f₂ : E → F} {m : ℕ∞ω}
    (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂) (hcov : Ω ⊆ U₁ ∪ U₂) (h1 : ∀ x ∈ U₁, f x = f₁ x)
    (h2 : ∀ x ∈ U₂, f x = f₂ x) (hf₁ : ContDiffOn ℝ m f₁ U₁) (hf₂ : ContDiffOn ℝ m f₂ U₂) :
    ContDiffOn ℝ m f Ω := fun _ hx ↦ ((hcov hx).elim
  (fun h ↦ (hf₁.contDiffAt (hU₁.mem_nhds h)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU₁.mem_nhds h) h1))
  (fun h ↦ (hf₂.contDiffAt (hU₂.mem_nhds h)).congr_of_eventuallyEq
    (Filter.eventually_of_mem (hU₂.mem_nhds h) h2))).contDiffWithinAt
/-- Range and square bounds `0 ≤ e, e ≤ 1, e^2 ≤ 1, 0 ≤ 1 - e^2` for `levelSetCutoff`. -/
lemma lsc_sq_Icc {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (a b Mψ : ℝ) (hM : 0 < Mψ) (ha : 0 < a) (hab : a < b)
    (x : EuclideanSpace ℝ (Fin n)) : let e := levelSetCutoff Ω ψ a b Mψ x
    0 ≤ e ∧ e ≤ 1 ∧ e ^ 2 ≤ 1 ∧ 0 ≤ 1 - e ^ 2 := by
  intro e; have h0 := levelSetCutoff_nonneg Ω ψ hM ha hab x
  have h1 := levelSetCutoff_le_one Ω ψ hM ha hab x; exact ⟨h0, h1, by nlinarith, by nlinarith⟩
/-- Triangle inequality for `fderiv` of `f - h` via `f - g` and `g - h`. -/
lemma fderiv_sub_tri {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f g h : EuclideanSpace ℝ (Fin n) → V} {x : EuclideanSpace ℝ (Fin n)}
    (hfg : ContDiffAt ℝ 1 (f - g) x) (hgh : ContDiffAt ℝ 1 (g - h) x) :
    ‖fderiv ℝ (fun y ↦ f y - h y) x‖ ≤
      ‖fderiv ℝ (fun y ↦ f y - g y) x‖ + ‖fderiv ℝ (fun y ↦ g y - h y) x‖ := by
  rw [show (fun y ↦ f y - h y) = (f - g) + (g - h) from funext fun _ ↦ by simp,
    fderiv_add (hfg.differentiableAt one_ne_zero) (hgh.differentiableAt one_ne_zero)]
  exact norm_add_le _ _
/-- Entrywise partial derivative bound by `‖fderiv ℝ f x‖`. -/
lemma abs_partialDeriv_le {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin n) : |partialDeriv k f x| ≤ ‖fderiv ℝ f x‖ := by
  rw [partialDeriv_apply, ← Real.norm_eq_abs]
  exact ((fderiv ℝ f x).le_opNorm _).trans_eq (by simp [PiLp.norm_single])
/-- First-derivative bound for `partialDeriv i f` via `‖iteratedFDeriv ℝ 2 f x‖`. -/
lemma norm_fderiv_partialDeriv_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {M₂ : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hΩ : IsOpen Ω)
    (hf : ContDiffOn ℝ 2 f Ω) (hx : x ∈ Ω) (hb : ‖iteratedFDeriv ℝ 2 f x‖ ≤ M₂) (i : Fin n) :
    ‖fderiv ℝ (partialDeriv i f) x‖ ≤ M₂ := by
  have hd := ((hf.fderiv_of_isOpen hΩ (m := 1) le_rfl).contDiffAt
    (hΩ.mem_nhds hx)).differentiableAt one_ne_zero
  let ev := ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))
  have hev : ‖ev‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ by
    simpa [ev, PiLp.norm_single] using L.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  rw [partialDeriv_def, show (fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1)) = ⇑ev ∘ fderiv ℝ f
    from rfl, (ev.hasFDerivAt.comp x hd.hasFDerivAt).fderiv,
    ← TauCeti.continuousMultilinearCurryFin2_iteratedFDeriv_two f x]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul_of_nonneg_right hev
    (norm_nonneg _)).trans (by simpa [LinearIsometryEquiv.norm_map] using hb))
/-- `ContDiff` regularity for entries of `symGrad W`. -/
lemma contDiff_symGrad_entry' {n : ℕ} {m : WithTop ℕ∞}
    {W : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hW : ContDiff ℝ (m + 1) W)
    (i j : Fin n) : ContDiff ℝ m (fun y ↦ symGrad W y i j) := by
  simp_rw [show ∀ y, symGrad W y i j = (1 / 2 : ℝ) * (partialDeriv i (fun z ↦ W z j) y +
    partialDeriv j (fun z ↦ W z i) y) from fun y ↦ by simp [symGrad_apply, partialDeriv_apply]]
  exact contDiff_const.mul ((contDiff_partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) j).contDiff.comp
    hW) i).add (contDiff_partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hW) j))
/-- Uniform `C^3` product bound `‖D^m(fg)‖ ≤ 8 C₁ C₂ R^m` for all `m ≤ 3`. -/
lemma norm_iteratedFDeriv_mul_rpow_all_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f g : E → ℝ} {x : E} {C₁ C₂ R : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hR : 0 ≤ R) (hf_cd : ContDiffAt ℝ 3 f x) (hg_cd : ContDiffAt ℝ 3 g x)
    (hf : ∀ m ≤ 3, ‖iteratedFDeriv ℝ m f x‖ ≤ C₁ * R ^ m)
    (hg : ∀ m ≤ 3, ‖iteratedFDeriv ℝ m g x‖ ≤ C₂ * R ^ m) :
    ∀ m ≤ 3, ‖iteratedFDeriv ℝ m (fun y ↦ f y * g y) x‖ ≤ 8 * C₁ * C₂ * R ^ m := by
  have f0 : |f x| ≤ C₁ := by simpa [norm_iteratedFDeriv_zero] using hf 0 (by decide)
  have f1 : ‖fderiv ℝ f x‖ ≤ C₁ * R := by simpa [norm_iteratedFDeriv_one] using hf 1 (by decide)
  have g0 : |g x| ≤ C₂ := by simpa [norm_iteratedFDeriv_zero] using hg 0 (by decide)
  have g1 : ‖fderiv ℝ g x‖ ≤ C₂ * R := by simpa [norm_iteratedFDeriv_one] using hg 1 (by decide)
  have h1 := (norm_iteratedFDeriv_mul_three_bounds hC₁ (mul_nonneg hC₁ hR) (by positivity) hf_cd
    hg_cd f0 f1 (hf 2 (by decide)) (hf 3 (by decide)) g0 g1 (hg 2 (by decide)) (hg 3 (by decide))).1
  have h23 := norm_iteratedFDeriv_mul_rpow_le hC₁ hR hf_cd hg_cd hf hg
  intro m hm3; have hC12 := mul_nonneg hC₁ hC₂; interval_cases m
  · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, abs_mul, pow_zero, mul_one]
    linarith [mul_le_mul f0 g0 (abs_nonneg _) hC₁]
  · rw [norm_iteratedFDeriv_one, pow_one]; exact h1.trans (by linarith [mul_nonneg hC12 hR])
  · exact h23.1.trans (by linarith [mul_nonneg hC12 (sq_nonneg R)])
  · exact h23.2
/-- `C^3` bounds for `levelSetCutoff` and its square. -/
lemma levelSetCutoff_rpow_sq_le {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ : EuclideanSpace ℝ (Fin n) → ℝ} {a b Mψ R : ℝ} (hΩ : IsOpen Ω)
    (hψ : ContDiffOn ℝ 1 ψ Ω) (hMψ : 0 < Mψ) (ha : 0 < a) (hab : a < b) (hba : b - a ≤ 2 * a)
    (hr : 4 * Mψ / (b - a) ≤ R) (hR : 0 ≤ R) (x : EuclideanSpace ℝ (Fin n)) :
    ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (levelSetCutoff Ω ψ a b Mψ) x‖ ≤ bumpCm n * R ^ k ∧
      ‖iteratedFDeriv ℝ k (fun y ↦ levelSetCutoff Ω ψ a b Mψ y ^ 2) x‖ ≤
        8 * bumpCm n ^ 2 * R ^ k := by
  have hcd := contDiff_levelSetCutoff hΩ hψ hMψ ha hab
  have hCm0 := zero_le_one.trans (one_le_bumpCm n)
  have h1 : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (levelSetCutoff Ω ψ a b Mψ) x‖ ≤ bumpCm n * R ^ k :=
    fun k hk ↦ ((by rw [Real.rpow_neg (by positivity : 0 < (b - a) / (4 * Mψ)).le,
        Real.rpow_natCast, ← inv_pow, inv_div] :
        ((b - a) / (4 * Mψ)) ^ (-(k : ℝ)) = (4 * Mψ / (b - a)) ^ k) ▸
        norm_iteratedFDeriv_levelSetCutoff_le hΩ hψ hMψ ha hab hba k x).trans
        (mul_le_mul (bumpPhi_le_bumpCm hk) (pow_le_pow_left₀ (by positivity) hr k) (by positivity)
          ((MeasureTheory.mollifierDerivConst_nonneg _ k).trans (bumpPhi_le_bumpCm hk)))
  have h2 := norm_iteratedFDeriv_mul_rpow_all_le hCm0 hCm0 hR
    (hcd.contDiffAt.of_le (by simp)) (hcd.contDiffAt.of_le (by simp)) h1 h1
  intro k hk; refine ⟨h1 k hk, ?_⟩
  rw [show (fun y ↦ levelSetCutoff Ω ψ a b Mψ y ^ 2) =
    fun y ↦ levelSetCutoff Ω ψ a b Mψ y * levelSetCutoff Ω ψ a b Mψ y from funext fun _ ↦ sq _]
  exact (h2 k hk).trans_eq (by ring)
/-- Higher-derivative bound for `mollifyScalar l f - c` of orders `1 ≤ i ≤ 3`. -/
lemma norm_iteratedFDeriv_sub_const_mollify_le {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {s f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {l c Mf : ℝ} (hl : 0 < l) (hΩ : IsOpen Ω)
    (hball : Metric.closedBall x l ⊆ Ω) (hf_cd : ContDiffOn ℝ 1 f Ω)
    (hf_bnd : ∀ y ∈ Ω, ‖fderiv ℝ f y‖ ≤ Mf) (hMf : 0 ≤ Mf) (hs_cd : ContDiff ℝ ∞ s)
    (hev : s =ᶠ[𝓝 x] fun y ↦ mollifyScalar l f y - c) {i : ℕ} (hi1 : 1 ≤ i) (hi3 : i ≤ 3) :
    ‖iteratedFDeriv ℝ i s x‖ ≤ bumpCm n * Mf * l * l⁻¹ ^ i := by
  have hcd : ContDiffAt ℝ i (mollifyScalar l f) x := ((hs_cd.contDiffAt.add
    (contDiffAt_const (c := c))).congr_of_eventuallyEq (hev.mono fun _ h ↦ by linarith)).of_le
      (by simp)
  rw [(hev.iteratedFDeriv ℝ i).eq_of_nhds, show (fun y ↦ mollifyScalar l f y - c) =
      mollifyScalar l f + fun _ ↦ -c from funext fun _ ↦ sub_eq_add_neg _ _,
    iteratedFDeriv_add_apply hcd contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hi1), Pi.zero_apply, add_zero]
  have hm1 := norm_iteratedFDeriv_mollifyScalar_add_le 1 (i - 1) hl hΩ hball hf_cd
    fun y hy ↦ by rw [norm_iteratedFDeriv_one]; exact hf_bnd y (hball hy)
  rw [show 1 + (i - 1) = i by omega, Real.rpow_neg hl.le, Real.rpow_natCast, ← inv_pow] at hm1
  have hpow : l⁻¹ ^ (i - 1) = l * l⁻¹ ^ i := by
    conv_rhs => rw [← Nat.sub_add_cancel hi1, pow_succ']
    rw [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul]
  exact hm1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (bumpPhi_le_bumpCm (by omega)) hMf) (by positivity)).trans_eq (by rw [hpow]; ring))
end SharedGluingAndMollify

section CutoffStep

/-- Gluing cutoff `η_{q+1}` supported on `\{\psi > (9/8) δ₁\}`. -/
@[expose] def cEta {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ₁ Mψ : ℝ) := levelSetCutoff Ω ψ ((9 / 8 : ℝ) * δ₁) ((5 / 4 : ℝ) * δ₁) Mψ
/-- Cut-off `η_{q+2}` supported on `\{\psi > (3/2) δ₂\}`. -/
@[expose] def cEta2 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ₂ Mψ : ℝ) := levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₂) (2 * δ₂) Mψ
/-- Stage-`q` smooth truncation `\psi_{q+1}`. -/
@[expose] def cPsi1 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ₁ Mψ : ℝ) := smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ) ψ δ₁
/-- Stage-`(q+1)` smooth truncation `\psi_{q+2}`. -/
@[expose] def cPsi2 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ₂ Mψ : ℝ) := smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₂) (2 * δ₂) Mψ) ψ δ₂
/-- Base matrix field `A = \psi I + (1/2) \nabla v^b \otimes \nabla v^b`. -/
@[expose] def cA {n : ℕ} (ψ vb : EuclideanSpace ℝ (Fin n) → ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := ψ z • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • gradOuter vb z
/-- Stage-`q` deficit matrix `D_q`. -/
@[expose] def cDq {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ Mψ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  cA ψ vb z - (1 / 2 : ℝ) • gradOuter Vq z - symGrad Wq z -
    cPsi1 Ω ψ δ₁ Mψ z • (1 : Matrix (Fin n) (Fin n) ℝ)
/-- Mollified and boundary-blended target deficit matrix `\tilde{D}`. -/
@[expose] def cTildeD {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ δ₂ Mψ l : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : Matrix (Fin n) (Fin n) ℝ :=
  cEta Ω ψ δ₁ Mψ y ^ 2 • (Matrix.of (fun i j ↦ mollifyScalar l (Ω.indicator fun z ↦
      cA ψ vb z i j) y) - (1 / 2 : ℝ) • gradOuter (mollifyScalar l (Ω.indicator Vq)) y -
      symGrad (mollifyVec l (Ω.indicator Wq)) y - δ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
    ((1 - cEta Ω ψ δ₁ Mψ y ^ 2) * cEta2 Ω ψ δ₂ Mψ y ^ 2 *
      (mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ)) y - δ₂)) • (1 : Matrix (Fin n) (Fin n) ℝ)
/-- Blended smooth scalar field `v_0`. -/
@[expose] def cV0 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ₁ Mψ l : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  cEta Ω ψ δ₁ Mψ y ^ 2 * mollifyScalar l (Ω.indicator Vq) y + (1 - cEta Ω ψ δ₁ Mψ y ^ 2) * Vq y
/-- Blended smooth vector field `w_0`. -/
@[expose] def cW0 {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ Mψ l : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  cEta Ω ψ δ₁ Mψ y ^ 2 • mollifyVec l (Ω.indicator Wq) y + (1 - cEta Ω ψ δ₁ Mψ y ^ 2) • Wq y

theorem cEta_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ₁ Mψ : ℝ) :
    cEta Ω ψ δ₁ Mψ = levelSetCutoff Ω ψ ((9 / 8 : ℝ) * δ₁) ((5 / 4 : ℝ) * δ₁) Mψ := rfl

theorem cEta_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (δ₁ Mψ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    cEta Ω ψ δ₁ Mψ z = levelSetCutoff Ω ψ ((9 / 8 : ℝ) * δ₁) ((5 / 4 : ℝ) * δ₁) Mψ z := rfl

theorem cEta2_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (δ₂ Mψ : ℝ) :
    cEta2 Ω ψ δ₂ Mψ = levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₂) (2 * δ₂) Mψ := rfl

theorem cEta2_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (δ₂ Mψ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    cEta2 Ω ψ δ₂ Mψ z = levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₂) (2 * δ₂) Mψ z := rfl

theorem cPsi1_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (δ₁ Mψ : ℝ) :
    cPsi1 Ω ψ δ₁ Mψ =
      smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ) ψ δ₁ := rfl

theorem cPsi1_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (δ₁ Mψ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    cPsi1 Ω ψ δ₁ Mψ z =
      smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ) ψ δ₁ z := rfl

theorem cPsi2_def {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (δ₂ Mψ : ℝ) :
    cPsi2 Ω ψ δ₂ Mψ =
      smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₂) (2 * δ₂) Mψ) ψ δ₂ := rfl

theorem cPsi2_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ) (δ₂ Mψ : ℝ) (z : EuclideanSpace ℝ (Fin n)) :
    cPsi2 Ω ψ δ₂ Mψ z =
      smoothTrunc (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₂) (2 * δ₂) Mψ) ψ δ₂ z := rfl

theorem cA_apply {n : ℕ} (ψ vb : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    cA ψ vb z = ψ z • (1 : Matrix (Fin n) (Fin n) ℝ) + (1 / 2 : ℝ) • gradOuter vb z := rfl

theorem cDq_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ Mψ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) :
    cDq Ω ψ vb Vq Wq δ₁ Mψ z =
      cA ψ vb z - (1 / 2 : ℝ) • gradOuter Vq z - symGrad Wq z -
        cPsi1 Ω ψ δ₁ Mψ z • (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

theorem cTildeD_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ δ₂ Mψ l : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l y =
      cEta Ω ψ δ₁ Mψ y ^ 2 • (Matrix.of (fun i j ↦ mollifyScalar l (Ω.indicator fun z ↦
          cA ψ vb z i j) y) - (1 / 2 : ℝ) • gradOuter (mollifyScalar l (Ω.indicator Vq)) y -
          symGrad (mollifyVec l (Ω.indicator Wq)) y - δ₂ • (1 : Matrix (Fin n) (Fin n) ℝ)) +
        ((1 - cEta Ω ψ δ₁ Mψ y ^ 2) * cEta2 Ω ψ δ₂ Mψ y ^ 2 *
          (mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ)) y - δ₂)) •
            (1 : Matrix (Fin n) (Fin n) ℝ) := rfl

theorem cV0_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ Vq : EuclideanSpace ℝ (Fin n) → ℝ) (δ₁ Mψ l : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cV0 Ω ψ Vq δ₁ Mψ l y =
      cEta Ω ψ δ₁ Mψ y ^ 2 * mollifyScalar l (Ω.indicator Vq) y +
        (1 - cEta Ω ψ δ₁ Mψ y ^ 2) * Vq y := rfl

theorem cW0_apply {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n))) (ψ : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ Mψ l : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    cW0 Ω ψ Wq δ₁ Mψ l y =
      cEta Ω ψ δ₁ Mψ y ^ 2 • mollifyVec l (Ω.indicator Wq) y +
        (1 - cEta Ω ψ δ₁ Mψ y ^ 2) • Wq y := rfl

/-- Domain-level standing assumptions for the cut-off stage induction. -/
structure DomainAssm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ vb : EuclideanSpace ℝ (Fin n) → ℝ) (Mψ Mb : ℝ) : Prop where
  /-- Openness of `Ω`. -/
  hΩ : IsOpen Ω
  /-- Continuity of `ψ` on `closure Ω`. -/
  hψc : ContinuousOn ψ (closure Ω)
  /-- `C^1` regularity of `ψ` on `Ω`. -/
  hψd : ContDiffOn ℝ 1 ψ Ω
  /-- Zero boundary value of `ψ`. -/
  hbdry : ∀ z ∈ frontier Ω, ψ z = 0
  /-- Continuity of `vb` on `closure Ω`. -/
  hvbc : ContinuousOn vb (closure Ω)
  /-- Harmonicity of `vb` on `Ω`. -/
  hvbh : HarmonicOnNhd vb Ω
  /-- Lower bound `1 ≤ Mψ`. -/
  hMψ : 1 ≤ Mψ
  /-- Lower bound `1 ≤ Mb`. -/
  hMb : 1 ≤ Mb
  /-- `C^1` bound on `ψ` in `Ω`. -/
  hψb : ∀ z ∈ Ω, |ψ z| ≤ Mψ ∧ ‖fderiv ℝ ψ z‖ ≤ Mψ
  /-- `C^2` bound on `vb` in `Ω`. -/
  hvbb : ∀ z ∈ Ω, |vb z| ≤ Mb ∧ ‖fderiv ℝ vb z‖ ≤ Mb ∧ ‖iteratedFDeriv ℝ 2 vb z‖ ≤ Mb

/-- Stage-`q` inductive assumptions for the cut-off stage induction. -/
structure StageAssm {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (σ δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ) : Prop where
  /-- Continuity of `Vq` on `closure Ω`. -/
  hVq_c : ContinuousOn Vq (closure Ω)
  /-- `C^2` regularity of `Vq` on `Ω`. -/
  hVq_d : ContDiffOn ℝ 2 Vq Ω
  /-- Continuity of `Wq` on `closure Ω`. -/
  hWq_c : ContinuousOn Wq (closure Ω)
  /-- `C^2` regularity of `Wq` on `Ω`. -/
  hWq_d : ContDiffOn ℝ 2 Wq Ω
  /-- Boundary condition on `frontier Ω`. -/
  hbd : ∀ z ∈ frontier Ω, Vq z = vb z ∧ Wq z = 0
  /-- Stage parameter inequalities. -/
  hpar : 0 < σ ∧ σ ≤ 1 / 6 ∧ 0 < δ₁ ∧ δ₁ ≤ σ ∧ 0 < δ₂ ∧ δ₂ ≤ σ * δ₁ ∧
    0 < mu0 ∧ 0 < l ∧ l ≤ 1 ∧ mu0 * l ≤ 1 ∧ 1 ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 ∧ 0 < K
  /-- `C^1` bounds for `Vq` and `Wq`. -/
  hVW1 : ∀ z ∈ Ω, |Vq z| ≤ Real.sqrt K ∧ ‖fderiv ℝ Vq z‖ ≤ Real.sqrt K ∧
    ‖Wq z‖ ≤ Real.sqrt K ∧ ‖fderiv ℝ Wq z‖ ≤ Real.sqrt K
  /-- `C^2` bounds for `Vq` and `Wq`. -/
  hVW2 : ∀ z ∈ Ω, ‖iteratedFDeriv ℝ 2 Vq z‖ ≤ δ₁ ^ (1 / 2 : ℝ) * mu0 ∧
    ‖iteratedFDeriv ℝ 2 Wq z‖ ≤ δ₁ ^ (1 / 2 : ℝ) * mu0
  /-- Entrywise bound on stage-`q` deficit `cDq`. -/
  hDq : ∀ z ∈ Ω, ∀ i j, |cDq Ω ψ vb Vq Wq δ₁ Mψ z i j| ≤ σ * δ₁
  /-- Boundary-neighborhood constancy on `ψ ≤ (3/2) δ₁`. -/
  hlo : ∀ z ∈ Ω, ψ z ≤ (3 / 2 : ℝ) * δ₁ → Vq z = vb z ∧ Wq z = 0 ∧ cDq Ω ψ vb Vq Wq δ₁ Mψ z = 0
  /-- Cut-off length-scale bounds. -/
  hcut : l ≤ δ₂ / C_cut ∧ 8 * bumpCm n * (1 + 16 * bumpCm n) * Mψ / σ ^ 3 ≤ C_cut ∧
    512 * bumpCm n ^ 2 * Mψ ≤ C_cut ∧ 2 * cHarm n * Mb * Mψ ≤ C_cut

/-- Lower bounds `32 M_ψ ≤ C_cut` and `8 bumpCm M_ψ ≤ C_cut`. -/
lemma hcut_32 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut) :
    32 * Mψ ≤ C_cut ∧ 8 * bumpCm n * Mψ ≤ C_cut := by
  have hCm := one_le_bumpCm n; have hM : 0 ≤ Mψ := by linarith [hd.hMψ]
  have h1 : 1 ≤ bumpCm n ^ 2 := one_le_pow₀ hCm; have h2 : bumpCm n ≤ bumpCm n ^ 2 := by nlinarith
  exact ⟨(by nlinarith [hs.hcut.2.2.1]), (by nlinarith [hs.hcut.2.2.1])⟩

/-- Closed-ball containment and Lipschitz oscillation for `\psi` where `\psi x > c`. -/
lemma ball_subset_psi_of_gt {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb : EuclideanSpace ℝ (Fin n) → ℝ} {Mψ Mb c : ℝ} (l : ℝ) {x : EuclideanSpace ℝ (Fin n)}
    (hd : DomainAssm Ω ψ vb Mψ Mb) (hxΩ : x ∈ Ω) (hc : 0 < c) (hcx : c < ψ x) (hl : l < c / Mψ) :
    Metric.closedBall x l ⊆ Ω ∧ ∀ y ∈ Metric.closedBall x l, |ψ y - ψ x| ≤ Mψ * l := by
  have hMψ : 0 < Mψ := by linarith [hd.hMψ]
  obtain ⟨hsub, hlip⟩ := ball_subset_of_pos_on_and_zero_frontier hd.hΩ hd.hψc hd.hψd hd.hbdry
    hMψ (fun z hz ↦ (hd.hψb z hz).2) hxΩ hc hcx.le
  have hcb := Metric.closedBall_subset_ball (x := x) hl
  exact ⟨hcb.trans hsub, fun y hy ↦ (hlip y (hcb hy)).trans (mul_le_mul_of_nonneg_left
    (by simpa [Metric.mem_closedBall, dist_eq_norm] using hy) hMψ.le)⟩

/-- Closed-ball containment and `M_ψ l ≤ δ₂ / 32` where `\psi x > (5/4) δ₂`. -/
lemma ball_subset_of_gt_54d2 {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hx : (5 / 4 : ℝ) * δ₂ < ψ x) :
    Metric.closedBall x l ⊆ Ω ∧ (∀ y ∈ Metric.closedBall x l, |ψ y - ψ x| ≤ Mψ * l) ∧
    Mψ * l ≤ δ₂ / 32 := by
  have hMψ : 0 < Mψ := by linarith [hd.hMψ]
  have hδ₂ := hs.hpar.2.2.2.2.1
  have hl_32 : Mψ * l ≤ δ₂ / 32 := (mul_le_mul_of_nonneg_left (hs.hcut.1.trans
    (div_le_div_of_nonneg_left hδ₂.le (by positivity) (hcut_32 hd hs).1)) hMψ.le).trans_eq
    (by field_simp)
  have hbl := ball_subset_psi_of_gt l hd hxΩ (by positivity) hx
    (by rw [lt_div_iff₀ hMψ, mul_comm]; linarith [hδ₂, hl_32])
  exact ⟨hbl.1, hbl.2, hl_32⟩

/-- Neighborhood identifications in the transition strip `(5/4) δ₂ < \psi x ≤ (5/4) δ₁`. -/
lemma cutoffStep_lo_nhds {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hxlo : (5 / 4 : ℝ) * δ₂ < ψ x)
    (hxhi : ψ x ≤ (5 / 4 : ℝ) * δ₁) :
    let U_lo := {y ∈ Ω | ψ y < (3 / 2 : ℝ) * δ₁}
    Metric.closedBall x l ⊆ U_lo ∧ Vq =ᶠ[𝓝 x] vb ∧ Wq =ᶠ[𝓝 x] 0 ∧
    mollifyScalar l (Ω.indicator Vq) =ᶠ[𝓝 x] mollifyScalar l vb ∧
    mollifyVec l (Ω.indicator Wq) =ᶠ[𝓝 x] 0 ∧
    mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ)) =ᶠ[𝓝 x] mollifyScalar l ψ ∧
    (∀ z ∈ Metric.closedBall x l, ‖iteratedFDeriv ℝ 2 vb z‖ ≤ δ₁ ^ (1 / 2 : ℝ) * mu0) := by
  intro U_lo; obtain ⟨hbl1, hbl2, hl_32⟩ := ball_subset_of_gt_54d2 hd hs hxΩ hxlo
  rcases hs.hpar with ⟨hσ0, hσ6, hδ₁, _, hδ₂, hδ₂_le, _, hl, _⟩
  have hMψ0 : 0 < Mψ := by linarith [hd.hMψ]
  have hδ₂_le1 : δ₂ ≤ δ₁ / 6 := hδ₂_le.trans (by nlinarith)
  have hU_lo : IsOpen U_lo := hd.hψd.continuousOn.isOpen_inter_preimage hd.hΩ isOpen_Iio
  have hball_lo : Metric.closedBall x l ⊆ U_lo := fun y hy ↦
    ⟨hbl1 hy, by linarith [(abs_le.mp (hbl2 y hy)).2, hl_32, hδ₂_le1]⟩
  have hx_lo : x ∈ U_lo := hball_lo (Metric.mem_closedBall_self hl.le)
  have hm_eq : ∀ (f g : EuclideanSpace ℝ (Fin n) → ℝ), (∀ y ∈ U_lo, f y = g y) →
      mollifyScalar l (Ω.indicator f) =ᶠ[𝓝 x] mollifyScalar l g := fun f g hfg ↦
    (mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hbl1).trans
      ((mollifyScalar_indicator_eventuallyEq _ hl hU_lo hball_lo).symm.trans
        ((Set.indicator_congr hfg) ▸ mollifyScalar_indicator_eventuallyEq g hl hU_lo hball_lo))
  refine ⟨hball_lo,
    Filter.eventually_of_mem (hU_lo.mem_nhds hx_lo) fun y hy ↦ (hs.hlo y hy.1 hy.2.le).1,
    Filter.eventually_of_mem (hU_lo.mem_nhds hx_lo) fun y hy ↦ (hs.hlo y hy.1 hy.2.le).2.1,
    hm_eq Vq vb fun y hy ↦ (hs.hlo y hy.1 hy.2.le).1, ?_,
    hm_eq _ ψ (fun y hy ↦ (smoothTrunc_bounds_on_domain hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
      (fun z hz ↦ (hd.hψb z hz).2) hδ₁ y).2.1 hy.2.le), fun z hz ↦ ?_⟩
  · have hz_m0 : mollifyVec l (0 : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) = 0 := by
      ext z i; simp [mollifyVec_apply, mollifyScalar_apply, MeasureTheory.radialMollification_apply]
    have hind : U_lo.indicator Wq = U_lo.indicator 0 := Set.indicator_congr
      fun y (hy : y ∈ Ω ∧ ψ y < (3 / 2 : ℝ) * δ₁) ↦ (hs.hlo y hy.1 hy.2.le).2.1
    have hmv0 := mollifyVec_indicator_eventuallyEq 0 hl hU_lo hball_lo
    rw [hz_m0] at hmv0
    exact (mollifyVec_indicator_eventuallyEq _ hl hd.hΩ hbl1).trans
      ((mollifyVec_indicator_eventuallyEq _ hl hU_lo hball_lo).symm.trans (hind ▸ hmv0))
  · have hzd : Vq =ᶠ[𝓝 z] vb := Filter.eventually_of_mem (hU_lo.mem_nhds (hball_lo hz))
      fun y (hy : y ∈ Ω ∧ ψ y < (3 / 2 : ℝ) * δ₁) ↦ (hs.hlo y hy.1 hy.2.le).1
    rw [← (hzd.iteratedFDeriv ℝ 2).eq_of_nhds]; exact (hs.hVW2 z (hbl1 hz)).1

/-- Regularity and sup-bound `|cPsi1| ≤ M_ψ` on `\Omega`. -/
lemma cPsi1_cd_and_bnd {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb : EuclideanSpace ℝ (Fin n) → ℝ} {δ₁ Mψ Mb : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hδ₁ : 0 < δ₁) : ContDiffOn ℝ 1 (cPsi1 Ω ψ δ₁ Mψ) Ω ∧ ∀ z ∈ Ω, |cPsi1 Ω ψ δ₁ Mψ z| ≤ Mψ := by
  have hMψ : 0 < Mψ := by linarith [hd.hMψ]
  refine ⟨contDiffOn_smoothTrunc ((contDiff_levelSetCutoff hd.hΩ hd.hψd hMψ (by positivity)
    (by linarith)).contDiffOn.of_le (by simp)) hd.hψd, fun z hz ↦ ?_⟩
  rw [cPsi1]; by_cases hle : ψ z ≤ (3 / 2 : ℝ) * δ₁
  · rw [(smoothTrunc_bounds_on_domain hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ
      (fun w hw ↦ (hd.hψb w hw).2) hδ₁ z).2.1 hle]; exact (hd.hψb z hz).1
  · have hψz := abs_le.mp (hd.hψb z hz).1
    obtain ⟨_, _, hsq1, h1sq⟩ := lsc_sq_Icc Ω ψ ((3/2:ℝ)*δ₁) (2*δ₁) Mψ hMψ (by positivity)
      (by linarith) z
    rw [smoothTrunc_apply, abs_le]; constructor <;>
      nlinarith [sq_nonneg (levelSetCutoff Ω ψ ((3 / 2 : ℝ) * δ₁) (2 * δ₁) Mψ z)]

/-- Local integrability witness bundle for cut-off stage indicators. -/
structure LocIntFields {n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin n)))
    (ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ)
    (Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (δ₁ Mψ : ℝ) : Prop where
  /-- Local integrability of `Ω.indicator Vq`. -/
  tv : LocallyIntegrable (Ω.indicator Vq) volume
  /-- Local integrability of `Ω.indicator Wq`. -/
  tw : LocallyIntegrable (Ω.indicator Wq) volume
  /-- Local integrability of `Ω.indicator (cPsi1 ...)`. -/
  ψ₁ : LocallyIntegrable (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ)) volume
  /-- Local integrability of `Ω.indicator (partialDeriv i Vq)`. -/
  dv : ∀ i, LocallyIntegrable (Ω.indicator (partialDeriv i Vq)) volume
  /-- Local integrability of `Ω.indicator (cA ... i j)`. -/
  A : ∀ i j, LocallyIntegrable (Ω.indicator fun z ↦ cA ψ vb z i j) volume
  /-- Local integrability of `Ω.indicator (∂_i Vq * ∂_j Vq)`. -/
  go : ∀ i j, LocallyIntegrable (Ω.indicator fun z ↦ partialDeriv i Vq z * partialDeriv j Vq z)
    volume
  /-- Local integrability of `Ω.indicator (symGrad Wq i j)`. -/
  sym : ∀ i j, LocallyIntegrable (Ω.indicator fun z ↦ symGrad Wq z i j) volume
  /-- Local integrability of `Ω.indicator (cDq ... i j)`. -/
  Dq : ∀ i j, LocallyIntegrable (Ω.indicator fun z ↦ cDq Ω ψ vb Vq Wq δ₁ Mψ z i j) volume
  /-- Local integrability of `Ω.indicator (∂_i Wq_j)`. -/
  dw : ∀ i j, LocallyIntegrable (Ω.indicator (partialDeriv i fun z ↦ Wq z j)) volume

/-- Constructs `LocIntFields` from `DomainAssm` and `StageAssm`. -/
lemma locInt_cutoff_fields {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut) :
    LocIntFields Ω ψ vb Vq Wq δ₁ Mψ := by
  obtain ⟨hψ₁_cd, hψ₁_bnd⟩ := cPsi1_cd_and_bnd hd hs.hpar.2.2.1
  have hMψ : 0 ≤ Mψ := by linarith [hd.hMψ]
  have hMb : 0 ≤ Mb := by linarith [hd.hMb]
  have hpdw : ∀ r s : Fin n, ∀ z ∈ Ω, |partialDeriv r (fun u ↦ Wq u s) z| ≤ Real.sqrt K :=
    fun r s z hz ↦ by
      have hd' := ((hs.hWq_d.of_le one_le_two).contDiffAt (hd.hΩ.mem_nhds hz)).differentiableAt
        one_ne_zero
      rw [partialDeriv_apply, show (fun u ↦ Wq u s) = ⇑(EuclideanSpace.proj (𝕜 := ℝ) s) ∘ Wq
        from rfl, ((EuclideanSpace.proj (𝕜 := ℝ) s).hasFDerivAt.comp z hd'.hasFDerivAt).fderiv,
        ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
      exact (PiLp.norm_apply_le _ s).trans (((fderiv ℝ Wq z).le_opNorm _).trans
        (by simpa [PiLp.norm_single] using (hs.hVW1 z hz).2.2.2))
  have hdv := fun k ↦ continuousOn_partialDeriv hd.hΩ (hs.hVq_d.of_le one_le_two) k
  have hdb := fun k ↦ continuousOn_partialDeriv hd.hΩ (hd.hvbh.contDiffOn.of_le one_le_two) k
  have hdw : ∀ r s : Fin n, ContinuousOn (partialDeriv r fun z ↦ Wq z s) Ω := fun r s ↦
    continuousOn_partialDeriv hd.hΩ
      ((EuclideanSpace.proj (𝕜 := ℝ) s).contDiff.comp_contDiffOn (hs.hWq_d.of_le one_le_two)) r
  have hA_c : ∀ i j, ContinuousOn (fun z ↦ cA ψ vb z i j) Ω := fun i j ↦ by
    simp only [cA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gradOuter_apply]
    exact (hd.hψd.continuousOn.mul continuousOn_const).add
      (continuousOn_const.mul ((hdb i).mul (hdb j)))
  have hsym_c : ∀ i j, ContinuousOn (fun z ↦ symGrad Wq z i j) Ω := fun i j ↦ by
    simp_rw [show ∀ y, symGrad Wq y i j = (1 / 2 : ℝ) * (partialDeriv i (fun z ↦ Wq z j) y +
      partialDeriv j (fun z ↦ Wq z i) y) from fun y ↦ by simp [symGrad_apply, partialDeriv_apply]]
    exact continuousOn_const.mul ((hdw i j).add (hdw j i))
  have hA_b : ∀ i j z, z ∈ Ω → |cA ψ vb z i j| ≤ Mψ + (1 / 2 : ℝ) * Mb ^ 2 := fun i j z hz ↦ by
    have h1 : |(1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ 1 := by
      by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
    simp only [cA, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, gradOuter_apply]
    have t1 := (abs_mul (ψ z) _).symm ▸ (mul_le_mul (hd.hψb z hz).1 h1 (abs_nonneg _)
      hMψ).trans_eq (mul_one _)
    have t2 := mul_le_mul ((abs_partialDeriv_le vb z i).trans (hd.hvbb z hz).2.1)
      ((abs_partialDeriv_le vb z j).trans (hd.hvbb z hz).2.1) (abs_nonneg _) hMb
    rw [← abs_mul, ← sq] at t2
    exact (abs_add_le _ _).trans
      (add_le_add t1 (by rw [abs_mul, abs_of_nonneg (by norm_num)]; linarith))
  have li := fun {f : EuclideanSpace ℝ (Fin n) → ℝ} (hc : ContinuousOn f Ω)
      (hb : ∃ M, ∀ z ∈ Ω, ‖f z‖ ≤ M) ↦
    locallyIntegrable_indicator_open_of_bounded hd.hΩ hc hb
  refine ⟨li (hs.hVq_c.mono subset_closure) ⟨_, fun z hz ↦ by simpa using (hs.hVW1 z hz).1⟩,
    locallyIntegrable_indicator_open_of_bounded hd.hΩ (hs.hWq_c.mono subset_closure)
      ⟨_, fun z hz ↦ (hs.hVW1 z hz).2.2.1⟩,
    li hψ₁_cd.continuousOn ⟨Mψ, fun z hz ↦ by simpa using hψ₁_bnd z hz⟩,
    fun i ↦ li (hdv i) ⟨_, fun z hz ↦ by
      simpa using (abs_partialDeriv_le Vq z i).trans (hs.hVW1 z hz).2.1⟩,
    fun i j ↦ li (hA_c i j) ⟨_, fun z hz ↦ by simpa using hA_b i j z hz⟩,
    fun i j ↦ li ((hdv i).mul (hdv j)) ⟨Real.sqrt K ^ 2, fun z hz ↦ by
      rw [Real.norm_eq_abs, abs_mul, sq]; exact mul_le_mul ((abs_partialDeriv_le Vq z i).trans
        (hs.hVW1 z hz).2.1) ((abs_partialDeriv_le Vq z j).trans (hs.hVW1 z hz).2.1)
        (abs_nonneg _) (Real.sqrt_nonneg _)⟩,
    fun i j ↦ li (hsym_c i j) ⟨Real.sqrt K, fun z hz ↦ by
      simp only [symGrad_apply, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hi := hpdw i j z hz; have hj := hpdw j i z hz; simp only [partialDeriv_apply] at hi hj
      linarith [abs_add_le (fderiv ℝ (fun u ↦ Wq u j) z (EuclideanSpace.single i 1))
        (fderiv ℝ (fun u ↦ Wq u i) z (EuclideanSpace.single j 1))]⟩,
    fun i j ↦ li (by
      simp only [cDq, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, gradOuter_apply]
      exact (((hA_c i j).sub (continuousOn_const.mul ((hdv i).mul (hdv j)))).sub
        (hsym_c i j)).sub (hψ₁_cd.continuousOn.mul continuousOn_const))
      ⟨σ * δ₁, fun z hz ↦ by simpa using hs.hDq z hz i j⟩,
    fun r s ↦ li (hdw r s) ⟨_, fun z hz ↦ by simpa using hpdw r s z hz⟩⟩

/-- Differentiation and deficit expansion identities for mollified cut-off indicators. -/
lemma mollify_indicator_derivs {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut)
    {y : EuclideanSpace ℝ (Fin n)} (hyball : Metric.closedBall y l ⊆ Ω) :
    (∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ 2 f Ω → ∀ k,
      partialDeriv k (mollifyScalar l (Ω.indicator f)) y =
        mollifyScalar l (Ω.indicator (partialDeriv k f)) y) ∧
    (∀ i j, symGrad (mollifyVec l (Ω.indicator Wq)) y i j =
      mollifyScalar l (Ω.indicator fun z ↦ symGrad Wq z i j) y) ∧
    (∀ i j, mollifyScalar l (Ω.indicator fun z ↦ cDq Ω ψ vb Vq Wq δ₁ Mψ z i j) y =
      mollifyScalar l (Ω.indicator fun z ↦ cA ψ vb z i j) y -
      (1 / 2 : ℝ) * mollifyScalar l (Ω.indicator fun z ↦
        partialDeriv i Vq z * partialDeriv j Vq z) y -
      symGrad (mollifyVec l (Ω.indicator Wq)) y i j -
      mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ)) y * (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
  have lf := locInt_cutoff_fields hd hs; have hl := hs.hpar.2.2.2.2.2.2.2.1
  have hpd_s : ∀ (f : EuclideanSpace ℝ (Fin n) → ℝ), ContDiffOn ℝ 2 f Ω → ∀ k,
      partialDeriv k (mollifyScalar l (Ω.indicator f)) y =
        mollifyScalar l (Ω.indicator (partialDeriv k f)) y := fun f hf k ↦ by
    rw [partialDeriv_congr_nhds k (mollifyScalar_indicator_eventuallyEq f hl hd.hΩ hyball),
      partialDeriv_apply, fderiv_mollifyScalar_eq_mollify hl hd.hΩ hyball (hf.of_le one_le_two),
      ← partialDeriv_def k f]
    exact (mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hyball).self_of_nhds.symm
  have hpd_w : ∀ r s : Fin n,
      fderiv ℝ (fun z ↦ mollifyVec l (Ω.indicator Wq) z s) y (EuclideanSpace.single r 1) =
        mollifyScalar l (Ω.indicator (partialDeriv r fun z ↦ Wq z s)) y := fun r s ↦ by
    rw [show (fun z ↦ mollifyVec l (Ω.indicator Wq) z s) =
        mollifyScalar l (Ω.indicator fun z ↦ Wq z s) from funext fun z ↦ by
      rw [mollifyVec_apply]; congr 1; ext u; by_cases hu : u ∈ Ω <;> simp [hu],
      ← partialDeriv_apply r _ y]
    exact hpd_s _ ((EuclideanSpace.proj (𝕜 := ℝ) s).contDiff.comp_contDiffOn hs.hWq_d) r
  have hφc := (MeasureTheory.contDiff_normalizedRadialBump (n := 0)
    (E := EuclideanSpace ℝ (Fin n))).continuous
  have hφs : ∀ w : EuclideanSpace ℝ (Fin n), 1 ≤ ‖w‖ →
      MeasureTheory.normalizedRadialBump w = 0 :=
    fun _ ↦ MeasureTheory.normalizedRadialBump_eq_zero_of_one_le_norm
  have hsym : ∀ i j, symGrad (mollifyVec l (Ω.indicator Wq)) y i j =
      mollifyScalar l (Ω.indicator fun z ↦ symGrad Wq z i j) y := fun i j ↦ by
    have h1 : Ω.indicator (fun z ↦ symGrad Wq z i j) = fun z ↦ (1 / 2 : ℝ) *
        (Ω.indicator (partialDeriv i fun u ↦ Wq u j) z +
          Ω.indicator (partialDeriv j fun u ↦ Wq u i) z) := by
      ext z; by_cases hz : z ∈ Ω <;> simp [hz, symGrad_apply, partialDeriv_apply]
    rw [symGrad_apply, hpd_w i j, hpd_w j i, h1, mollifyScalar_apply, mollifyScalar_apply,
      mollifyScalar_apply, MeasureTheory.radialMollification_const_mul,
      MeasureTheory.radialMollification_add hl hφc hφs (lf.dw i j) (lf.dw j i) y]
  refine ⟨hpd_s, hsym, fun i j ↦ ?_⟩
  have hind : (Ω.indicator fun z ↦ cDq Ω ψ vb Vq Wq δ₁ Mψ z i j) = fun z ↦
      (Ω.indicator fun u ↦ cA ψ vb u i j) z -
      (1 / 2 : ℝ) * (Ω.indicator fun u ↦ partialDeriv i Vq u * partialDeriv j Vq u) z -
      (Ω.indicator fun u ↦ symGrad Wq u i j) z -
      ((1 : Matrix (Fin n) (Fin n) ℝ) i j) * Ω.indicator (cPsi1 Ω ψ δ₁ Mψ) z := by
    ext z; by_cases hz : z ∈ Ω <;> simp [cDq, hz, gradOuter_apply, mul_comm]
  have hsub4 : ∀ (f1 f2 f3 f4 : EuclideanSpace ℝ (Fin n) → ℝ) (c2 c4 : ℝ),
      LocallyIntegrable f1 volume → LocallyIntegrable f2 volume →
      LocallyIntegrable f3 volume → LocallyIntegrable f4 volume →
      mollifyScalar l (fun z ↦ f1 z - c2 * f2 z - f3 z - c4 * f4 z) y =
        mollifyScalar l f1 y - c2 * mollifyScalar l f2 y - mollifyScalar l f3 y -
          c4 * mollifyScalar l f4 y := fun f1 f2 f3 f4 c2 c4 h1 h2 h3 h4 ↦ by
    have h2' : LocallyIntegrable (fun z ↦ c2 * f2 z) volume := h2.smul c2
    have h4' : LocallyIntegrable (fun z ↦ c4 * f4 z) volume := h4.smul c4
    have h12 : LocallyIntegrable (fun z ↦ f1 z - c2 * f2 z) volume := h1.sub h2'
    have h123 : LocallyIntegrable (fun z ↦ (f1 z - c2 * f2 z) - f3 z) volume := h12.sub h3
    rw [mollifyScalar_apply, MeasureTheory.radialMollification_sub hl hφc hφs h123 h4' y,
      MeasureTheory.radialMollification_sub hl hφc hφs h12 h3 y,
      MeasureTheory.radialMollification_sub hl hφc hφs h1 h2' y,
      MeasureTheory.radialMollification_const_mul, MeasureTheory.radialMollification_const_mul]
    simp only [mollifyScalar_apply]
  rw [hind, hsub4 _ _ _ _ (1 / 2 : ℝ) ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
    (lf.A i j) (lf.go i j) (lf.sym i j) lf.ψ₁, hsym i j]
  ring

/-- Positivity, upper/lower bounds, and square-root derivative bounds for `s₁`. -/
lemma cutoffStep_s1_props {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut) :
    let tildeψ₁ := mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ))
    let s₁ := fun y ↦ tildeψ₁ y - δ₂
    ContDiff ℝ ∞ tildeψ₁ ∧ (∀ {x}, x ∈ Ω → δ₁ < ψ x → (2 / 3 : ℝ) * δ₁ ≤ s₁ x) ∧
    (∀ {x}, x ∈ Ω → (5 / 4 : ℝ) * δ₂ < ψ x → δ₂ / 8 ≤ s₁ x ∧ s₁ x ≤ 2 * δ₁ ∧
      (∀ i, 1 ≤ i → i ≤ 3 → (s₁ x)⁻¹ * ‖iteratedFDeriv ℝ i s₁ x‖ ≤ l⁻¹ ^ i) ∧
      ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y ↦ Real.sqrt (s₁ y)) x‖ ≤
        2 * cSqrt n * δ₁ ^ (1 / 2 : ℝ) * l⁻¹ ^ k) := by
  intro tildeψ₁ s₁; obtain ⟨hψ₁_cd, hψ₁_bnd⟩ := cPsi1_cd_and_bnd hd hs.hpar.2.2.1
  rcases hs.hpar with ⟨hσ0, hσ6, hδ₁, _, hδ₂, hδ₂_le, _, hl, _, _, _, _⟩
  rcases hs.hcut with ⟨hl_cut, hC1, _, _⟩; obtain ⟨hC2, hC5⟩ := hcut_32 hd hs
  have hσ_lt1 : σ < 1 := by linarith
  have hMψ0 : 0 < Mψ := by linarith [hd.hMψ]
  have hCm1 := one_le_bumpCm n
  have hψ₁_fd : ∀ z ∈ Ω, ‖fderiv ℝ (cPsi1 Ω ψ δ₁ Mψ) z‖ ≤ (1 + 16 * bumpCm n) * Mψ :=
    fun z hz ↦ (norm_fderiv_smoothTrunc_le hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
      (fun w hw ↦ (hd.hψb w hw).2) hδ₁ hz).trans (by gcongr; exact bumpPhi_le_bumpCm (by decide))
  have htψ₁_cd : ContDiff ℝ ∞ tildeψ₁ := contDiff_mollifyScalar hl
    (locallyIntegrable_indicator_open_of_bounded hd.hΩ hψ₁_cd.continuousOn
      ⟨Mψ, fun z hz ↦ by simpa using hψ₁_bnd z hz⟩)
  have hs₁_cd : ContDiff ℝ ∞ s₁ := htψ₁_cd.sub contDiff_const
  have hl_δ₁ : l ≤ δ₁ / (8 * bumpCm n * (1 + 16 * bumpCm n) * Mψ / σ ^ 3) := hl_cut.trans
    ((div_le_div_of_nonneg_right (hδ₂_le.trans (mul_le_of_le_one_left hδ₁.le hσ_lt1.le))
      (by linarith [hC1, hCm1, hMψ0, hσ0])).trans (div_le_div_of_nonneg_left hδ₁.le
        (by positivity) hC1))
  have hU₁ : ∀ {x}, x ∈ Ω → δ₁ < ψ x → (2 / 3 : ℝ) * δ₁ ≤ s₁ x ∧
      ∀ i, 1 ≤ i → i ≤ 3 → (s₁ x)⁻¹ * ‖iteratedFDeriv ℝ i s₁ x‖ ≤ l⁻¹ ^ i := fun {x} hxΩ hxψ ↦ by
    have hδ₂6 : δ₂ ≤ δ₁ / 6 := hδ₂_le.trans (by nlinarith)
    have h32 : Mψ * l ≤ δ₂ / 32 := (mul_le_mul_of_nonneg_left (hl_cut.trans
      (div_le_div_of_nonneg_left hδ₂.le (by positivity) hC2)) hMψ0.le).trans_eq (by field_simp)
    have hball := (ball_subset_psi_of_gt l hd hxΩ hδ₁ hxψ (by
      rw [lt_div_iff₀ hMψ0, mul_comm]; exact h32.trans_lt (by linarith))).1
    have herr : |tildeψ₁ x - cPsi1 Ω ψ δ₁ Mψ x| ≤ δ₁ / 48 := by
      dsimp only [tildeψ₁]
      rw [(mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hball).self_of_nhds]
      have h16 : 0 < 1 + 16 * bumpCm n := by positivity
      have halg : (1 + 16 * bumpCm n) * Mψ * (δ₁ / (8 * bumpCm n * (1 + 16 * bumpCm n) * Mψ /
          σ ^ 3)) = σ ^ 3 / (8 * bumpCm n) * δ₁ := by field_simp [hMψ0.ne']
      have h48 : σ ^ 3 / (8 * bumpCm n) * δ₁ ≤ δ₁ / 48 := by
        have hcm := div_le_div_of_nonneg_left (pow_nonneg hσ0.le 3) (by positivity)
          (by linarith : 8 ≤ 8 * bumpCm n)
        have hσ3 : σ ^ 3 ≤ 1 / 216 := (pow_le_pow_left₀ hσ0.le hσ6 3).trans_eq (by norm_num)
        nlinarith [mul_le_mul_of_nonneg_right hcm hδ₁.le]
      exact (abs_mollifyScalar_sub_le_of_fderiv hl hd.hΩ hball hψ₁_cd
        (fun z hz ↦ hψ₁_fd z (hball hz))).trans
        ((mul_le_mul_of_nonneg_left hl_δ₁ (by positivity)).trans (halg ▸ h48))
    have hs₁_lo : (2 / 3 : ℝ) * δ₁ ≤ s₁ x := by
      have hc1 := (smoothTrunc_bounds_on_domain hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) hδ₁ x).1 hxψ.le
      dsimp only [cPsi1] at herr
      dsimp only [s₁]; linarith [(abs_le.mp herr).1, hδ₂6]
    refine ⟨hs₁_lo, fun i hi1 hi3 ↦ ?_⟩
    have hm2 := norm_iteratedFDeriv_sub_const_mollify_le hl hd.hΩ hball hψ₁_cd hψ₁_fd
      (by positivity) hs₁_cd ((mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hball).mono
        fun y hy ↦ by dsimp only [s₁, tildeψ₁]; rw [hy]) hi1 hi3
    have h16 : 0 < 1 + 16 * bumpCm n := by positivity
    have halg2 : (3 / 2 : ℝ) * δ₁⁻¹ * (bumpCm n * ((1 + 16 * bumpCm n) * Mψ) *
        (δ₁ / (8 * bumpCm n * (1 + 16 * bumpCm n) * Mψ / σ ^ 3))) = (3 / 16 : ℝ) * σ ^ 3 := by
      field_simp [hMψ0.ne']; ring
    have hcoeff : (3 / 2 : ℝ) * δ₁⁻¹ * (bumpCm n * ((1 + 16 * bumpCm n) * Mψ) * l) ≤ 1 :=
      ((mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hl_δ₁ (by positivity))
        (by positivity)).trans_eq halg2).trans
        (by nlinarith [pow_pos hσ0 3, pow_le_pow_left₀ hσ0.le hσ6 3])
    have hinv_lo : (s₁ x)⁻¹ ≤ (3 / 2 : ℝ) * δ₁⁻¹ :=
      (inv_anti₀ (by positivity) hs₁_lo).trans_eq (by rw [div_eq_mul_inv, mul_inv]; norm_num)
    exact (mul_le_mul hinv_lo hm2 (norm_nonneg _) (by positivity)).trans
      ((by ring : (3 / 2 : ℝ) * δ₁⁻¹ * (bumpCm n * ((1 + 16 * bumpCm n) * Mψ) * l * l⁻¹ ^ i) =
        ((3 / 2 : ℝ) * δ₁⁻¹ * (bumpCm n * ((1 + 16 * bumpCm n) * Mψ) * l)) * l⁻¹ ^ i).symm ▸
        (mul_le_mul_of_nonneg_right hcoeff (by positivity)).trans_eq (one_mul _))
  refine ⟨htψ₁_cd, fun hxΩ hxψ ↦ (hU₁ hxΩ hxψ).1, fun {x} hxΩ hxψ ↦ ?_⟩
  obtain ⟨hbl1, hbl2, hl_32⟩ := ball_subset_of_gt_54d2 hd hs hxΩ hxψ
  have hs₁_ub : s₁ x ≤ 2 * δ₁ := by
    have hbd : ∀ y ∈ Metric.closedBall x l, |cPsi1 Ω ψ δ₁ Mψ y| ≤ 2 * δ₁ := fun y hy ↦ by
      have hyψ0 : 0 ≤ ψ y := by linarith [(abs_le.mp (hbl2 y hy)).1]
      obtain ⟨_, _, hsq1, h1sq⟩ := lsc_sq_Icc Ω ψ ((3/2:ℝ)*δ₁) (2*δ₁) Mψ hMψ0 (by positivity)
        (by linarith) y
      have hc0 : 0 ≤ cPsi1 Ω ψ δ₁ Mψ y := by
        rw [cPsi1, smoothTrunc_apply]
        nlinarith [sq_nonneg (levelSetCutoff Ω ψ ((3/2:ℝ)*δ₁) (2*δ₁) Mψ y)]
      have hc2 : cPsi1 Ω ψ δ₁ Mψ y ≤ 2 * δ₁ := by
        by_cases h2 : ψ y ≤ 2 * δ₁
        · exact (smoothTrunc_bounds_on_domain hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
            (fun w hw ↦ (hd.hψb w hw).2) hδ₁ y).2.2 h2
        · push Not at h2; rw [cPsi1, smoothTrunc_eq_delta_of_one (levelSetCutoff_eq_one_of_ge
            hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0 (fun w hw ↦ (hd.hψb w hw).2) (by positivity)
            (by linarith) (hbl1 hy) h2.le)]; linarith
      rwa [abs_of_nonneg hc0]
    have ht_le : |tildeψ₁ x| ≤ 2 * δ₁ := by
      dsimp only [tildeψ₁]; rw [(mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hbl1).self_of_nhds]
      exact abs_mollifyScalar_le hl hbd
    dsimp only [s₁]; linarith [(abs_le.mp ht_le).2]
  have hs₁_all : δ₂ / 8 ≤ s₁ x ∧ ∀ i, 1 ≤ i → i ≤ 3 →
      (s₁ x)⁻¹ * ‖iteratedFDeriv ℝ i s₁ x‖ ≤ l⁻¹ ^ i := by
    by_cases hx₁ : δ₁ < ψ x
    · exact ⟨by have := (hU₁ hxΩ hx₁).1; nlinarith [hδ₂_le], (hU₁ hxΩ hx₁).2⟩
    · push Not at hx₁
      have hev_ψ := (cutoffStep_lo_nhds hd hs hxΩ hxψ (by linarith)).2.2.2.2.2.1
      have herr : |tildeψ₁ x - ψ x| ≤ δ₂ / 32 := by
        dsimp only [tildeψ₁]; rw [hev_ψ.self_of_nhds]
        exact (abs_mollifyScalar_sub_le_of_fderiv hl hd.hΩ hbl1 hd.hψd
          (fun z hz ↦ (hd.hψb z (hbl1 hz)).2)).trans hl_32
      have hs₁_lo' : δ₂ / 8 ≤ s₁ x := by dsimp only [s₁]; linarith [(abs_le.mp herr).1]
      refine ⟨hs₁_lo', fun i hi1 hi3 ↦ ?_⟩
      have hm2 := norm_iteratedFDeriv_sub_const_mollify_le hl hd.hΩ hbl1 hd.hψd
        (fun z hz ↦ (hd.hψb z hz).2) hMψ0.le hs₁_cd
        (hev_ψ.mono fun y hy ↦ by dsimp only [s₁, tildeψ₁]; rw [hy]) hi1 hi3
      have h8Cm : 8 * bumpCm n * Mψ * l ≤ δ₂ := (mul_le_mul_of_nonneg_left (hl_cut.trans
        (div_le_div_of_nonneg_left hδ₂.le (by positivity) hC5)) (by positivity)).trans_eq
        (mul_div_cancel₀ δ₂ (by positivity))
      have hinv_le' : (s₁ x)⁻¹ ≤ 8 * δ₂⁻¹ := (inv_anti₀ (by positivity) hs₁_lo').trans_eq
        (by rw [div_eq_mul_inv, mul_inv, inv_inv, mul_comm])
      exact ((mul_le_mul hinv_le' hm2 (norm_nonneg _) (by positivity)).trans_eq (by ring)).trans
        ((mul_le_mul_of_nonneg_right ((div_le_one hδ₂).mpr h8Cm) (by positivity)).trans_eq
          (one_mul _))
  refine ⟨hs₁_all.1, hs₁_ub, hs₁_all.2, fun k hk ↦ ((cSqrt_spec n).2
    (hs₁_cd.contDiffAt.of_le (by simp)) (by linarith [hs₁_all.1]) hs₁_all.2 k hk).trans ?_⟩
  have hsq : Real.sqrt (s₁ x) ≤ 2 * δ₁ ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow]
    exact (Real.sqrt_le_sqrt (by linarith : s₁ x ≤ 4 * δ₁)).trans_eq (by
      rw [Real.sqrt_mul (by norm_num), show Real.sqrt 4 = 2 by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]])
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq
    (zero_le_one.trans (cSqrt_spec n).1)) (by positivity)).trans_eq (by ring)

/-- Global smoothness of `cTildeD`. -/
lemma contDiff_cTildeD {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut) :
    ∀ i j, ContDiff ℝ ∞ (fun y ↦ cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l y i j) := fun i j ↦ by
  have lf := locInt_cutoff_fields hd hs; rcases hs.hpar with ⟨_, _, hδ₁, _, hδ₂, _, _, hl, _⟩
  have htv := contDiff_mollifyScalar hl lf.tv; have htw := contDiff_mollifyVec hl lf.tw
  have hMψ : 0 < Mψ := by linarith [hd.hMψ]
  have hη := contDiff_levelSetCutoff hd.hΩ hd.hψd hMψ (by positivity)
    (by linarith : (9 / 8 : ℝ) * δ₁ < (5 / 4 : ℝ) * δ₁)
  have hη₂ := contDiff_levelSetCutoff hd.hΩ hd.hψd hMψ (by positivity)
    (by linarith : (3 / 2 : ℝ) * δ₂ < 2 * δ₂)
  simp only [cTildeD, cEta, cEta2, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, gradOuter_apply]
  exact (((hη.pow 2).mul ((((contDiff_mollifyScalar hl (lf.A i j)).sub ((contDiff_const (c :=
    (1 / 2 : ℝ))).mul ((contDiff_partialDeriv htv i).mul (contDiff_partialDeriv htv j)))).sub
    (contDiff_symGrad_entry' (m := ∞) (by simpa using htw) i j)).sub contDiff_const)).add
    (((((contDiff_const (c := (1 : ℝ))).sub (hη.pow 2)).mul (hη₂.pow 2)).mul
    ((contDiff_mollifyScalar hl lf.ψ₁).sub (contDiff_const (c := δ₂)))).mul contDiff_const))

/-- Symmetry, closeness to `I`, and `C^3` derivative bounds for `M₁` on `\{\psi > \delta₁\}`. -/
lemma cutoffStep_U1_F_bounds {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin n))}
    {ψ vb Vq : EuclideanSpace ℝ (Fin n) → ℝ}
    {Wq : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {σ σstar C_l δ₁ δ₂ mu0 l Mψ Mb K C_cut : ℝ} (hd : DomainAssm Ω ψ vb Mψ Mb)
    (hs : StageAssm Ω ψ vb Vq Wq σ δ₁ δ₂ mu0 l Mψ Mb K C_cut)
    (hσ_le : σ ≤ σstar / 3) (hmu0_l : mu0 * l = σ / C_l) (hC_l : 1 + bumpComm n 0 ≤ C_l)
    {x : EuclideanSpace ℝ (Fin n)} (hxΩ : x ∈ Ω) (hxψ : δ₁ < ψ x) :
    let tildeψ₁ := mollifyScalar l (Ω.indicator (cPsi1 Ω ψ δ₁ Mψ))
    let s₁ := fun y ↦ tildeψ₁ y - δ₂
    let M₁ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ :=
      fun y ↦ (s₁ y)⁻¹ • cTildeD Ω ψ vb Vq Wq δ₁ δ₂ Mψ l y
    let B_F := 768 * cInv n * bumpCm n ^ 2 * (bumpCm n + bumpCcomm n)
    (2 / 3 : ℝ) * δ₁ ≤ s₁ x ∧ (M₁ x).IsSymm ∧
    (∀ i j, |M₁ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ σstar) ∧
    (∀ m, 1 ≤ m → m ≤ 3 → ‖iteratedFDeriv ℝ m (fun y ↦ toEntryFun (M₁ y)) x‖ ≤ B_F * l⁻¹ ^ m) := by
  intro tildeψ₁ s₁ M₁ B_F; have lf := locInt_cutoff_fields hd hs
  obtain ⟨htψ₁_cd, hs₁_lo, hs₁_sub⟩ := cutoffStep_s1_props hd hs
  have htD_cd := contDiff_cTildeD hd hs
  rcases hs.hpar with ⟨hσ0, hσ6, hδ₁, _, hδ₂, hδ₂_le, _, hl, _, _, _, _⟩
  have hCm1 := one_le_bumpCm n; have hC2 := (hcut_32 hd hs).1; have hσ_lt1 : σ < 1 := by linarith
  have hMψ0 : 0 < Mψ := by linarith [hd.hMψ]
  have hCl_ge1 : 1 ≤ C_l := le_trans (le_add_of_nonneg_right
    (MeasureTheory.mollifierCommutatorConst_nonneg _ 0)) hC_l
  have hs₁_low := hs₁_lo hxΩ hxψ
  have hs₁_d := (hs₁_sub hxΩ (by nlinarith [hδ₁, hδ₂_le])).2.2.1
  have hs₁_pos : 0 < s₁ x := by linarith
  have hl_δ1 : l ≤ δ₁ / (32 * Mψ) := (hs.hcut.1.trans (div_le_div_of_nonneg_right (hδ₂_le.trans
    (mul_le_of_le_one_left hδ₁.le hσ_lt1.le)) (by linarith [hC2, hMψ0]))).trans
    (div_le_div_of_nonneg_left hδ₁.le (by positivity) hC2)
  have hball := (ball_subset_psi_of_gt l hd hxΩ hδ₁ hxψ (by
    rw [lt_div_iff₀ hMψ0, mul_comm]; exact (mul_le_mul_of_nonneg_left hl_δ1 hMψ0.le).trans_lt
      (by rw [show Mψ * (δ₁ / (32 * Mψ)) = δ₁ / 32 by field_simp]; linarith))).1
  have hSymm : (M₁ x).IsSymm := by
    have hA_sym : (Matrix.of (fun i j ↦ mollifyScalar l (Ω.indicator fun z ↦
        cA ψ vb z i j) x)).IsSymm := Matrix.IsSymm.ext fun i j ↦ by
      dsimp only [Matrix.of_apply]; congr 1; ext z
      by_cases hz : z ∈ Ω <;> simp [cA, hz, Matrix.one_apply, eq_comm, gradOuter_apply, mul_comm]
    dsimp only [M₁]; unfold cTildeD
    exact ((((hA_sym.sub ((gradOuter_isSymm _ x).smul _)).sub (symGrad_isSymm _ x)).sub
      (Matrix.isSymm_one.smul _)).smul _ |>.add (Matrix.isSymm_one.smul _)).smul _
  let commMat : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun y i j ↦
    mollifyScalar l (Ω.indicator fun z ↦ partialDeriv i Vq z * partialDeriv j Vq z) y -
      mollifyScalar l (Ω.indicator (partialDeriv i Vq)) y *
        mollifyScalar l (Ω.indicator (partialDeriv j Vq)) y
  let R_err : EuclideanSpace ℝ (Fin n) → Fin n → Fin n → ℝ := fun y i j ↦
    mollifyScalar l (Ω.indicator fun z ↦ cDq Ω ψ vb Vq Wq δ₁ Mψ z i j) y +
      (1 / 2 : ℝ) * commMat y i j
  let η := cEta Ω ψ δ₁ Mψ; have hs₁_cd : ContDiff ℝ ∞ s₁ := htψ₁_cd.sub contDiff_const
  have hev_M1 : ∀ i j, (fun y ↦ M₁ y i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) =ᶠ[𝓝 x]
      fun y ↦ (s₁ y)⁻¹ * η y ^ 2 * R_err y i j := fun i j ↦ by
    filter_upwards [closedBall_eventually_subset_of_subset hd.hΩ hball,
      levelSetCutoff_eq_one_eventually_of_gt hd.hΩ hd.hψc hd.hψd hd.hbdry hMψ0
        (fun z hz ↦ (hd.hψb z hz).2) (by positivity : 0 < (3 / 2 : ℝ) * δ₂)
        (by linarith) hxΩ (by nlinarith : 2 * δ₂ < ψ x),
      hs₁_cd.continuous.continuousAt.preimage_mem_nhds (isOpen_Ioi.mem_nhds hs₁_pos)]
      with y hyball hyη hypos
    obtain ⟨hpd_s, _, hmoll_Dq⟩ := mollify_indicator_derivs hd hs hyball
    have hyη' : cEta2 Ω ψ δ₂ Mψ y = 1 := hyη
    have hM1 : M₁ y i j = (s₁ y)⁻¹ * (η y ^ 2 * (mollifyScalar l (Ω.indicator fun z ↦
        cA ψ vb z i j) y - (1 / 2 : ℝ) * (mollifyScalar l (Ω.indicator (partialDeriv i Vq)) y *
          mollifyScalar l (Ω.indicator (partialDeriv j Vq)) y) -
        symGrad (mollifyVec l (Ω.indicator Wq)) y i j - δ₂ * (1 : Matrix (Fin n) (Fin n) ℝ) i j) +
        (1 - η y ^ 2) * s₁ y * (1 : Matrix (Fin n) (Fin n) ℝ) i j) := by
      dsimp only [M₁, s₁, η]; unfold cTildeD
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.of_apply,
        smul_eq_mul, gradOuter_apply, hyη', one_pow, mul_one, hpd_s Vq hs.hVq_d i,
        hpd_s Vq hs.hVq_d j]; ring
    have hne : s₁ y ≠ 0 := hypos.ne'; dsimp only [R_err, commMat]
    rw [hM1, hmoll_Dq i j]; dsimp only [s₁] at hne ⊢; field_simp [hne]; ring
  have hδ₁_sq : δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ) = δ₁ :=
    (Real.rpow_add hδ₁ _ _).symm.trans (by norm_num)
  have hev_comm : ∀ i j, (fun y ↦ commMat y i j) =ᶠ[𝓝 x] fun y ↦
      mollifyScalar l (fun z ↦ partialDeriv i Vq z * partialDeriv j Vq z) y -
        mollifyScalar l (partialDeriv i Vq) y * mollifyScalar l (partialDeriv j Vq) y :=
    fun i j ↦ (closedBall_eventually_subset_of_subset hd.hΩ hball).mono fun y hy ↦ by
      dsimp only [commMat]
      rw [(mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hy).self_of_nhds,
        (mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hy).self_of_nhds,
        (mollifyScalar_indicator_eventuallyEq _ hl hd.hΩ hy).self_of_nhds]
  have hcomm_k : ∀ i j k, k ≤ 3 → ‖iteratedFDeriv ℝ k (fun y ↦ commMat y i j) x‖ ≤
      bumpComm n k * δ₁ * (σ / C_l) ^ 2 * l⁻¹ ^ k := fun i j k _ ↦ by
    rw [((hev_comm i j).iteratedFDeriv ℝ k).eq_of_nhds]
    have h1 := norm_iteratedFDeriv_mollifierCommutator_scalar_le_of_contDiffOn (m := k) hl
      hd.hΩ hball (contDiffOn_partialDeriv hd.hΩ hs.hVq_d i)
      (contDiffOn_partialDeriv hd.hΩ hs.hVq_d j)
      (fun z hz ↦ norm_fderiv_partialDeriv_le hd.hΩ hs.hVq_d (hball hz) (hs.hVW2 z (hball hz)).1 i)
      (fun z hz ↦ norm_fderiv_partialDeriv_le hd.hΩ hs.hVq_d (hball hz) (hs.hVW2 z (hball hz)).1 j)
    have hrp : l ^ (2 - (k : ℝ)) = l ^ 2 * l⁻¹ ^ k := by
      rw [sub_eq_add_neg, Real.rpow_add hl, Real.rpow_two, Real.rpow_neg hl.le, Real.rpow_natCast,
        inv_pow]
    exact h1.trans_eq (by rw [hrp, show bumpComm n k * (δ₁ ^ (1 / 2 : ℝ) * mu0) *
      (δ₁ ^ (1 / 2 : ℝ) * mu0) * (l ^ 2 * l⁻¹ ^ k) = bumpComm n k *
      (δ₁ ^ (1 / 2 : ℝ) * δ₁ ^ (1 / 2 : ℝ)) * (mu0 * l) ^ 2 * l⁻¹ ^ k by ring, hδ₁_sq, hmu0_l])
  have hDq_k : ∀ i j k, k ≤ 3 → ‖iteratedFDeriv ℝ k (mollifyScalar l
      (Ω.indicator fun z ↦ cDq Ω ψ vb Vq Wq δ₁ Mψ z i j)) x‖ ≤ bumpCm n * σ * δ₁ * l⁻¹ ^ k :=
    fun i j k hk3 ↦ by
      have h1 := norm_iteratedFDeriv_mollifyScalar_le k hl (lf.Dq i j) (x := x) fun y _ ↦ by
        by_cases hyΩ : y ∈ Ω; · simpa [Set.indicator_of_mem hyΩ] using hs.hDq y hyΩ i j
        · rw [Set.indicator_of_notMem hyΩ, abs_zero]; positivity
      rw [Real.rpow_neg hl.le, Real.rpow_natCast, ← inv_pow] at h1
      exact h1.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (bumpPhi_le_bumpCm hk3) (by positivity)) (by positivity)).trans_eq (by ring))
  have hinv_le' : (s₁ x)⁻¹ ≤ (3 / 2 : ℝ) * δ₁⁻¹ :=
    (inv_anti₀ (by positivity) hs₁_low).trans_eq (by rw [div_eq_mul_inv, mul_inv]; norm_num)
  have hM1_ball : ∀ i j, |M₁ x i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j| ≤ σstar := fun i j ↦ by
    change |(fun y ↦ M₁ y i j - (1 : Matrix (Fin n) (Fin n) ℝ) i j) x| ≤ σstar
    rw [(hev_M1 i j).self_of_nhds, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hs₁_pos),
      abs_of_nonneg (sq_nonneg _)]
    have hη_le : η x ^ 2 ≤ 1 := (lsc_sq_Icc Ω ψ ((9/8:ℝ)*δ₁) ((5/4:ℝ)*δ₁) Mψ hMψ0
      (by positivity) (by linarith) x).2.2.1
    have hDq0 : |mollifyScalar l (Ω.indicator fun z ↦ cDq Ω ψ vb Vq Wq δ₁ Mψ z i j) x| ≤ σ * δ₁ :=
      abs_mollifyScalar_le hl fun y _ ↦ by
        by_cases hyΩ : y ∈ Ω; · simpa [Set.indicator_of_mem hyΩ] using hs.hDq y hyΩ i j
        · rw [Set.indicator_of_notMem hyΩ, abs_zero]; positivity
    have hcomm0 : |(1 / 2 : ℝ) * commMat x i j| ≤ σ * δ₁ := by
      have hc0 := hcomm_k i j 0 (by decide)
      rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs, pow_zero, mul_one] at hc0
      have hc_le1 : bumpComm n 0 / C_l ^ 2 ≤ 1 := (div_le_one (by positivity)).mpr
        ((le_add_of_nonneg_left zero_le_one).trans (hC_l.trans (le_self_pow₀ hCl_ge1 (by decide))))
      have hprod_le : (bumpComm n 0 / C_l ^ 2) * σ * (σ * δ₁) ≤ σ * δ₁ :=
        mul_le_of_le_one_left (by positivity) ((mul_le_of_le_one_right
          (div_nonneg (MeasureTheory.mollifierCommutatorConst_nonneg _ 0) (sq_nonneg _))
          hσ_lt1.le).trans hc_le1)
      rw [abs_mul, abs_of_nonneg (by norm_num)]
      exact (mul_le_mul_of_nonneg_left (hc0.trans ((by ring : bumpComm n 0 * δ₁ * (σ / C_l) ^ 2 =
        (bumpComm n 0 / C_l ^ 2) * σ * (σ * δ₁)) ▸ hprod_le))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans (by linarith [mul_pos hσ0 hδ₁])
    have hR0 : |R_err x i j| ≤ 2 * σ * δ₁ :=
      (abs_add_le _ _).trans ((add_le_add hDq0 hcomm0).trans_eq (by ring))
    have hbd3 : (s₁ x)⁻¹ * η x ^ 2 * |R_err x i j| ≤ 3 * σ :=
      (mul_le_mul (mul_le_mul hinv_le' hη_le (sq_nonneg _) (by positivity)) hR0 (abs_nonneg _)
        (by positivity)).trans_eq (by field_simp)
    linarith [hbd3, hσ_le]
  refine ⟨hs₁_low, hSymm, hM1_ball, fun m hm1 hm3 ↦ ?_⟩
  have hη_cd := contDiff_levelSetCutoff hd.hΩ hd.hψd hMψ0 (by positivity)
    (by linarith : (9 / 8 : ℝ) * δ₁ < (5 / 4 : ℝ) * δ₁)
  have h32_inv : 4 * Mψ / ((5 / 4 : ℝ) * δ₁ - (9 / 8 : ℝ) * δ₁) ≤ l⁻¹ := by
    rw [show 4 * Mψ / ((5 / 4 : ℝ) * δ₁ - (9 / 8 : ℝ) * δ₁) = (δ₁ / (32 * Mψ))⁻¹ by
      field_simp; ring]; exact inv_anti₀ hl hl_δ1
  have hCinv0 : 0 ≤ (3 / 2 : ℝ) * cInv n * δ₁⁻¹ := by
    have := zero_le_one.trans (cInv_spec n).1; positivity
  have hCmC : 0 ≤ (bumpCm n + bumpCcomm n) * σ * δ₁ := by have := bumpCcomm_nonneg n; positivity
  have hBF_nn : 0 ≤ B_F := by
    have := zero_le_one.trans (cInv_spec n).1; have := bumpCcomm_nonneg n
    dsimp only [B_F]; positivity
  have hs_η2_rpow := norm_iteratedFDeriv_mul_rpow_all_le
    (C₁ := (3 / 2 : ℝ) * cInv n * δ₁⁻¹) (C₂ := 8 * bumpCm n ^ 2) hCinv0 (by positivity)
    (inv_nonneg.mpr hl.le) ((hs₁_cd.contDiffAt.inv hs₁_pos.ne').of_le (by simp))
    ((hη_cd.pow 2).contDiffAt.of_le (by simp))
    (fun k hk3 ↦ ((cInv_spec n).2 (hs₁_cd.contDiffAt.of_le (by simp)) hs₁_pos
      hs₁_d k hk3).trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hinv_le'
      (zero_le_one.trans (cInv_spec n).1)) (pow_nonneg (inv_nonneg.mpr hl.le) k)).trans_eq
      (by ring)))
    fun k hk ↦ (levelSetCutoff_rpow_sq_le hd.hΩ hd.hψd hMψ0 (by positivity)
      (by linarith) (by linarith) h32_inv (by positivity) x k hk).2
  refine norm_iteratedFDeriv_matFun_le (mul_nonneg hBF_nn (by positivity))
    (fun i j ↦ ((hs₁_cd.contDiffAt.inv hs₁_pos.ne').mul (htD_cd i j).contDiffAt).of_le (by simp))
    fun i j ↦ ?_
  have hR_cd : ContDiff ℝ ∞ (fun y ↦ R_err y i j) :=
    (contDiff_mollifyScalar hl (lf.Dq i j)).add (contDiff_const.mul
      ((contDiff_mollifyScalar hl (lf.go i j)).sub
        ((contDiff_mollifyScalar hl (lf.dv i)).mul (contDiff_mollifyScalar hl (lf.dv j)))))
  have hR_rpow : ∀ k ≤ 3, ‖iteratedFDeriv ℝ k (fun y ↦ R_err y i j) x‖ ≤
      (bumpCm n + bumpCcomm n) * σ * δ₁ * l⁻¹ ^ k := fun k hk3 ↦ by
    let f1 := mollifyScalar l (Ω.indicator fun z ↦ cDq Ω ψ vb Vq Wq δ₁ Mψ z i j)
    let f2 := fun y ↦ commMat y i j
    have h1 : ContDiffAt ℝ k f1 x :=
      (contDiff_mollifyScalar hl (lf.Dq i j)).contDiffAt.of_le (by simp)
    have h2 : ContDiffAt ℝ k f2 x := ((contDiff_mollifyScalar hl (lf.go i j)).sub
      ((contDiff_mollifyScalar hl (lf.dv i)).mul (contDiff_mollifyScalar hl (lf.dv j)))).contDiffAt
      |>.of_le (by simp)
    rw [show iteratedFDeriv ℝ k (fun y ↦ R_err y i j) x =
        iteratedFDeriv ℝ k f1 x + (1 / 2 : ℝ) • iteratedFDeriv ℝ k f2 x from
      (iteratedFDeriv_add_apply (𝕜 := ℝ) (i := k) h1 (h2.const_smul (1 / 2 : ℝ))).trans
        (congrArg (iteratedFDeriv ℝ k f1 x + ·)
          (iteratedFDeriv_const_smul_apply' (𝕜 := ℝ) (i := k) (a := (1 / 2 : ℝ)) h2))]
    refine (norm_add_le _ _).trans ?_; rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
    have hsig_cl := pow_le_pow_left₀ (by positivity) (div_le_self hσ0.le hCl_ge1) 2
    have hcomm_le : (1 / 2 : ℝ) * ‖iteratedFDeriv ℝ k f2 x‖ ≤ bumpCcomm n * σ * δ₁ * l⁻¹ ^ k := by
      have hcc0 := bumpCcomm_nonneg n; have hhalf : (0 : ℝ) ≤ 1 / 2 := by norm_num
      have hbc : bumpComm n k * δ₁ * (σ / C_l) ^ 2 ≤ bumpCcomm n * δ₁ * σ :=
        mul_le_mul (mul_le_mul_of_nonneg_right (bumpComm_le_bumpCcomm hk3) hδ₁.le)
          (hsig_cl.trans (by nlinarith : σ ^ 2 ≤ σ)) (sq_nonneg _) (mul_nonneg hcc0 hδ₁.le)
      have hb := mul_nonneg (mul_nonneg (mul_nonneg hcc0 hσ0.le) hδ₁.le)
        (pow_nonneg (inv_nonneg.mpr hl.le) k)
      have h1 := (mul_le_mul_of_nonneg_left (hcomm_k i j k hk3) hhalf).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hbc
          (pow_nonneg (inv_nonneg.mpr hl.le) k)) hhalf)
      linarith [show (1 / 2 : ℝ) * (bumpCcomm n * δ₁ * σ * l⁻¹ ^ k) =
        (1 / 2 : ℝ) * (bumpCcomm n * σ * δ₁ * l⁻¹ ^ k) by ring]
    exact (add_le_add (hDq_k i j k hk3) hcomm_le).trans_eq (by ring)
  have hprod := norm_iteratedFDeriv_mul_rpow_all_le
    (C₁ := 8 * ((3 / 2 : ℝ) * cInv n * δ₁⁻¹) * (8 * bumpCm n ^ 2))
    (C₂ := (bumpCm n + bumpCcomm n) * σ * δ₁) (by positivity) hCmC (inv_nonneg.mpr hl.le)
    (((hs₁_cd.contDiffAt.inv hs₁_pos.ne').mul (hη_cd.pow 2).contDiffAt).of_le (by simp))
    (hR_cd.contDiffAt.of_le (by simp)) hs_η2_rpow hR_rpow m hm3
  have hev_sub : (fun y ↦ M₁ y i j) =ᶠ[𝓝 x]
      fun y ↦ (s₁ y)⁻¹ * η y ^ 2 * R_err y i j + (1 : Matrix (Fin n) (Fin n) ℝ) i j :=
    (hev_M1 i j).mono fun y hy ↦ eq_add_of_sub_eq hy
  have hL_cd : ContDiffAt ℝ m (fun y ↦ (s₁ y)⁻¹ * η y ^ 2 * R_err y i j) x :=
    ((((hs₁_cd.contDiffAt.inv hs₁_pos.ne').mul (hη_cd.pow 2).contDiffAt).mul
      hR_cd.contDiffAt).of_le (by simp))
  rw [show (fun y ↦ toEntryFun (M₁ y) i j) = fun y ↦ M₁ y i j from rfl,
    (hev_sub.iteratedFDeriv ℝ m).eq_of_nhds,
    show (fun y ↦ (s₁ y)⁻¹ * η y ^ 2 * R_err y i j + (1 : Matrix (Fin n) (Fin n) ℝ) i j) =
      (fun y ↦ (s₁ y)⁻¹ * η y ^ 2 * R_err y i j) + fun _ ↦ (1 : Matrix (Fin n) (Fin n) ℝ) i j
      from rfl, iteratedFDeriv_add_apply hL_cd contDiffAt_const,
    iteratedFDeriv_const_of_ne (Nat.pos_iff_ne_zero.mp hm1), Pi.zero_apply, add_zero]
  refine hprod.trans ?_
  rw [show 8 * (8 * ((3 / 2 : ℝ) * cInv n * δ₁⁻¹) * (8 * bumpCm n ^ 2)) *
      ((bumpCm n + bumpCcomm n) * σ * δ₁) = B_F * σ by dsimp [B_F]; field_simp; ring]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hBF_nn hσ_lt1.le) (by positivity)

end CutoffStep

end Papers.arxiv_2403_09356
end
end
