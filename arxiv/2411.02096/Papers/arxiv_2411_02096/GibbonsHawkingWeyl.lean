module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Tod, "Rod Structures and Patching
   Matrices: a review", arXiv:2411.02096, https://arxiv.org/abs/2411.02096. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.SpecialHolonomy.GibbonsHawking
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2411_02096.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Gibbons–Hawking Metrics, Bazaikin Metric, and Weyl Double Schwarzschild Solutions

This module formalizes Subsections 4.5 and 4.6 of Paul Tod, *Rod Structures and Patching
Matrices: a review* (`arXiv:2411.02096`):

- The 3D Gibbons–Hawking hyper-Kähler equivalence (`gh_extDeriv_eq_zero_iff_curl3_eq_grad3` and
  `gh_laplacian3_eq_zero_of_curl3_eq_grad3`, i.e., `dΩ_i = 0 ↔ curl A = grad V`, implying
  `Δ V = 0`) wired directly to `PaperLib.Geometry.SpecialHolonomy.GibbonsHawking`;
- Axisymmetric Gibbons–Hawking metrics, monopole equations, harmonicity, twist potential,
  patching matrix `ghPatch V`, and harmonicity/axis evaluation of multi-Taub-NUT and
  multi-Eguchi-Hanson potentials;
- Flat space in Gibbons–Hawking form, conjugation by `ghTransformMat`, recovery of flat-space
  `P_+` at `γ = 0, α = β = √2`, and a public disproof of the sign error in the paper's
  printed congruence transformation (58) and parameter choice `α = -β = √2` (Erratum 5);
- The Bazaikin metric in confocal coordinates (59)–(61), complex coordinate identity, conformal
  metric and orthogonality, determinant `det J = r²`, two-monopole potential identity, axis
  patching matrix, and a public disproof of the `σ²` vs. `σ` mismatch (Erratum 6);
- Static Weyl solutions (`f = e^(2U)` with `Δ U = 0`), harmonicity of the massive-rod and
  double-Schwarzschild potentials, axis evaluations, and the full 4-step node-passing chain.

All theorems are proved under standard Lean axioms with zero `sorry`.
-/

namespace Papers.arxiv_2411_02096

noncomputable section

public section

open Filter Matrix Topology
open scoped BigOperators

/-! ### Gibbons–Hawking Hyper-Kähler Equations (Subsection 4.5) -/

/-- Closedness of the three Gibbons–Hawking Kähler forms `Ω_i` at `x` is equivalent to the
3D monopole equation `curl A = grad V` at `π(x)`. -/
theorem gh_extDeriv_eq_zero_iff_curl3_eq_grad3
    {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hV : DifferentiableAt ℝ V (SpecialHolonomy.ghProj x))
    (hA : DifferentiableAt ℝ A (SpecialHolonomy.ghProj x)) :
    (∀ i : Fin 3, extDeriv (SpecialHolonomy.ghForm V A i) x = 0) ↔
      SpecialHolonomy.curl3 A (SpecialHolonomy.ghProj x) =
        SpecialHolonomy.grad3 V (SpecialHolonomy.ghProj x) :=
  SpecialHolonomy.extDeriv_ghForm_eq_zero_iff_curl3_eq_grad3 hV hA

/-- The 3D monopole equation `curl A = grad V` near `y` (with `A` `C²` at `y`) implies that
`V` is harmonic on flat `ℝ³`. -/
theorem gh_laplacian3_eq_zero_of_curl3_eq_grad3
    {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {y : EuclideanSpace ℝ (Fin 3)}
    (hA : ContDiffAt ℝ 2 A y)
    (hmono : SpecialHolonomy.curl3 A =ᶠ[𝓝 y] SpecialHolonomy.grad3 V) :
    SpecialHolonomy.laplacian3 V y = 0 :=
  SpecialHolonomy.laplacian3_eq_zero_of_curl3_eq_grad3 hA hmono

/-- Closedness of the three Gibbons–Hawking Kähler forms near `x` implies that the potential
`V` is harmonic at `π(x)`. -/
theorem gh_laplacian3_eq_zero_of_closed
    {V : EuclideanSpace ℝ (Fin 3) → ℝ}
    {A : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ}
    {x : EuclideanSpace ℝ (Fin 4)}
    (hV : ∀ᶠ y in 𝓝 (SpecialHolonomy.ghProj x), DifferentiableAt ℝ V y)
    (hA : ContDiffAt ℝ 2 A (SpecialHolonomy.ghProj x))
    (hclosed : ∀ᶠ x' in 𝓝 x, ∀ i : Fin 3, extDeriv (SpecialHolonomy.ghForm V A i) x' = 0) :
    SpecialHolonomy.laplacian3 V (SpecialHolonomy.ghProj x) = 0 := by
  let s : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 4) :=
    fun y ↦ x + SpecialHolonomy.ghLift (y - SpecialHolonomy.ghProj x)
  have hs_proj (y : EuclideanSpace ℝ (Fin 3)) : SpecialHolonomy.ghProj (s y) = y := by
    simp [s, map_add, SpecialHolonomy.ghProj_ghLift]
  have hs_cont : Continuous s :=
    continuous_const.add
      (SpecialHolonomy.ghLift.continuous.comp (continuous_id.sub continuous_const))
  have hs_at : s (SpecialHolonomy.ghProj x) = x := by simp [s]
  have hclosed_y : ∀ᶠ y in 𝓝 (SpecialHolonomy.ghProj x),
      ∀ i : Fin 3, extDeriv (SpecialHolonomy.ghForm V A i) (s y) = 0 :=
    (hs_cont.continuousAt.tendsto.mono_right (by rw [hs_at])).eventually hclosed
  have hA_diff : ∀ᶠ y in 𝓝 (SpecialHolonomy.ghProj x), DifferentiableAt ℝ A y :=
    (hA.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hmono : SpecialHolonomy.curl3 A =ᶠ[𝓝 (SpecialHolonomy.ghProj x)]
      SpecialHolonomy.grad3 V := by
    filter_upwards [hV, hA_diff, hclosed_y] with y hVy hAy hcy
    rw [← hs_proj y] at hVy hAy ⊢
    exact (SpecialHolonomy.extDeriv_ghForm_eq_zero_iff_curl3_eq_grad3 hVy hAy).mp hcy
  exact SpecialHolonomy.laplacian3_eq_zero_of_curl3_eq_grad3 hA hmono

/-! ### Axisymmetric Gibbons–Hawking Metrics (Subsection 4.5) -/

/-- Axisymmetric Gibbons–Hawking Gram matrix `J` in `(t, φ)` coordinates. -/
def ghGram (V W r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![V⁻¹, V⁻¹ * W; V⁻¹ * W, V⁻¹ * W ^ 2 + r ^ 2 * V]

theorem ghGram_def (V W r : ℝ) :
    ghGram V W r = !![V⁻¹, V⁻¹ * W; V⁻¹ * W, V⁻¹ * W ^ 2 + r ^ 2 * V] := by rfl

@[simp]
theorem ghGram_apply_00 (V W r : ℝ) : ghGram V W r 0 0 = V⁻¹ := by rfl

@[simp]
theorem ghGram_apply_01 (V W r : ℝ) : ghGram V W r 0 1 = V⁻¹ * W := by rfl

@[simp]
theorem ghGram_apply_10 (V W r : ℝ) : ghGram V W r 1 0 = V⁻¹ * W := by rfl

@[simp]
theorem ghGram_apply_11 (V W r : ℝ) : ghGram V W r 1 1 = V⁻¹ * W ^ 2 + r ^ 2 * V := by rfl

/-- Gibbons–Hawking patching matrix `P = [[V, -1], [-1, 0]]`. -/
def ghPatch (V : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![V, -1; -1, 0]

theorem ghPatch_def (V : ℝ) : ghPatch V = !![V, -1; -1, 0] := by rfl

@[simp]
theorem ghPatch_apply_00 (V : ℝ) : ghPatch V 0 0 = V := by rfl

@[simp]
theorem ghPatch_apply_01 (V : ℝ) : ghPatch V 0 1 = -1 := by rfl

@[simp]
theorem ghPatch_apply_10 (V : ℝ) : ghPatch V 1 0 = -1 := by rfl

@[simp]
theorem ghPatch_apply_11 (V : ℝ) : ghPatch V 1 1 = 0 := by rfl

/-- Determinant identity `det J = r²` for axisymmetric Gibbons–Hawking metrics. -/
theorem det_ghGram {V : ℝ} (hV : V ≠ 0) (W r : ℝ) : (ghGram V W r).det = r ^ 2 := by
  rw [ghGram_def, Matrix.det_fin_two_of]
  field_simp [hV]
  ring

/-- Identification of `ghGram V W r` with the Riemannian Weyl–Papapetrou Gram matrix
at `f = V⁻¹`, `ω = -W`. -/
theorem ghGram_eq_riemannianGram {V : ℝ} (hV : V ≠ 0) (W r : ℝ) :
    ghGram V W r = riemannianGram V⁻¹ (-W) r := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> field_simp [hV]

/-- Evaluating the Riemannian Ernst matrix at `f = V⁻¹`, `ψ = V⁻¹` yields `ghPatch V`. -/
theorem riemannianErnst_gh {V : ℝ} (hV : V ≠ 0) : riemannianErnst V⁻¹ V⁻¹ = ghPatch V := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hV]

/-- Determinant of `ghPatch V` equals `-1`. -/
theorem det_ghPatch (V : ℝ) : (ghPatch V).det = -1 := by
  rw [ghPatch_def, Matrix.det_fin_two_of]
  ring

private lemma partialR_eq_fderiv {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F q) : partialR F q = fderiv ℝ F q (1, 0) := by
  have h1 : HasDerivAt (fun r' : ℝ ↦ (r', q.2)) (1, 0) q.1 :=
    (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
  rw [partialR_def]
  exact (hF.hasFDerivAt.comp_hasDerivAt q.1 h1).deriv

private lemma partialZ_eq_fderiv {F : ℝ × ℝ → ℝ} {q : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F q) : partialZ F q = fderiv ℝ F q (0, 1) := by
  have h1 : HasDerivAt (fun z' : ℝ ↦ (q.1, z')) (0, 1) q.2 :=
    (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
  rw [partialZ_def]
  exact (hF.hasFDerivAt.comp_hasDerivAt q.2 h1).deriv

private lemma hasDerivAt_fderiv_eval_R {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (v : ℝ × ℝ) :
    HasDerivAt (fun r' : ℝ ↦ fderiv ℝ F (r', p.2) v)
      (fderiv ℝ (fderiv ℝ F) p (1, 0) v) p.1 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun r' : ℝ ↦ (r', p.2)) (1, 0) p.1 :=
    (hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd.hasFDerivAt).comp_hasDerivAt
    p.1 h1

private lemma hasDerivAt_fderiv_eval_Z {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p) (v : ℝ × ℝ) :
    HasDerivAt (fun z' : ℝ ↦ fderiv ℝ F (p.1, z') v)
      (fderiv ℝ (fderiv ℝ F) p (0, 1) v) p.2 := by
  have hd : DifferentiableAt ℝ (fderiv ℝ F) p :=
    (hF.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h1 : HasDerivAt (fun z' : ℝ ↦ (p.1, z')) (0, 1) p.2 :=
    (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
  exact ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp p hd.hasFDerivAt).comp_hasDerivAt
    p.2 h1

private lemma partialR_partialZ_eq_partialZ_partialR {W : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hW : ContDiffAt ℝ 2 W p) :
    partialR (partialZ W) p = partialZ (partialR W) p := by
  have hW_diff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ W q :=
    (hW.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hR_ev : (fun r' ↦ partialZ W (r', p.2)) =ᶠ[𝓝 p.1]
      (fun r' ↦ fderiv ℝ W (r', p.2) (0, 1)) := by
    have hcont : Continuous (fun r' : ℝ ↦ (r', p.2)) := continuous_id.prodMk continuous_const
    filter_upwards [hcont.continuousAt.tendsto.eventually hW_diff] with r' hr'
    exact partialZ_eq_fderiv hr'
  have hZ_ev : (fun z' ↦ partialR W (p.1, z')) =ᶠ[𝓝 p.2]
      (fun z' ↦ fderiv ℝ W (p.1, z') (1, 0)) := by
    have hcont : Continuous (fun z' : ℝ ↦ (p.1, z')) := continuous_const.prodMk continuous_id
    filter_upwards [hcont.continuousAt.tendsto.eventually hW_diff] with z' hz'
    exact partialR_eq_fderiv hz'
  rw [partialR_def, partialZ_def, hR_ev.deriv_eq, hZ_ev.deriv_eq,
    (hasDerivAt_fderiv_eval_R hW (0, 1)).deriv, (hasDerivAt_fderiv_eval_Z hW (1, 0)).deriv]
  exact hW.isSymmSndFDerivAt (by simp) (1, 0) (0, 1)

/-- The axisymmetric monopole equations `r V_z = W_r` and `r V_r = -W_z` near `p` (with `V, W`
`C²` at `p` and `r ≠ 0`) imply that `V` is cylindrically harmonic: `Δ V(p) = 0`. -/
theorem cylLaplacian_eq_zero_of_axisymmetric_monopole {V W : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hr : p.1 ≠ 0) (hV : ContDiffAt ℝ 2 V p) (hW : ContDiffAt ℝ 2 W p)
    (h1 : (fun q ↦ q.1 * partialZ V q) =ᶠ[𝓝 p] partialR W)
    (h2 : (fun q ↦ q.1 * partialR V q) =ᶠ[𝓝 p] (fun q ↦ -partialZ W q)) :
    cylLaplacian V p = 0 := by
  have hV_diff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ V q :=
    (hV.eventually (by norm_num)).mono fun _ hq ↦ hq.differentiableAt (by norm_num)
  have hVr_diff : DifferentiableAt ℝ (fun r' ↦ partialR V (r', p.2)) p.1 := by
    have hcont : Continuous (fun r' : ℝ ↦ (r', p.2)) := continuous_id.prodMk continuous_const
    have hev : (fun r' ↦ partialR V (r', p.2)) =ᶠ[𝓝 p.1]
        (fun r' ↦ fderiv ℝ V (r', p.2) (1, 0)) :=
      (hcont.continuousAt.tendsto.eventually hV_diff).mono fun _ hr' ↦ partialR_eq_fderiv hr'
    exact (hasDerivAt_fderiv_eval_R hV (1, 0)).differentiableAt.congr_of_eventuallyEq hev
  have hVz_diff : DifferentiableAt ℝ (fun z' ↦ partialZ V (p.1, z')) p.2 := by
    have hcont : Continuous (fun z' : ℝ ↦ (p.1, z')) := continuous_const.prodMk continuous_id
    have hev : (fun z' ↦ partialZ V (p.1, z')) =ᶠ[𝓝 p.2]
        (fun z' ↦ fderiv ℝ V (p.1, z') (0, 1)) :=
      (hcont.continuousAt.tendsto.eventually hV_diff).mono fun _ hz' ↦ partialZ_eq_fderiv hz'
    exact (hasDerivAt_fderiv_eval_Z hV (0, 1)).differentiableAt.congr_of_eventuallyEq hev
  have h1z : (fun z' ↦ p.1 * partialZ V (p.1, z')) =ᶠ[𝓝 p.2]
      (fun z' ↦ partialR W (p.1, z')) := by
    have hcont : Continuous (fun z' : ℝ ↦ (p.1, z')) := continuous_const.prodMk continuous_id
    exact hcont.continuousAt.tendsto.eventually h1
  have h2r : (fun r' ↦ r' * partialR V (r', p.2)) =ᶠ[𝓝 p.1]
      (fun r' ↦ -partialZ W (r', p.2)) := by
    have hcont : Continuous (fun r' : ℝ ↦ (r', p.2)) := continuous_id.prodMk continuous_const
    exact hcont.continuousAt.tendsto.eventually h2
  have eqZ : p.1 * partialZ (partialZ V) p = partialZ (partialR W) p := by
    have hd := HasDerivAt.const_mul p.1 hVz_diff.hasDerivAt
    rw [partialZ_def, partialZ_def, ← h1z.deriv_eq, hd.deriv]
  have eqR : partialR V p + p.1 * partialR (partialR V) p = -partialR (partialZ W) p := by
    have hd : HasDerivAt (fun r' ↦ r' * partialR V (r', p.2))
        (1 * partialR V p + p.1 * partialR (partialR V) p) p.1 := by
      simpa [partialR_def] using (hasDerivAt_id' p.1).fun_mul hVr_diff.hasDerivAt
    have hneg : deriv (fun r' ↦ -partialZ W (r', p.2)) p.1 = -partialR (partialZ W) p := by
      rw [partialR_def, deriv.fun_neg']
    rw [← hneg, ← h2r.deriv_eq, hd.deriv, one_mul]
  have hsym := partialR_partialZ_eq_partialZ_partialR hW
  have hsum : p.1 * partialR (partialR V) p + partialR V p + p.1 * partialZ (partialZ V) p = 0 := by
    linarith
  rw [cylLaplacian_def]
  field_simp [hr]
  linarith

/-- Under the axisymmetric monopole equations `r V_z = W_r`, `r V_r = -W_z`, the twist potential
of `f = V⁻¹` with `ω = -W` (matching the orientation convention of `IsTwistPotential`) is
`ψ = -V⁻¹ + c`; equivalently, with `ω = W` (opposite `φ`-orientation `dt - W dφ`), it is
`ψ = V⁻¹ + c`. -/
theorem gh_isTwistPotential {V W : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (c : ℝ)
    (hr : p.1 ≠ 0) (hV : V p ≠ 0)
    (hVr : DifferentiableAt ℝ (fun r' ↦ V (r', p.2)) p.1)
    (hVz : DifferentiableAt ℝ (fun z' ↦ V (p.1, z')) p.2)
    (h1 : p.1 * partialZ V p = partialR W p)
    (h2 : p.1 * partialR V p = -partialZ W p) :
    IsTwistPotential (fun q ↦ (V q)⁻¹) (fun q ↦ -W q) (fun q ↦ -(V q)⁻¹ + c) p ∧
      IsTwistPotential (fun q ↦ (V q)⁻¹) W (fun q ↦ (V q)⁻¹ + c) p := by
  have hd_inv_r : HasDerivAt (fun r' ↦ (V (r', p.2))⁻¹) (-(partialR V p) / V p ^ 2) p.1 := by
    simpa [partialR_def] using hVr.hasDerivAt.fun_inv hV
  have hd_inv_z : HasDerivAt (fun z' ↦ (V (p.1, z'))⁻¹) (-(partialZ V p) / V p ^ 2) p.2 := by
    simpa [partialZ_def] using hVz.hasDerivAt.fun_inv hV
  have hnegWr : partialR (fun q ↦ -W q) p = -partialR W p := by
    rw [partialR_def, partialR_def, deriv.fun_neg']
  have hnegWz : partialZ (fun q ↦ -W q) p = -partialZ W p := by
    rw [partialZ_def, partialZ_def, deriv.fun_neg']
  constructor
  · rw [isTwistPotential_iff]
    constructor
    · rw [partialR_def, (HasDerivAt.add_const c hd_inv_r.fun_neg).deriv, hnegWz]
      have hWz : -partialZ W p = p.1 * partialR V p := by linarith
      rw [hWz]
      field_simp [hr, hV]
    · rw [partialZ_def, (HasDerivAt.add_const c hd_inv_z.fun_neg).deriv, hnegWr, ← h1]
      field_simp [hr, hV]
  · rw [isTwistPotential_iff]
    constructor
    · rw [partialR_def, (HasDerivAt.add_const c hd_inv_r).deriv]
      have hWz : partialZ W p = -(p.1 * partialR V p) := by linarith
      rw [hWz]
      field_simp [hr, hV]
    · rw [partialZ_def, (HasDerivAt.add_const c hd_inv_z).deriv, ← h1]
      field_simp [hr, hV]

/-- Single axisymmetric monopole potential `(r² + (z - a)²)⁻¹/²` centred at `(0, a)`. -/
def singleMonopole (a : ℝ) (p : ℝ × ℝ) : ℝ :=
  (Real.sqrt (p.1 ^ 2 + (p.2 - a) ^ 2))⁻¹

theorem singleMonopole_def (a : ℝ) (p : ℝ × ℝ) :
    singleMonopole a p = (Real.sqrt (p.1 ^ 2 + (p.2 - a) ^ 2))⁻¹ := by rfl

/-- Multi-Taub-NUT Gibbons–Hawking potential `V_{mTN} = 1 + ∑ m (r² + (z - a_i)²)⁻¹/²`. -/
def multiTaubNUTPot {n : ℕ} (m : ℝ) (nodes : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  1 + ∑ i : Fin n, m * singleMonopole (nodes i) p

theorem multiTaubNUTPot_def {n : ℕ} (m : ℝ) (nodes : Fin n → ℝ) (p : ℝ × ℝ) :
    multiTaubNUTPot m nodes p = 1 + ∑ i : Fin n, m * singleMonopole (nodes i) p := by rfl

/-- Multi-Eguchi-Hanson Gibbons–Hawking potential `V_{mEH} = ∑ m (r² + (z - a_i)²)⁻¹/²`. -/
def multiEguchiHansonPot {n : ℕ} (m : ℝ) (nodes : Fin n → ℝ) (p : ℝ × ℝ) : ℝ :=
  ∑ i : Fin n, m * singleMonopole (nodes i) p

theorem multiEguchiHansonPot_def {n : ℕ} (m : ℝ) (nodes : Fin n → ℝ) (p : ℝ × ℝ) :
    multiEguchiHansonPot m nodes p = ∑ i : Fin n, m * singleMonopole (nodes i) p := by rfl

private lemma hasDerivAt_singleMonopole_r (a r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r' ↦ singleMonopole a (r', z))
      (-(r / (Real.sqrt (r ^ 2 + (z - a) ^ 2)) ^ 3)) r := by
  have hpos : 0 < r ^ 2 + (z - a) ^ 2 := by positivity
  have hne : r ^ 2 + (z - a) ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (r ^ 2 + (z - a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : HasDerivAt (fun r' ↦ r' ^ 2 + (z - a) ^ 2) (2 * r) r := by
    simpa using HasDerivAt.add_const ((z - a) ^ 2) (hasDerivAt_pow 2 r)
  have h2 : HasDerivAt (fun r' ↦ Real.sqrt (r' ^ 2 + (z - a) ^ 2))
      (r / Real.sqrt (r ^ 2 + (z - a) ^ 2)) r := by
    have h := h1.sqrt hne
    convert h using 1
    field_simp [hsq]
  have h3 := h2.fun_inv hsq
  have hfn : (fun r' ↦ singleMonopole a (r', z)) =
      fun r' ↦ (Real.sqrt (r' ^ 2 + (z - a) ^ 2))⁻¹ := rfl
  rw [hfn]
  convert h3 using 1
  field_simp [hsq]

private lemma hasDerivAt_singleMonopole_z (a r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun z' ↦ singleMonopole a (r, z'))
      (-((z - a) / (Real.sqrt (r ^ 2 + (z - a) ^ 2)) ^ 3)) z := by
  have hpos : 0 < r ^ 2 + (z - a) ^ 2 := by positivity
  have hne : r ^ 2 + (z - a) ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (r ^ 2 + (z - a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have h1 : HasDerivAt (fun z' ↦ r ^ 2 + (z' - a) ^ 2) (2 * (z - a)) z := by
    have hsub : HasDerivAt (fun z' : ℝ ↦ z' - a) 1 z := by
      simpa using HasDerivAt.sub_const a (hasDerivAt_id z)
    have hpow := hsub.pow 2
    simpa [mul_one] using HasDerivAt.const_add (r ^ 2) hpow
  have h2 : HasDerivAt (fun z' ↦ Real.sqrt (r ^ 2 + (z' - a) ^ 2))
      ((z - a) / Real.sqrt (r ^ 2 + (z - a) ^ 2)) z := by
    have h := h1.sqrt hne
    convert h using 1
    field_simp [hsq]
  have h3 := h2.fun_inv hsq
  have hfn : (fun z' ↦ singleMonopole a (r, z')) =
      fun z' ↦ (Real.sqrt (r ^ 2 + (z' - a) ^ 2))⁻¹ := rfl
  rw [hfn]
  convert h3 using 1
  field_simp [hsq]

private lemma hasDerivAt_singleMonopole_rr (a r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r' ↦ partialR (singleMonopole a) (r', z))
      ((2 * r ^ 2 - (z - a) ^ 2) / (Real.sqrt (r ^ 2 + (z - a) ^ 2)) ^ 5) r := by
  have hpos : 0 < r ^ 2 + (z - a) ^ 2 := by positivity
  have hne : r ^ 2 + (z - a) ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (r ^ 2 + (z - a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq2 : Real.sqrt (r ^ 2 + (z - a) ^ 2) ^ 2 = r ^ 2 + (z - a) ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  have hev : (fun r' ↦ partialR (singleMonopole a) (r', z)) =ᶠ[𝓝 r]
      (fun r' ↦ -(r' / (Real.sqrt (r' ^ 2 + (z - a) ^ 2)) ^ 3)) := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    rw [partialR_def, (hasDerivAt_singleMonopole_r a r' z hr').deriv]
  have h1 : HasDerivAt (fun r' ↦ r' ^ 2 + (z - a) ^ 2) (2 * r) r := by
    simpa using HasDerivAt.add_const ((z - a) ^ 2) (hasDerivAt_pow 2 r)
  have h2 : HasDerivAt (fun r' ↦ Real.sqrt (r' ^ 2 + (z - a) ^ 2))
      (r / Real.sqrt (r ^ 2 + (z - a) ^ 2)) r := by
    have h := h1.sqrt hne
    convert h using 1; field_simp [hsq]
  have h3 := h2.pow 3
  have h4 := ((hasDerivAt_id r).div h3 (pow_ne_zero 3 hsq)).neg
  refine (h4.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hsq]
  nlinarith [hsq2]

private lemma hasDerivAt_singleMonopole_zz (a r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun z' ↦ partialZ (singleMonopole a) (r, z'))
      ((2 * (z - a) ^ 2 - r ^ 2) / (Real.sqrt (r ^ 2 + (z - a) ^ 2)) ^ 5) z := by
  have hpos : 0 < r ^ 2 + (z - a) ^ 2 := by positivity
  have hne : r ^ 2 + (z - a) ^ 2 ≠ 0 := ne_of_gt hpos
  have hsq : Real.sqrt (r ^ 2 + (z - a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq2 : Real.sqrt (r ^ 2 + (z - a) ^ 2) ^ 2 = r ^ 2 + (z - a) ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  have hev : (fun z' ↦ partialZ (singleMonopole a) (r, z')) =ᶠ[𝓝 z]
      (fun z' ↦ -((z' - a) / (Real.sqrt (r ^ 2 + (z' - a) ^ 2)) ^ 3)) := by
    filter_upwards with z'
    rw [partialZ_def, (hasDerivAt_singleMonopole_z a r z' hr).deriv]
  have hsub : HasDerivAt (fun z' : ℝ ↦ z' - a) 1 z := by
    simpa using HasDerivAt.sub_const a (hasDerivAt_id z)
  have h1 : HasDerivAt (fun z' ↦ r ^ 2 + (z' - a) ^ 2) (2 * (z - a)) z := by
    simpa [mul_one] using HasDerivAt.const_add (r ^ 2) (hsub.pow 2)
  have h2 : HasDerivAt (fun z' ↦ Real.sqrt (r ^ 2 + (z' - a) ^ 2))
      ((z - a) / Real.sqrt (r ^ 2 + (z - a) ^ 2)) z := by
    have h := h1.sqrt hne
    convert h using 1; field_simp [hsq]
  have h3 := h2.pow 3
  have h4 := (hsub.div h3 (pow_ne_zero 3 hsq)).neg
  refine (h4.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub]
  field_simp [hsq]
  nlinarith [hsq2]

/-- Each single monopole `(r² + (z - a)²)⁻¹/²` is cylindrically harmonic for `r > 0`. -/
theorem cylLaplacian_singleMonopole (a : ℝ) {p : ℝ × ℝ} (hr : 0 < p.1) :
    cylLaplacian (singleMonopole a) p = 0 := by
  have hpos : 0 < p.1 ^ 2 + (p.2 - a) ^ 2 := by positivity
  have hsq : Real.sqrt (p.1 ^ 2 + (p.2 - a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq2 : Real.sqrt (p.1 ^ 2 + (p.2 - a) ^ 2) ^ 2 = p.1 ^ 2 + (p.2 - a) ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  rw [cylLaplacian_def, partialR_def, partialR_def, partialZ_def,
    (hasDerivAt_singleMonopole_rr a p.1 p.2 hr).deriv,
    (hasDerivAt_singleMonopole_r a p.1 p.2 hr).deriv,
    (hasDerivAt_singleMonopole_zz a p.1 p.2 hr).deriv]
  field_simp [ne_of_gt hr, hsq]
  nlinarith [hsq2]

private lemma partialR_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (fun r' ↦ F i (r', p.2)) p.1) :
    partialR (fun q ↦ ∑ i ∈ s, F i q) p = ∑ i ∈ s, partialR (F i) p := by
  rw [partialR_def]
  have hd : HasDerivAt (fun r' ↦ ∑ i ∈ s, F i (r', p.2))
      (∑ i ∈ s, partialR (F i) p) p.1 := by
    simpa [partialR_def] using HasDerivAt.fun_sum fun i hi ↦ (hF i hi).hasDerivAt
  exact hd.deriv

private lemma partialZ_sum {ι : Type*} (s : Finset ι) (F : ι → ℝ × ℝ → ℝ) {p : ℝ × ℝ}
    (hF : ∀ i ∈ s, DifferentiableAt ℝ (fun z' ↦ F i (p.1, z')) p.2) :
    partialZ (fun q ↦ ∑ i ∈ s, F i q) p = ∑ i ∈ s, partialZ (F i) p := by
  rw [partialZ_def]
  have hd : HasDerivAt (fun z' ↦ ∑ i ∈ s, F i (p.1, z'))
      (∑ i ∈ s, partialZ (F i) p) p.2 := by
    simpa [partialZ_def] using HasDerivAt.fun_sum fun i hi ↦ (hF i hi).hasDerivAt
  exact hd.deriv

/-- The multi-Eguchi-Hanson potential is cylindrically harmonic for `r > 0`. -/
theorem cylLaplacian_multiEguchiHansonPot {n : ℕ} (m : ℝ) (nodes : Fin n → ℝ)
    {p : ℝ × ℝ} (hr : 0 < p.1) :
    cylLaplacian (multiEguchiHansonPot m nodes) p = 0 := by
  have hfn : multiEguchiHansonPot m nodes =
      fun q ↦ ∑ i ∈ Finset.univ, m * singleMonopole (nodes i) q := by
    ext q; exact multiEguchiHansonPot_def m nodes q
  have hdiffR (q : ℝ × ℝ) (hq : 0 < q.1) (i : Fin n) :
      DifferentiableAt ℝ (fun r' ↦ m * singleMonopole (nodes i) (r', q.2)) q.1 :=
    (HasDerivAt.const_mul m (hasDerivAt_singleMonopole_r (nodes i) q.1 q.2 hq)).differentiableAt
  have hdiffZ (q : ℝ × ℝ) (hq : 0 < q.1) (i : Fin n) :
      DifferentiableAt ℝ (fun z' ↦ m * singleMonopole (nodes i) (q.1, z')) q.2 :=
    (HasDerivAt.const_mul m (hasDerivAt_singleMonopole_z (nodes i) q.1 q.2 hq)).differentiableAt
  have hR_ev : (fun r' ↦ partialR (multiEguchiHansonPot m nodes) (r', p.2)) =ᶠ[𝓝 p.1]
      (fun r' ↦ ∑ i : Fin n, m * partialR (singleMonopole (nodes i)) (r', p.2)) := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    rw [hfn, partialR_sum Finset.univ (fun i q ↦ m * singleMonopole (nodes i) q)
      (fun i _ ↦ hdiffR (r', p.2) hr' i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialR_def, partialR_def, deriv_const_mul_field]
  have hZ_ev : (fun z' ↦ partialZ (multiEguchiHansonPot m nodes) (p.1, z')) =ᶠ[𝓝 p.2]
      (fun z' ↦ ∑ i : Fin n, m * partialZ (singleMonopole (nodes i)) (p.1, z')) := by
    filter_upwards with z'
    rw [hfn, partialZ_sum Finset.univ (fun i q ↦ m * singleMonopole (nodes i) q)
      (fun i _ ↦ hdiffZ (p.1, z') hr i)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [partialZ_def, partialZ_def, deriv_const_mul_field]
  have hRR : partialR (partialR (multiEguchiHansonPot m nodes)) p =
      ∑ i : Fin n, m * partialR (partialR (singleMonopole (nodes i))) p := by
    rw [partialR_def, hR_ev.deriv_eq]
    have hd : HasDerivAt (fun r' ↦ ∑ i : Fin n, m * partialR (singleMonopole (nodes i)) (r', p.2))
        (∑ i : Fin n, m * partialR (partialR (singleMonopole (nodes i))) p) p.1 := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      rw [partialR_def, (hasDerivAt_singleMonopole_rr (nodes i) p.1 p.2 hr).deriv]
      exact HasDerivAt.const_mul m (hasDerivAt_singleMonopole_rr (nodes i) p.1 p.2 hr)
    exact hd.deriv
  have hZZ : partialZ (partialZ (multiEguchiHansonPot m nodes)) p =
      ∑ i : Fin n, m * partialZ (partialZ (singleMonopole (nodes i))) p := by
    rw [partialZ_def, hZ_ev.deriv_eq]
    have hd : HasDerivAt (fun z' ↦ ∑ i : Fin n, m * partialZ (singleMonopole (nodes i)) (p.1, z'))
        (∑ i : Fin n, m * partialZ (partialZ (singleMonopole (nodes i))) p) p.2 := by
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      rw [partialZ_def, (hasDerivAt_singleMonopole_zz (nodes i) p.1 p.2 hr).deriv]
      exact HasDerivAt.const_mul m (hasDerivAt_singleMonopole_zz (nodes i) p.1 p.2 hr)
    exact hd.deriv
  have hR : partialR (multiEguchiHansonPot m nodes) p =
      ∑ i : Fin n, m * partialR (singleMonopole (nodes i)) p := hR_ev.self_of_nhds
  rw [cylLaplacian_def, hRR, hR, hZZ, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hi := cylLaplacian_singleMonopole (nodes i) hr
  rw [cylLaplacian_def] at hi
  linear_combination m * hi

/-- The multi-Taub-NUT potential is cylindrically harmonic for `r > 0`. -/
theorem cylLaplacian_multiTaubNUTPot {n : ℕ} (m : ℝ) (nodes : Fin n → ℝ)
    {p : ℝ × ℝ} (hr : 0 < p.1) :
    cylLaplacian (multiTaubNUTPot m nodes) p = 0 := by
  have hR_fn : partialR (multiTaubNUTPot m nodes) = partialR (multiEguchiHansonPot m nodes) := by
    ext q
    rw [partialR_def, partialR_def]
    have hq : (fun r' ↦ multiTaubNUTPot m nodes (r', q.2)) =
        fun r' ↦ 1 + multiEguchiHansonPot m nodes (r', q.2) := by
      ext r'; rw [multiTaubNUTPot_def, multiEguchiHansonPot_def]
    rw [hq, deriv_const_add]
  have hZ_fn : partialZ (multiTaubNUTPot m nodes) = partialZ (multiEguchiHansonPot m nodes) := by
    ext q
    rw [partialZ_def, partialZ_def]
    have hq : (fun z' ↦ multiTaubNUTPot m nodes (q.1, z')) =
        fun z' ↦ 1 + multiEguchiHansonPot m nodes (q.1, z') := by
      ext z'; rw [multiTaubNUTPot_def, multiEguchiHansonPot_def]
    rw [hq, deriv_const_add]
  rw [cylLaplacian_def, hR_fn, hZ_fn, ← cylLaplacian_def]
  exact cylLaplacian_multiEguchiHansonPot m nodes hr

/-- Axis evaluation of a single monopole: `V(0, z) = |z - a|⁻¹`, switching from `(z - a)⁻¹`
for `z > a` to `(a - z)⁻¹` for `z < a`. -/
theorem singleMonopole_axis (a z : ℝ) :
    singleMonopole a (0, z) = |z - a|⁻¹ ∧
      (a < z → singleMonopole a (0, z) = (z - a)⁻¹) ∧
      (z < a → singleMonopole a (0, z) = (a - z)⁻¹) := by
  have h0 : singleMonopole a (0, z) = |z - a|⁻¹ := by
    rw [singleMonopole_def, zero_pow two_ne_zero, zero_add, Real.sqrt_sq_eq_abs]
  refine ⟨h0, fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h0, abs_of_pos (sub_pos.mpr h)]
  · rw [h0, abs_of_neg (sub_neg.mpr h), neg_sub]

/-! ### Flat Space Another Way and Erratum 5 (Subsection 4.5.2) -/

/-- Gibbons–Hawking flat-space patching matrix `P_+ = [[1/z, -1], [-1, 0]]`. -/
def ghFlatPPlus (z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ghPatch z⁻¹

theorem ghFlatPPlus_def (z : ℝ) : ghFlatPPlus z = ghPatch z⁻¹ := by rfl

/-- Exact congruence formula `C(z) P_+ C(z)ᵀ` for `C(z) = ghTransformMat α β γ z` acting on
`ghFlatPPlus z`. -/
theorem patchConj_ghTransformMat_ghFlatPPlus {α z : ℝ} (hα : α ≠ 0) (hz : z ≠ 0) (β γ : ℝ) :
    patchConj (ghTransformMat α β γ z) (ghFlatPPlus z) =
      !![(α ^ 2 * z)⁻¹, ((β - α) * z + γ) / (α * z);
        ((β - α) * z + γ) / (α * z),
        ((β ^ 2 - 2 * α * β) * z ^ 2 + 2 * γ * (β - α) * z + γ ^ 2) / z] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [patchConj_def, ghTransformMat_def, ghFlatPPlus_def, ghPatch_def, Matrix.mul_apply,
      Fin.sum_univ_two] <;>
    field_simp [hα, hz] <;> ring

/-- Setting `γ = 0`, `α = √2`, `β = √2` transforms `ghFlatPPlus z` into the flat-space
patching matrix `!![(2z)⁻¹, 0; 0, -2z]`. -/
theorem ghFlat_recovers_e4PPlus {z : ℝ} (hz : z ≠ 0) :
    patchConj (ghTransformMat (Real.sqrt 2) (Real.sqrt 2) 0 z) (ghFlatPPlus z) =
      !![(2 * z)⁻¹, 0; 0, -(2 * z)] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rw [patchConj_ghTransformMat_ghFlatPPlus hne hz]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hsq]
  field_simp [hz]
  nlinarith [hsq]

/-- **Erratum 5**: In Subsection 4.5.2, the paper's printed formula for `C P_+ Cᵀ` has flipped
signs on the `α`-cross terms, and its stated parameter choice `γ = 0, α = √2, β = -√2` yields
`!![(2z)⁻¹, -2; -2, 6z] ≠ !![(2z)⁻¹, 0; 0, -2z]`. -/
theorem erratum_gh6_sign {z : ℝ} (hz : z ≠ 0) :
    patchConj (ghTransformMat (Real.sqrt 2) (-Real.sqrt 2) 0 z) (ghFlatPPlus z) =
        !![(2 * z)⁻¹, -2; -2, 6 * z] ∧
      patchConj (ghTransformMat (Real.sqrt 2) (-Real.sqrt 2) 0 z) (ghFlatPPlus z) ≠
        !![(2 * z)⁻¹, 0; 0, -(2 * z)] ∧
      patchConj (ghTransformMat 1 1 0 1) (ghFlatPPlus 1) ≠
        !![(1 ^ 2 * 1 : ℝ)⁻¹, ((1 + 1) * 1 + 0) / (1 * 1);
          ((1 + 1) * 1 + 0) / (1 * 1),
          ((2 * 1 * 1 + 1 ^ 2) * 1 ^ 2 + 2 * 0 * (1 + 1) * 1 + 0 ^ 2) / 1] := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have heval : patchConj (ghTransformMat (Real.sqrt 2) (-Real.sqrt 2) 0 z) (ghFlatPPlus z) =
      !![(2 * z)⁻¹, -2; -2, 6 * z] := by
    rw [patchConj_ghTransformMat_ghFlatPPlus hne hz]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [hsq]
    · field_simp [hne, hz]; ring
    · field_simp [hne, hz]; ring
    · field_simp [hz]; nlinarith [hsq]
  refine ⟨heval, ?_, ?_⟩
  · intro h
    rw [heval] at h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num at h01
  · intro h
    rw [patchConj_ghTransformMat_ghFlatPPlus one_ne_zero one_ne_zero] at h
    have h01 := congr_fun (congr_fun h 0) 1
    norm_num at h01

/-! ### Bazaikin Metric and Erratum 6 (Subsection 4.5.3) -/

/-- Bazaikin metric conformal function `f(ρ, θ) = b cosh ρ - a cos θ`. -/
def bazaikinF (a b ρ θ : ℝ) : ℝ :=
  b * Real.cosh ρ - a * Real.cos θ

theorem bazaikinF_def (a b ρ θ : ℝ) :
    bazaikinF a b ρ θ = b * Real.cosh ρ - a * Real.cos θ := by rfl

/-- Confocal radial coordinate `r = σ sin θ sinh ρ` for the Bazaikin metric. -/
def bazaikinR (σ ρ θ : ℝ) : ℝ :=
  σ * Real.sin θ * Real.sinh ρ

theorem bazaikinR_def (σ ρ θ : ℝ) :
    bazaikinR σ ρ θ = σ * Real.sin θ * Real.sinh ρ := by rfl

/-- Confocal axial coordinate `z = σ cos θ cosh ρ` for the Bazaikin metric. -/
def bazaikinZ (σ ρ θ : ℝ) : ℝ :=
  σ * Real.cos θ * Real.cosh ρ

theorem bazaikinZ_def (σ ρ θ : ℝ) :
    bazaikinZ σ ρ θ = σ * Real.cos θ * Real.cosh ρ := by rfl

/-- Gram matrix `J` of the Bazaikin metric in `(χ, φ)` coordinates. -/
def bazaikinGram (σ a b ρ θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  let f := bazaikinF a b ρ θ
  !![f⁻¹ * (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.sinh ρ ^ 2),
      f⁻¹ * (a * σ * Real.sin θ ^ 2 * Real.cosh ρ + b * σ * Real.sinh ρ ^ 2 * Real.cos θ);
    f⁻¹ * (a * σ * Real.sin θ ^ 2 * Real.cosh ρ + b * σ * Real.sinh ρ ^ 2 * Real.cos θ),
      f⁻¹ * (σ ^ 2 * Real.sin θ ^ 2 * Real.cosh ρ ^ 2 + σ ^ 2 * Real.sinh ρ ^ 2 * Real.cos θ ^ 2)]

theorem bazaikinGram_def (σ a b ρ θ : ℝ) :
    bazaikinGram σ a b ρ θ =
      !![(bazaikinF a b ρ θ)⁻¹ * (a ^ 2 * Real.sin θ ^ 2 + b ^ 2 * Real.sinh ρ ^ 2),
          (bazaikinF a b ρ θ)⁻¹ *
            (a * σ * Real.sin θ ^ 2 * Real.cosh ρ + b * σ * Real.sinh ρ ^ 2 * Real.cos θ);
        (bazaikinF a b ρ θ)⁻¹ *
            (a * σ * Real.sin θ ^ 2 * Real.cosh ρ + b * σ * Real.sinh ρ ^ 2 * Real.cos θ),
          (bazaikinF a b ρ θ)⁻¹ *
            (σ ^ 2 * Real.sin θ ^ 2 * Real.cosh ρ ^ 2 +
              σ ^ 2 * Real.sinh ρ ^ 2 * Real.cos θ ^ 2)] := by rfl

/-- Gibbons–Hawking harmonic potential `V` for the Bazaikin metric in confocal coordinates. -/
def bazaikinV (α β σ ρ θ : ℝ) : ℝ :=
  α / (σ * (Real.cosh ρ - Real.cos θ)) + β / (σ * (Real.cosh ρ + Real.cos θ))

theorem bazaikinV_def (α β σ ρ θ : ℝ) :
    bazaikinV α β σ ρ θ =
      α / (σ * (Real.cosh ρ - Real.cos θ)) + β / (σ * (Real.cosh ρ + Real.cos θ)) := by rfl

/-- Top-rod patching matrix `P_+` for the Bazaikin metric. -/
def bazaikinPPlus (a b σ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ghPatch ((b * z - a * σ) / (z ^ 2 - σ ^ 2))

theorem bazaikinPPlus_def (a b σ z : ℝ) :
    bazaikinPPlus a b σ z = ghPatch ((b * z - a * σ) / (z ^ 2 - σ ^ 2)) := by rfl

/-- Complex confocal identity `z + i r = σ cosh(ρ + i θ)`. -/
theorem bazaikin_complex_confocal (σ ρ θ : ℝ) :
    (bazaikinZ σ ρ θ : ℂ) + Complex.I * (bazaikinR σ ρ θ : ℂ) =
      (σ : ℂ) * Complex.cosh ((ρ : ℂ) + Complex.I * (θ : ℂ)) := by
  rw [bazaikinZ_def, bazaikinR_def, Complex.cosh_add,
    show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
    Complex.cosh_mul_I, Complex.sinh_mul_I]
  push_cast
  ring

/-- Conformal factor and orthogonality identities for the confocal transformation
`(ρ, θ) ↦ (r, z)`: `(∂_ρ z)² + (∂_ρ r)² = (∂_θ z)² + (∂_θ r)² = σ²(cosh² ρ - cos² θ)` and
`(∂_ρ z)(∂_θ z) + (∂_ρ r)(∂_θ r) = 0`. -/
theorem bazaikin_conformal_and_orthogonal (σ ρ θ : ℝ) :
    deriv (fun ρ' ↦ bazaikinZ σ ρ' θ) ρ ^ 2 + deriv (fun ρ' ↦ bazaikinR σ ρ' θ) ρ ^ 2 =
        σ ^ 2 * (Real.cosh ρ ^ 2 - Real.cos θ ^ 2) ∧
      deriv (fun θ' ↦ bazaikinZ σ ρ θ') θ ^ 2 + deriv (fun θ' ↦ bazaikinR σ ρ θ') θ ^ 2 =
        σ ^ 2 * (Real.cosh ρ ^ 2 - Real.cos θ ^ 2) ∧
      deriv (fun ρ' ↦ bazaikinZ σ ρ' θ) ρ * deriv (fun θ' ↦ bazaikinZ σ ρ θ') θ +
          deriv (fun ρ' ↦ bazaikinR σ ρ' θ) ρ * deriv (fun θ' ↦ bazaikinR σ ρ θ') θ = 0 := by
  have hzρ : HasDerivAt (fun ρ' ↦ bazaikinZ σ ρ' θ) (σ * Real.cos θ * Real.sinh ρ) ρ := by
    have hfn : (fun ρ' ↦ bazaikinZ σ ρ' θ) = fun ρ' ↦ (σ * Real.cos θ) * Real.cosh ρ' := by
      ext ρ'; exact bazaikinZ_def σ ρ' θ
    rw [hfn]
    exact HasDerivAt.const_mul (σ * Real.cos θ) (Real.hasDerivAt_cosh ρ)
  have hrρ : HasDerivAt (fun ρ' ↦ bazaikinR σ ρ' θ) (σ * Real.sin θ * Real.cosh ρ) ρ := by
    have hfn : (fun ρ' ↦ bazaikinR σ ρ' θ) = fun ρ' ↦ (σ * Real.sin θ) * Real.sinh ρ' := by
      ext ρ'; exact bazaikinR_def σ ρ' θ
    rw [hfn]
    exact HasDerivAt.const_mul (σ * Real.sin θ) (Real.hasDerivAt_sinh ρ)
  have hzθ : HasDerivAt (fun θ' ↦ bazaikinZ σ ρ θ') (-(σ * Real.sin θ * Real.cosh ρ)) θ := by
    have hfn : (fun θ' ↦ bazaikinZ σ ρ θ') = fun θ' ↦ σ * Real.cos θ' * Real.cosh ρ := by
      ext θ'; exact bazaikinZ_def σ ρ θ'
    rw [hfn]
    have h := HasDerivAt.mul_const (HasDerivAt.const_mul σ (Real.hasDerivAt_cos θ)) (Real.cosh ρ)
    convert h using 1; ring
  have hrθ : HasDerivAt (fun θ' ↦ bazaikinR σ ρ θ') (σ * Real.cos θ * Real.sinh ρ) θ := by
    have hfn : (fun θ' ↦ bazaikinR σ ρ θ') = fun θ' ↦ σ * Real.sin θ' * Real.sinh ρ := by
      ext θ'; exact bazaikinR_def σ ρ θ'
    rw [hfn]
    exact HasDerivAt.mul_const (HasDerivAt.const_mul σ (Real.hasDerivAt_sin θ)) (Real.sinh ρ)
  rw [hzρ.deriv, hrρ.deriv, hzθ.deriv, hrθ.deriv]
  have htrig : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
  have hhyp : Real.cosh ρ ^ 2 - Real.sinh ρ ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq ρ
  refine ⟨?_, ?_, by ring⟩
  · nlinarith [htrig, hhyp, sq_nonneg (σ * Real.cos θ), sq_nonneg (σ * Real.cosh ρ)]
  · nlinarith [htrig, hhyp, sq_nonneg (σ * Real.cos θ), sq_nonneg (σ * Real.cosh ρ)]

/-- Determinant identity `det J = r²` for the Bazaikin metric. -/
theorem det_bazaikinGram {σ a b ρ θ : ℝ} (hf : bazaikinF a b ρ θ ≠ 0) :
    (bazaikinGram σ a b ρ θ).det = (bazaikinR σ ρ θ) ^ 2 := by
  rw [bazaikinGram_def, bazaikinR_def, Matrix.det_fin_two_of]
  have hf_eq : bazaikinF a b ρ θ = b * Real.cosh ρ - a * Real.cos θ := rfl
  field_simp [hf]
  rw [hf_eq]
  ring

private lemma one_lt_cosh_of_ne_zero {ρ : ℝ} (hρ : ρ ≠ 0) : 1 < Real.cosh ρ := by
  have he : Real.exp ρ ≠ 1 := fun h ↦ hρ (Real.exp_injective (by rw [h, Real.exp_zero]))
  have hpos : 0 < Real.exp ρ := Real.exp_pos ρ
  have hsq : 0 < (Real.exp ρ - 1) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr he)
  rw [Real.cosh_eq, Real.exp_neg]
  have hdiff : (Real.exp ρ + (Real.exp ρ)⁻¹) / 2 - 1 = (Real.exp ρ - 1) ^ 2 / (2 * Real.exp ρ) := by
    field_simp [ne_of_gt hpos]
    ring
  linarith [div_pos hsq (mul_pos two_pos hpos)]

/-- Partial-fraction and Cartesian two-monopole identities for the Bazaikin potential `V`. -/
theorem bazaikinV_identities (α β : ℝ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : ρ ≠ 0) (θ : ℝ) :
    bazaikinV α β σ ρ θ =
        bazaikinF (β - α) (α + β) ρ θ / (σ * (Real.cosh ρ ^ 2 - Real.cos θ ^ 2)) ∧
      σ * (Real.cosh ρ - Real.cos θ) =
        Real.sqrt (bazaikinR σ ρ θ ^ 2 + (bazaikinZ σ ρ θ - σ) ^ 2) ∧
      σ * (Real.cosh ρ + Real.cos θ) =
        Real.sqrt (bazaikinR σ ρ θ ^ 2 + (bazaikinZ σ ρ θ + σ) ^ 2) ∧
      bazaikinV α β σ ρ θ =
        α * singleMonopole σ (bazaikinR σ ρ θ, bazaikinZ σ ρ θ) +
          β * singleMonopole (-σ) (bazaikinR σ ρ θ, bazaikinZ σ ρ θ) := by
  have hcosh_gt : 1 < Real.cosh ρ := one_lt_cosh_of_ne_zero hρ
  have hcos_le : Real.cos θ ≤ 1 := Real.cos_le_one θ
  have hneg_cos_le : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
  have hsub_pos : 0 < Real.cosh ρ - Real.cos θ := by linarith
  have hadd_pos : 0 < Real.cosh ρ + Real.cos θ := by linarith
  have hsin : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  have hsinh : Real.sinh ρ ^ 2 = Real.cosh ρ ^ 2 - 1 := by linarith [Real.cosh_sq_sub_sinh_sq ρ]
  have hpf : bazaikinV α β σ ρ θ =
      bazaikinF (β - α) (α + β) ρ θ / (σ * (Real.cosh ρ ^ 2 - Real.cos θ ^ 2)) := by
    rw [bazaikinV_def, bazaikinF_def]
    have hsq_ne : Real.cosh ρ ^ 2 - Real.cos θ ^ 2 ≠ 0 := by
      have : Real.cosh ρ ^ 2 - Real.cos θ ^ 2 =
          (Real.cosh ρ - Real.cos θ) * (Real.cosh ρ + Real.cos θ) := by ring
      rw [this]
      exact mul_ne_zero (ne_of_gt hsub_pos) (ne_of_gt hadd_pos)
    field_simp [ne_of_gt hσ, ne_of_gt hsub_pos, ne_of_gt hadd_pos, hsq_ne]
    ring
  have hd1 : σ * (Real.cosh ρ - Real.cos θ) =
      Real.sqrt (bazaikinR σ ρ θ ^ 2 + (bazaikinZ σ ρ θ - σ) ^ 2) := by
    have heq : bazaikinR σ ρ θ ^ 2 + (bazaikinZ σ ρ θ - σ) ^ 2 =
        (σ * (Real.cosh ρ - Real.cos θ)) ^ 2 := by
      rw [bazaikinR_def, bazaikinZ_def, mul_pow, mul_pow, hsin, hsinh]
      ring
    rw [heq, Real.sqrt_sq (mul_nonneg (le_of_lt hσ) (le_of_lt hsub_pos))]
  have hd2 : σ * (Real.cosh ρ + Real.cos θ) =
      Real.sqrt (bazaikinR σ ρ θ ^ 2 + (bazaikinZ σ ρ θ + σ) ^ 2) := by
    have heq : bazaikinR σ ρ θ ^ 2 + (bazaikinZ σ ρ θ + σ) ^ 2 =
        (σ * (Real.cosh ρ + Real.cos θ)) ^ 2 := by
      rw [bazaikinR_def, bazaikinZ_def, mul_pow, mul_pow, hsin, hsinh]
      ring
    rw [heq, Real.sqrt_sq (mul_nonneg (le_of_lt hσ) (le_of_lt hadd_pos))]
  have hmon : bazaikinV α β σ ρ θ =
      α * singleMonopole σ (bazaikinR σ ρ θ, bazaikinZ σ ρ θ) +
        β * singleMonopole (-σ) (bazaikinR σ ρ θ, bazaikinZ σ ρ θ) := by
    rw [bazaikinV_def, singleMonopole_def, singleMonopole_def, sub_neg_eq_add, ← hd1, ← hd2,
      div_eq_mul_inv, div_eq_mul_inv]
  exact ⟨hpf, hd1, hd2, hmon⟩

/-- Axis evaluation `θ = 0` (`z = σ cosh ρ`) of the Bazaikin potential yields `bazaikinPPlus`. -/
theorem bazaikin_axis_patch (α β : ℝ) {σ ρ : ℝ} (hσ : 0 < σ) (hρ : ρ ≠ 0) :
    bazaikinV α β σ ρ 0 =
        ((α + β) * bazaikinZ σ ρ 0 - (β - α) * σ) / (bazaikinZ σ ρ 0 ^ 2 - σ ^ 2) ∧
      ghPatch (bazaikinV α β σ ρ 0) = bazaikinPPlus (β - α) (α + β) σ (bazaikinZ σ ρ 0) := by
  have hcosh_gt : 1 < Real.cosh ρ := one_lt_cosh_of_ne_zero hρ
  have hsub_ne : Real.cosh ρ - 1 ≠ 0 := by linarith
  have hadd_ne : Real.cosh ρ + 1 ≠ 0 := by linarith
  have hsq_ne : Real.cosh ρ ^ 2 - 1 ≠ 0 := by
    have : Real.cosh ρ ^ 2 - 1 = (Real.cosh ρ - 1) * (Real.cosh ρ + 1) := by ring
    rw [this]
    exact mul_ne_zero hsub_ne hadd_ne
  have hV : bazaikinV α β σ ρ 0 =
      ((α + β) * bazaikinZ σ ρ 0 - (β - α) * σ) / (bazaikinZ σ ρ 0 ^ 2 - σ ^ 2) := by
    rw [bazaikinV_def, bazaikinZ_def, Real.cos_zero, mul_one]
    have hden : (σ * Real.cosh ρ) ^ 2 - σ ^ 2 ≠ 0 := by
      have : (σ * Real.cosh ρ) ^ 2 - σ ^ 2 = σ ^ 2 * (Real.cosh ρ ^ 2 - 1) := by ring
      rw [this]
      exact mul_ne_zero (pow_ne_zero 2 (ne_of_gt hσ)) hsq_ne
    field_simp [ne_of_gt hσ, hsub_ne, hadd_ne, hden]
    ring
  exact ⟨hV, by rw [bazaikinPPlus_def, hV]⟩

/-- **Erratum 6**: In Subsection 4.5.3, the formula `f / (σ² (cosh² ρ - cos² θ))` disagrees with
the two-monopole potential `bazaikinV` whenever `σ ≠ 1` (shown here both in general and at
`α = 1, β = 1, σ = 2, ρ = 1, θ = 0`). -/
theorem erratum_bazaikin_sigma_factor :
    bazaikinF (1 - 1) (1 + 1) 1 0 / (2 ^ 2 * (Real.cosh 1 ^ 2 - Real.cos 0 ^ 2)) ≠
      bazaikinV 1 1 2 1 0 := by
  have h1 : (1 : ℝ) ≠ 0 := one_ne_zero
  have hV := (bazaikinV_identities 1 1 (by norm_num : (0 : ℝ) < 2) h1 0).1
  rw [hV]
  have hcosh_gt : 1 < Real.cosh 1 := one_lt_cosh_of_ne_zero h1
  have hden_pos : 0 < Real.cosh 1 ^ 2 - Real.cos 0 ^ 2 := by
    rw [Real.cos_zero]
    nlinarith
  have hnum_pos : 0 < bazaikinF (1 - 1) (1 + 1) 1 0 := by
    rw [bazaikinF_def]
    linarith
  intro h
  have h1' : bazaikinF (1 - 1) (1 + 1) 1 0 * (2 * (Real.cosh 1 ^ 2 - Real.cos 0 ^ 2)) =
      bazaikinF (1 - 1) (1 + 1) 1 0 * (2 ^ 2 * (Real.cosh 1 ^ 2 - Real.cos 0 ^ 2)) := by
    have hmul := (div_eq_div_iff (ne_of_gt (by positivity)) (ne_of_gt (by positivity))).mp h
    linarith
  nlinarith

/-! ### Weyl Static Solutions and Double Schwarzschild (Subsection 4.6) -/

/-- Static Weyl equivalence: for `ω = 0` and `f = e^(2U)`, the Lorentzian vacuum equations
reduce identically to cylindrical harmonicity `Δ U = 0`. -/
theorem static_weyl_iff_cylLaplacian (U : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    LorentzianVacuumEqs (fun q ↦ Real.exp (2 * U q)) (fun _ ↦ 0) p ↔
      cylLaplacian U p = 0 := by
  have hlog : (fun q ↦ Real.log (Real.exp (2 * U q))) = fun q ↦ 2 * U q := by
    ext q; exact Real.log_exp (2 * U q)
  have hR0 : partialR (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    ext q; simp [partialR_def]
  have hZ0 : partialZ (fun _ : ℝ × ℝ ↦ (0 : ℝ)) = fun _ ↦ 0 := by
    ext q; simp [partialZ_def]
  have hR2 : partialR (fun q ↦ 2 * U q) = fun q ↦ 2 * partialR U q := by
    ext q; rw [partialR_def, partialR_def, deriv_const_mul_field]
  have hZ2 : partialZ (fun q ↦ 2 * U q) = fun q ↦ 2 * partialZ U q := by
    ext q; rw [partialZ_def, partialZ_def, deriv_const_mul_field]
  have hlap2 : cylLaplacian (fun q ↦ 2 * U q) p = 2 * cylLaplacian U p := by
    rw [cylLaplacian_def, hR2, hZ2, partialR_def, partialZ_def, deriv_const_mul_field,
      deriv_const_mul_field, cylLaplacian_def, ← partialR_def, ← partialZ_def]
    ring
  rw [lorentzianVacuumEqs_iff, hlog, hlap2, hR0, hZ0]
  simp [partialR_def, partialZ_def]

/-- Weyl massive-rod potential `U_{[a₀, a₁]}(r, z) = (1/2) log((ρ₀ + ρ₁ - b)/(ρ₀ + ρ₁ + b))`. -/
def rodPotential (a₀ a₁ : ℝ) (p : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.log
    ((Real.sqrt (p.1 ^ 2 + (p.2 - a₀) ^ 2) + Real.sqrt (p.1 ^ 2 + (p.2 - a₁) ^ 2) - (a₁ - a₀)) /
      (Real.sqrt (p.1 ^ 2 + (p.2 - a₀) ^ 2) + Real.sqrt (p.1 ^ 2 + (p.2 - a₁) ^ 2) + (a₁ - a₀)))

theorem rodPotential_def (a₀ a₁ : ℝ) (p : ℝ × ℝ) :
    rodPotential a₀ a₁ p =
      (1 / 2 : ℝ) * Real.log
        ((Real.sqrt (p.1 ^ 2 + (p.2 - a₀) ^ 2) +
            Real.sqrt (p.1 ^ 2 + (p.2 - a₁) ^ 2) - (a₁ - a₀)) /
          (Real.sqrt (p.1 ^ 2 + (p.2 - a₀) ^ 2) +
            Real.sqrt (p.1 ^ 2 + (p.2 - a₁) ^ 2) + (a₁ - a₀))) := by rfl

/-- Double-Schwarzschild Weyl potential `U = U_{[a₀, a₁]} + U_{[a₂, a₃]}`. -/
def doubleSchwU (a₀ a₁ a₂ a₃ : ℝ) (p : ℝ × ℝ) : ℝ :=
  rodPotential a₀ a₁ p + rodPotential a₂ a₃ p

theorem doubleSchwU_def (a₀ a₁ a₂ a₃ : ℝ) (p : ℝ × ℝ) :
    doubleSchwU a₀ a₁ a₂ a₃ p = rodPotential a₀ a₁ p + rodPotential a₂ a₃ p := by rfl

private lemma z_add_sqrt_pos {r z : ℝ} (hr : 0 < r) : 0 < z + Real.sqrt (r ^ 2 + z ^ 2) := by
  have hlt : z ^ 2 < r ^ 2 + z ^ 2 := by nlinarith
  have hsq : |z| < Real.sqrt (r ^ 2 + z ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg z) hlt
  linarith [neg_abs_le z]

private lemma rodPotential_eq_half_log_sub (a₀ a₁ : ℝ) {p : ℝ × ℝ} (hr : 0 < p.1) :
    rodPotential a₀ a₁ p =
      (1 / 2 : ℝ) * Real.log ((p.2 - a₁) + Real.sqrt (p.1 ^ 2 + (p.2 - a₁) ^ 2)) -
        (1 / 2 : ℝ) * Real.log ((p.2 - a₀) + Real.sqrt (p.1 ^ 2 + (p.2 - a₀) ^ 2)) := by
  set r := p.1
  set z₀ := p.2 - a₀
  set z₁ := p.2 - a₁
  set ρ₀ := Real.sqrt (r ^ 2 + z₀ ^ 2)
  set ρ₁ := Real.sqrt (r ^ 2 + z₁ ^ 2)
  have hρ₀2 : ρ₀ ^ 2 = r ^ 2 + z₀ ^ 2 := Real.sq_sqrt (by positivity)
  have hρ₁2 : ρ₁ ^ 2 = r ^ 2 + z₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hpos0 : 0 < z₀ + ρ₀ := z_add_sqrt_pos hr
  have hpos1 : 0 < z₁ + ρ₁ := z_add_sqrt_pos hr
  have hρ₀_gt : |z₀| < ρ₀ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg z₀) (by nlinarith)
  have hρ₁_gt : |z₁| < ρ₁ := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg z₁) (by nlinarith)
  have hden_pos : 0 < ρ₀ + ρ₁ + (a₁ - a₀) := by
    have h1 : -z₀ < ρ₀ := by linarith [neg_abs_le z₀]
    have h2 : z₁ < ρ₁ := by linarith [le_abs_self z₁]
    linarith
  have hquot : (ρ₀ + ρ₁ - (a₁ - a₀)) / (ρ₀ + ρ₁ + (a₁ - a₀)) = (z₁ + ρ₁) / (z₀ + ρ₀) := by
    rw [div_eq_div_iff (ne_of_gt hden_pos) (ne_of_gt hpos0)]
    have hab : a₁ - a₀ = z₀ - z₁ := by dsimp [z₀, z₁]; ring
    rw [hab]
    nlinarith [hρ₀2, hρ₁2]
  rw [rodPotential_def, hquot, Real.log_div (ne_of_gt hpos1) (ne_of_gt hpos0)]
  ring

private lemma hasDerivAt_log_z_add_sqrt_r (a r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r' ↦ Real.log ((z - a) + Real.sqrt (r' ^ 2 + (z - a) ^ 2)))
      (r⁻¹ - (z - a) / (r * Real.sqrt (r ^ 2 + (z - a) ^ 2))) r := by
  have hpos : 0 < r ^ 2 + (z - a) ^ 2 := by positivity
  have hsq_pos : 0 < Real.sqrt (r ^ 2 + (z - a) ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt (r ^ 2 + (z - a) ^ 2) ≠ 0 := ne_of_gt hsq_pos
  have hsq2 : Real.sqrt (r ^ 2 + (z - a) ^ 2) ^ 2 = r ^ 2 + (z - a) ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  have harg : (z - a) + Real.sqrt (r ^ 2 + (z - a) ^ 2) ≠ 0 := ne_of_gt (z_add_sqrt_pos hr)
  have h1 : HasDerivAt (fun r' ↦ r' ^ 2 + (z - a) ^ 2) (2 * r) r := by
    simpa using HasDerivAt.add_const ((z - a) ^ 2) (hasDerivAt_pow 2 r)
  have h2 : HasDerivAt (fun r' ↦ Real.sqrt (r' ^ 2 + (z - a) ^ 2))
      (r / Real.sqrt (r ^ 2 + (z - a) ^ 2)) r := by
    have h := h1.sqrt (ne_of_gt hpos)
    convert h using 1; field_simp [hsq]
  have h3 := (HasDerivAt.const_add (z - a) h2).log harg
  convert h3 using 1
  field_simp [ne_of_gt hr, hsq, harg]
  nlinarith [hsq2]

private lemma hasDerivAt_log_z_add_sqrt_z (a r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun z' ↦ Real.log ((z' - a) + Real.sqrt (r ^ 2 + (z' - a) ^ 2)))
      (Real.sqrt (r ^ 2 + (z - a) ^ 2))⁻¹ z := by
  have hpos : 0 < r ^ 2 + (z - a) ^ 2 := by positivity
  have hsq : Real.sqrt (r ^ 2 + (z - a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have harg : (z - a) + Real.sqrt (r ^ 2 + (z - a) ^ 2) ≠ 0 := ne_of_gt (z_add_sqrt_pos hr)
  have hsub : HasDerivAt (fun z' : ℝ ↦ z' - a) 1 z := by
    simpa using HasDerivAt.sub_const a (hasDerivAt_id z)
  have h1 : HasDerivAt (fun z' ↦ r ^ 2 + (z' - a) ^ 2) (2 * (z - a)) z := by
    simpa [mul_one] using HasDerivAt.const_add (r ^ 2) (hsub.pow 2)
  have h2 : HasDerivAt (fun z' ↦ Real.sqrt (r ^ 2 + (z' - a) ^ 2))
      ((z - a) / Real.sqrt (r ^ 2 + (z - a) ^ 2)) z := by
    have h := h1.sqrt (ne_of_gt hpos)
    convert h using 1; field_simp [hsq]
  have h3 := (hsub.fun_add h2).log harg
  convert h3 using 1
  field_simp [hsq, harg]
  ring

private lemma hasDerivAt_log_z_add_sqrt_rr (a r z : ℝ) (hr : 0 < r) :
    HasDerivAt
      (fun r' ↦ partialR (fun q ↦ Real.log ((q.2 - a) + Real.sqrt (q.1 ^ 2 + (q.2 - a) ^ 2)))
        (r', z))
      (-(r ^ 2)⁻¹ + (z - a) / (r ^ 2 * Real.sqrt (r ^ 2 + (z - a) ^ 2)) +
        (z - a) / (Real.sqrt (r ^ 2 + (z - a) ^ 2)) ^ 3) r := by
  have hpos : 0 < r ^ 2 + (z - a) ^ 2 := by positivity
  have hsq : Real.sqrt (r ^ 2 + (z - a) ^ 2) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  have hsq2 : Real.sqrt (r ^ 2 + (z - a) ^ 2) ^ 2 = r ^ 2 + (z - a) ^ 2 :=
    Real.sq_sqrt (le_of_lt hpos)
  have hrne : r ≠ 0 := ne_of_gt hr
  have hev : (fun r' ↦ partialR
      (fun q ↦ Real.log ((q.2 - a) + Real.sqrt (q.1 ^ 2 + (q.2 - a) ^ 2))) (r', z)) =ᶠ[𝓝 r]
      (fun r' ↦ r'⁻¹ - (z - a) / (r' * Real.sqrt (r' ^ 2 + (z - a) ^ 2))) := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    rw [partialR_def, (hasDerivAt_log_z_add_sqrt_r a r' z hr').deriv]
  have h1 : HasDerivAt (fun r' ↦ r' ^ 2 + (z - a) ^ 2) (2 * r) r := by
    simpa using HasDerivAt.add_const ((z - a) ^ 2) (hasDerivAt_pow 2 r)
  have h2 : HasDerivAt (fun r' ↦ Real.sqrt (r' ^ 2 + (z - a) ^ 2))
      (r / Real.sqrt (r ^ 2 + (z - a) ^ 2)) r := by
    have h := h1.sqrt (ne_of_gt hpos)
    convert h using 1; field_simp [hsq]
  have hprod := (hasDerivAt_id r).mul h2
  have hdiv := (hasDerivAt_const r (z - a)).div hprod (mul_ne_zero hrne hsq)
  have hsub := (hasDerivAt_inv hrne).sub hdiv
  refine (hsub.congr_of_eventuallyEq hev).congr_deriv ?_
  simp only [Pi.mul_apply, id_eq]
  field_simp [hrne, hsq]
  nlinarith [hsq2]

private lemma hasDerivAt_log_z_add_sqrt_zz (a r z : ℝ) (hr : 0 < r) :
    HasDerivAt
      (fun z' ↦ partialZ (fun q ↦ Real.log ((q.2 - a) + Real.sqrt (q.1 ^ 2 + (q.2 - a) ^ 2)))
        (r, z'))
      (-((z - a) / (Real.sqrt (r ^ 2 + (z - a) ^ 2)) ^ 3)) z := by
  have hev : (fun z' ↦ partialZ
      (fun q ↦ Real.log ((q.2 - a) + Real.sqrt (q.1 ^ 2 + (q.2 - a) ^ 2))) (r, z')) =ᶠ[𝓝 z]
      (fun z' ↦ singleMonopole a (r, z')) := by
    filter_upwards with z'
    rw [partialZ_def, (hasDerivAt_log_z_add_sqrt_z a r z' hr).deriv, singleMonopole_def]
  exact (hasDerivAt_singleMonopole_z a r z hr).congr_of_eventuallyEq hev

private lemma hasDerivAt_rodPotential_r (a₀ a₁ r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r' ↦ rodPotential a₀ a₁ (r', z))
      ((1 / 2 : ℝ) * (r⁻¹ - (z - a₁) / (r * Real.sqrt (r ^ 2 + (z - a₁) ^ 2))) -
        (1 / 2 : ℝ) * (r⁻¹ - (z - a₀) / (r * Real.sqrt (r ^ 2 + (z - a₀) ^ 2)))) r := by
  have hev : (fun r' ↦ rodPotential a₀ a₁ (r', z)) =ᶠ[𝓝 r]
      (fun r' ↦ (1 / 2 : ℝ) * Real.log ((z - a₁) + Real.sqrt (r' ^ 2 + (z - a₁) ^ 2)) -
        (1 / 2 : ℝ) * Real.log ((z - a₀) + Real.sqrt (r' ^ 2 + (z - a₀) ^ 2))) := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    exact rodPotential_eq_half_log_sub a₀ a₁ hr'
  have hd1 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_log_z_add_sqrt_r a₁ r z hr)
  have hd0 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_log_z_add_sqrt_r a₀ r z hr)
  exact (hd1.sub hd0).congr_of_eventuallyEq hev

private lemma hasDerivAt_rodPotential_z (a₀ a₁ r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun z' ↦ rodPotential a₀ a₁ (r, z'))
      ((1 / 2 : ℝ) * (Real.sqrt (r ^ 2 + (z - a₁) ^ 2))⁻¹ -
        (1 / 2 : ℝ) * (Real.sqrt (r ^ 2 + (z - a₀) ^ 2))⁻¹) z := by
  have hev : (fun z' ↦ rodPotential a₀ a₁ (r, z')) =ᶠ[𝓝 z]
      (fun z' ↦ (1 / 2 : ℝ) * Real.log ((z' - a₁) + Real.sqrt (r ^ 2 + (z' - a₁) ^ 2)) -
        (1 / 2 : ℝ) * Real.log ((z' - a₀) + Real.sqrt (r ^ 2 + (z' - a₀) ^ 2))) := by
    filter_upwards with z'
    exact rodPotential_eq_half_log_sub a₀ a₁ hr
  have hd1 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_log_z_add_sqrt_z a₁ r z hr)
  have hd0 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_log_z_add_sqrt_z a₀ r z hr)
  exact (hd1.sub hd0).congr_of_eventuallyEq hev

private lemma hasDerivAt_rodPotential_rr (a₀ a₁ r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun r' ↦ partialR (rodPotential a₀ a₁) (r', z))
      ((1 / 2 : ℝ) * (-(r ^ 2)⁻¹ + (z - a₁) / (r ^ 2 * Real.sqrt (r ^ 2 + (z - a₁) ^ 2)) +
          (z - a₁) / (Real.sqrt (r ^ 2 + (z - a₁) ^ 2)) ^ 3) -
        (1 / 2 : ℝ) * (-(r ^ 2)⁻¹ + (z - a₀) / (r ^ 2 * Real.sqrt (r ^ 2 + (z - a₀) ^ 2)) +
          (z - a₀) / (Real.sqrt (r ^ 2 + (z - a₀) ^ 2)) ^ 3)) r := by
  have hev : (fun r' ↦ partialR (rodPotential a₀ a₁) (r', z)) =ᶠ[𝓝 r]
      (fun r' ↦ (1 / 2 : ℝ) *
          partialR (fun q ↦ Real.log ((q.2 - a₁) + Real.sqrt (q.1 ^ 2 + (q.2 - a₁) ^ 2)))
            (r', z) -
        (1 / 2 : ℝ) *
          partialR (fun q ↦ Real.log ((q.2 - a₀) + Real.sqrt (q.1 ^ 2 + (q.2 - a₀) ^ 2)))
            (r', z)) := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    rw [partialR_def, partialR_def, partialR_def,
      (hasDerivAt_rodPotential_r a₀ a₁ r' z hr').deriv,
      (hasDerivAt_log_z_add_sqrt_r a₁ r' z hr').deriv,
      (hasDerivAt_log_z_add_sqrt_r a₀ r' z hr').deriv]
  have hd1 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_log_z_add_sqrt_rr a₁ r z hr)
  have hd0 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_log_z_add_sqrt_rr a₀ r z hr)
  exact (hd1.sub hd0).congr_of_eventuallyEq hev

private lemma hasDerivAt_rodPotential_zz (a₀ a₁ r z : ℝ) (hr : 0 < r) :
    HasDerivAt (fun z' ↦ partialZ (rodPotential a₀ a₁) (r, z'))
      ((1 / 2 : ℝ) * (-((z - a₁) / (Real.sqrt (r ^ 2 + (z - a₁) ^ 2)) ^ 3)) -
        (1 / 2 : ℝ) * (-((z - a₀) / (Real.sqrt (r ^ 2 + (z - a₀) ^ 2)) ^ 3))) z := by
  have hev : (fun z' ↦ partialZ (rodPotential a₀ a₁) (r, z')) =ᶠ[𝓝 z]
      (fun z' ↦ (1 / 2 : ℝ) *
          partialZ (fun q ↦ Real.log ((q.2 - a₁) + Real.sqrt (q.1 ^ 2 + (q.2 - a₁) ^ 2)))
            (r, z') -
        (1 / 2 : ℝ) *
          partialZ (fun q ↦ Real.log ((q.2 - a₀) + Real.sqrt (q.1 ^ 2 + (q.2 - a₀) ^ 2)))
            (r, z')) := by
    filter_upwards with z'
    rw [partialZ_def, partialZ_def, partialZ_def,
      (hasDerivAt_rodPotential_z a₀ a₁ r z' hr).deriv,
      (hasDerivAt_log_z_add_sqrt_z a₁ r z' hr).deriv,
      (hasDerivAt_log_z_add_sqrt_z a₀ r z' hr).deriv]
  have hd1 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_log_z_add_sqrt_zz a₁ r z hr)
  have hd0 := HasDerivAt.const_mul (1 / 2 : ℝ) (hasDerivAt_log_z_add_sqrt_zz a₀ r z hr)
  exact (hd1.sub hd0).congr_of_eventuallyEq hev

/-- The Weyl massive-rod potential `rodPotential a₀ a₁` is cylindrically harmonic for `r > 0`. -/
theorem cylLaplacian_rodPotential (a₀ a₁ : ℝ) {p : ℝ × ℝ} (hr : 0 < p.1) :
    cylLaplacian (rodPotential a₀ a₁) p = 0 := by
  have hrne : p.1 ≠ 0 := ne_of_gt hr
  have hsq₀ : Real.sqrt (p.1 ^ 2 + (p.2 - a₀) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  have hsq₁ : Real.sqrt (p.1 ^ 2 + (p.2 - a₁) ^ 2) ≠ 0 :=
    ne_of_gt (Real.sqrt_pos.mpr (by positivity))
  rw [cylLaplacian_def, partialR_def, partialR_def, partialZ_def,
    (hasDerivAt_rodPotential_rr a₀ a₁ p.1 p.2 hr).deriv,
    (hasDerivAt_rodPotential_r a₀ a₁ p.1 p.2 hr).deriv,
    (hasDerivAt_rodPotential_zz a₀ a₁ p.1 p.2 hr).deriv]
  field_simp [hrne, hsq₀, hsq₁]
  ring

/-- The double-Schwarzschild Weyl potential `doubleSchwU` is cylindrically harmonic for `r > 0`. -/
theorem cylLaplacian_doubleSchwU (a₀ a₁ a₂ a₃ : ℝ) {p : ℝ × ℝ} (hr : 0 < p.1) :
    cylLaplacian (doubleSchwU a₀ a₁ a₂ a₃) p = 0 := by
  have hR_ev : (fun r' ↦ partialR (doubleSchwU a₀ a₁ a₂ a₃) (r', p.2)) =ᶠ[𝓝 p.1]
      (fun r' ↦ partialR (rodPotential a₀ a₁) (r', p.2) +
        partialR (rodPotential a₂ a₃) (r', p.2)) := by
    filter_upwards [Ioi_mem_nhds hr] with r' hr'
    rw [partialR_def, partialR_def, partialR_def]
    have hfn : (fun x ↦ doubleSchwU a₀ a₁ a₂ a₃ (x, p.2)) =
        fun x ↦ rodPotential a₀ a₁ (x, p.2) + rodPotential a₂ a₃ (x, p.2) := rfl
    rw [hfn, deriv_fun_add (hasDerivAt_rodPotential_r a₀ a₁ r' p.2 hr').differentiableAt
      (hasDerivAt_rodPotential_r a₂ a₃ r' p.2 hr').differentiableAt]
  have hZ_ev : (fun z' ↦ partialZ (doubleSchwU a₀ a₁ a₂ a₃) (p.1, z')) =ᶠ[𝓝 p.2]
      (fun z' ↦ partialZ (rodPotential a₀ a₁) (p.1, z') +
        partialZ (rodPotential a₂ a₃) (p.1, z')) := by
    filter_upwards with z'
    rw [partialZ_def, partialZ_def, partialZ_def]
    have hfn : (fun y ↦ doubleSchwU a₀ a₁ a₂ a₃ (p.1, y)) =
        fun y ↦ rodPotential a₀ a₁ (p.1, y) + rodPotential a₂ a₃ (p.1, y) := rfl
    rw [hfn, deriv_fun_add (hasDerivAt_rodPotential_z a₀ a₁ p.1 z' hr).differentiableAt
      (hasDerivAt_rodPotential_z a₂ a₃ p.1 z' hr).differentiableAt]
  have hRR : partialR (partialR (doubleSchwU a₀ a₁ a₂ a₃)) p =
      partialR (partialR (rodPotential a₀ a₁)) p + partialR (partialR (rodPotential a₂ a₃)) p := by
    rw [partialR_def, hR_ev.deriv_eq,
      deriv_fun_add (hasDerivAt_rodPotential_rr a₀ a₁ p.1 p.2 hr).differentiableAt
        (hasDerivAt_rodPotential_rr a₂ a₃ p.1 p.2 hr).differentiableAt,
      ← partialR_def, ← partialR_def]
  have hZZ : partialZ (partialZ (doubleSchwU a₀ a₁ a₂ a₃)) p =
      partialZ (partialZ (rodPotential a₀ a₁)) p + partialZ (partialZ (rodPotential a₂ a₃)) p := by
    rw [partialZ_def, hZ_ev.deriv_eq,
      deriv_fun_add (hasDerivAt_rodPotential_zz a₀ a₁ p.1 p.2 hr).differentiableAt
        (hasDerivAt_rodPotential_zz a₂ a₃ p.1 p.2 hr).differentiableAt,
      ← partialZ_def, ← partialZ_def]
  have hR : partialR (doubleSchwU a₀ a₁ a₂ a₃) p =
      partialR (rodPotential a₀ a₁) p + partialR (rodPotential a₂ a₃) p := hR_ev.self_of_nhds
  have h1 := cylLaplacian_rodPotential a₀ a₁ hr
  have h2 := cylLaplacian_rodPotential a₂ a₃ hr
  rw [cylLaplacian_def] at h1 h2 ⊢
  rw [hRR, hR, hZZ]
  linarith

/-- Top-rod patching matrix `P_+` (`z > a₃`) for double Schwarzschild. -/
def doubleSchwPPlus (a₀ a₁ a₂ a₃ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![((z - a₀) * (z - a₂)) / ((z - a₁) * (z - a₃)), 0;
    0, ((z - a₁) * (z - a₃)) / ((z - a₀) * (z - a₂))]

theorem doubleSchwPPlus_def (a₀ a₁ a₂ a₃ z : ℝ) :
    doubleSchwPPlus a₀ a₁ a₂ a₃ z =
      !![((z - a₀) * (z - a₂)) / ((z - a₁) * (z - a₃)), 0;
        0, ((z - a₁) * (z - a₃)) / ((z - a₀) * (z - a₂))] := by rfl

/-- Upper-horizon patching matrix `P_3` (`a₂ < z < a₃`) for double Schwarzschild. -/
def doubleSchwP3 (a₀ a₁ a₂ a₃ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(4 * (z - a₀) * (z - a₂) * (z - a₃)) / (z - a₁), 0;
    0, (z - a₁) / (4 * (z - a₀) * (z - a₂) * (z - a₃))]

theorem doubleSchwP3_def (a₀ a₁ a₂ a₃ z : ℝ) :
    doubleSchwP3 a₀ a₁ a₂ a₃ z =
      !![(4 * (z - a₀) * (z - a₂) * (z - a₃)) / (z - a₁), 0;
        0, (z - a₁) / (4 * (z - a₀) * (z - a₂) * (z - a₃))] := by rfl

/-- Middle-rod patching matrix `P_2` (`a₁ < z < a₂`) for double Schwarzschild. -/
def doubleSchwP2 (a₀ a₁ a₂ a₃ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![((z - a₀) * (z - a₃)) / ((z - a₁) * (z - a₂)), 0;
    0, ((z - a₁) * (z - a₂)) / ((z - a₀) * (z - a₃))]

theorem doubleSchwP2_def (a₀ a₁ a₂ a₃ z : ℝ) :
    doubleSchwP2 a₀ a₁ a₂ a₃ z =
      !![((z - a₀) * (z - a₃)) / ((z - a₁) * (z - a₂)), 0;
        0, ((z - a₁) * (z - a₂)) / ((z - a₀) * (z - a₃))] := by rfl

/-- Lower-horizon patching matrix `P_1` (`a₀ < z < a₁`) for double Schwarzschild. -/
def doubleSchwP1 (a₀ a₁ a₂ a₃ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(4 * (z - a₀) * (z - a₁) * (z - a₃)) / (z - a₂), 0;
    0, (z - a₂) / (4 * (z - a₀) * (z - a₁) * (z - a₃))]

theorem doubleSchwP1_def (a₀ a₁ a₂ a₃ z : ℝ) :
    doubleSchwP1 a₀ a₁ a₂ a₃ z =
      !![(4 * (z - a₀) * (z - a₁) * (z - a₃)) / (z - a₂), 0;
        0, (z - a₂) / (4 * (z - a₀) * (z - a₁) * (z - a₃))] := by rfl

/-- Bottom-rod patching matrix `P_-` (`z < a₀`) for double Schwarzschild. -/
def doubleSchwPMinus (a₀ a₁ a₂ a₃ z : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![((z - a₁) * (z - a₃)) / ((z - a₀) * (z - a₂)), 0;
    0, ((z - a₀) * (z - a₂)) / ((z - a₁) * (z - a₃))]

theorem doubleSchwPMinus_def (a₀ a₁ a₂ a₃ z : ℝ) :
    doubleSchwPMinus a₀ a₁ a₂ a₃ z =
      !![((z - a₁) * (z - a₃)) / ((z - a₀) * (z - a₂)), 0;
        0, ((z - a₀) * (z - a₂)) / ((z - a₁) * (z - a₃))] := by rfl

private lemma exp_two_rodPotential_gt {a₀ a₁ z : ℝ} (h01 : a₀ < a₁) (hz : a₁ < z) :
    Real.exp (2 * rodPotential a₀ a₁ (0, z)) = (z - a₁) / (z - a₀) := by
  have h1 : 0 < z - a₀ := by linarith
  have h2 : 0 < z - a₁ := by linarith
  rw [rodPotential_def, zero_pow two_ne_zero, zero_add, zero_add, Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs, abs_of_pos h1, abs_of_pos h2]
  have hquot : (z - a₀ + (z - a₁) - (a₁ - a₀)) / (z - a₀ + (z - a₁) + (a₁ - a₀)) =
      (z - a₁) / (z - a₀) := by
    field_simp [ne_of_gt h1]
    ring
  rw [hquot, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul,
    Real.exp_log (div_pos h2 h1)]

private lemma exp_two_rodPotential_lt {a₀ a₁ z : ℝ} (h01 : a₀ < a₁) (hz : z < a₀) :
    Real.exp (2 * rodPotential a₀ a₁ (0, z)) = (z - a₀) / (z - a₁) := by
  have h1 : z - a₀ < 0 := by linarith
  have h2 : z - a₁ < 0 := by linarith
  rw [rodPotential_def, zero_pow two_ne_zero, zero_add, zero_add, Real.sqrt_sq_eq_abs,
    Real.sqrt_sq_eq_abs, abs_of_neg h1, abs_of_neg h2]
  have hquot : (-(z - a₀) + -(z - a₁) - (a₁ - a₀)) / (-(z - a₀) + -(z - a₁) + (a₁ - a₀)) =
      (z - a₀) / (z - a₁) := by
    have hden1 : -(z - a₀) + -(z - a₁) + (a₁ - a₀) = 2 * (a₁ - z) := by ring
    rw [hden1]
    field_simp [ne_of_lt h2, show a₁ - z ≠ 0 by linarith]
    ring
  have hpos : 0 < (z - a₀) / (z - a₁) := div_pos_of_neg_of_neg h1 h2
  rw [hquot, ← mul_assoc, show (2 : ℝ) * (1 / 2) = 1 by norm_num, one_mul, Real.exp_log hpos]

/-- Axis evaluation of `f = e^(2U)` for double Schwarzschild yields `P_+`, `P_2`, and `P_-` on
the three non-horizon rods `z > a₃`, `a₁ < z < a₂`, and `z < a₀`. -/
theorem doubleSchw_axis_eval {a₀ a₁ a₂ a₃ : ℝ} (h01 : a₀ < a₁) (h12 : a₁ < a₂) (h23 : a₂ < a₃) :
    (∀ z, a₃ < z →
      lorentzianErnst (Real.exp (2 * doubleSchwU a₀ a₁ a₂ a₃ (0, z))) 0 =
        doubleSchwPPlus a₀ a₁ a₂ a₃ z) ∧
    (∀ z, a₁ < z → z < a₂ →
      lorentzianErnst (Real.exp (2 * doubleSchwU a₀ a₁ a₂ a₃ (0, z))) 0 =
        doubleSchwP2 a₀ a₁ a₂ a₃ z) ∧
    (∀ z, z < a₀ →
      lorentzianErnst (Real.exp (2 * doubleSchwU a₀ a₁ a₂ a₃ (0, z))) 0 =
        doubleSchwPMinus a₀ a₁ a₂ a₃ z) := by
  refine ⟨fun z hz ↦ ?_, fun z hz1 hz2 ↦ ?_, fun z hz ↦ ?_⟩
  · have hf : Real.exp (2 * doubleSchwU a₀ a₁ a₂ a₃ (0, z)) =
        ((z - a₁) * (z - a₃)) / ((z - a₀) * (z - a₂)) := by
      rw [doubleSchwU_def, mul_add, Real.exp_add, exp_two_rodPotential_gt h01 (by linarith),
        exp_two_rodPotential_gt h23 hz, div_mul_div_comm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubleSchwPPlus_def, hf]
    field_simp [show z - a₀ ≠ 0 by linarith, show z - a₁ ≠ 0 by linarith,
      show z - a₂ ≠ 0 by linarith, show z - a₃ ≠ 0 by linarith]
  · have hf : Real.exp (2 * doubleSchwU a₀ a₁ a₂ a₃ (0, z)) =
        ((z - a₁) * (z - a₂)) / ((z - a₀) * (z - a₃)) := by
      rw [doubleSchwU_def, mul_add, Real.exp_add, exp_two_rodPotential_gt h01 hz1,
        exp_two_rodPotential_lt h23 hz2, div_mul_div_comm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubleSchwP2_def, hf]
    field_simp [show z - a₀ ≠ 0 by linarith, show z - a₁ ≠ 0 by linarith,
      show z - a₂ ≠ 0 by linarith, show z - a₃ ≠ 0 by linarith]
  · have hf : Real.exp (2 * doubleSchwU a₀ a₁ a₂ a₃ (0, z)) =
        ((z - a₀) * (z - a₂)) / ((z - a₁) * (z - a₃)) := by
      rw [doubleSchwU_def, mul_add, Real.exp_add, exp_two_rodPotential_lt h01 hz,
        exp_two_rodPotential_lt h23 (by linarith), div_mul_div_comm]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [doubleSchwPMinus_def, hf]
    field_simp [show z - a₀ ≠ 0 by linarith, show z - a₁ ≠ 0 by linarith,
      show z - a₂ ≠ 0 by linarith, show z - a₃ ≠ 0 by linarith]

/-- Full 4-step node-passing consistency chain for the double-Schwarzschild patching matrices
across all four nodes `a₃, a₂, a₁, a₀`. -/
theorem doubleSchw_nodePassing_chain {a₀ a₁ a₂ a₃ z : ℝ}
    (h0 : z ≠ a₀) (h1 : z ≠ a₁) (h2 : z ≠ a₂) (h3 : z ≠ a₃) :
    passNode a₃ z (doubleSchwPPlus a₀ a₁ a₂ a₃ z) = doubleSchwP3 a₀ a₁ a₂ a₃ z ∧
      passNodeInv a₂ z (doubleSchwP3 a₀ a₁ a₂ a₃ z) = doubleSchwP2 a₀ a₁ a₂ a₃ z ∧
      passNode a₁ z (doubleSchwP2 a₀ a₁ a₂ a₃ z) = doubleSchwP1 a₀ a₁ a₂ a₃ z ∧
      passNodeInv a₀ z (doubleSchwP1 a₀ a₁ a₂ a₃ z) = doubleSchwPMinus a₀ a₁ a₂ a₃ z := by
  have hs0 : z - a₀ ≠ 0 := sub_ne_zero.mpr h0
  have hs1 : z - a₁ ≠ 0 := sub_ne_zero.mpr h1
  have hs2 : z - a₂ ≠ 0 := sub_ne_zero.mpr h2
  have hs3 : z - a₃ ≠ 0 := sub_ne_zero.mpr h3
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [passNode_def, doubleSchwPPlus_def, doubleSchwP3_def] <;>
      field_simp [hs0, hs1, hs2, hs3] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [passNodeInv_def, doubleSchwP3_def, doubleSchwP2_def] <;>
      field_simp [hs0, hs1, hs2, hs3] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [passNode_def, doubleSchwP2_def, doubleSchwP1_def] <;>
      field_simp [hs0, hs1, hs2, hs3] <;> ring
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [passNodeInv_def, doubleSchwP1_def, doubleSchwPMinus_def] <;>
      field_simp [hs0, hs1, hs2, hs3] <;> ring

end

end

end Papers.arxiv_2411_02096
