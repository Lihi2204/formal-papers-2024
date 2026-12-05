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

public import Papers.arxiv_2411_02096.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Yang's Equation, Ernst Potentials, and Conformal-Factor Equations (Section 2.1)

This module proves the Section 2.1 PDE equivalences of Paul Tod, *Rod Structures and Patching
Matrices: a review* (`arXiv:2411.02096`):

1. Integrability of the conformal-factor equations (9)–(10) from the vacuum equations (7)–(8),
   in both Lorentzian and Riemannian signatures;
2. Equivalence of the vacuum field equations (7)–(8) with Yang's matrix equation (11) for both
   Lorentzian and Riemannian Gram matrices `J`;
3. Bäcklund invariance of Yang's equation (11) for the Lorentzian and Riemannian Ernst potential
   matrices `J'` defined via a twist potential `ψ`;
4. The complex conformal-factor equation (12) for `Ω² = f⁻¹ exp(2 k)` in both signatures;
5. The repaired equation (14) for `k` in terms of `J'` (restoring the missing factor `r` on the
   right-hand side) together with a smooth vacuum counterexample (`erratum_eq12a_missing_r`)
   disproving the literal compiled equation (14).

All proofs use standard Lean axioms only.
-/

namespace Papers.arxiv_2411_02096

noncomputable section

public section

open Matrix
open scoped Topology

/-! ### Private Calculus Helpers on `ℝ × ℝ` -/

private theorem hasDerivAt_mk_left (z : ℝ) (r : ℝ) :
    HasDerivAt (fun r' : ℝ ↦ (r', z)) (1, (0 : ℝ)) r :=
  (hasDerivAt_id r).prodMk (hasDerivAt_const r z)

private theorem hasDerivAt_mk_right (r : ℝ) (z : ℝ) :
    HasDerivAt (fun z' : ℝ ↦ (r, z')) ((0 : ℝ), 1) z :=
  (hasDerivAt_const z r).prodMk (hasDerivAt_id z)

private theorem hasDerivAt_sliceR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun r' ↦ F (r', p.2)) (fderiv ℝ F p (1, 0)) p.1 := by
  have h1 : HasFDerivAt F (fderiv ℝ F p) p := hF.hasFDerivAt
  have h2 : HasDerivAt (fun r' : ℝ ↦ (r', p.2)) (1, (0 : ℝ)) p.1 := hasDerivAt_mk_left p.2 p.1
  simpa [Function.comp_def] using h1.comp_hasDerivAt p.1 h2

private theorem hasDerivAt_sliceZ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun z' ↦ F (p.1, z')) (fderiv ℝ F p (0, 1)) p.2 := by
  have h1 : HasFDerivAt F (fderiv ℝ F p) p := hF.hasFDerivAt
  have h2 : HasDerivAt (fun z' : ℝ ↦ (p.1, z')) ((0 : ℝ), 1) p.2 := hasDerivAt_mk_right p.1 p.2
  simpa [Function.comp_def] using h1.comp_hasDerivAt p.2 h2

private theorem partialR_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    partialR F p = fderiv ℝ F p (1, 0) := by
  rw [partialR_def]
  exact (hasDerivAt_sliceR hF).deriv

private theorem partialZ_eq_fderiv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    partialZ F p = fderiv ℝ F p (0, 1) := by
  rw [partialZ_def]
  exact (hasDerivAt_sliceZ hF).deriv

private theorem hasDerivAt_partialR_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun r' ↦ F (r', p.2)) (partialR F p) p.1 := by
  rw [partialR_eq_fderiv hF]
  exact hasDerivAt_sliceR hF

private theorem hasDerivAt_partialZ_slice {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    HasDerivAt (fun z' ↦ F (p.1, z')) (partialZ F p) p.2 := by
  rw [partialZ_eq_fderiv hF]
  exact hasDerivAt_sliceZ hF

private theorem partialR_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ × ℝ → E} {p : ℝ × ℝ} (h : F =ᶠ[𝓝 p] G) :
    partialR F p = partialR G p := by
  rw [partialR_def, partialR_def]
  have hcont : ContinuousAt (fun r' : ℝ ↦ (r', p.2)) p.1 :=
    (hasDerivAt_mk_left p.2 p.1).continuousAt
  exact (h.comp_tendsto hcont).deriv_eq

private theorem partialZ_eventuallyEq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : ℝ × ℝ → E} {p : ℝ × ℝ} (h : F =ᶠ[𝓝 p] G) :
    partialZ F p = partialZ G p := by
  rw [partialZ_def, partialZ_def]
  have hcont : ContinuousAt (fun z' : ℝ ↦ (p.1, z')) p.2 :=
    (hasDerivAt_mk_right p.1 p.2).continuousAt
  exact (h.comp_tendsto hcont).deriv_eq

private theorem eventually_differentiableAt_of_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q := by
  have h1 : ContDiffAt ℝ 1 F p := hF.of_le (by norm_num)
  exact (h1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)

private theorem contDiffAt_partialR {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} {n : ℕ} (hF : ContDiffAt ℝ (n + 1 : ℕ) F p) :
    ContDiffAt ℝ n (partialR F) p := by
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q := by
    have h1 : ContDiffAt ℝ 1 F p := hF.of_le (by norm_cast; omega)
    exact (h1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have heq : partialR F =ᶠ[𝓝 p] fun q ↦ fderiv ℝ F q (1, 0) :=
    hdiff.mono fun q hq ↦ partialR_eq_fderiv hq
  have hfderiv : ContDiffAt ℝ n (fun q ↦ fderiv ℝ F q) p :=
    hF.fderiv_right (by norm_cast)
  exact (hfderiv.clm_apply contDiffAt_const).congr_of_eventuallyEq heq

private theorem contDiffAt_partialZ {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} {n : ℕ} (hF : ContDiffAt ℝ (n + 1 : ℕ) F p) :
    ContDiffAt ℝ n (partialZ F) p := by
  have hdiff : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ F q := by
    have h1 : ContDiffAt ℝ 1 F p := hF.of_le (by norm_cast; omega)
    exact (h1.eventually (by simp)).mono fun q hq ↦ hq.differentiableAt (by simp)
  have heq : partialZ F =ᶠ[𝓝 p] fun q ↦ fderiv ℝ F q (0, 1) :=
    hdiff.mono fun q hq ↦ partialZ_eq_fderiv hq
  have hfderiv : ContDiffAt ℝ n (fun q ↦ fderiv ℝ F q) p :=
    hF.fderiv_right (by norm_cast)
  exact (hfderiv.clm_apply contDiffAt_const).congr_of_eventuallyEq heq

private theorem partialZ_partialR_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ × ℝ → E} {p : ℝ × ℝ} (hF : ContDiffAt ℝ 2 F p) :
    partialZ (partialR F) p = partialR (partialZ F) p := by
  have hdiff := eventually_differentiableAt_of_contDiffAt hF
  have hR_eq : partialR F =ᶠ[𝓝 p] fun q ↦ fderiv ℝ F q (1, 0) :=
    hdiff.mono fun q hq ↦ partialR_eq_fderiv hq
  have hZ_eq : partialZ F =ᶠ[𝓝 p] fun q ↦ fderiv ℝ F q (0, 1) :=
    hdiff.mono fun q hq ↦ partialZ_eq_fderiv hq
  have hfderiv_diff : DifferentiableAt ℝ (fun q ↦ fderiv ℝ F q) p :=
    (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : partialZ (partialR F) p = fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0) := by
    rw [partialZ_eventuallyEq hR_eq, partialZ_def]
    have hclm : HasDerivAt (fun z' ↦ fderiv ℝ F (p.1, z') (1, 0))
        (fderiv ℝ (fderiv ℝ F) p (0, 1) (1, 0)) p.2 := by
      have hs := hasDerivAt_sliceZ hfderiv_diff
      simpa using hs.clm_apply (hasDerivAt_const p.2 ((1 : ℝ), (0 : ℝ)))
    exact hclm.deriv
  have h2 : partialR (partialZ F) p = fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1) := by
    rw [partialR_eventuallyEq hZ_eq, partialR_def]
    have hclm : HasDerivAt (fun r' ↦ fderiv ℝ F (r', p.2) (0, 1))
        (fderiv ℝ (fderiv ℝ F) p (1, 0) (0, 1)) p.1 := by
      have hs := hasDerivAt_sliceR hfderiv_diff
      simpa using hs.clm_apply (hasDerivAt_const p.1 ((0 : ℝ), (1 : ℝ)))
    exact hclm.deriv
  rw [h1, h2]
  exact hF.isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

private theorem cylLaplacian_log {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hfp : f p ≠ 0) :
    cylLaplacian (fun q ↦ Real.log (f q)) p =
      (partialR (partialR f) p + p.1⁻¹ * partialR f p + partialZ (partialZ f) p) / f p -
        (partialR f p ^ 2 + partialZ f p ^ 2) / f p ^ 2 := by
  have hne : ∀ᶠ q in 𝓝 p, f q ≠ 0 := hf.continuousAt.eventually_ne hfp
  have hdiff := eventually_differentiableAt_of_contDiffAt hf
  have hlogR : partialR (fun q ↦ Real.log (f q)) =ᶠ[𝓝 p] fun q ↦ partialR f q / f q := by
    filter_upwards [hne, hdiff] with q hq hd
    rw [partialR_def]
    exact ((hasDerivAt_partialR_slice hd).log hq).deriv
  have hlogZ : partialZ (fun q ↦ Real.log (f q)) =ᶠ[𝓝 p] fun q ↦ partialZ f q / f q := by
    filter_upwards [hne, hdiff] with q hq hd
    rw [partialZ_def]
    exact ((hasDerivAt_partialZ_slice hd).log hq).deriv
  have hf_diff : DifferentiableAt ℝ f p := hf.differentiableAt (by simp)
  have hfR_diff : DifferentiableAt ℝ (partialR f) p :=
    (contDiffAt_partialR (n := 1) hf).differentiableAt (by simp)
  have hfZ_diff : DifferentiableAt ℝ (partialZ f) p :=
    (contDiffAt_partialZ (n := 1) hf).differentiableAt (by simp)
  have hRR : partialR (partialR (fun q ↦ Real.log (f q))) p =
      (partialR (partialR f) p * f p - partialR f p * partialR f p) / f p ^ 2 := by
    rw [partialR_eventuallyEq hlogR, partialR_def]
    exact ((hasDerivAt_partialR_slice hfR_diff).div (hasDerivAt_partialR_slice hf_diff) hfp).deriv
  have hZZ : partialZ (partialZ (fun q ↦ Real.log (f q))) p =
      (partialZ (partialZ f) p * f p - partialZ f p * partialZ f p) / f p ^ 2 := by
    rw [partialZ_eventuallyEq hlogZ, partialZ_def]
    exact ((hasDerivAt_partialZ_slice hfZ_diff).div (hasDerivAt_partialZ_slice hf_diff) hfp).deriv
  rw [cylLaplacian_def, hRR, hZZ, hlogR.self_of_nhds]
  field_simp [hfp]
  ring

private theorem eq8_expand {f ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p) (hr : p.1 ≠ 0) :
    partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
        partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p =
      (2 * f p * (partialR f p * partialR ω p + partialZ f p * partialZ ω p) +
        f p ^ 2 * (partialR (partialR ω) p - p.1⁻¹ * partialR ω p +
          partialZ (partialZ ω) p)) / p.1 := by
  have hf_d := hf.differentiableAt (by simp)
  have hωR_d := (contDiffAt_partialR (n := 1) hω).differentiableAt (by simp)
  have hωZ_d := (contDiffAt_partialZ (n := 1) hω).differentiableAt (by simp)
  have hR : partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p =
      ((2 * f p ^ (2 - 1) * partialR f p * partialR ω p +
        f p ^ 2 * partialR (partialR ω) p) * p.1 -
        f p ^ 2 * partialR ω p * 1) / p.1 ^ 2 := by
    rw [partialR_def]
    have h1 := ((hasDerivAt_partialR_slice hf_d).pow 2).mul (hasDerivAt_partialR_slice hωR_d)
    exact (h1.div (hasDerivAt_id p.1) hr).deriv
  have hZ : partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p =
      ((2 * f p ^ (2 - 1) * partialZ f p * partialZ ω p +
        f p ^ 2 * partialZ (partialZ ω) p) * p.1 -
        f p ^ 2 * partialZ ω p * 0) / p.1 ^ 2 := by
    rw [partialZ_def]
    have h1 := ((hasDerivAt_partialZ_slice hf_d).pow 2).mul (hasDerivAt_partialZ_slice hωZ_d)
    exact (h1.div (hasDerivAt_const p.2 p.1) hr).deriv
  rw [hR, hZ]
  field_simp [hr]
  ring

/-! ### Part 1: Integrability of Conformal-Factor Equations (9)–(10) -/

/-- Right-hand side of equation (9) for `k_r` in Lorentzian signature. -/
def lorentzianConformalRHS_r (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) -
    f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2)

theorem lorentzianConformalRHS_r_def (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lorentzianConformalRHS_r f ω p =
      p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) -
        f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2) := by rfl

/-- Right-hand side of equation (10) for `k_z` in Lorentzian signature. -/
def lorentzianConformalRHS_z (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) -
    f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p)

theorem lorentzianConformalRHS_z_def (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    lorentzianConformalRHS_z f ω p =
      p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) -
        f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p) := by rfl

/-- Right-hand side of equation (9) for `k_r` in Riemannian signature. -/
def riemannianConformalRHS_r (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) +
    f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2)

theorem riemannianConformalRHS_r_def (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannianConformalRHS_r f ω p =
      p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) +
        f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2) := by rfl

/-- Right-hand side of equation (10) for `k_z` in Riemannian signature. -/
def riemannianConformalRHS_z (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) +
    f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p)

theorem riemannianConformalRHS_z_def (f ω : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    riemannianConformalRHS_z f ω p =
      p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) +
        f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p) := by rfl

private theorem conformal_integrability_signed (σ : ℝ) {f ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p) (hr : p.1 ≠ 0) (hfp : f p ≠ 0)
    (h7 : cylLaplacian (fun q ↦ Real.log (f q)) p =
      σ * (f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2))
    (h8 : partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
      partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p = 0) :
    partialZ (fun q ↦ q.1 / (4 * f q ^ 2) * (partialR f q ^ 2 - partialZ f q ^ 2) +
        σ * (f q ^ 2 / (4 * q.1) * (partialR ω q ^ 2 - partialZ ω q ^ 2))) p =
      partialR (fun q ↦ q.1 / (2 * f q ^ 2) * (partialR f q * partialZ f q) +
        σ * (f q ^ 2 / (2 * q.1) * (partialR ω q * partialZ ω q))) p := by
  have hf_d := hf.differentiableAt (by simp)
  have hfR_d := (contDiffAt_partialR (n := 1) hf).differentiableAt (by simp)
  have hfZ_d := (contDiffAt_partialZ (n := 1) hf).differentiableAt (by simp)
  have hωR_d := (contDiffAt_partialR (n := 1) hω).differentiableAt (by simp)
  have hωZ_d := (contDiffAt_partialZ (n := 1) hω).differentiableAt (by simp)
  have hfsym := partialZ_partialR_eq hf
  have hωsym := partialZ_partialR_eq hω
  have h4f : 4 * f p ^ 2 ≠ 0 := by positivity
  have h2f : 2 * f p ^ 2 ≠ 0 := by positivity
  have h4r : 4 * p.1 ≠ 0 := mul_ne_zero (by norm_num) hr
  have h2r : 2 * p.1 ≠ 0 := mul_ne_zero (by norm_num) hr
  have hZ : partialZ (fun q ↦ q.1 / (4 * f q ^ 2) * (partialR f q ^ 2 - partialZ f q ^ 2) +
        σ * (f q ^ 2 / (4 * q.1) * (partialR ω q ^ 2 - partialZ ω q ^ 2))) p =
      (((0 * (4 * f p ^ 2) - p.1 * (4 * (2 * f p ^ (2 - 1) * partialZ f p))) / (4 * f p ^ 2) ^ 2) *
          (partialR f p ^ 2 - partialZ f p ^ 2) +
        p.1 / (4 * f p ^ 2) *
          (2 * partialR f p ^ (2 - 1) * partialZ (partialR f) p -
            2 * partialZ f p ^ (2 - 1) * partialZ (partialZ f) p)) +
      σ * ((((2 * f p ^ (2 - 1) * partialZ f p) * (4 * p.1) - f p ^ 2 * 0) / (4 * p.1) ^ 2) *
          (partialR ω p ^ 2 - partialZ ω p ^ 2) +
        f p ^ 2 / (4 * p.1) *
          (2 * partialR ω p ^ (2 - 1) * partialZ (partialR ω) p -
            2 * partialZ ω p ^ (2 - 1) * partialZ (partialZ ω) p)) := by
    rw [partialZ_def]
    have ha := ((hasDerivAt_const p.2 p.1).div
      (((hasDerivAt_partialZ_slice hf_d).pow 2).const_mul 4) h4f).mul
      (((hasDerivAt_partialZ_slice hfR_d).pow 2).sub ((hasDerivAt_partialZ_slice hfZ_d).pow 2))
    have hb := ((((hasDerivAt_partialZ_slice hf_d).pow 2).div
      (hasDerivAt_const p.2 (4 * p.1)) h4r).mul
      (((hasDerivAt_partialZ_slice hωR_d).pow 2).sub
        ((hasDerivAt_partialZ_slice hωZ_d).pow 2))).const_mul σ
    exact (ha.add hb).deriv
  have hR : partialR (fun q ↦ q.1 / (2 * f q ^ 2) * (partialR f q * partialZ f q) +
        σ * (f q ^ 2 / (2 * q.1) * (partialR ω q * partialZ ω q))) p =
      (((1 * (2 * f p ^ 2) - p.1 * (2 * (2 * f p ^ (2 - 1) * partialR f p))) / (2 * f p ^ 2) ^ 2) *
          (partialR f p * partialZ f p) +
        p.1 / (2 * f p ^ 2) *
          (partialR (partialR f) p * partialZ f p + partialR f p * partialR (partialZ f) p)) +
      σ * ((((2 * f p ^ (2 - 1) * partialR f p) * (2 * p.1) - f p ^ 2 * (2 * 1)) / (2 * p.1) ^ 2) *
          (partialR ω p * partialZ ω p) +
        f p ^ 2 / (2 * p.1) *
          (partialR (partialR ω) p * partialZ ω p + partialR ω p * partialR (partialZ ω) p)) := by
    rw [partialR_def]
    have ha := ((hasDerivAt_id p.1).div
      (((hasDerivAt_partialR_slice hf_d).pow 2).const_mul 2) h2f).mul
      ((hasDerivAt_partialR_slice hfR_d).mul (hasDerivAt_partialR_slice hfZ_d))
    have hb := ((((hasDerivAt_partialR_slice hf_d).pow 2).div
      ((hasDerivAt_id p.1).const_mul 2) h2r).mul
      ((hasDerivAt_partialR_slice hωR_d).mul (hasDerivAt_partialR_slice hωZ_d))).const_mul σ
    exact (ha.add hb).deriv
  rw [cylLaplacian_log hf hfp] at h7
  rw [eq8_expand hf hω hr] at h8
  have h7' : (partialR (partialR f) p * p.1 + partialR f p + partialZ (partialZ f) p * p.1) *
        f p * p.1 - (partialR f p ^ 2 + partialZ f p ^ 2) * p.1 ^ 2 =
      σ * f p ^ 4 * (partialR ω p ^ 2 + partialZ ω p ^ 2) := by
    have := congr_arg (fun x ↦ x * (f p ^ 2 * p.1 ^ 2)) h7
    field_simp [hfp, hr] at this
    linarith
  have h8' : 2 * f p * (partialR f p * partialR ω p + partialZ f p * partialZ ω p) * p.1 +
      f p ^ 2 * (partialR (partialR ω) p * p.1 - partialR ω p +
        partialZ (partialZ ω) p * p.1) = 0 := by
    have := congr_arg (fun x ↦ x * p.1 ^ 2) h8
    field_simp [hr] at this
    linarith
  rw [hZ, hR, hfsym, hωsym]
  apply sub_eq_zero.mp
  field_simp [hfp, hr]
  linear_combination
    -16 * p.1 * f p * partialZ f p * h7' - 16 * σ * f p ^ 4 * partialZ ω p * h8'

/-- Integrability of the Lorentzian conformal-factor equations (9)–(10) follows from the vacuum
equations (7)–(8) (Section 2.1). -/
theorem lorentzianConformal_integrability {f ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p) (hr : p.1 ≠ 0) (hfp : f p ≠ 0)
    (hvac : LorentzianVacuumEqs f ω p) :
    partialZ (lorentzianConformalRHS_r f ω) p = partialR (lorentzianConformalRHS_z f ω) p := by
  rw [lorentzianVacuumEqs_iff] at hvac
  have h := conformal_integrability_signed (-1) hf hω hr hfp (by simpa using hvac.1) hvac.2
  have hr_eq : lorentzianConformalRHS_r f ω = fun q ↦
      q.1 / (4 * f q ^ 2) * (partialR f q ^ 2 - partialZ f q ^ 2) +
        (-1 : ℝ) * (f q ^ 2 / (4 * q.1) * (partialR ω q ^ 2 - partialZ ω q ^ 2)) :=
    funext fun q ↦ by rw [lorentzianConformalRHS_r_def]; ring
  have hz_eq : lorentzianConformalRHS_z f ω = fun q ↦
      q.1 / (2 * f q ^ 2) * (partialR f q * partialZ f q) +
        (-1 : ℝ) * (f q ^ 2 / (2 * q.1) * (partialR ω q * partialZ ω q)) :=
    funext fun q ↦ by rw [lorentzianConformalRHS_z_def]; ring
  rw [hr_eq, hz_eq]
  exact h

/-- Integrability of the Riemannian conformal-factor equations follows from the Riemannian vacuum
equations (Section 2.1). -/
theorem riemannianConformal_integrability {f ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p) (hr : p.1 ≠ 0) (hfp : f p ≠ 0)
    (hvac : RiemannianVacuumEqs f ω p) :
    partialZ (riemannianConformalRHS_r f ω) p = partialR (riemannianConformalRHS_z f ω) p := by
  rw [riemannianVacuumEqs_iff] at hvac
  have h := conformal_integrability_signed 1 hf hω hr hfp (by simpa using hvac.1) hvac.2
  have hr_eq : riemannianConformalRHS_r f ω = fun q ↦
      q.1 / (4 * f q ^ 2) * (partialR f q ^ 2 - partialZ f q ^ 2) +
        (1 : ℝ) * (f q ^ 2 / (4 * q.1) * (partialR ω q ^ 2 - partialZ ω q ^ 2)) :=
    funext fun q ↦ by rw [riemannianConformalRHS_r_def]; ring
  have hz_eq : riemannianConformalRHS_z f ω = fun q ↦
      q.1 / (2 * f q ^ 2) * (partialR f q * partialZ f q) +
        (1 : ℝ) * (f q ^ 2 / (2 * q.1) * (partialR ω q * partialZ ω q)) :=
    funext fun q ↦ by rw [riemannianConformalRHS_z_def]; ring
  rw [hr_eq, hz_eq]
  exact h

/-! ### Part 2: Equivalence of (7)–(8) with Yang's Equation (11) -/

private def signedGram (σ f ω r : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f, -ω * f; -ω * f, ω ^ 2 * f + σ * (r ^ 2 / f)]

private theorem signedGram_neg_one (f ω r : ℝ) :
    signedGram (-1) f ω r = lorentzianGram f ω r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signedGram, sub_eq_add_neg]

private theorem signedGram_one (f ω r : ℝ) :
    signedGram 1 f ω r = riemannianGram f ω r := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signedGram]

private theorem det_signedGram (σ : ℝ) {f : ℝ} (hf : f ≠ 0) (ω r : ℝ) :
    (signedGram σ f ω r).det = σ * r ^ 2 := by
  rw [signedGram, Matrix.det_fin_two_of]
  field_simp [hf]
  ring

private theorem inv_fin_two_mul_of {A B : Matrix (Fin 2) (Fin 2) ℝ} {d b00 b01 b10 b11 : ℝ}
    (hd : A.det = d)
    (h00 : B 0 0 = b00) (h01 : B 0 1 = b01) (h10 : B 1 0 = b10) (h11 : B 1 1 = b11) :
    A⁻¹ * B = !![d⁻¹ * (A 1 1 * b00 - A 0 1 * b10), d⁻¹ * (A 1 1 * b01 - A 0 1 * b11);
                 d⁻¹ * (-A 1 0 * b00 + A 0 0 * b10), d⁻¹ * (-A 1 0 * b01 + A 0 0 * b11)] := by
  rw [inv_fin_two, hd]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · dsimp only [Fin.zero_eta, Fin.mk_one]
      simp only [Matrix.smul_apply, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        smul_eq_mul, h00, h01, h10, h11]
      ring

private theorem signedGram_inv_mul_partialR (σ : ℝ) (hσ : σ ^ 2 = 1) {f ω : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) (hω : DifferentiableAt ℝ ω q)
    (hr : q.1 ≠ 0) (hfq : f q ≠ 0) :
    let J := fun p ↦ signedGram σ (f p) (ω p) p.1
    q.1 • ((J q)⁻¹ * partialRMat J q) =
      !![q.1 * partialR f q / f q - σ * ω q * (f q ^ 2 * partialR ω q / q.1),
         2 * ω q + σ * ω q ^ 2 * (f q ^ 2 * partialR ω q / q.1) - q.1 * partialR ω q -
           2 * ω q * (q.1 * partialR f q / f q);
         -(σ * (f q ^ 2 * partialR ω q / q.1)),
         2 - q.1 * partialR f q / f q + σ * ω q * (f q ^ 2 * partialR ω q / q.1)] := by
  intro J
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have h00 : partialRMat J q 0 0 = partialR f q := by rw [partialRMat_apply]; rfl
  have h01 : partialRMat J q 0 1 = -(partialR ω q * f q + ω q * partialR f q) := by
    rw [partialRMat_apply, partialR_def]
    have hd := ((hasDerivAt_partialR_slice hω).neg).mul (hasDerivAt_partialR_slice hf)
    exact hd.deriv.trans (by simp only [Pi.neg_apply]; ring)
  have h10 : partialRMat J q 1 0 = -(partialR ω q * f q + ω q * partialR f q) := by
    rw [partialRMat_apply]; exact (partialRMat_apply J q 0 1).symm.trans h01
  have h11 : partialRMat J q 1 1 =
      2 * ω q * partialR ω q * f q + ω q ^ 2 * partialR f q +
        σ * ((2 * q.1 * f q - q.1 ^ 2 * partialR f q) / f q ^ 2) := by
    rw [partialRMat_apply, partialR_def]
    have hd1 := ((hasDerivAt_partialR_slice hω).pow 2).mul (hasDerivAt_partialR_slice hf)
    have hd2 := (((hasDerivAt_id q.1).pow 2).div (hasDerivAt_partialR_slice hf) hfq).const_mul σ
    exact (hd1.add hd2).deriv.trans
      (by simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_one, id_eq]; ring)
  rw [inv_fin_two_mul_of (det_signedGram σ hfq (ω q) q.1) h00 h01 h10 h11]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · dsimp only [Fin.zero_eta, Fin.mk_one]
      simp only [signedGram, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
      field_simp [hσ0, hr, hfq]
      rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring

private theorem signedGram_inv_mul_partialZ (σ : ℝ) (hσ : σ ^ 2 = 1) {f ω : ℝ × ℝ → ℝ}
    {q : ℝ × ℝ} (hf : DifferentiableAt ℝ f q) (hω : DifferentiableAt ℝ ω q)
    (hr : q.1 ≠ 0) (hfq : f q ≠ 0) :
    let J := fun p ↦ signedGram σ (f p) (ω p) p.1
    (J q)⁻¹ * partialZMat J q =
      !![partialZ f q / f q - σ * ω q * (f q ^ 2 * partialZ ω q / q.1 ^ 2),
         σ * ω q ^ 2 * (f q ^ 2 * partialZ ω q / q.1 ^ 2) - partialZ ω q -
           2 * ω q * (partialZ f q / f q);
         -(σ * (f q ^ 2 * partialZ ω q / q.1 ^ 2)),
         -(partialZ f q / f q) + σ * ω q * (f q ^ 2 * partialZ ω q / q.1 ^ 2)] := by
  intro J
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have h00 : partialZMat J q 0 0 = partialZ f q := by rw [partialZMat_apply]; rfl
  have h01 : partialZMat J q 0 1 = -(partialZ ω q * f q + ω q * partialZ f q) := by
    rw [partialZMat_apply, partialZ_def]
    have hd := ((hasDerivAt_partialZ_slice hω).neg).mul (hasDerivAt_partialZ_slice hf)
    exact hd.deriv.trans (by simp only [Pi.neg_apply]; ring)
  have h10 : partialZMat J q 1 0 = -(partialZ ω q * f q + ω q * partialZ f q) := by
    rw [partialZMat_apply]; exact (partialZMat_apply J q 0 1).symm.trans h01
  have h11 : partialZMat J q 1 1 =
      2 * ω q * partialZ ω q * f q + ω q ^ 2 * partialZ f q +
        σ * (-(q.1 ^ 2 * partialZ f q) / f q ^ 2) := by
    rw [partialZMat_apply, partialZ_def]
    have hd1 := ((hasDerivAt_partialZ_slice hω).pow 2).mul (hasDerivAt_partialZ_slice hf)
    have hd2 := ((hasDerivAt_const q.2 (q.1 ^ 2)).div
      (hasDerivAt_partialZ_slice hf) hfq).const_mul σ
    exact (hd1.add hd2).deriv.trans
      (by simp only [Pi.pow_apply, Nat.add_one_sub_one, pow_one, zero_mul, zero_sub]; ring)
  rw [inv_fin_two_mul_of (det_signedGram σ hfq (ω q) q.1) h00 h01 h10 h11]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · dsimp only [Fin.zero_eta, Fin.mk_one]
      simp only [signedGram, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hσ0, hr, hfq]
      rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring

private theorem yangOp_signedGram_entries (σ : ℝ) (hσ : σ ^ 2 = 1) {f ω : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p)
    (hr : p.1 ≠ 0) (hfp : f p ≠ 0) :
    let J := fun q ↦ signedGram σ (f q) (ω q) q.1
    let E7 := cylLaplacian (fun q ↦ Real.log (f q)) p -
      σ * (f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2)
    let E8 := partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
      partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p
    yangOp J p =
      !![E7 - σ * ω p * p.1⁻¹ * E8,
         -2 * ω p * E7 + (σ * ω p ^ 2 * p.1⁻¹ - p.1 / f p ^ 2) * E8;
         -(σ * p.1⁻¹ * E8),
         -E7 + σ * ω p * p.1⁻¹ * E8] := by
  intro J E7 E8
  have hnbhd : ∀ᶠ q in 𝓝 p,
      DifferentiableAt ℝ f q ∧ DifferentiableAt ℝ ω q ∧ q.1 ≠ 0 ∧ f q ≠ 0 := by
    have h1 := eventually_differentiableAt_of_contDiffAt hf
    have h2 := eventually_differentiableAt_of_contDiffAt hω
    have h3 : ∀ᶠ q in 𝓝 p, q.1 ≠ 0 := continuousAt_fst.eventually_ne hr
    have h4 : ∀ᶠ q in 𝓝 p, f q ≠ 0 := hf.continuousAt.eventually_ne hfp
    filter_upwards [h1, h2, h3, h4] with q h1 h2 h3 h4 using ⟨h1, h2, h3, h4⟩
  have hRmat : (fun q ↦ q.1 • ((J q)⁻¹ * partialRMat J q)) =ᶠ[𝓝 p] fun q ↦
      !![q.1 * partialR f q / f q - σ * ω q * (f q ^ 2 * partialR ω q / q.1),
         2 * ω q + σ * ω q ^ 2 * (f q ^ 2 * partialR ω q / q.1) - q.1 * partialR ω q -
           2 * ω q * (q.1 * partialR f q / f q);
         -(σ * (f q ^ 2 * partialR ω q / q.1)),
         2 - q.1 * partialR f q / f q + σ * ω q * (f q ^ 2 * partialR ω q / q.1)] :=
    hnbhd.mono fun q ⟨hqf, hqω, hqr, hqfp⟩ ↦ signedGram_inv_mul_partialR σ hσ hqf hqω hqr hqfp
  have hZmat : (fun q ↦ (J q)⁻¹ * partialZMat J q) =ᶠ[𝓝 p] fun q ↦
      !![partialZ f q / f q - σ * ω q * (f q ^ 2 * partialZ ω q / q.1 ^ 2),
         σ * ω q ^ 2 * (f q ^ 2 * partialZ ω q / q.1 ^ 2) - partialZ ω q -
           2 * ω q * (partialZ f q / f q);
         -(σ * (f q ^ 2 * partialZ ω q / q.1 ^ 2)),
         -(partialZ f q / f q) + σ * ω q * (f q ^ 2 * partialZ ω q / q.1 ^ 2)] :=
    hnbhd.mono fun q ⟨hqf, hqω, hqr, hqfp⟩ ↦ signedGram_inv_mul_partialZ σ hσ hqf hqω hqr hqfp
  have hf_d := hf.differentiableAt (by simp)
  have hω_d := hω.differentiableAt (by simp)
  have hfR_d := (contDiffAt_partialR (n := 1) hf).differentiableAt (by simp)
  have hfZ_d := (contDiffAt_partialZ (n := 1) hf).differentiableAt (by simp)
  have hωR_d := (contDiffAt_partialR (n := 1) hω).differentiableAt (by simp)
  have hωZ_d := (contDiffAt_partialZ (n := 1) hω).differentiableAt (by simp)
  have hE7 : E7 = (partialR (partialR f) p + p.1⁻¹ * partialR f p + partialZ (partialZ f) p) / f p -
      (partialR f p ^ 2 + partialZ f p ^ 2) / f p ^ 2 -
      σ * (f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2) := by
    simp only [E7, cylLaplacian_log hf hfp]
  have hE8 : E8 = (2 * f p * (partialR f p * partialR ω p + partialZ f p * partialZ ω p) +
      f p ^ 2 * (partialR (partialR ω) p - p.1⁻¹ * partialR ω p +
        partialZ (partialZ ω) p)) / p.1 := by
    simp only [E8, eq8_expand hf hω hr]
  have hd_rfR := ((hasDerivAt_id p.1).mul (hasDerivAt_partialR_slice hfR_d)).div
    (hasDerivAt_partialR_slice hf_d) hfp
  have hd_fZ := (hasDerivAt_partialZ_slice hfZ_d).div (hasDerivAt_partialZ_slice hf_d) hfp
  have hd_f2wR := (((hasDerivAt_partialR_slice hf_d).pow 2).mul
    (hasDerivAt_partialR_slice hωR_d)).div (hasDerivAt_id p.1) hr
  have hd_f2wZ := (((hasDerivAt_partialZ_slice hf_d).pow 2).mul
    (hasDerivAt_partialZ_slice hωZ_d)).div (hasDerivAt_const p.2 (p.1 ^ 2)) (pow_ne_zero 2 hr)
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · -- (0, 0) entry
    have hR00 : partialR (fun q ↦ (q.1 • ((J q)⁻¹ * partialRMat J q)) 0 0) p =
        ((1 * partialR f p + p.1 * partialR (partialR f) p) * f p -
          p.1 * partialR f p * partialR f p) / f p ^ 2 -
        (σ * partialR ω p * (f p ^ 2 * partialR ω p / p.1) +
          σ * ω p * (((2 * f p ^ (2 - 1) * partialR f p * partialR ω p +
            f p ^ 2 * partialR (partialR ω) p) * p.1 - f p ^ 2 * partialR ω p * 1) / p.1 ^ 2)) := by
      rw [partialR_eventuallyEq (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 0), partialR_def]
      exact (hd_rfR.sub (((hasDerivAt_partialR_slice hω_d).const_mul σ).mul hd_f2wR)).deriv
    have hZ00 : partialZ (fun q ↦ ((J q)⁻¹ * partialZMat J q) 0 0) p =
        (partialZ (partialZ f) p * f p - partialZ f p * partialZ f p) / f p ^ 2 -
        (σ * partialZ ω p * (f p ^ 2 * partialZ ω p / p.1 ^ 2) +
          σ * ω p * (((2 * f p ^ (2 - 1) * partialZ f p * partialZ ω p +
            f p ^ 2 * partialZ (partialZ ω) p) * p.1 ^ 2 -
            f p ^ 2 * partialZ ω p * 0) / (p.1 ^ 2) ^ 2)) := by
      rw [partialZ_eventuallyEq (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 0), partialZ_def]
      exact (hd_fZ.sub (((hasDerivAt_partialZ_slice hω_d).const_mul σ).mul hd_f2wZ)).deriv
    rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
      smul_eq_mul, hR00, hZ00]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, hE7, hE8]
    field_simp [hr, hfp]
    ring
  · -- (0, 1) entry
    have hR01 : partialR (fun q ↦ (q.1 • ((J q)⁻¹ * partialRMat J q)) 0 1) p =
        2 * partialR ω p +
        (σ * (2 * ω p ^ (2 - 1) * partialR ω p) * (f p ^ 2 * partialR ω p / p.1) +
          σ * ω p ^ 2 * (((2 * f p ^ (2 - 1) * partialR f p * partialR ω p +
            f p ^ 2 * partialR (partialR ω) p) * p.1 - f p ^ 2 * partialR ω p * 1) / p.1 ^ 2)) -
        (1 * partialR ω p + p.1 * partialR (partialR ω) p) -
        (2 * partialR ω p * (p.1 * partialR f p / f p) +
          2 * ω p * (((1 * partialR f p + p.1 * partialR (partialR f) p) * f p -
            p.1 * partialR f p * partialR f p) / f p ^ 2)) := by
      rw [partialR_eventuallyEq (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 1), partialR_def]
      have h1 := ((hasDerivAt_partialR_slice hω_d).const_mul 2).add
        ((((hasDerivAt_partialR_slice hω_d).pow 2).const_mul σ).mul hd_f2wR)
      have h2 := h1.sub ((hasDerivAt_id p.1).mul (hasDerivAt_partialR_slice hωR_d))
      have h3 := h2.sub (((hasDerivAt_partialR_slice hω_d).const_mul 2).mul hd_rfR)
      exact h3.deriv
    have hZ01 : partialZ (fun q ↦ ((J q)⁻¹ * partialZMat J q) 0 1) p =
        (σ * (2 * ω p ^ (2 - 1) * partialZ ω p) * (f p ^ 2 * partialZ ω p / p.1 ^ 2) +
          σ * ω p ^ 2 * (((2 * f p ^ (2 - 1) * partialZ f p * partialZ ω p +
            f p ^ 2 * partialZ (partialZ ω) p) * p.1 ^ 2 -
            f p ^ 2 * partialZ ω p * 0) / (p.1 ^ 2) ^ 2)) -
        partialZ (partialZ ω) p -
        (2 * partialZ ω p * (partialZ f p / f p) +
          2 * ω p * ((partialZ (partialZ f) p * f p - partialZ f p * partialZ f p) / f p ^ 2)) := by
      rw [partialZ_eventuallyEq (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 1), partialZ_def]
      have h1 := ((((hasDerivAt_partialZ_slice hω_d).pow 2).const_mul σ).mul hd_f2wZ).sub
        (hasDerivAt_partialZ_slice hωZ_d)
      have h2 := h1.sub (((hasDerivAt_partialZ_slice hω_d).const_mul 2).mul hd_fZ)
      exact h2.deriv
    rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
      smul_eq_mul, hR01, hZ01]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hE7, hE8]
    field_simp [hr, hfp]
    ring
  · -- (1, 0) entry
    have hR10 : partialR (fun q ↦ (q.1 • ((J q)⁻¹ * partialRMat J q)) 1 0) p =
        -(σ * (((2 * f p ^ (2 - 1) * partialR f p * partialR ω p +
          f p ^ 2 * partialR (partialR ω) p) * p.1 - f p ^ 2 * partialR ω p * 1) / p.1 ^ 2)) := by
      rw [partialR_eventuallyEq (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 0), partialR_def]
      exact ((hd_f2wR.const_mul σ).neg).deriv
    have hZ10 : partialZ (fun q ↦ ((J q)⁻¹ * partialZMat J q) 1 0) p =
        -(σ * (((2 * f p ^ (2 - 1) * partialZ f p * partialZ ω p +
          f p ^ 2 * partialZ (partialZ ω) p) * p.1 ^ 2 -
          f p ^ 2 * partialZ ω p * 0) / (p.1 ^ 2) ^ 2)) := by
      rw [partialZ_eventuallyEq (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 0), partialZ_def]
      exact ((hd_f2wZ.const_mul σ).neg).deriv
    rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
      smul_eq_mul, hR10, hZ10]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hE8]
    field_simp [hr]
    ring
  · -- (1, 1) entry
    have hR11 : partialR (fun q ↦ (q.1 • ((J q)⁻¹ * partialRMat J q)) 1 1) p =
        0 - ((1 * partialR f p + p.1 * partialR (partialR f) p) * f p -
          p.1 * partialR f p * partialR f p) / f p ^ 2 +
        (σ * partialR ω p * (f p ^ 2 * partialR ω p / p.1) +
          σ * ω p * (((2 * f p ^ (2 - 1) * partialR f p * partialR ω p +
            f p ^ 2 * partialR (partialR ω) p) * p.1 - f p ^ 2 * partialR ω p * 1) / p.1 ^ 2)) := by
      rw [partialR_eventuallyEq (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 1), partialR_def]
      exact (((hasDerivAt_const p.1 (2 : ℝ)).sub hd_rfR).add
        (((hasDerivAt_partialR_slice hω_d).const_mul σ).mul hd_f2wR)).deriv
    have hZ11 : partialZ (fun q ↦ ((J q)⁻¹ * partialZMat J q) 1 1) p =
        -((partialZ (partialZ f) p * f p - partialZ f p * partialZ f p) / f p ^ 2) +
        (σ * partialZ ω p * (f p ^ 2 * partialZ ω p / p.1 ^ 2) +
          σ * ω p * (((2 * f p ^ (2 - 1) * partialZ f p * partialZ ω p +
            f p ^ 2 * partialZ (partialZ ω) p) * p.1 ^ 2 -
            f p ^ 2 * partialZ ω p * 0) / (p.1 ^ 2) ^ 2)) := by
      rw [partialZ_eventuallyEq (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 1), partialZ_def]
      exact ((hd_fZ.neg).add (((hasDerivAt_partialZ_slice hω_d).const_mul σ).mul hd_f2wZ)).deriv
    rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
      smul_eq_mul, hR11, hZ11]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hE7, hE8]
    field_simp [hr, hfp]
    ring

/-- Equivalence of Yang's matrix equation (11) for the Lorentzian Gram matrix `J` with the vacuum
field equations (7)–(8) (Section 2.1). -/
theorem yangOp_lorentzianGram_eq_zero_iff {f ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p) (hr : p.1 ≠ 0) (hfp : f p ≠ 0) :
    yangOp (fun q ↦ lorentzianGram (f q) (ω q) q.1) p = 0 ↔ LorentzianVacuumEqs f ω p := by
  have hJ : (fun q ↦ lorentzianGram (f q) (ω q) q.1) = fun q ↦ signedGram (-1) (f q) (ω q) q.1 :=
    funext fun q ↦ (signedGram_neg_one (f q) (ω q) q.1).symm
  rw [hJ, yangOp_signedGram_entries (-1) (by norm_num) hf hω hr hfp, lorentzianVacuumEqs_iff]
  constructor
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at h10 h00
    have hE8 : partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
        partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p = 0 := by
      have : p.1⁻¹ * (partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
          partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hr)
    refine ⟨?_, hE8⟩
    rw [hE8] at h00
    linarith
  · rintro ⟨h7, h8⟩
    have hE7 : cylLaplacian (fun q ↦ Real.log (f q)) p -
        (-1 : ℝ) * (f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2) = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one]
        simp only [Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hE7, h8]
        ring

/-- Equivalence of Yang's matrix equation (11) for the Riemannian Gram matrix `J` with the
Riemannian vacuum equations (Section 2.1). -/
theorem yangOp_riemannianGram_eq_zero_iff {f ω : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p) (hr : p.1 ≠ 0) (hfp : f p ≠ 0) :
    yangOp (fun q ↦ riemannianGram (f q) (ω q) q.1) p = 0 ↔ RiemannianVacuumEqs f ω p := by
  have hJ : (fun q ↦ riemannianGram (f q) (ω q) q.1) = fun q ↦ signedGram 1 (f q) (ω q) q.1 :=
    funext fun q ↦ (signedGram_one (f q) (ω q) q.1).symm
  rw [hJ, yangOp_signedGram_entries 1 (by norm_num) hf hω hr hfp, riemannianVacuumEqs_iff]
  constructor
  · intro h
    have h10 := congr_fun (congr_fun h 1) 0
    have h00 := congr_fun (congr_fun h 0) 0
    simp only [Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one] at h10 h00
    have hE8 : partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
        partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p = 0 := by
      have : p.1⁻¹ * (partialR (fun q ↦ f q ^ 2 * partialR ω q / q.1) p +
          partialZ (fun q ↦ f q ^ 2 * partialZ ω q / q.1) p) = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_left (inv_ne_zero hr)
    refine ⟨?_, hE8⟩
    rw [hE8] at h00
    linarith
  · rintro ⟨h7, h8⟩
    have hE7 : cylLaplacian (fun q ↦ Real.log (f q)) p -
        (1 : ℝ) * (f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2) = 0 := by linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one]
        simp only [Matrix.zero_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, hE7, h8]
        ring

/-! ### Part 3: Bäcklund Invariance of the Ernst Potential Matrix `J'` -/

private def signedErnst (σ f ψ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![f⁻¹, -ψ / f; -ψ / f, (ψ ^ 2 - σ * f ^ 2) / f]

private theorem signedErnst_neg_one (f ψ : ℝ) :
    signedErnst (-1) f ψ = lorentzianErnst f ψ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signedErnst]

private theorem signedErnst_one (f ψ : ℝ) :
    signedErnst 1 f ψ = riemannianErnst f ψ := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [signedErnst]

private theorem det_signedErnst (σ : ℝ) {f : ℝ} (hf : f ≠ 0) (ψ : ℝ) :
    (signedErnst σ f ψ).det = -σ := by
  rw [signedErnst, Matrix.det_fin_two_of]
  field_simp [hf]
  ring

private theorem signedErnst_inv_mul_deriv (σ : ℝ) (hσ : σ ^ 2 = 1)
    {f ψ : ℝ → ℝ} {t f' ψ' : ℝ}
    (hf : HasDerivAt f f' t) (hψ : HasDerivAt ψ ψ' t) (hft : f t ≠ 0) :
    let E := fun s ↦ signedErnst σ (f s) (ψ s)
    (E t)⁻¹ * Matrix.of (fun i j ↦ deriv (fun s ↦ E s i j) t) =
      !![-(f' / f t) + σ * ψ t * ψ' / f t ^ 2,
         -(σ * ψ t ^ 2 * ψ' / f t ^ 2) - ψ' + 2 * ψ t * f' / f t;
         σ * ψ' / f t ^ 2,
         f' / f t - σ * ψ t * ψ' / f t ^ 2] := by
  intro E
  have hσ0 : σ ≠ 0 := by intro h; rw [h] at hσ; norm_num at hσ
  have h00 : Matrix.of (fun i j ↦ deriv (fun s ↦ E s i j) t) 0 0 = -f' / f t ^ 2 :=
    (hf.inv hft).deriv
  have h01 : Matrix.of (fun i j ↦ deriv (fun s ↦ E s i j) t) 0 1 =
      (-ψ' * f t - (-ψ t) * f') / f t ^ 2 :=
    ((hψ.neg).div hf hft).deriv
  have h10 : Matrix.of (fun i j ↦ deriv (fun s ↦ E s i j) t) 1 0 =
      (-ψ' * f t - (-ψ t) * f') / f t ^ 2 := h01
  have h11 : Matrix.of (fun i j ↦ deriv (fun s ↦ E s i j) t) 1 1 =
      ((2 * ψ t * ψ' - σ * (2 * f t * f')) * f t -
        (ψ t ^ 2 - σ * f t ^ 2) * f') / f t ^ 2 := by
    have hnum := (hψ.pow 2).sub ((hf.pow 2).const_mul σ)
    exact (hnum.div hf hft).deriv.trans
      (by simp only [Pi.sub_apply, Pi.pow_apply, Nat.add_one_sub_one, pow_one, Nat.cast_ofNat])
  rw [inv_fin_two_mul_of (det_signedErnst σ hft (ψ t)) h00 h01 h10 h11]
  ext i j
  fin_cases i <;> fin_cases j <;>
    · dsimp only [Fin.zero_eta, Fin.mk_one]
      simp only [signedErnst, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      field_simp [hσ0, hft]
      rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring

private theorem yangOp_signedErnst_entries (σ : ℝ) (hσ : σ ^ 2 = 1) {f ψ : ℝ × ℝ → ℝ}
    {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) (hψ : ContDiffAt ℝ 2 ψ p)
    (hr : p.1 ≠ 0) (hfp : f p ≠ 0) :
    let J' := fun q ↦ signedErnst σ (f q) (ψ q)
    let E7' := cylLaplacian (fun q ↦ Real.log (f q)) p -
      σ * ((partialR ψ p ^ 2 + partialZ ψ p ^ 2) / f p ^ 2)
    let Fψ := p.1⁻¹ * partialR (fun q ↦ q.1 * partialR ψ q / f q ^ 2) p +
      partialZ (fun q ↦ partialZ ψ q / f q ^ 2) p
    yangOp J' p =
      !![-E7' + σ * ψ p * Fψ,
         2 * ψ p * E7' - (σ * ψ p ^ 2 + f p ^ 2) * Fψ;
         σ * Fψ,
         E7' - σ * ψ p * Fψ] := by
  intro J' E7' Fψ
  have hnbhd : ∀ᶠ q in 𝓝 p,
      DifferentiableAt ℝ f q ∧ DifferentiableAt ℝ ψ q ∧ f q ≠ 0 := by
    have h1 := eventually_differentiableAt_of_contDiffAt hf
    have h2 := eventually_differentiableAt_of_contDiffAt hψ
    have h3 : ∀ᶠ q in 𝓝 p, f q ≠ 0 := hf.continuousAt.eventually_ne hfp
    filter_upwards [h1, h2, h3] with q h1 h2 h3 using ⟨h1, h2, h3⟩
  have hRmat : (fun q ↦ q.1 • ((J' q)⁻¹ * partialRMat J' q)) =ᶠ[𝓝 p] fun q ↦
      !![-(q.1 * partialR f q / f q) + σ * ψ q * (q.1 * partialR ψ q / f q ^ 2),
         -(σ * ψ q ^ 2 * (q.1 * partialR ψ q / f q ^ 2)) - q.1 * partialR ψ q +
           2 * ψ q * (q.1 * partialR f q / f q);
         σ * (q.1 * partialR ψ q / f q ^ 2),
         q.1 * partialR f q / f q - σ * ψ q * (q.1 * partialR ψ q / f q ^ 2)] := by
    filter_upwards [hnbhd] with q ⟨hqf, hqψ, hqfp⟩
    have hmul := signedErnst_inv_mul_deriv σ hσ
      (hasDerivAt_partialR_slice hqf) (hasDerivAt_partialR_slice hqψ) hqfp
    dsimp only at hmul
    have hEq : Matrix.of (fun i j ↦ deriv (fun s ↦ signedErnst σ (f (s, q.2)) (ψ (s, q.2)) i j) q.1)
        = partialRMat J' q := by
      ext i j; rw [partialRMat_apply, partialR_def]; rfl
    rw [hEq] at hmul
    change (J' q)⁻¹ * partialRMat J' q = _ at hmul
    rw [hmul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one]
        simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul]
        ring
  have hZmat : (fun q ↦ (J' q)⁻¹ * partialZMat J' q) =ᶠ[𝓝 p] fun q ↦
      !![-(partialZ f q / f q) + σ * ψ q * (partialZ ψ q / f q ^ 2),
         -(σ * ψ q ^ 2 * (partialZ ψ q / f q ^ 2)) - partialZ ψ q +
           2 * ψ q * (partialZ f q / f q);
         σ * (partialZ ψ q / f q ^ 2),
         partialZ f q / f q - σ * ψ q * (partialZ ψ q / f q ^ 2)] := by
    filter_upwards [hnbhd] with q ⟨hqf, hqψ, hqfp⟩
    have hmul := signedErnst_inv_mul_deriv σ hσ
      (hasDerivAt_partialZ_slice hqf) (hasDerivAt_partialZ_slice hqψ) hqfp
    dsimp only at hmul
    have hEq : Matrix.of (fun i j ↦ deriv (fun s ↦ signedErnst σ (f (q.1, s)) (ψ (q.1, s)) i j) q.2)
        = partialZMat J' q := by
      ext i j; rw [partialZMat_apply, partialZ_def]; rfl
    rw [hEq] at hmul
    change (J' q)⁻¹ * partialZMat J' q = _ at hmul
    rw [hmul]
    ext i j
    fin_cases i <;> fin_cases j <;>
      · dsimp only [Fin.zero_eta, Fin.mk_one]
        simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
  have hf_d := hf.differentiableAt (by simp)
  have hψ_d := hψ.differentiableAt (by simp)
  have hfR_d := (contDiffAt_partialR (n := 1) hf).differentiableAt (by simp)
  have hfZ_d := (contDiffAt_partialZ (n := 1) hf).differentiableAt (by simp)
  have hψR_d := (contDiffAt_partialR (n := 1) hψ).differentiableAt (by simp)
  have hψZ_d := (contDiffAt_partialZ (n := 1) hψ).differentiableAt (by simp)
  have hf2 : f p ^ 2 ≠ 0 := pow_ne_zero 2 hfp
  have hd_rfR := ((hasDerivAt_id p.1).mul (hasDerivAt_partialR_slice hfR_d)).div
    (hasDerivAt_partialR_slice hf_d) hfp
  have hd_fZ := (hasDerivAt_partialZ_slice hfZ_d).div (hasDerivAt_partialZ_slice hf_d) hfp
  have hd_rψR := ((hasDerivAt_id p.1).mul (hasDerivAt_partialR_slice hψR_d)).div
    ((hasDerivAt_partialR_slice hf_d).pow 2) hf2
  have hd_ψZ := (hasDerivAt_partialZ_slice hψZ_d).div
    ((hasDerivAt_partialZ_slice hf_d).pow 2) hf2
  have hFψR : partialR (fun q ↦ q.1 * partialR ψ q / f q ^ 2) p =
      ((1 * partialR ψ p + p.1 * partialR (partialR ψ) p) * f p ^ 2 -
        p.1 * partialR ψ p * (2 * f p ^ (2 - 1) * partialR f p)) / (f p ^ 2) ^ 2 := by
    rw [partialR_def]
    exact hd_rψR.deriv
  have hFψZ : partialZ (fun q ↦ partialZ ψ q / f q ^ 2) p =
      (partialZ (partialZ ψ) p * f p ^ 2 -
        partialZ ψ p * (2 * f p ^ (2 - 1) * partialZ f p)) / (f p ^ 2) ^ 2 := by
    rw [partialZ_def]
    exact hd_ψZ.deriv
  have hFψ : Fψ = p.1⁻¹ * (((1 * partialR ψ p + p.1 * partialR (partialR ψ) p) * f p ^ 2 -
        p.1 * partialR ψ p * (2 * f p ^ (2 - 1) * partialR f p)) / (f p ^ 2) ^ 2) +
      ((partialZ (partialZ ψ) p * f p ^ 2 -
        partialZ ψ p * (2 * f p ^ (2 - 1) * partialZ f p)) / (f p ^ 2) ^ 2) := by
    simp only [Fψ, hFψR, hFψZ]
  have hE7' : E7' =
      (partialR (partialR f) p + p.1⁻¹ * partialR f p + partialZ (partialZ f) p) / f p -
      (partialR f p ^ 2 + partialZ f p ^ 2) / f p ^ 2 -
      σ * ((partialR ψ p ^ 2 + partialZ ψ p ^ 2) / f p ^ 2) := by
    simp only [E7', cylLaplacian_log hf hfp]
  ext i j
  fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
  · -- (0, 0)
    have hR00 : partialR (fun q ↦ (q.1 • ((J' q)⁻¹ * partialRMat J' q)) 0 0) p =
        -(((1 * partialR f p + p.1 * partialR (partialR f) p) * f p -
          p.1 * partialR f p * partialR f p) / f p ^ 2) +
        (σ * partialR ψ p * (p.1 * partialR ψ p / f p ^ 2) +
          σ * ψ p * (((1 * partialR ψ p + p.1 * partialR (partialR ψ) p) * f p ^ 2 -
            p.1 * partialR ψ p * (2 * f p ^ (2 - 1) * partialR f p)) / (f p ^ 2) ^ 2)) := by
      rw [partialR_eventuallyEq (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 0), partialR_def]
      exact ((hd_rfR.neg).add (((hasDerivAt_partialR_slice hψ_d).const_mul σ).mul hd_rψR)).deriv
    have hZ00 : partialZ (fun q ↦ ((J' q)⁻¹ * partialZMat J' q) 0 0) p =
        -((partialZ (partialZ f) p * f p - partialZ f p * partialZ f p) / f p ^ 2) +
        (σ * partialZ ψ p * (partialZ ψ p / f p ^ 2) +
          σ * ψ p * ((partialZ (partialZ ψ) p * f p ^ 2 -
            partialZ ψ p * (2 * f p ^ (2 - 1) * partialZ f p)) / (f p ^ 2) ^ 2)) := by
      rw [partialZ_eventuallyEq (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 0), partialZ_def]
      exact ((hd_fZ.neg).add (((hasDerivAt_partialZ_slice hψ_d).const_mul σ).mul hd_ψZ)).deriv
    rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
      smul_eq_mul, hR00, hZ00]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, hE7', hFψ]
    field_simp [hr, hfp]
    ring
  · -- (0, 1)
    have hR01 : partialR (fun q ↦ (q.1 • ((J' q)⁻¹ * partialRMat J' q)) 0 1) p =
        -(σ * (2 * ψ p ^ (2 - 1) * partialR ψ p) * (p.1 * partialR ψ p / f p ^ 2) +
          σ * ψ p ^ 2 * (((1 * partialR ψ p + p.1 * partialR (partialR ψ) p) * f p ^ 2 -
            p.1 * partialR ψ p * (2 * f p ^ (2 - 1) * partialR f p)) / (f p ^ 2) ^ 2)) -
        (1 * partialR ψ p + p.1 * partialR (partialR ψ) p) +
        (2 * partialR ψ p * (p.1 * partialR f p / f p) +
          2 * ψ p * (((1 * partialR f p + p.1 * partialR (partialR f) p) * f p -
            p.1 * partialR f p * partialR f p) / f p ^ 2)) := by
      rw [partialR_eventuallyEq (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 1), partialR_def]
      have h1 := (((((hasDerivAt_partialR_slice hψ_d).pow 2).const_mul σ).mul hd_rψR).neg).sub
        ((hasDerivAt_id p.1).mul (hasDerivAt_partialR_slice hψR_d))
      exact (h1.add (((hasDerivAt_partialR_slice hψ_d).const_mul 2).mul hd_rfR)).deriv
    have hZ01 : partialZ (fun q ↦ ((J' q)⁻¹ * partialZMat J' q) 0 1) p =
        -(σ * (2 * ψ p ^ (2 - 1) * partialZ ψ p) * (partialZ ψ p / f p ^ 2) +
          σ * ψ p ^ 2 * ((partialZ (partialZ ψ) p * f p ^ 2 -
            partialZ ψ p * (2 * f p ^ (2 - 1) * partialZ f p)) / (f p ^ 2) ^ 2)) -
        partialZ (partialZ ψ) p +
        (2 * partialZ ψ p * (partialZ f p / f p) +
          2 * ψ p * ((partialZ (partialZ f) p * f p - partialZ f p * partialZ f p) / f p ^ 2)) := by
      rw [partialZ_eventuallyEq (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 0) 1), partialZ_def]
      have h1 := (((((hasDerivAt_partialZ_slice hψ_d).pow 2).const_mul σ).mul hd_ψZ).neg).sub
        (hasDerivAt_partialZ_slice hψZ_d)
      exact (h1.add (((hasDerivAt_partialZ_slice hψ_d).const_mul 2).mul hd_fZ)).deriv
    rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
      smul_eq_mul, hR01, hZ01]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, hE7', hFψ]
    field_simp [hr, hfp]
    ring
  · -- (1, 0)
    have hR10 : partialR (fun q ↦ (q.1 • ((J' q)⁻¹ * partialRMat J' q)) 1 0) p =
        σ * (((1 * partialR ψ p + p.1 * partialR (partialR ψ) p) * f p ^ 2 -
          p.1 * partialR ψ p * (2 * f p ^ (2 - 1) * partialR f p)) / (f p ^ 2) ^ 2) := by
      rw [partialR_eventuallyEq (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 0), partialR_def]
      exact (hd_rψR.const_mul σ).deriv
    have hZ10 : partialZ (fun q ↦ ((J' q)⁻¹ * partialZMat J' q) 1 0) p =
        σ * ((partialZ (partialZ ψ) p * f p ^ 2 -
          partialZ ψ p * (2 * f p ^ (2 - 1) * partialZ f p)) / (f p ^ 2) ^ 2) := by
      rw [partialZ_eventuallyEq (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 0), partialZ_def]
      exact (hd_ψZ.const_mul σ).deriv
    rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
      smul_eq_mul, hR10, hZ10]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, hFψ]
    field_simp [hr, hfp]
  · -- (1, 1)
    have hR11 : partialR (fun q ↦ (q.1 • ((J' q)⁻¹ * partialRMat J' q)) 1 1) p =
        (((1 * partialR f p + p.1 * partialR (partialR f) p) * f p -
          p.1 * partialR f p * partialR f p) / f p ^ 2) -
        (σ * partialR ψ p * (p.1 * partialR ψ p / f p ^ 2) +
          σ * ψ p * (((1 * partialR ψ p + p.1 * partialR (partialR ψ) p) * f p ^ 2 -
            p.1 * partialR ψ p * (2 * f p ^ (2 - 1) * partialR f p)) / (f p ^ 2) ^ 2)) := by
      rw [partialR_eventuallyEq (hRmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 1), partialR_def]
      exact (hd_rfR.sub (((hasDerivAt_partialR_slice hψ_d).const_mul σ).mul hd_rψR)).deriv
    have hZ11 : partialZ (fun q ↦ ((J' q)⁻¹ * partialZMat J' q) 1 1) p =
        ((partialZ (partialZ f) p * f p - partialZ f p * partialZ f p) / f p ^ 2) -
        (σ * partialZ ψ p * (partialZ ψ p / f p ^ 2) +
          σ * ψ p * ((partialZ (partialZ ψ) p * f p ^ 2 -
            partialZ ψ p * (2 * f p ^ (2 - 1) * partialZ f p)) / (f p ^ 2) ^ 2)) := by
      rw [partialZ_eventuallyEq (hZmat.mono fun q hq ↦ congr_fun (congr_fun hq 1) 1), partialZ_def]
      exact (hd_fZ.sub (((hasDerivAt_partialZ_slice hψ_d).const_mul σ).mul hd_ψZ)).deriv
    rw [yangOp_def, Matrix.add_apply, Matrix.smul_apply, partialRMat_apply, partialZMat_apply,
      smul_eq_mul, hR11, hZ11]
    simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hE7', hFψ]
    field_simp [hr, hfp]
    ring

private theorem yangOp_signedErnst_eq_zero_of_twist (σ : ℝ) (hσ : σ ^ 2 = 1)
    {f ω ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p) (hψ : ContDiffAt ℝ 2 ψ p)
    (hr : p.1 ≠ 0) (hfp : f p ≠ 0)
    (htwist : ∀ᶠ q in 𝓝 p, IsTwistPotential f ω ψ q)
    (h7 : cylLaplacian (fun q ↦ Real.log (f q)) p =
      σ * (f p ^ 2 / p.1 ^ 2) * (partialR ω p ^ 2 + partialZ ω p ^ 2)) :
    yangOp (fun q ↦ signedErnst σ (f q) (ψ q)) p = 0 := by
  rw [yangOp_signedErnst_entries σ hσ hf hψ hr hfp]
  have hnbhd : ∀ᶠ q in 𝓝 p, q.1 ≠ 0 ∧ f q ≠ 0 :=
    (continuousAt_fst.eventually_ne hr).and (hf.continuousAt.eventually_ne hfp)
  have hR_eq : (fun q ↦ q.1 * partialR ψ q / f q ^ 2) =ᶠ[𝓝 p] partialZ ω := by
    filter_upwards [htwist, hnbhd] with q hqt ⟨hqr, hqf⟩
    rw [isTwistPotential_iff] at hqt
    rw [hqt.1]
    field_simp [hqr, hqf]
  have hZ_eq : (fun q ↦ partialZ ψ q / f q ^ 2) =ᶠ[𝓝 p] fun q ↦ -(partialR ω q / q.1) := by
    filter_upwards [htwist, hnbhd] with q hqt ⟨hqr, hqf⟩
    rw [isTwistPotential_iff] at hqt
    rw [hqt.2]
    field_simp [hqr, hqf]
  have hFψ : p.1⁻¹ * partialR (fun q ↦ q.1 * partialR ψ q / f q ^ 2) p +
      partialZ (fun q ↦ partialZ ψ q / f q ^ 2) p = 0 := by
    rw [partialR_eventuallyEq hR_eq, partialZ_eventuallyEq hZ_eq]
    have hωR_d := (contDiffAt_partialR (n := 1) hω).differentiableAt (by simp)
    have hZ : partialZ (fun q ↦ -(partialR ω q / q.1)) p = -(partialZ (partialR ω) p / p.1) := by
      rw [partialZ_def]
      have hd := ((hasDerivAt_partialZ_slice hωR_d).div_const p.1).neg
      exact hd.deriv
    rw [hZ, partialZ_partialR_eq hω]
    field_simp [hr]
    ring
  have htp := (isTwistPotential_iff f ω ψ p).mp htwist.self_of_nhds
  have hE7' : cylLaplacian (fun q ↦ Real.log (f q)) p -
      σ * ((partialR ψ p ^ 2 + partialZ ψ p ^ 2) / f p ^ 2) = 0 := by
    rw [h7, htp.1, htp.2]
    field_simp [hr, hfp]
    ring
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hE7', hFψ]

/-- Bäcklund invariance of Yang's equation (11): if `ψ` is a twist potential for `(f, ω)` near
`p` and `(f, ω)` satisfies the Lorentzian vacuum equations at `p`, then the Lorentzian Ernst
matrix `J'` (equation (13)) satisfies Yang's equation at `p` (Section 2.1). -/
theorem yangOp_lorentzianErnst_eq_zero_of_twist {f ω ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p) (hψ : ContDiffAt ℝ 2 ψ p)
    (hr : p.1 ≠ 0) (hfp : f p ≠ 0)
    (htwist : ∀ᶠ q in 𝓝 p, IsTwistPotential f ω ψ q)
    (hvac : LorentzianVacuumEqs f ω p) :
    yangOp (fun q ↦ lorentzianErnst (f q) (ψ q)) p = 0 := by
  have hJ' : (fun q ↦ lorentzianErnst (f q) (ψ q)) = fun q ↦ signedErnst (-1) (f q) (ψ q) :=
    funext fun q ↦ (signedErnst_neg_one (f q) (ψ q)).symm
  rw [hJ']
  exact yangOp_signedErnst_eq_zero_of_twist (-1) (by norm_num) hf hω hψ hr hfp htwist
    (by simpa using ((lorentzianVacuumEqs_iff f ω p).mp hvac).1)

/-- Bäcklund invariance of Yang's equation (11) in Riemannian signature: if `ψ` is a twist
potential for `(f, ω)` near `p` and `(f, ω)` satisfies the Riemannian vacuum equations at `p`,
then the Riemannian Ernst matrix `J'` (equation (16)) satisfies Yang's equation at `p`
(Section 2.1). -/
theorem yangOp_riemannianErnst_eq_zero_of_twist {f ω ψ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : ContDiffAt ℝ 2 f p) (hω : ContDiffAt ℝ 2 ω p) (hψ : ContDiffAt ℝ 2 ψ p)
    (hr : p.1 ≠ 0) (hfp : f p ≠ 0)
    (htwist : ∀ᶠ q in 𝓝 p, IsTwistPotential f ω ψ q)
    (hvac : RiemannianVacuumEqs f ω p) :
    yangOp (fun q ↦ riemannianErnst (f q) (ψ q)) p = 0 := by
  have hJ' : (fun q ↦ riemannianErnst (f q) (ψ q)) = fun q ↦ signedErnst 1 (f q) (ψ q) :=
    funext fun q ↦ (signedErnst_one (f q) (ψ q)).symm
  rw [hJ']
  exact yangOp_signedErnst_eq_zero_of_twist 1 (by norm_num) hf hω hψ hr hfp htwist
    (by simpa using ((riemannianVacuumEqs_iff f ω p).mp hvac).1)

/-! ### Part 4: Complex Conformal-Factor Equation (12) -/

/-- Squared conformal factor `Ω² = f⁻¹ exp(2 k)` from the Weyl–Papapetrou metric (5)/(15). -/
def conformalFactorSq (f k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (f p)⁻¹ * Real.exp (2 * k p)

theorem conformalFactorSq_def (f k : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    conformalFactorSq f k p = (f p)⁻¹ * Real.exp (2 * k p) := by rfl

private theorem partialR_ofReal {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    partialR (fun q ↦ (F q : ℂ)) p = Complex.ofReal (partialR F p) := by
  rw [partialR_def]
  exact (hasDerivAt_partialR_slice hF).ofReal_comp.deriv

private theorem partialZ_ofReal {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    partialZ (fun q ↦ (F q : ℂ)) p = Complex.ofReal (partialZ F p) := by
  rw [partialZ_def]
  exact (hasDerivAt_partialZ_slice hF).ofReal_comp.deriv

private theorem partialW_ofReal {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hF : DifferentiableAt ℝ F p) :
    partialW (fun q ↦ (F q : ℂ)) p =
      (1 / 2 : ℂ) *
        (Complex.ofReal (partialZ F p) - Complex.I * Complex.ofReal (partialR F p)) := by
  rw [partialW_def, partialR_ofReal hF, partialZ_ofReal hF]

private theorem two_I_mul_partialW_ofReal {F : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hF : DifferentiableAt ℝ F p) :
    2 * Complex.I * partialW (fun q ↦ (F q : ℂ)) p =
      Complex.ofReal (partialR F p) + Complex.I * Complex.ofReal (partialZ F p) := by
  rw [partialW_ofReal hF]
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem inv_map_ofReal (A : Matrix (Fin 2) (Fin 2) ℝ) :
    (A.map Complex.ofReal)⁻¹ = (A⁻¹).map Complex.ofReal := by
  rw [inv_fin_two, Matrix.inv_def, Ring.inverse_eq_inv']
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_two, Matrix.det_fin_two, Matrix.map_apply]

private theorem trace_neg_inv_mul_partialWMat {J : ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℝ}
    {p : ℝ × ℝ} (hJ : ∀ i j, DifferentiableAt ℝ (fun q ↦ J q i j) p) :
    let Jℂ := fun q ↦ (J q).map Complex.ofReal
    let A := (J p)⁻¹ * partialRMat J p
    let B := (J p)⁻¹ * partialZMat J p
    Matrix.trace (-(Jℂ p)⁻¹ * partialWMat J p * (Jℂ p)⁻¹ * partialWMat J p) =
      Complex.ofReal ((1 / 4 : ℝ) * (Matrix.trace (A * A) - Matrix.trace (B * B))) +
        Complex.I * Complex.ofReal ((1 / 2 : ℝ) * Matrix.trace (A * B)) := by
  intro Jℂ A B
  have hW : (Jℂ p)⁻¹ * partialWMat J p =
      (1 / 2 : ℂ) • (B.map Complex.ofReal - Complex.I • A.map Complex.ofReal) := by
    have hJW : partialWMat J p =
        (1 / 2 : ℂ) • ((partialZMat J p).map Complex.ofReal -
          Complex.I • (partialRMat J p).map Complex.ofReal) := by
      ext i j
      simp only [partialWMat_apply, partialW_ofReal (hJ i j), Matrix.smul_apply, Matrix.sub_apply,
        Matrix.map_apply, partialZMat_apply, partialRMat_apply, smul_eq_mul]
    rw [hJW, inv_map_ofReal, Matrix.mul_smul, Matrix.mul_sub, Matrix.mul_smul]
    congr 1
    have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
        X.map Complex.ofReal * Y.map Complex.ofReal = (X * Y).map Complex.ofReal := by
      intro X Y
      ext i j
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    rw [hmul, hmul]
  have hneg : -(Jℂ p)⁻¹ * partialWMat J p * (Jℂ p)⁻¹ * partialWMat J p =
      -(((Jℂ p)⁻¹ * partialWMat J p) * ((Jℂ p)⁻¹ * partialWMat J p)) := by
    simp [Matrix.mul_assoc]
  rw [hneg, hW]
  simp only [Matrix.trace_neg, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, smul_eq_mul]
  have hmul : ∀ X Y : Matrix (Fin 2) (Fin 2) ℝ,
      Matrix.trace (X.map Complex.ofReal * Y.map Complex.ofReal) =
        Complex.ofReal (Matrix.trace (X * Y)) := by
    intro X Y
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hBA : Matrix.trace (B * A) = Matrix.trace (A * B) := Matrix.trace_mul_comm B A
  rw [hmul B B, hmul B A, hmul A B, hmul A A, hBA]
  push_cast
  ring_nf
  rw [Complex.I_sq]
  ring

private theorem eq12_signed (σ : ℝ) (hσ : σ ^ 2 = 1) {f ω k : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hω : DifferentiableAt ℝ ω p) (hk : DifferentiableAt ℝ k p)
    (hr : 0 < p.1) (hfp : 0 < f p)
    (hkR : partialR k p = p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) +
      σ * (f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2)))
    (hkZ : partialZ k p = p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) +
      σ * (f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p))) :
    let J := fun q ↦ signedGram σ (f q) (ω q) q.1
    let Jℂ := fun q ↦ (J q).map Complex.ofReal
    2 * Complex.I * partialW (fun q ↦ (Real.log (q.1 * conformalFactorSq f k q) : ℂ)) p =
      (p.1 : ℂ) * Matrix.trace (-(Jℂ p)⁻¹ * partialWMat J p * (Jℂ p)⁻¹ * partialWMat J p) := by
  intro J Jℂ
  have hr0 : p.1 ≠ 0 := hr.ne'
  have hfp0 : f p ≠ 0 := hfp.ne'
  have hlog_eq : (fun q ↦ Real.log (q.1 * conformalFactorSq f k q)) =ᶠ[𝓝 p]
      fun q ↦ Real.log q.1 - Real.log (f q) + 2 * k q := by
    have h1 : ∀ᶠ q in 𝓝 p, 0 < q.1 := continuousAt_fst.eventually (Ioi_mem_nhds hr)
    have h2 : ∀ᶠ q in 𝓝 p, 0 < f q := hf.continuousAt.eventually (Ioi_mem_nhds hfp)
    filter_upwards [h1, h2] with q hqr hqf
    rw [conformalFactorSq_def, Real.log_mul hqr.ne' (by positivity),
      Real.log_mul (inv_ne_zero hqf.ne') (Real.exp_ne_zero _), Real.log_inv, Real.log_exp]
    ring
  have hlog_diff : DifferentiableAt ℝ (fun q ↦ Real.log q.1 - Real.log (f q) + 2 * k q) p := by
    have hd1 : DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ Real.log q.1) p :=
      (Real.differentiableAt_log hr0).comp p differentiableAt_fst
    have hd2 : DifferentiableAt ℝ (fun q ↦ Real.log (f q)) p :=
      (Real.differentiableAt_log hfp0).comp p hf
    exact (hd1.sub hd2).add (hk.const_mul 2)
  have hlog_diff' : DifferentiableAt ℝ (fun q ↦ Real.log (q.1 * conformalFactorSq f k q)) p :=
    hlog_diff.congr_of_eventuallyEq hlog_eq
  have hlogR : partialR (fun q ↦ Real.log (q.1 * conformalFactorSq f k q)) p =
      p.1⁻¹ - partialR f p / f p + 2 * partialR k p := by
    rw [partialR_eventuallyEq hlog_eq, partialR_def]
    have hd1 := Real.hasDerivAt_log hr0
    have hd2 := (hasDerivAt_partialR_slice hf).log hfp0
    have hd3 := (hasDerivAt_partialR_slice hk).const_mul 2
    exact ((hd1.sub hd2).add hd3).deriv
  have hlogZ : partialZ (fun q ↦ Real.log (q.1 * conformalFactorSq f k q)) p =
      -(partialZ f p / f p) + 2 * partialZ k p := by
    rw [partialZ_eventuallyEq hlog_eq, partialZ_def]
    have hd1 := hasDerivAt_const p.2 (Real.log p.1)
    have hd2 := (hasDerivAt_partialZ_slice hf).log hfp0
    have hd3 := (hasDerivAt_partialZ_slice hk).const_mul 2
    exact ((hd1.sub hd2).add hd3).deriv.trans (by ring)
  have hJdiff : ∀ i j, DifferentiableAt ℝ (fun q ↦ J q i j) p := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · exact hf
    · exact hω.neg.mul hf
    · exact hω.neg.mul hf
    · change DifferentiableAt ℝ (fun q ↦ ω q ^ 2 * f q + σ * (q.1 ^ 2 * (f q)⁻¹)) p
      exact ((hω.pow 2).mul hf).add
        ((((differentiableAt_fst (𝕜 := ℝ)).pow 2).mul
          ((differentiableAt_inv hfp0).comp p hf)).const_mul σ)
  rw [two_I_mul_partialW_ofReal hlog_diff', hlogR, hlogZ, trace_neg_inv_mul_partialWMat hJdiff]
  have hA := signedGram_inv_mul_partialR σ hσ hf hω hr0 hfp0
  have hB := signedGram_inv_mul_partialZ σ hσ hf hω hr0 hfp0
  have hA' : (J p)⁻¹ * partialRMat J p = p.1⁻¹ • (p.1 • ((J p)⁻¹ * partialRMat J p)) := by
    rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
  have hTrAA_BB : p.1 * ((1 / 4 : ℝ) * (Matrix.trace (((J p)⁻¹ * partialRMat J p) *
        ((J p)⁻¹ * partialRMat J p)) -
      Matrix.trace (((J p)⁻¹ * partialZMat J p) * ((J p)⁻¹ * partialZMat J p)))) =
      p.1⁻¹ - partialR f p / f p + 2 * partialR k p := by
    rw [hA', hA, hB, hkR]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    field_simp [hr0, hfp0]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
  have hTrAB : p.1 * ((1 / 2 : ℝ) * Matrix.trace (((J p)⁻¹ * partialRMat J p) *
        ((J p)⁻¹ * partialZMat J p))) =
      -(partialZ f p / f p) + 2 * partialZ k p := by
    rw [hA', hA, hB, hkZ]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply, Matrix.smul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul]
    field_simp [hr0, hfp0]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
  apply Complex.ext
  · simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, sub_zero, zero_mul, add_zero]
    exact hTrAA_BB.symm
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, zero_mul, zero_add, add_zero, one_mul]
    exact hTrAB.symm

/-- Complex conformal-factor equation (12) in Lorentzian signature (Section 2.1). -/
theorem lorentzian_eq12 {f ω k : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hω : DifferentiableAt ℝ ω p) (hk : DifferentiableAt ℝ k p)
    (hr : 0 < p.1) (hfp : 0 < f p) (hconf : LorentzianConformalEqs f ω k p) :
    let J := fun q ↦ lorentzianGram (f q) (ω q) q.1
    let Jℂ := fun q ↦ (J q).map Complex.ofReal
    2 * Complex.I * partialW (fun q ↦ (Real.log (q.1 * conformalFactorSq f k q) : ℂ)) p =
      (p.1 : ℂ) * Matrix.trace (-(Jℂ p)⁻¹ * partialWMat J p * (Jℂ p)⁻¹ * partialWMat J p) := by
  rw [lorentzianConformalEqs_iff] at hconf
  dsimp only
  simp_rw [← signedGram_neg_one]
  exact eq12_signed (-1) (by norm_num) hf hω hk hr hfp
    (by linarith [hconf.1]) (by linarith [hconf.2])

/-- Complex conformal-factor equation (12) in Riemannian signature (Section 2.1). -/
theorem riemannian_eq12 {f ω k : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hω : DifferentiableAt ℝ ω p) (hk : DifferentiableAt ℝ k p)
    (hr : 0 < p.1) (hfp : 0 < f p) (hconf : RiemannianConformalEqs f ω k p) :
    let J := fun q ↦ riemannianGram (f q) (ω q) q.1
    let Jℂ := fun q ↦ (J q).map Complex.ofReal
    2 * Complex.I * partialW (fun q ↦ (Real.log (q.1 * conformalFactorSq f k q) : ℂ)) p =
      (p.1 : ℂ) * Matrix.trace (-(Jℂ p)⁻¹ * partialWMat J p * (Jℂ p)⁻¹ * partialWMat J p) := by
  rw [riemannianConformalEqs_iff] at hconf
  dsimp only
  simp_rw [← signedGram_one]
  exact eq12_signed 1 (by norm_num) hf hω hk hr hfp
    (by linarith [hconf.1]) (by linarith [hconf.2])

/-! ### Part 5: Repaired Equation (14) and Erratum 1 Counterexample -/

private theorem eq12a_signed_repaired (σ : ℝ) (hσ : σ ^ 2 = 1) {f ω ψ k : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hψ : DifferentiableAt ℝ ψ p) (hk : DifferentiableAt ℝ k p)
    (hr : p.1 ≠ 0) (hfp : f p ≠ 0)
    (htwist : IsTwistPotential f ω ψ p)
    (hkR : partialR k p = p.1 / (4 * f p ^ 2) * (partialR f p ^ 2 - partialZ f p ^ 2) +
      σ * (f p ^ 2 / (4 * p.1) * (partialR ω p ^ 2 - partialZ ω p ^ 2)))
    (hkZ : partialZ k p = p.1 / (2 * f p ^ 2) * (partialR f p * partialZ f p) +
      σ * (f p ^ 2 / (2 * p.1) * (partialR ω p * partialZ ω p))) :
    let J' := fun q ↦ signedErnst σ (f q) (ψ q)
    let J'ℂ := fun q ↦ (J' q).map Complex.ofReal
    4 * Complex.I * partialW (fun q ↦ (k q : ℂ)) p =
      (p.1 : ℂ) * Matrix.trace (-(J'ℂ p)⁻¹ * partialWMat J' p * (J'ℂ p)⁻¹ * partialWMat J' p) := by
  intro J' J'ℂ
  have hfinv : DifferentiableAt ℝ (fun q ↦ (f q)⁻¹) p := (differentiableAt_inv hfp).comp p hf
  have hJdiff : ∀ i j, DifferentiableAt ℝ (fun q ↦ J' q i j) p := by
    intro i j
    fin_cases i <;> fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one]
    · exact hfinv
    · change DifferentiableAt ℝ (fun q ↦ -ψ q * (f q)⁻¹) p
      exact hψ.neg.mul hfinv
    · change DifferentiableAt ℝ (fun q ↦ -ψ q * (f q)⁻¹) p
      exact hψ.neg.mul hfinv
    · change DifferentiableAt ℝ (fun q ↦ (ψ q ^ 2 - σ * f q ^ 2) * (f q)⁻¹) p
      exact ((hψ.pow 2).sub ((hf.pow 2).const_mul σ)).mul hfinv
  have h4 : 4 * Complex.I * partialW (fun q ↦ (k q : ℂ)) p =
      2 * (2 * Complex.I * partialW (fun q ↦ (k q : ℂ)) p) := by ring
  rw [h4, two_I_mul_partialW_ofReal hk, trace_neg_inv_mul_partialWMat hJdiff]
  have hA := signedErnst_inv_mul_deriv σ hσ
    (hasDerivAt_partialR_slice hf) (hasDerivAt_partialR_slice hψ) hfp
  have hB := signedErnst_inv_mul_deriv σ hσ
    (hasDerivAt_partialZ_slice hf) (hasDerivAt_partialZ_slice hψ) hfp
  dsimp only at hA hB
  have hEqA : Matrix.of (fun i j ↦ deriv (fun s ↦ signedErnst σ (f (s, p.2)) (ψ (s, p.2)) i j) p.1)
      = partialRMat J' p := by ext i j; rw [partialRMat_apply, partialR_def]; rfl
  have hEqB : Matrix.of (fun i j ↦ deriv (fun s ↦ signedErnst σ (f (p.1, s)) (ψ (p.1, s)) i j) p.2)
      = partialZMat J' p := by ext i j; rw [partialZMat_apply, partialZ_def]; rfl
  rw [hEqA] at hA
  rw [hEqB] at hB
  rw [isTwistPotential_iff] at htwist
  have hTrAA_BB : p.1 * ((1 / 4 : ℝ) * (Matrix.trace (((J' p)⁻¹ * partialRMat J' p) *
        ((J' p)⁻¹ * partialRMat J' p)) -
      Matrix.trace (((J' p)⁻¹ * partialZMat J' p) * ((J' p)⁻¹ * partialZMat J' p)))) =
      2 * partialR k p := by
    rw [hA, hB, hkR, htwist.1, htwist.2]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hr, hfp]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
  have hTrAB : p.1 * ((1 / 2 : ℝ) * Matrix.trace (((J' p)⁻¹ * partialRMat J' p) *
        ((J' p)⁻¹ * partialZMat J' p))) =
      2 * partialZ k p := by
    rw [hA, hB, hkZ, htwist.1, htwist.2]
    simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.mul_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    field_simp [hr, hfp]
    rcases sq_eq_one_iff.mp hσ with rfl | rfl <;> ring
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero,
      zero_mul, add_zero]
    exact hTrAA_BB.symm
  · simp only [Complex.mul_im, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, zero_add,
      add_zero, one_mul, zero_mul]
    exact hTrAB.symm

/-- Repaired equation (14) in Lorentzian signature, restoring the missing factor `r = p.1` on the
right-hand side (Section 2.1). -/
theorem lorentzian_eq12a_repaired {f ω ψ k : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hψ : DifferentiableAt ℝ ψ p) (hk : DifferentiableAt ℝ k p)
    (hr : p.1 ≠ 0) (hfp : f p ≠ 0)
    (htwist : IsTwistPotential f ω ψ p) (hconf : LorentzianConformalEqs f ω k p) :
    let J' := fun q ↦ lorentzianErnst (f q) (ψ q)
    let J'ℂ := fun q ↦ (J' q).map Complex.ofReal
    4 * Complex.I * partialW (fun q ↦ (k q : ℂ)) p =
      (p.1 : ℂ) * Matrix.trace (-(J'ℂ p)⁻¹ * partialWMat J' p * (J'ℂ p)⁻¹ * partialWMat J' p) := by
  rw [lorentzianConformalEqs_iff] at hconf
  dsimp only
  simp_rw [← signedErnst_neg_one]
  exact eq12a_signed_repaired (-1) (by norm_num) hf hψ hk hr hfp htwist
    (by linarith [hconf.1]) (by linarith [hconf.2])

/-- Repaired equation (14) in Riemannian signature, restoring the missing factor `r = p.1` on the
right-hand side (Section 2.1). -/
theorem riemannian_eq12a_repaired {f ω ψ k : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hψ : DifferentiableAt ℝ ψ p) (hk : DifferentiableAt ℝ k p)
    (hr : p.1 ≠ 0) (hfp : f p ≠ 0)
    (htwist : IsTwistPotential f ω ψ p) (hconf : RiemannianConformalEqs f ω k p) :
    let J' := fun q ↦ riemannianErnst (f q) (ψ q)
    let J'ℂ := fun q ↦ (J' q).map Complex.ofReal
    4 * Complex.I * partialW (fun q ↦ (k q : ℂ)) p =
      (p.1 : ℂ) * Matrix.trace (-(J'ℂ p)⁻¹ * partialWMat J' p * (J'ℂ p)⁻¹ * partialWMat J' p) := by
  rw [riemannianConformalEqs_iff] at hconf
  dsimp only
  simp_rw [← signedErnst_one]
  exact eq12a_signed_repaired 1 (by norm_num) hf hψ hk hr hfp htwist
    (by linarith [hconf.1]) (by linarith [hconf.2])

/-- Disproof of the literal compiled equation (14) without the factor `r` on the right-hand side:
the smooth static vacuum solution `f(r, z) = exp z`, `ω = 0`, `ψ = 0`, `k(r, z) = -r² / 8`
satisfies all standing Lorentzian vacuum, twist-potential, conformal-factor, and Yang equations
for every `r > 0`, yet at `p = (2, 0)` we have `4 i k_w = -1 ≠ -1 / 2 = Tr(-J'⁻¹ J'_w J'⁻¹ J'_w)`.
-/
theorem erratum_eq12a_missing_r :
    ∃ (f ω ψ k : ℝ × ℝ → ℝ) (p : ℝ × ℝ),
      0 < p.1 ∧ (∀ q, 0 < f q) ∧
      ContDiff ℝ ⊤ f ∧ ContDiff ℝ ⊤ ω ∧ ContDiff ℝ ⊤ ψ ∧ ContDiff ℝ ⊤ k ∧
      (∀ q, 0 < q.1 → LorentzianVacuumEqs f ω q) ∧
      (∀ q, 0 < q.1 → LorentzianConformalEqs f ω k q) ∧
      (∀ q, 0 < q.1 → IsTwistPotential f ω ψ q) ∧
      yangOp (fun q ↦ lorentzianErnst (f q) (ψ q)) p = 0 ∧
      let J' := fun q ↦ lorentzianErnst (f q) (ψ q)
      let J'ℂ := fun q ↦ (J' q).map Complex.ofReal
      4 * Complex.I * partialW (fun q ↦ (k q : ℂ)) p ≠
        Matrix.trace (-(J'ℂ p)⁻¹ * partialWMat J' p * (J'ℂ p)⁻¹ * partialWMat J' p) := by
  let f : ℝ × ℝ → ℝ := fun q ↦ Real.exp q.2
  let ω : ℝ × ℝ → ℝ := fun _ ↦ 0
  let ψ : ℝ × ℝ → ℝ := fun _ ↦ 0
  let k : ℝ × ℝ → ℝ := fun q ↦ -(q.1 ^ 2) / 8
  have hf_sm : ContDiff ℝ ⊤ f := Real.contDiff_exp.comp contDiff_snd
  have hk_sm : ContDiff ℝ ⊤ k := ((contDiff_fst.pow 2).neg).div_const 8
  have hvac_all : ∀ q : ℝ × ℝ, 0 < q.1 → LorentzianVacuumEqs f ω q := by
    intro q _
    rw [lorentzianVacuumEqs_iff]
    have hlog : (fun p : ℝ × ℝ ↦ Real.log (f p)) = fun p ↦ p.2 := funext fun p ↦ Real.log_exp p.2
    have hRp2 : partialR (fun p : ℝ × ℝ ↦ p.2) = fun _ ↦ 0 := by ext p; simp [partialR_def]
    have hZp2 : partialZ (fun p : ℝ × ℝ ↦ p.2) = fun _ ↦ 1 := by ext p; simp [partialZ_def]
    refine ⟨?_, ?_⟩
    · rw [hlog, cylLaplacian_def, hRp2, hZp2]
      simp [ω, partialR_def, partialZ_def]
    · simp [ω, partialR_def, partialZ_def]
  have hkR_all : ∀ q : ℝ × ℝ, partialR k q = -q.1 / 4 := fun q ↦ by
    rw [partialR_def]
    have hd := (((hasDerivAt_id q.1).pow 2).neg).div_const 8
    exact hd.deriv.trans (by simp [id_eq]; ring)
  have hkZ_all : ∀ q : ℝ × ℝ, partialZ k q = 0 := fun q ↦ by simp [k, partialZ_def]
  have hconf_all : ∀ q : ℝ × ℝ, 0 < q.1 → LorentzianConformalEqs f ω k q := by
    intro q _
    rw [lorentzianConformalEqs_iff]
    have hfR : partialR f q = 0 := by simp [f, partialR_def]
    have hfZ : partialZ f q = Real.exp q.2 := by
      rw [partialZ_def]; exact (Real.hasDerivAt_exp q.2).deriv
    have hωR : partialR ω q = 0 := by simp [ω, partialR_def]
    have hωZ : partialZ ω q = 0 := by simp [ω, partialZ_def]
    rw [hfR, hfZ, hkR_all q, hkZ_all q, hωR, hωZ]
    have hexp : Real.exp q.2 ≠ 0 := Real.exp_ne_zero q.2
    constructor <;> · dsimp only [f]; field_simp [hexp]; ring
  have htwist_all : ∀ q : ℝ × ℝ, IsTwistPotential f ω ψ q := fun q ↦ by
    rw [isTwistPotential_iff]; simp [ω, ψ, partialR_def, partialZ_def]
  refine ⟨f, ω, ψ, k, (2, 0), by norm_num, fun q ↦ Real.exp_pos q.2,
    hf_sm, contDiff_const, contDiff_const, hk_sm, hvac_all, hconf_all, fun q _ ↦ htwist_all q,
    ?_, ?_⟩
  · have hf2 : ContDiffAt ℝ 2 f (2, 0) := hf_sm.contDiffAt.of_le le_top
    have h02 : ContDiffAt ℝ 2 (fun _ : ℝ × ℝ ↦ (0 : ℝ)) (2, 0) :=
      contDiff_const.contDiffAt.of_le le_top
    exact yangOp_lorentzianErnst_eq_zero_of_twist hf2 h02 h02 (by norm_num) (by simp [f])
      (Filter.Eventually.of_forall htwist_all) (hvac_all (2, 0) (by norm_num))
  · intro J' J'ℂ h_lit
    have hf_d : DifferentiableAt ℝ f (2, 0) := (hf_sm.differentiable (by simp)) (2, 0)
    have hψ_d : DifferentiableAt ℝ ψ (2, 0) := differentiableAt_const 0
    have hk_d : DifferentiableAt ℝ k (2, 0) := (hk_sm.differentiable (by simp)) (2, 0)
    have hrep := lorentzian_eq12a_repaired hf_d hψ_d hk_d (by norm_num) (by simp [f])
      (htwist_all (2, 0)) (hconf_all (2, 0) (by norm_num))
    dsimp only at hrep
    have hval : 4 * Complex.I * partialW (fun q ↦ (k q : ℂ)) (2, 0) = -1 := by
      have h4 : 4 * Complex.I * partialW (fun q ↦ (k q : ℂ)) (2, 0) =
          2 * (2 * Complex.I * partialW (fun q ↦ (k q : ℂ)) (2, 0)) := by ring
      rw [h4, two_I_mul_partialW_ofReal hk_d, hkR_all (2, 0), hkZ_all (2, 0)]
      norm_num
    change 4 * Complex.I * partialW (fun q ↦ (k q : ℂ)) (2, 0) = _ at h_lit
    rw [← h_lit, hval] at hrep
    norm_num at hrep

end

end

end Papers.arxiv_2411_02096
