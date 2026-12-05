module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvise Sommariva, Marco Vianello, "Unisolvence of unsymmetric random Kansa collocation by
Gaussians and other analytic RBF vanishing at infinity", arXiv:2405.18550 (v1),
https://arxiv.org/abs/2405.18550v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.InnerProductSpace.Laplacian

import PaperLib.NumericalAnalysis.ScatteredData.RadialLaplacian
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Unsymmetric Kansa Collocation Setup and Bordered Matrix Analysis

This module formalizes the unsymmetric Kansa radial basis function (RBF) collocation setup for the
Poisson equation with Dirichlet boundary conditions, corresponding to Section 1 (Eqs. (1)–(6)) and
the bordered-matrix inductive step of Section 2 in `arXiv:2405.18550v1`:

1. **Scaled radial basis and trial functions (`Papers.arxiv_2405_18550.kansaBasis`,
   `Papers.arxiv_2405_18550.kansaTrial`)**: shifted-scaled radial profiles `P ↦ φ (ε * ‖P - A‖)`,
   symmetry,
   global `C²` regularity when `φ ∈ C²([0, ∞))` with `φ'₊(0) = 0`, Laplacian translation and
   diagonal constancy, and linearity of `Δ` on Kansa trial functions `u_N`.
2. **Kansa block collocation matrix (`Papers.arxiv_2405_18550.kansaMatrix`)**: the `(n + m) × (n +
m)` block
   matrix `K_N = [ΔΦ ΔΨ; Φ Ψ]`, its block-entry API, equivalence of `K_N *ᵥ Sum.elim c d` with
   the discretized Dirichlet–Poisson collocation system, and unique solvability whenever
   `det K_N ≠ 0`.
3. **Interpolation matrix and bordered determinant analysis
(`Papers.arxiv_2405_18550.rbfInterpMatrix`,
   `Papers.arxiv_2405_18550.borderKansaMatrix`)**: the `n = 0` reduction `det K_0 = det V_m`, the
   determinant identity `det K_{n+1} = det K(P_{n+1})` for `Fin.snoc`, joint continuity in
   `(P, x)`, real-analyticity on `(Set.range P ∪ Set.range Q)ᶜ`, and the limit along
   `Filter.cocompact E`.

## Main declarations

* `Papers.arxiv_2405_18550.kansaBasis`, `Papers.arxiv_2405_18550.kansaBasis_def`,
  `Papers.arxiv_2405_18550.kansaBasis_self`,
  `Papers.arxiv_2405_18550.kansaBasis_comm`, `Papers.arxiv_2405_18550.contDiff_kansaBasis`,
  `Papers.arxiv_2405_18550.kansaBasis_laplacian_eq_zero_center`,
  `Papers.arxiv_2405_18550.laplacian_kansaBasis_self_eq_const`,
  `Papers.arxiv_2405_18550.laplacian_kansaBasis_self_of_tendsto_add_div`,
  `Papers.arxiv_2405_18550.laplacian_kansaBasis_comm`,
  `Papers.arxiv_2405_18550.analyticOnNhd_kansaBasis`,
  `Papers.arxiv_2405_18550.analyticOnNhd_laplacian_kansaBasis`,
  `Papers.arxiv_2405_18550.tendsto_kansaBasis_cocompact`,
  `Papers.arxiv_2405_18550.tendsto_laplacian_kansaBasis_cocompact`
* `Papers.arxiv_2405_18550.kansaTrial`, `Papers.arxiv_2405_18550.kansaTrial_def`,
  `Papers.arxiv_2405_18550.contDiff_kansaTrial`,
  `Papers.arxiv_2405_18550.laplacian_kansaTrial`
* `Papers.arxiv_2405_18550.kansaMatrix`, `Papers.arxiv_2405_18550.kansaMatrix_def`,
  `Papers.arxiv_2405_18550.kansaMatrix_inl_inl`,
  `Papers.arxiv_2405_18550.kansaMatrix_inl_inr`, `Papers.arxiv_2405_18550.kansaMatrix_inr_inl`,
  `Papers.arxiv_2405_18550.kansaMatrix_inr_inr`,
  `Papers.arxiv_2405_18550.kansaMatrix_mulVec_elim`,
  `Papers.arxiv_2405_18550.kansaMatrix_mulVec_eq_iff`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_of_det_ne_zero`
* `Papers.arxiv_2405_18550.rbfInterpMatrix`, `Papers.arxiv_2405_18550.rbfInterpMatrix_def`,
  `Papers.arxiv_2405_18550.rbfInterpMatrix_apply`,
  `Papers.arxiv_2405_18550.det_kansaMatrix_zero`
* `Papers.arxiv_2405_18550.borderKansaMatrix`, `Papers.arxiv_2405_18550.borderKansaMatrix_def`,
  `Papers.arxiv_2405_18550.borderKansaMatrix_inl_inl`,
  `Papers.arxiv_2405_18550.borderKansaMatrix_inl_inr`,
  `Papers.arxiv_2405_18550.borderKansaMatrix_inr_inl`,
  `Papers.arxiv_2405_18550.borderKansaMatrix_inr_inr`,
  `Papers.arxiv_2405_18550.det_kansaMatrix_snoc_eq_det_borderKansaMatrix`,
  `Papers.arxiv_2405_18550.continuous_det_borderKansaMatrix_prod`,
  `Papers.arxiv_2405_18550.continuous_det_kansaMatrix`,
  `Papers.arxiv_2405_18550.analyticOnNhd_det_borderKansaMatrix`,
  `Papers.arxiv_2405_18550.tendsto_det_borderKansaMatrix_cocompact`

## Source correspondence

`main.tex` (`arXiv:2405.18550v1`):
* Section 1 (`\label{poisson}`, lines 70–136):
  `Papers.arxiv_2405_18550.kansaBasis`,
  `Papers.arxiv_2405_18550.kansaTrial`, `Papers.arxiv_2405_18550.kansaMatrix`,
  `Papers.arxiv_2405_18550.kansaMatrix_mulVec_elim`,
  `Papers.arxiv_2405_18550.kansaCollocation_existsUnique_of_det_ne_zero`.
* Section 2 (Theorem 1 setup and bordered matrix `K(P)`, lines 143–196):
  `Papers.arxiv_2405_18550.rbfInterpMatrix`, `Papers.arxiv_2405_18550.det_kansaMatrix_zero`,
  `Papers.arxiv_2405_18550.borderKansaMatrix`,
  `Papers.arxiv_2405_18550.det_kansaMatrix_snoc_eq_det_borderKansaMatrix`,
  `Papers.arxiv_2405_18550.continuous_det_borderKansaMatrix_prod`,
  `Papers.arxiv_2405_18550.analyticOnNhd_det_borderKansaMatrix`,
  `Papers.arxiv_2405_18550.tendsto_det_borderKansaMatrix_cocompact`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Laplacian Matrix

namespace Papers.arxiv_2405_18550

/-! ### 1. Scaled Radial Basis and Kansa Trial Function -/

section BasisAndTrial

/-- The scaled radial basis function centered at `A : E` and evaluated at `P : E`:
`φ (ε * ‖P - A‖)` (`main.tex`, Section 1, Equations (3)–(4), `\label{phij}` and `\label{psik}`). -/
noncomputable def kansaBasis {E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) (A P : E) : ℝ :=
  φ (ε * ‖P - A‖)

/-- Definitional formula for `Papers.arxiv_2405_18550.kansaBasis`. -/
theorem kansaBasis_def {E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) (A P : E) :
    kansaBasis φ ε A P = φ (ε * ‖P - A‖) := rfl

/-- Evaluating `kansaBasis φ ε A` at its own center yields `φ 0`. -/
@[simp, grind =]
theorem kansaBasis_self {E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) (A : E) :
    kansaBasis φ ε A A = φ 0 := by
  simp [kansaBasis_def]

/-- Center-evaluation symmetry of `kansaBasis`: `φ_A(B) = φ_B(A)`. -/
theorem kansaBasis_comm {E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) (A B : E) :
    kansaBasis φ ε A B = kansaBasis φ ε B A := by
  rw [kansaBasis_def, kansaBasis_def, norm_sub_rev]

/-- Global `C²` regularity of `kansaBasis φ ε A` when `φ` is `C²` on `[0, ∞)` with vanishing
right derivative at `0` and `0 < ε`. -/
theorem contDiff_kansaBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0)
    {ε : ℝ} (hε : 0 < ε) (A : E) :
    ContDiff ℝ 2 (kansaBasis φ ε A) := by
  have hfun : kansaBasis φ ε A = fun P : E ↦ φ (ε * ‖P - A‖) :=
    funext (kansaBasis_def φ ε A)
  rw [hfun]
  exact hφ.contDiff_comp_mul_norm_sub hφ0 hε A

/-- Translation identity for the Laplacian of `kansaBasis`:
`Δ (kansaBasis φ ε A) P = Δ (fun z : E ↦ φ (ε * ‖z‖)) (P - A)`. -/
theorem kansaBasis_laplacian_eq_zero_center {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) (A P : E) :
    Δ (kansaBasis φ ε A) P = Δ (fun z : E ↦ φ (ε * ‖z‖)) (P - A) := by
  have hfun : kansaBasis φ ε A = fun Q : E ↦ (fun z : E ↦ φ (ε * ‖z‖)) (Q + (-A)) := by
    ext Q
    rw [kansaBasis_def, ← sub_eq_add_neg]
  rw [hfun, congrFun (TauCeti.laplacian_comp_add_right (fun z : E ↦ φ (ε * ‖z‖)) (-A)) P,
    ← sub_eq_add_neg]

/-- Diagonal constancy of the Laplacian of `kansaBasis`:
`Δ (kansaBasis φ ε x) x = Δ (fun z : E ↦ φ (ε * ‖z‖)) 0`. -/
theorem laplacian_kansaBasis_self_eq_const {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) (x : E) :
    Δ (kansaBasis φ ε x) x = Δ (fun z : E ↦ φ (ε * ‖z‖)) 0 := by
  rw [kansaBasis_laplacian_eq_zero_center, sub_self]

/-- Center-evaluation symmetry of the Laplacian of `kansaBasis`:
`Δ (kansaBasis φ ε A) B = Δ (kansaBasis φ ε B) A`. -/
theorem laplacian_kansaBasis_comm {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) (A B : E) :
    Δ (kansaBasis φ ε A) B = Δ (kansaBasis φ ε B) A := by
  have hA : kansaBasis φ ε A = fun P : E ↦ φ (ε * ‖P - A‖) := funext (kansaBasis_def φ ε A)
  have hB : kansaBasis φ ε B = fun P : E ↦ φ (ε * ‖P - B‖) := funext (kansaBasis_def φ ε B)
  rw [hA, hB]
  exact ContDiffOn.laplacian_comp_mul_norm_sub_comm φ ε A B

/-- Value of the Laplacian of `kansaBasis φ ε A` at its own center `A`, expressed in terms of the
radial limit `L = lim_{r → 0⁺} (φ''(r) + φ'(r)/r)`. -/
theorem laplacian_kansaBasis_self_of_tendsto_add_div {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) (A : E) :
    Δ (kansaBasis φ ε A) A = ε ^ 2 * ((Module.finrank ℝ E : ℝ) / 2) * L := by
  have hfun : kansaBasis φ ε A = fun P : E ↦ φ (ε * ‖P - A‖) := funext (kansaBasis_def φ ε A)
  rw [hfun]
  exact hφ.laplacian_comp_mul_norm_sub_self_of_tendsto_add_div hL hε A

/-- Off-center real-analyticity of `kansaBasis φ ε A` on `{A}ᶜ` when `φ` is real-analytic on
`(0, ∞)` and `0 < ε`. -/
theorem analyticOnNhd_kansaBasis {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → ℝ} (hφ : AnalyticOnNhd ℝ φ (Ioi 0)) {ε : ℝ} (hε : 0 < ε) (A : E) :
    AnalyticOnNhd ℝ (kansaBasis φ ε A) {A}ᶜ := by
  have hfun : kansaBasis φ ε A = fun x : E ↦ φ (ε * ‖x - A‖) := funext (kansaBasis_def φ ε A)
  rw [hfun]
  exact hφ.comp_mul_norm_sub hε A

/-- Off-center real-analyticity of `Δ (kansaBasis φ ε A)` on `{A}ᶜ` when `φ` is real-analytic on
`(0, ∞)` and `0 < ε`. -/
theorem analyticOnNhd_laplacian_kansaBasis {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Ioi 0)) {ε : ℝ} (hε : 0 < ε) (A : E) :
    AnalyticOnNhd ℝ (Δ (kansaBasis φ ε A)) {A}ᶜ := by
  have hfun : kansaBasis φ ε A = fun x : E ↦ φ (ε * ‖x - A‖) := funext (kansaBasis_def φ ε A)
  rw [hfun]
  exact hφ.laplacian_comp_mul_norm_sub hε A

/-- Decay of `kansaBasis φ ε A` along `Filter.cocompact E` when `φ(r) → 0` as `r → ∞` and
`0 < ε` (`main.tex`, Section 2, Equation (7)). -/
theorem tendsto_kansaBasis_cocompact {E : Type*} [NormedAddCommGroup E] [ProperSpace E]
    {φ : ℝ → ℝ} (hφ : Tendsto φ atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) (A : E) :
    Tendsto (kansaBasis φ ε A) (cocompact E) (𝓝 0) := by
  have hfun : kansaBasis φ ε A = fun x : E ↦ φ (ε * ‖x - A‖) := funext (kansaBasis_def φ ε A)
  rw [hfun]
  exact ContDiffOn.tendsto_comp_mul_norm_sub_cocompact hφ hε A

/-- Decay of `Δ (kansaBasis φ ε A)` along `Filter.cocompact E` when `φ` is `C²` on `[0, ∞)`,
`φ''(r) + φ'(r)/r → 0` as `r → ∞`, and `0 < ε` (`main.tex`, Section 2, Equation (7)). -/
theorem tendsto_laplacian_kansaBasis_cocompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hlim : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) (A : E) :
    Tendsto (Δ (kansaBasis φ ε A)) (cocompact E) (𝓝 0) := by
  have hfun : kansaBasis φ ε A = fun x : E ↦ φ (ε * ‖x - A‖) := funext (kansaBasis_def φ ε A)
  rw [hfun]
  exact hφ.tendsto_laplacian_comp_mul_norm_sub_cocompact hlim hε A

/-- The unsymmetric Kansa collocation trial function `u_N` formed from interior centers
`P : Fin n → E`, boundary centers `Q : Fin m → E`, and coefficient vectors `c : Fin n → ℝ`,
`d : Fin m → ℝ` (`main.tex`, Section 1, Equation (2)). -/
noncomputable def kansaTrial {E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (c : Fin n → ℝ) (d : Fin m → ℝ) (x : E) : ℝ :=
  ∑ j, c j * kansaBasis φ ε (P j) x + ∑ k, d k * kansaBasis φ ε (Q k) x

/-- Definitional formula for `Papers.arxiv_2405_18550.kansaTrial`. -/
theorem kansaTrial_def {E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (c : Fin n → ℝ) (d : Fin m → ℝ) (x : E) :
    kansaTrial φ ε P Q c d x =
      ∑ j, c j * kansaBasis φ ε (P j) x + ∑ k, d k * kansaBasis φ ε (Q k) x := rfl

/-- Global `C²` regularity of the Kansa trial function `kansaTrial φ ε P Q c d` when `φ` is `C²`
on `[0, ∞)` with `derivWithin φ (Set.Ici 0) 0 = 0` and `0 < ε`. -/
theorem contDiff_kansaTrial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0)
    {ε : ℝ} (hε : 0 < ε) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (c : Fin n → ℝ) (d : Fin m → ℝ) :
    ContDiff ℝ 2 (kansaTrial φ ε P Q c d) := by
  have hfun : kansaTrial φ ε P Q c d =
      (fun x : E ↦ ∑ j, c j * kansaBasis φ ε (P j) x) +
        (fun x : E ↦ ∑ k, d k * kansaBasis φ ε (Q k) x) := by
    ext x
    exact kansaTrial_def φ ε P Q c d x
  rw [hfun]
  exact (ContDiff.sum fun j _ ↦ contDiff_const.mul (contDiff_kansaBasis hφ hφ0 hε (P j))).add
    (ContDiff.sum fun k _ ↦ contDiff_const.mul (contDiff_kansaBasis hφ hφ0 hε (Q k)))

private lemma laplacian_sum_mul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {κ : Type*} (s : Finset κ) (a : κ → ℝ) (g : κ → E → ℝ) (x : E)
    (hg : ∀ i ∈ s, ContDiffAt ℝ 2 (g i) x) :
    Δ (fun y : E ↦ ∑ i ∈ s, a i * g i y) x = ∑ i ∈ s, a i * Δ (g i) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    simp [InnerProductSpace.laplacian_const]
  | @insert b t hb ih =>
    have hgb : ContDiffAt ℝ 2 (g b) x := hg b (Finset.mem_insert_self b t)
    have hgt : ∀ i ∈ t, ContDiffAt ℝ 2 (g i) x := fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    have h1 : ContDiffAt ℝ 2 (a b • g b) x := contDiffAt_const.smul hgb
    have h2 : ContDiffAt ℝ 2 (fun y : E ↦ ∑ i ∈ t, a i * g i y) x :=
      ContDiffAt.sum fun i hi ↦ contDiffAt_const.mul (hgt i hi)
    have hfun : (fun y : E ↦ ∑ i ∈ insert b t, a i * g i y) =
        (a b • g b) + fun y : E ↦ ∑ i ∈ t, a i * g i y := by
      ext y
      simp [Finset.sum_insert hb, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hfun, h1.laplacian_add h2, InnerProductSpace.laplacian_smul (a b) hgb, smul_eq_mul,
      ih hgt, Finset.sum_insert hb]

/-- Linearity of the Laplacian on `kansaTrial φ ε P Q c d` when `φ` is `C²` on `[0, ∞)` with
`derivWithin φ (Set.Ici 0) 0 = 0` and `0 < ε`. -/
theorem laplacian_kansaTrial {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) {ε : ℝ} (hε : 0 < ε) {n m : ℕ}
    (P : Fin n → E) (Q : Fin m → E) (c : Fin n → ℝ) (d : Fin m → ℝ) (x : E) :
    Δ (kansaTrial φ ε P Q c d) x =
      ∑ j, c j * Δ (kansaBasis φ ε (P j)) x + ∑ k, d k * Δ (kansaBasis φ ε (Q k)) x := by
  have hcP : ∀ j ∈ Finset.univ, ContDiffAt ℝ 2 (kansaBasis φ ε (P j)) x :=
    fun j _ ↦ (contDiff_kansaBasis hφ hφ0 hε (P j)).contDiffAt
  have hcQ : ∀ k ∈ Finset.univ, ContDiffAt ℝ 2 (kansaBasis φ ε (Q k)) x :=
    fun k _ ↦ (contDiff_kansaBasis hφ hφ0 hε (Q k)).contDiffAt
  have hs1 : ContDiffAt ℝ 2 (fun y : E ↦ ∑ j, c j * kansaBasis φ ε (P j) y) x :=
    ContDiffAt.sum fun j hj ↦ contDiffAt_const.mul (hcP j hj)
  have hs2 : ContDiffAt ℝ 2 (fun y : E ↦ ∑ k, d k * kansaBasis φ ε (Q k) y) x :=
    ContDiffAt.sum fun k hk ↦ contDiffAt_const.mul (hcQ k hk)
  have hfun : kansaTrial φ ε P Q c d =
      (fun y : E ↦ ∑ j, c j * kansaBasis φ ε (P j) y) +
        (fun y : E ↦ ∑ k, d k * kansaBasis φ ε (Q k) y) := by
    ext y
    exact kansaTrial_def φ ε P Q c d y
  rw [hfun, hs1.laplacian_add hs2, laplacian_sum_mul Finset.univ c _ x hcP,
    laplacian_sum_mul Finset.univ d _ x hcQ]

end BasisAndTrial

/-! ### 2. Kansa Block Collocation Matrix and Discretized System -/

section CollocationMatrix

/-- The `(n + m) × (n + m)` unsymmetric Kansa collocation block matrix `[ΔΦ ΔΨ; Φ Ψ]` for
interior collocation points `P : Fin n → E` and boundary collocation points `Q : Fin m → E`
(`main.tex`, Section 1, Equation (6)). -/
noncomputable def kansaMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j ↦ Δ (kansaBasis φ ε (P j)) (P i))
    (Matrix.of fun i k ↦ Δ (kansaBasis φ ε (Q k)) (P i))
    (Matrix.of fun h j ↦ kansaBasis φ ε (P j) (Q h))
    (Matrix.of fun h k ↦ kansaBasis φ ε (Q k) (Q h))

/-- Definitional formula for `Papers.arxiv_2405_18550.kansaMatrix`. -/
theorem kansaMatrix_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E) :
    kansaMatrix φ ε P Q =
      Matrix.fromBlocks
        (Matrix.of fun i j ↦ Δ (kansaBasis φ ε (P j)) (P i))
        (Matrix.of fun i k ↦ Δ (kansaBasis φ ε (Q k)) (P i))
        (Matrix.of fun h j ↦ kansaBasis φ ε (P j) (Q h))
        (Matrix.of fun h k ↦ kansaBasis φ ε (Q k) (Q h)) := rfl

@[simp, grind =]
theorem kansaMatrix_inl_inl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (i j : Fin n) :
    kansaMatrix φ ε P Q (Sum.inl i) (Sum.inl j) = Δ (kansaBasis φ ε (P j)) (P i) := rfl

@[simp, grind =]
theorem kansaMatrix_inl_inr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (i : Fin n) (k : Fin m) :
    kansaMatrix φ ε P Q (Sum.inl i) (Sum.inr k) = Δ (kansaBasis φ ε (Q k)) (P i) := rfl

@[simp, grind =]
theorem kansaMatrix_inr_inl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (h : Fin m) (j : Fin n) :
    kansaMatrix φ ε P Q (Sum.inr h) (Sum.inl j) = kansaBasis φ ε (P j) (Q h) := rfl

@[simp, grind =]
theorem kansaMatrix_inr_inr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (h k : Fin m) :
    kansaMatrix φ ε P Q (Sum.inr h) (Sum.inr k) = kansaBasis φ ε (Q k) (Q h) := rfl

/-- Action of `kansaMatrix φ ε P Q` on the concatenated coefficient vector `Sum.elim c d`,
producing `Δ (kansaTrial φ ε P Q c d) (P i)` on `Sum.inl i` and `kansaTrial φ ε P Q c d (Q h)`
on `Sum.inr h`. -/
theorem kansaMatrix_mulVec_elim {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) {ε : ℝ} (hε : 0 < ε) {n m : ℕ}
    (P : Fin n → E) (Q : Fin m → E) (c : Fin n → ℝ) (d : Fin m → ℝ) :
    kansaMatrix φ ε P Q *ᵥ Sum.elim c d =
      Sum.elim (fun i ↦ Δ (kansaTrial φ ε P Q c d) (P i))
        (fun h ↦ kansaTrial φ ε P Q c d (Q h)) := by
  ext row
  cases row with
  | inl i =>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, kansaMatrix_inl_inl,
      kansaMatrix_inl_inr, Sum.elim_inl, Sum.elim_inr]
    rw [laplacian_kansaTrial hφ hφ0 hε P Q c d (P i)]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  | inr h =>
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, kansaMatrix_inr_inl,
      kansaMatrix_inr_inr, Sum.elim_inl, Sum.elim_inr, kansaTrial_def]
    congr 1 <;> refine Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Equivalence between the matrix equation `kansaMatrix φ ε P Q *ᵥ Sum.elim c d = Sum.elim r₁ r₂`
and the pointwise collocation equations for `kansaTrial φ ε P Q c d`. -/
theorem kansaMatrix_mulVec_eq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hφ0 : derivWithin φ (Ici 0) 0 = 0) {ε : ℝ} (hε : 0 < ε) {n m : ℕ}
    (P : Fin n → E) (Q : Fin m → E) (c r₁ : Fin n → ℝ) (d r₂ : Fin m → ℝ) :
    kansaMatrix φ ε P Q *ᵥ Sum.elim c d = Sum.elim r₁ r₂ ↔
      (∀ i, Δ (kansaTrial φ ε P Q c d) (P i) = r₁ i) ∧
        ∀ h, kansaTrial φ ε P Q c d (Q h) = r₂ h := by
  rw [kansaMatrix_mulVec_elim hφ hφ0 hε P Q c d]
  constructor
  · intro heq
    exact ⟨fun i ↦ congrFun heq (Sum.inl i), fun h ↦ congrFun heq (Sum.inr h)⟩
  · rintro ⟨h1, h2⟩
    ext row
    cases row with
    | inl i => exact h1 i
    | inr h => exact h2 h

/-- **Unisolvence of Kansa collocation**: when `(kansaMatrix φ ε P Q).det ≠ 0`, for any forcing
`f : E → ℝ` and boundary data `g : E → ℝ` (`main.tex`, Equations (1), (5), and (6)), there
exists a unique
coefficient pair `(c, d)` such that `kansaTrial φ ε P Q c d` solves the discretized
Poisson–Dirichlet collocation system at `P` and `Q`. -/
theorem kansaCollocation_existsUnique_of_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0) {ε : ℝ} (hε : 0 < ε)
    {n m : ℕ} {P : Fin n → E} {Q : Fin m → E} (hdet : (kansaMatrix φ ε P Q).det ≠ 0)
    (f g : E → ℝ) :
    ∃! cd : (Fin n → ℝ) × (Fin m → ℝ),
      (∀ i, Δ (kansaTrial φ ε P Q cd.1 cd.2) (P i) = f (P i)) ∧
        ∀ h, kansaTrial φ ε P Q cd.1 cd.2 (Q h) = g (Q h) := by
  let M := kansaMatrix φ ε P Q
  have hunit : IsUnit M := (Matrix.isUnit_iff_isUnit_det M).mpr hdet.isUnit
  let rhs : Fin n ⊕ Fin m → ℝ := Sum.elim (fun i ↦ f (P i)) (fun h ↦ g (Q h))
  let v : Fin n ⊕ Fin m → ℝ := M⁻¹ *ᵥ rhs
  have hMv : M *ᵥ Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = rhs := by
    have hv : Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) = v := by
      ext k
      cases k <;> rfl
    rw [hv]
    dsimp [v]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hdet.isUnit, Matrix.one_mulVec]
  refine ⟨(v ∘ Sum.inl, v ∘ Sum.inr), ?_, ?_⟩
  · exact (kansaMatrix_mulVec_eq_iff hφ hφ0 hε P Q (v ∘ Sum.inl) _ (v ∘ Sum.inr) _).mp hMv
  · rintro ⟨c', d'⟩ hsol
    have hMc : M *ᵥ Sum.elim c' d' = rhs :=
      (kansaMatrix_mulVec_eq_iff hφ hφ0 hε P Q c' _ d' _).mpr hsol
    have hinj := (Matrix.mulVec_injective_iff_isUnit (A := M)).mpr hunit (hMc.trans hMv.symm)
    ext i
    · exact congrFun hinj (Sum.inl i)
    · exact congrFun hinj (Sum.inr i)

end CollocationMatrix

/-! ### 3. Interpolation Matrix, Bordered Matrix, and Inductive Step Analysis -/

section BorderedMatrix

/-- The `m × m` radial basis interpolation matrix `V_m` with entries
`V_m (h, k) = kansaBasis φ ε (Q k) (Q h)`. -/
noncomputable def rbfInterpMatrix {E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) {m : ℕ} (Q : Fin m → E) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun h k ↦ kansaBasis φ ε (Q k) (Q h)

/-- Definitional formula for `Papers.arxiv_2405_18550.rbfInterpMatrix`. -/
theorem rbfInterpMatrix_def {E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) {m : ℕ} (Q : Fin m → E) :
    rbfInterpMatrix φ ε Q = Matrix.of fun h k ↦ kansaBasis φ ε (Q k) (Q h) := rfl

@[simp, grind =]
theorem rbfInterpMatrix_apply {E : Type*} [SeminormedAddCommGroup E]
    (φ : ℝ → ℝ) (ε : ℝ) {m : ℕ} (Q : Fin m → E) (h k : Fin m) :
    rbfInterpMatrix φ ε Q h k = kansaBasis φ ε (Q k) (Q h) := rfl

/-- Base case `n = 0` for the Kansa determinant: when there are no interior collocation points,
`(kansaMatrix φ ε P Q).det = (rbfInterpMatrix φ ε Q).det`. -/
theorem det_kansaMatrix_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {m : ℕ} (P : Fin 0 → E) (Q : Fin m → E) :
    (kansaMatrix φ ε P Q).det = (rbfInterpMatrix φ ε Q).det := by
  have hmat : kansaMatrix φ ε P Q =
      Matrix.fromBlocks
        (Matrix.of fun i j ↦ Δ (kansaBasis φ ε (P j)) (P i))
        (Matrix.of fun i k ↦ Δ (kansaBasis φ ε (Q k)) (P i))
        (0 : Matrix (Fin m) (Fin 0) ℝ)
        (rbfInterpMatrix φ ε Q) := by
    ext r c
    cases r with
    | inl i => exact i.elim0
    | inr h =>
      cases c with
      | inl j => exact j.elim0
      | inr k => simp [kansaMatrix_inr_inr, rbfInterpMatrix_apply]
  rw [hmat, Matrix.det_fromBlocks_zero₂₁, Matrix.det_isEmpty, one_mul]

/-- The `(n + m + 1) × (n + m + 1)` bordered Kansa matrix `K(x)` obtained by bordering
`kansaMatrix φ ε P Q` with the row and column evaluations corresponding to an additional interior
point `x : E`. -/
noncomputable def borderKansaMatrix {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (x : E) : Matrix ((Fin n ⊕ Fin m) ⊕ Unit) ((Fin n ⊕ Fin m) ⊕ Unit) ℝ :=
  Matrix.fromBlocks
    (kansaMatrix φ ε P Q)
    (Matrix.of fun r _ ↦ Sum.elim (fun i ↦ Δ (kansaBasis φ ε (P i)) x)
      (fun h ↦ kansaBasis φ ε (Q h) x) r)
    (Matrix.of fun _ c ↦ Sum.elim (fun j ↦ Δ (kansaBasis φ ε (P j)) x)
      (fun k ↦ Δ (kansaBasis φ ε (Q k)) x) c)
    (Matrix.of fun _ _ ↦ Δ (kansaBasis φ ε x) x)

/-- Definitional formula for `Papers.arxiv_2405_18550.borderKansaMatrix`. -/
theorem borderKansaMatrix_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (x : E) :
    borderKansaMatrix φ ε P Q x =
      Matrix.fromBlocks
        (kansaMatrix φ ε P Q)
        (Matrix.of fun r _ ↦ Sum.elim (fun i ↦ Δ (kansaBasis φ ε (P i)) x)
          (fun h ↦ kansaBasis φ ε (Q h) x) r)
        (Matrix.of fun _ c ↦ Sum.elim (fun j ↦ Δ (kansaBasis φ ε (P j)) x)
          (fun k ↦ Δ (kansaBasis φ ε (Q k)) x) c)
        (Matrix.of fun _ _ ↦ Δ (kansaBasis φ ε x) x) := rfl

@[simp, grind =]
theorem borderKansaMatrix_inl_inl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (x : E) (r c : Fin n ⊕ Fin m) :
    borderKansaMatrix φ ε P Q x (Sum.inl r) (Sum.inl c) = kansaMatrix φ ε P Q r c := rfl

@[simp, grind =]
theorem borderKansaMatrix_inl_inr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (x : E) (r : Fin n ⊕ Fin m) (u : Unit) :
    borderKansaMatrix φ ε P Q x (Sum.inl r) (Sum.inr u) =
      Sum.elim (fun i ↦ Δ (kansaBasis φ ε (P i)) x)
        (fun h ↦ kansaBasis φ ε (Q h) x) r := rfl

@[simp, grind =]
theorem borderKansaMatrix_inr_inl {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (x : E) (u : Unit) (c : Fin n ⊕ Fin m) :
    borderKansaMatrix φ ε P Q x (Sum.inr u) (Sum.inl c) =
      Sum.elim (fun j ↦ Δ (kansaBasis φ ε (P j)) x)
        (fun k ↦ Δ (kansaBasis φ ε (Q k)) x) c := rfl

@[simp, grind =]
theorem borderKansaMatrix_inr_inr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E)
    (x : E) (u v : Unit) :
    borderKansaMatrix φ ε P Q x (Sum.inr u) (Sum.inr v) = Δ (kansaBasis φ ε x) x := rfl

private def snocSumEquiv (n m : ℕ) : Fin (n + 1) ⊕ Fin m ≃ (Fin n ⊕ Fin m) ⊕ Unit where
  toFun := Sum.elim
    (Fin.lastCases (Sum.inr ()) fun i ↦ Sum.inl (Sum.inl i))
    (fun h ↦ Sum.inl (Sum.inr h))
  invFun := Sum.elim
    (Sum.elim (fun i ↦ Sum.inl i.castSucc) (fun h ↦ Sum.inr h))
    (fun _ ↦ Sum.inl (Fin.last n))
  left_inv x := by
    rcases x with i | h
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
    · simp
  right_inv y := by
    rcases y with (i | h) | u
    · simp
    · simp
    · simp

/-- **Inductive determinant identity**: appending an interior collocation point `x` via `Fin.snoc`
gives a matrix `kansaMatrix φ ε (Fin.snoc P x) Q` whose determinant equals that of the bordered
matrix `borderKansaMatrix φ ε P Q x`. -/
theorem det_kansaMatrix_snoc_eq_det_borderKansaMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (φ : ℝ → ℝ) (ε : ℝ) {n m : ℕ}
    (P : Fin n → E) (Q : Fin m → E) (x : E) :
    (kansaMatrix φ ε (Fin.snoc P x) Q).det = (borderKansaMatrix φ ε P Q x).det := by
  let e := snocSumEquiv n m
  rw [← Matrix.det_reindex_self e (kansaMatrix φ ε (Fin.snoc P x) Q)]
  congr 1
  ext r c
  rcases r with (i | h) | u <;> rcases c with (j | k) | v
  · simp [e, snocSumEquiv, Fin.snoc_castSucc]
  · simp [e, snocSumEquiv, Fin.snoc_castSucc]
  · simp [e, snocSumEquiv, Fin.snoc_castSucc, Fin.snoc_last, laplacian_kansaBasis_comm]
  · simp [e, snocSumEquiv, Fin.snoc_castSucc]
  · simp [e, snocSumEquiv]
  · simp [e, snocSumEquiv, Fin.snoc_last, kansaBasis_comm]
  · simp [e, snocSumEquiv, Fin.snoc_castSucc, Fin.snoc_last]
  · simp [e, snocSumEquiv, Fin.snoc_last]
  · simp [e, snocSumEquiv, Fin.snoc_last]

private lemma continuous_kansaBasis_comp {E X : Type*} [NormedAddCommGroup E] [TopologicalSpace X]
    {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Ici 0)) {ε : ℝ} (hε : 0 < ε)
    {f g : X → E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun q : X ↦ kansaBasis φ ε (f q) (g q) := by
  have hfun : (fun q : X ↦ kansaBasis φ ε (f q) (g q)) =
      fun q : X ↦ φ (ε * ‖g q - f q‖) := by
    ext q
    exact kansaBasis_def φ ε (f q) (g q)
  rw [hfun]
  refine hφ.comp_continuous (continuous_const.mul (hg.sub hf).norm) fun q ↦ ?_
  exact mul_nonneg hε.le (norm_nonneg _)

private lemma continuous_laplacian_kansaBasis_comp {E X : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace X]
    {φ : ℝ → ℝ} (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0)
    {ε : ℝ} (hε : 0 < ε) {f g : X → E} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun q : X ↦ Δ (kansaBasis φ ε (f q)) (g q) := by
  have hfun : (fun q : X ↦ Δ (kansaBasis φ ε (f q)) (g q)) =
      fun q : X ↦ Δ (fun z : E ↦ φ (ε * ‖z‖)) (g q - f q) := by
    ext q
    exact kansaBasis_laplacian_eq_zero_center φ ε (f q) (g q)
  rw [hfun]
  have hcd : ContDiff ℝ 2 (fun z : E ↦ φ (ε * ‖z‖)) := by
    have h0 : (fun z : E ↦ φ (ε * ‖z‖)) = fun z : E ↦ φ (ε * ‖z - 0‖) := by
      ext z
      rw [sub_zero]
    rw [h0]
    exact hφ.contDiff_comp_mul_norm_sub hφ0 hε 0
  exact hcd.continuous_laplacian.comp (hg.sub hf)

/-- **Joint continuity of the Kansa collocation determinant**: when `φ` is `C²` on `[0, ∞)` with
`derivWithin φ (Set.Ici 0) 0 = 0` and `0 < ε`, the map `P ↦ det (kansaMatrix φ ε P Q)` is
continuous on `Fin n → E`. -/
theorem continuous_det_kansaMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0) {ε : ℝ} (hε : 0 < ε)
    {n m : ℕ} (Q : Fin m → E) :
    Continuous (fun P : Fin n → E ↦ (kansaMatrix φ ε P Q).det) := by
  refine Continuous.matrix_det (continuous_matrix fun r c ↦ ?_)
  rcases r with i | h <;> rcases c with j | k
  · simp only [kansaMatrix_inl_inl]
    exact continuous_laplacian_kansaBasis_comp hφ hφ0 hε (continuous_apply j) (continuous_apply i)
  · simp only [kansaMatrix_inl_inr]
    exact continuous_laplacian_kansaBasis_comp hφ hφ0 hε continuous_const (continuous_apply i)
  · simp only [kansaMatrix_inr_inl]
    exact continuous_kansaBasis_comp hφ.continuousOn hε (continuous_apply j) continuous_const
  · simp only [kansaMatrix_inr_inr]
    exact continuous_const

/-- **Joint continuity of the bordered Kansa determinant**: when `φ` is `C²` on `[0, ∞)` with
`derivWithin φ (Set.Ici 0) 0 = 0` and `0 < ε`, the map `(P, x) ↦ det (borderKansaMatrix φ ε P Q x)`
is continuous on `(Fin n → E) × E`. -/
theorem continuous_det_borderKansaMatrix_prod {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ0 : derivWithin φ (Ici 0) 0 = 0) {ε : ℝ} (hε : 0 < ε)
    {n m : ℕ} (Q : Fin m → E) :
    Continuous (fun q : (Fin n → E) × E ↦ (borderKansaMatrix φ ε q.1 Q q.2).det) := by
  refine Continuous.matrix_det (continuous_matrix fun r c ↦ ?_)
  rcases r with (i | h) | u <;> rcases c with (j | k) | v
  · simp only [borderKansaMatrix_inl_inl, kansaMatrix_inl_inl]
    exact continuous_laplacian_kansaBasis_comp hφ hφ0 hε
      ((continuous_apply j).comp continuous_fst) ((continuous_apply i).comp continuous_fst)
  · simp only [borderKansaMatrix_inl_inl, kansaMatrix_inl_inr]
    exact continuous_laplacian_kansaBasis_comp hφ hφ0 hε
      continuous_const ((continuous_apply i).comp continuous_fst)
  · simp only [borderKansaMatrix_inl_inr, Sum.elim_inl]
    exact continuous_laplacian_kansaBasis_comp hφ hφ0 hε
      ((continuous_apply i).comp continuous_fst) continuous_snd
  · simp only [borderKansaMatrix_inl_inl, kansaMatrix_inr_inl]
    exact continuous_kansaBasis_comp hφ.continuousOn hε
      ((continuous_apply j).comp continuous_fst) continuous_const
  · simp only [borderKansaMatrix_inl_inl, kansaMatrix_inr_inr]
    exact continuous_const
  · simp only [borderKansaMatrix_inl_inr, Sum.elim_inr]
    exact continuous_kansaBasis_comp hφ.continuousOn hε continuous_const continuous_snd
  · simp only [borderKansaMatrix_inr_inl, Sum.elim_inl]
    exact continuous_laplacian_kansaBasis_comp hφ hφ0 hε
      ((continuous_apply j).comp continuous_fst) continuous_snd
  · simp only [borderKansaMatrix_inr_inl, Sum.elim_inr]
    exact continuous_laplacian_kansaBasis_comp hφ hφ0 hε continuous_const continuous_snd
  · simp only [borderKansaMatrix_inr_inr]
    exact continuous_laplacian_kansaBasis_comp hφ hφ0 hε continuous_snd continuous_snd

private lemma analyticOnNhd_matrix_det {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype ι] [DecidableEq ι] {M : E → Matrix ι ι ℝ} {s : Set E}
    (hM : ∀ r c, AnalyticOnNhd ℝ (fun x ↦ M x r c) s) :
    AnalyticOnNhd ℝ (fun x ↦ (M x).det) s := by
  have hdet : (fun x ↦ (M x).det) =
      fun x ↦ ∑ σ : Equiv.Perm ι, ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, M x (σ i) i := by
    ext x
    exact Matrix.det_apply' (M x) |>.trans rfl
  rw [hdet]
  refine Finset.analyticOnNhd_fun_sum Finset.univ fun σ _ ↦ ?_
  exact analyticOnNhd_const.mul (Finset.analyticOnNhd_fun_prod Finset.univ fun i _ ↦ hM (σ i) i)

/-- **Off-center real-analyticity of the bordered Kansa determinant**: when `φ` is real-analytic on
`(0, ∞)` and `0 < ε`, `x ↦ det (borderKansaMatrix φ ε P Q x)` is real-analytic on the open set
`(Set.range P ∪ Set.range Q)ᶜ`. -/
theorem analyticOnNhd_det_borderKansaMatrix {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hφ : AnalyticOnNhd ℝ φ (Ioi 0)) {ε : ℝ} (hε : 0 < ε) {n m : ℕ}
    (P : Fin n → E) (Q : Fin m → E) :
    AnalyticOnNhd ℝ (fun x : E ↦ (borderKansaMatrix φ ε P Q x).det)
      (Set.range P ∪ Set.range Q)ᶜ := by
  refine analyticOnNhd_matrix_det fun r c ↦ ?_
  have hsubP : ∀ i : Fin n, (Set.range P ∪ Set.range Q)ᶜ ⊆ {P i}ᶜ := fun i x hx ↦
    fun hxi ↦ hx (Or.inl ⟨i, hxi.symm⟩)
  have hsubQ : ∀ h : Fin m, (Set.range P ∪ Set.range Q)ᶜ ⊆ {Q h}ᶜ := fun h x hx ↦
    fun hxh ↦ hx (Or.inr ⟨h, hxh.symm⟩)
  rcases r with (i | h) | u <;> rcases c with (j | k) | v
  · simp only [borderKansaMatrix_inl_inl]
    exact analyticOnNhd_const
  · simp only [borderKansaMatrix_inl_inl]
    exact analyticOnNhd_const
  · simp only [borderKansaMatrix_inl_inr, Sum.elim_inl]
    exact (analyticOnNhd_laplacian_kansaBasis hφ hε (P i)).mono (hsubP i)
  · simp only [borderKansaMatrix_inl_inl]
    exact analyticOnNhd_const
  · simp only [borderKansaMatrix_inl_inl]
    exact analyticOnNhd_const
  · simp only [borderKansaMatrix_inl_inr, Sum.elim_inr]
    exact (analyticOnNhd_kansaBasis hφ hε (Q h)).mono (hsubQ h)
  · simp only [borderKansaMatrix_inr_inl, Sum.elim_inl]
    exact (analyticOnNhd_laplacian_kansaBasis hφ hε (P j)).mono (hsubP j)
  · simp only [borderKansaMatrix_inr_inl, Sum.elim_inr]
    exact (analyticOnNhd_laplacian_kansaBasis hφ hε (Q k)).mono (hsubQ k)
  · simp only [borderKansaMatrix_inr_inr]
    have hconst : (fun x : E ↦ Δ (kansaBasis φ ε x) x) =
        fun _ : E ↦ Δ (fun z : E ↦ φ (ε * ‖z‖)) 0 :=
      funext (laplacian_kansaBasis_self_eq_const φ ε)
    rw [hconst]
    exact analyticOnNhd_const

/-- **Limit at infinity of the bordered Kansa determinant**: if `φ` is `C²` on `[0, ∞)` with
`φ(r) → 0` as `r → ∞`, `φ''(r) + φ'(r)/r → L` as `r → 0⁺`, `φ''(r) + φ'(r)/r → 0` as `r → ∞`,
and `0 < ε`, then along `Filter.cocompact E`,
`det (borderKansaMatrix φ ε P Q x) → ε ^ 2 * ((dim E : ℝ) / 2) * L * det (kansaMatrix φ ε P Q)`. -/
theorem tendsto_det_borderKansaMatrix_cocompact {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) (hφ_inf : Tendsto φ atTop (𝓝 0)) {L : ℝ}
    (hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    (hlim : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) {n m : ℕ} (P : Fin n → E) (Q : Fin m → E) :
    Tendsto (fun x : E ↦ (borderKansaMatrix φ ε P Q x).det) (cocompact E)
      (𝓝 (ε ^ 2 * ((Module.finrank ℝ E : ℝ) / 2) * L * (kansaMatrix φ ε P Q).det)) := by
  let c₀ : ℝ := ε ^ 2 * ((Module.finrank ℝ E : ℝ) / 2) * L
  let Mlim : Matrix ((Fin n ⊕ Fin m) ⊕ Unit) ((Fin n ⊕ Fin m) ⊕ Unit) ℝ :=
    Matrix.fromBlocks (kansaMatrix φ ε P Q) 0 0 (Matrix.of fun _ _ ↦ c₀)
  have htend_entry : ∀ r c,
      Tendsto (fun x : E ↦ borderKansaMatrix φ ε P Q x r c) (cocompact E) (𝓝 (Mlim r c)) := by
    intro r c
    rcases r with (i | h) | u <;> rcases c with (j | k) | v
    · simp only [borderKansaMatrix_inl_inl, Mlim, Matrix.fromBlocks_apply₁₁]
      exact tendsto_const_nhds
    · simp only [borderKansaMatrix_inl_inl, Mlim, Matrix.fromBlocks_apply₁₁]
      exact tendsto_const_nhds
    · simp only [borderKansaMatrix_inl_inr, Sum.elim_inl, Mlim, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      exact tendsto_laplacian_kansaBasis_cocompact hφ hlim hε (P i)
    · simp only [borderKansaMatrix_inl_inl, Mlim, Matrix.fromBlocks_apply₁₁]
      exact tendsto_const_nhds
    · simp only [borderKansaMatrix_inl_inl, Mlim, Matrix.fromBlocks_apply₁₁]
      exact tendsto_const_nhds
    · simp only [borderKansaMatrix_inl_inr, Sum.elim_inr, Mlim, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply]
      exact tendsto_kansaBasis_cocompact hφ_inf hε (Q h)
    · simp only [borderKansaMatrix_inr_inl, Sum.elim_inl, Mlim, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      exact tendsto_laplacian_kansaBasis_cocompact hφ hlim hε (P j)
    · simp only [borderKansaMatrix_inr_inl, Sum.elim_inr, Mlim, Matrix.fromBlocks_apply₂₁,
        Matrix.zero_apply]
      exact tendsto_laplacian_kansaBasis_cocompact hφ hlim hε (Q k)
    · simp only [borderKansaMatrix_inr_inr, Mlim, Matrix.fromBlocks_apply₂₂, Matrix.of_apply]
      simp_rw [laplacian_kansaBasis_self_of_tendsto_add_div hφ hL hε]
      exact tendsto_const_nhds
  have htend_mat :
      Tendsto (fun x : E ↦ borderKansaMatrix φ ε P Q x) (cocompact E) (𝓝 Mlim) :=
    tendsto_pi_nhds.mpr fun r ↦ tendsto_pi_nhds.mpr fun c ↦ htend_entry r c
  have hdet_lim : Mlim.det = c₀ * (kansaMatrix φ ε P Q).det := by
    dsimp [Mlim]
    rw [Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique (Matrix.of fun _ _ : Unit ↦ c₀)]
    simp [mul_comm]
  rw [← hdet_lim]
  exact (continuous_id.matrix_det.tendsto Mlim).comp htend_mat

end BorderedMatrix

end Papers.arxiv_2405_18550
