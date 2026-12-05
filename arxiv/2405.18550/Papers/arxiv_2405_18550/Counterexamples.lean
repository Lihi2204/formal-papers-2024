module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvise Sommariva, Marco Vianello, "Unisolvence of unsymmetric random Kansa collocation by
Gaussians and other analytic RBF vanishing at infinity", arXiv:2405.18550 (v1),
https://arxiv.org/abs/2405.18550v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel
public import Papers.arxiv_2405_18550.Setup

import PaperLib.NumericalAnalysis.ScatteredData.RadialLaplacian
import PaperLib.NumericalAnalysis.ScatteredData.ScaleMixture

/-!
# Formalization Notes Counterexamples and Repaired Statements for `arXiv:2405.18550v1`

This module formalizes compiling counterexamples on genuine non-degenerate carriers (`n ≥ 1`,
`m ≥ 1`, bounded connected open domains `Ω = B(0, 1) ⊂ ℝ^d` with `P₀ ∈ Ω` and `Q₀ ∈ ∂Ω`)
satisfying all standing assumptions of `arXiv:2405.18550v1`, together with repaired statements,
for three intermediate discrepancies documented in `Papers/arxiv_2405_18550/README.md`
(`## Formalization Notes`):

1. **2D radial Laplacian asserted in dimension `d ≥ 2`**
   (`main.tex`, lines 161, 176, 187, 190):
   the compiled proof writes `Δ φ_A(P) = ε^2 (φ''(r) + φ'(r) / r) = ε^2 ℓ(r)`,
   `Δ φ_A(A) = ε^2 ℓ(0)`, and `det L = ε^2 ℓ(0) det K_n` for general `d ≥ 2`, omitting the
   `(d - 1)` angular factor off the center and the `d / 2` factor at the center.
   `Papers.arxiv_2405_18550.erratum1_radialLaplacian_dim_three_counterexample` and
   `Papers.arxiv_2405_18550.erratum1_limit_det_dim_three_counterexample` refute these
   identities on `EuclideanSpace ℝ (Fin 3)` (`n = 1`, `m = 1`, `P₀ = 0 ∈ B(0, 1)`,
   `Q₀ = (1, 0, 0) ∈ ∂B(0, 1)`) with the unit Gaussian profile `φ(r) = exp(-r^2)`, while
   `Papers.arxiv_2405_18550.kansaBasis_laplacian_eq_off_center` and
   `Papers.arxiv_2405_18550.kansaBasis_laplacian_self_eq_dim_div_two` supply the repaired
   formulas for `EuclideanSpace ℝ (Fin d)`.
2. **Sign of `ℓ(0)` for Gaussians** (`main.tex`, line 230):
   the Gaussian item in Corollary 1 states `ℓ(0) = 4` for `φ(r) = exp(-r^2)` with
   `ℓ(r) = 4 exp(-r^2)(r^2 - 1)`, whereas `ℓ(0) = -4`.
   `Papers.arxiv_2405_18550.erratum2_gaussian_origin_limit_sign` proves both the algebraic sign
   and the non-convergence to `4` as `r → 0⁺`.
3. **Singular set of `F(P) = det K(P)` omits boundary centers**
   (`main.tex`, line 196):
   the proof states `F(P) = det K(P)` lies in `H(ℝ^d \ {P₁, ..., Pₙ})`, omitting the boundary
   centers `{Q₁, ..., Qₘ} ⊂ ∂Ω` even though `ψ_k(P)` and `Δψ_k(P)` enter the bordered column
   and row. `Papers.arxiv_2405_18550.erratum3_singular_set_boundary_counterexample` constructs a
   genuine bounded connected open domain `Ω = B(0, 1) ⊂ ℝ²` with interior collocation point
   `P₀ = (0, 0) ∈ Ω` (`n = 1`), boundary collocation point `Q₀ = (1, 0) ∈ ∂Ω` (`m = 1`), and
   Matérn-`3/2` profile satisfying all standing hypotheses of Theorem 1 where
   `x ↦ det (borderKansaMatrix φ 1 P Q x)` has distinct right (`6 - 12 exp(-2)`) and left (`-6`)
   directional derivatives along `t ↦ Q₀ + t • Q₀` at `t = 0`, hence is neither differentiable nor
   real-analytic at `Q₀ ∈ (Set.range P)ᶜ`, alongside the repaired real-analyticity on
   `(Set.range P ∪ Set.range Q)ᶜ`.

## Main declarations

* `Papers.arxiv_2405_18550.kansaBasis_laplacian_eq_off_center`
* `Papers.arxiv_2405_18550.kansaBasis_laplacian_self_eq_dim_div_two`
* `Papers.arxiv_2405_18550.erratum1_radialLaplacian_dim_three_counterexample`
* `Papers.arxiv_2405_18550.erratum1_limit_det_dim_three_counterexample`
* `Papers.arxiv_2405_18550.erratum2_gaussian_origin_limit_sign`
* `Papers.arxiv_2405_18550.erratum3_singular_set_boundary_counterexample`

## Source correspondence

`main.tex` (`arXiv:2405.18550v1`):
* Section 2 (Theorem 1 proof, lines 161, 176, 187, 190):
  `Papers.arxiv_2405_18550.kansaBasis_laplacian_eq_off_center`,
  `Papers.arxiv_2405_18550.kansaBasis_laplacian_self_eq_dim_div_two`,
  `Papers.arxiv_2405_18550.erratum1_radialLaplacian_dim_three_counterexample`,
  `Papers.arxiv_2405_18550.erratum1_limit_det_dim_three_counterexample`.
* Section 2 (Corollary 1 proof, line 230):
  `Papers.arxiv_2405_18550.erratum2_gaussian_origin_limit_sign`.
* Section 2 (Theorem 1 proof, line 196):
  `Papers.arxiv_2405_18550.erratum3_singular_set_boundary_counterexample`.
-/

@[expose] public section

open Filter Set
open scoped Topology InnerProductSpace Laplacian

namespace Papers.arxiv_2405_18550

open RadialBasis

private def finOneSumEquiv : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun := Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)
  invFun i := if i = 0 then Sum.inl 0 else Sum.inr 0
  left_inv x := by
    rcases x with i | h
    · fin_cases i
      rfl
    · fin_cases h
      rfl
  right_inv i := by
    fin_cases i
    · rfl
    · rfl

/-! ### 1. Discrepancy 1: Dimension Factors in the Radial Laplacian (`d ≥ 2`) -/

/-- **Repaired off-center radial Laplacian in `EuclideanSpace ℝ (Fin d)`**: when `φ` is `C²` on
`[0, ∞)`, `0 < ε`, and `P ≠ A`,
`Δ (kansaBasis φ ε A) P = ε ^ 2 * (φ''(ε‖P - A‖) + (d - 1) * φ'(ε‖P - A‖) / (ε‖P - A‖))`. -/
theorem kansaBasis_laplacian_eq_off_center {d : ℕ} {φ : ℝ → ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0)) {ε : ℝ} (hε : 0 < ε)
    {P A : EuclideanSpace ℝ (Fin d)} (hPA : P ≠ A) :
    Δ (kansaBasis φ ε A) P =
      ε ^ 2 * (deriv (deriv φ) (ε * ‖P - A‖) +
        ((d : ℝ) - 1) * (deriv φ (ε * ‖P - A‖) / (ε * ‖P - A‖))) := by
  have hfun : kansaBasis φ ε A = fun Q : EuclideanSpace ℝ (Fin d) ↦ φ (ε * ‖Q - A‖) :=
    funext (kansaBasis_def φ ε A)
  rw [hfun, hφ.laplacian_comp_mul_norm_sub_ne hε hPA, finrank_euclideanSpace_fin]

/-- **Repaired center radial Laplacian in `EuclideanSpace ℝ (Fin d)`**: when `φ` is `C²` on
`[0, ∞)`, `φ''(r) + φ'(r)/r → L` as `r → 0⁺`, and `0 < ε`,
`Δ (kansaBasis φ ε A) A = ε ^ 2 * (d / 2) * L`. -/
theorem kansaBasis_laplacian_self_eq_dim_div_two {d : ℕ} {φ : ℝ → ℝ} {L : ℝ}
    (hφ : ContDiffOn ℝ 2 φ (Ici 0))
    (hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 L))
    {ε : ℝ} (hε : 0 < ε) (A : EuclideanSpace ℝ (Fin d)) :
    Δ (kansaBasis φ ε A) A = ε ^ 2 * ((d : ℝ) / 2) * L := by
  rw [laplacian_kansaBasis_self_of_tendsto_add_div hφ hL hε A, finrank_euclideanSpace_fin]

private lemma hasDerivAt_gaussian_profile (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Real.exp (-s ^ 2)) (-2 * t * Real.exp (-t ^ 2)) t := by
  have hsq : HasDerivAt (fun s : ℝ ↦ -s ^ 2) (-2 * t) t :=
    ((hasDerivAt_pow 2 t).fun_neg).congr_deriv (by ring)
  exact hsq.exp.congr_deriv (by ring)

private lemma deriv_gaussian_profile :
    deriv (fun s : ℝ ↦ Real.exp (-s ^ 2)) = fun s : ℝ ↦ -2 * s * Real.exp (-s ^ 2) :=
  funext fun s ↦ (hasDerivAt_gaussian_profile s).deriv

private lemma deriv_deriv_gaussian_profile_one :
    deriv (deriv (fun s : ℝ ↦ Real.exp (-s ^ 2))) 1 = 2 * Real.exp (-1) := by
  rw [deriv_gaussian_profile]
  have hlin : HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).const_mul (-2 : ℝ)
  have hd : HasDerivAt (fun s : ℝ ↦ -2 * s * Real.exp (-s ^ 2)) (2 * Real.exp (-1)) 1 := by
    refine (hlin.mul (hasDerivAt_gaussian_profile 1)).congr_deriv ?_
    norm_num
    ring
  exact hd.deriv

private lemma gaussian_rbfInterpMatrix_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (Q : Fin m → E) (hQ : Function.Injective Q) :
    (rbfInterpMatrix (fun r : ℝ ↦ Real.exp (-r ^ 2)) 1 Q).det ≠ 0 := by
  have hspd := isStrictlyPosDefKernel_gaussianKernel (V := E) one_pos
  have hmat : rbfInterpMatrix (fun r : ℝ ↦ Real.exp (-r ^ 2)) 1 Q =
      Matrix.of fun h k ↦ gaussianKernel (1 : ℝ) (Q h) (Q k) := by
    ext h k
    rw [rbfInterpMatrix_apply, kansaBasis_def, Matrix.of_apply, gaussianKernel_def]
    simp
  rw [hmat]
  exact (hspd.posDef_of_injective hQ).det_pos.ne'

/-- **Counterexample to the 2D radial Laplacian formulas in `d = 3`**:
on `E = EuclideanSpace ℝ (Fin 3)` (`dim = 3 ≥ 2`), with the unit Gaussian profile
`φ(r) = exp(-r^2)` (which satisfies all Theorem 1 assumptions `(i)`–`(iii)`), `ε = 1`, and center
`A = 0`:
* at the center `0`, `Δ (kansaBasis φ 1 0) 0 = -6`, whereas `1^2 * (-4) = -4 ≠ -6`;
* off the center at `P = EuclideanSpace.single 0 1` (`P ≠ 0`, `1 * ‖P - 0‖ = 1`),
  `Δ (kansaBasis φ 1 0) P = -2 * Real.exp (-1)`, whereas
  `1^2 * (4 * Real.exp (-1^2) * (1^2 - 1)) = 0 ≠ -2 * Real.exp (-1)`. -/
theorem erratum1_radialLaplacian_dim_three_counterexample :
    let E := EuclideanSpace ℝ (Fin 3)
    let φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2)
    let P : E := EuclideanSpace.single 0 1
    2 ≤ Module.finrank ℝ E ∧
    ContDiffOn ℝ 2 φ (Ici 0) ∧
    AnalyticOnNhd ℝ φ (Ioi 0) ∧
    Tendsto φ atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 (-4)) ∧
    (-4 : ℝ) ≠ 0 ∧
    Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0) ∧
    Matrix.IsStrictlyPosDefKernel (fun x y : E ↦ kansaBasis φ 1 y x) ∧
    (∀ (m : ℕ) (Q : Fin m → E), Function.Injective Q → (rbfInterpMatrix φ 1 Q).det ≠ 0) ∧
    Δ (kansaBasis φ 1 (0 : E)) 0 = -6 ∧
    (1 : ℝ) ^ 2 * (-4 : ℝ) = -4 ∧
    Δ (kansaBasis φ 1 (0 : E)) 0 ≠ (1 : ℝ) ^ 2 * (-4 : ℝ) ∧
    P ≠ 0 ∧
    1 * ‖P - (0 : E)‖ = 1 ∧
    Δ (kansaBasis φ 1 (0 : E)) P = -2 * Real.exp (-1) ∧
    (1 : ℝ) ^ 2 * (4 * Real.exp (-(1 : ℝ) ^ 2) * ((1 : ℝ) ^ 2 - 1)) = 0 ∧
    Δ (kansaBasis φ 1 (0 : E)) P ≠
      (1 : ℝ) ^ 2 * (4 * Real.exp (-(1 : ℝ) ^ 2) * ((1 : ℝ) ^ 2 - 1)) := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 3)
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2)
  let P : E := EuclideanSpace.single 0 1
  have hdim : 2 ≤ Module.finrank ℝ E := by
    rw [finrank_euclideanSpace_fin]
    norm_num
  have hcd : ContDiffOn ℝ 2 φ (Ici 0) := contDiff_exp_neg_sq.contDiffOn
  have hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 (-4)) :=
    tendsto_radialLaplacian2D_exp_neg_sq_nhdsGT_zero
  have hspd : Matrix.IsStrictlyPosDefKernel (fun x y : E ↦ kansaBasis φ 1 y x) := by
    have heq : (fun x y : E ↦ kansaBasis φ 1 y x) = gaussianKernel (E := E) 1 := by
      ext x y
      rw [kansaBasis_def, gaussianKernel_def]
      simp [φ]
    rw [heq]
    exact isStrictlyPosDefKernel_gaussianKernel one_pos
  have hcenter : Δ (kansaBasis φ 1 (0 : E)) 0 = -6 := by
    rw [kansaBasis_laplacian_self_eq_dim_div_two hcd hL one_pos (0 : E)]
    norm_num
  have hcenter_ne : Δ (kansaBasis φ 1 (0 : E)) 0 ≠ (1 : ℝ) ^ 2 * (-4 : ℝ) := by
    rw [hcenter]
    norm_num
  have hPnorm : ‖P‖ = 1 := by
    dsimp [P]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0
  have hPne : P ≠ (0 : E) := by
    refine norm_ne_zero_iff.mp ?_
    rw [hPnorm]
    exact one_ne_zero
  have hrP : 1 * ‖P - (0 : E)‖ = 1 := by
    rw [sub_zero, hPnorm, mul_one]
  have hoff : Δ (kansaBasis φ 1 (0 : E)) P = -2 * Real.exp (-1) := by
    rw [kansaBasis_laplacian_eq_off_center hcd one_pos hPne, hrP,
      deriv_deriv_gaussian_profile_one, deriv_gaussian_profile]
    norm_num
    ring
  have hne_off : -2 * Real.exp (-1) ≠
      (1 : ℝ) ^ 2 * (4 * Real.exp (-(1 : ℝ) ^ 2) * ((1 : ℝ) ^ 2 - 1)) := by
    have hzero : (1 : ℝ) ^ 2 * (4 * Real.exp (-(1 : ℝ) ^ 2) * ((1 : ℝ) ^ 2 - 1)) = 0 := by
      norm_num
    rw [hzero]
    exact mul_ne_zero (by norm_num) (Real.exp_pos (-1)).ne'
  refine ⟨hdim, hcd, analyticOnNhd_exp_neg_sq.mono (subset_univ _), tendsto_exp_neg_sq_atTop,
    hL, by norm_num, tendsto_radialLaplacian2D_exp_neg_sq_atTop, hspd,
    fun m Q hQ ↦ gaussian_rbfInterpMatrix_det_ne_zero Q hQ,
    hcenter, by norm_num, hcenter_ne, hPne, hrP, hoff, by norm_num, ?_⟩
  rw [hoff]
  exact hne_off

/-- **Limit determinant discrepancy in `d = 3`** (`main.tex` line 190): on the bounded connected
open unit ball `Ω = Metric.ball 0 1 ⊂ EuclideanSpace ℝ (Fin 3)` with interior center
`P₀ = 0 ∈ Ω` (`n = 1`), boundary center `Q₀ = EuclideanSpace.single 0 1 ∈ frontier Ω` (`m = 1`),
`φ(r) = exp(-r^2)`, and `ε = 1`:
* `det (kansaMatrix φ 1 P Q) = 2 * exp (-2) - 6 ≠ 0`;
* `det (borderKansaMatrix φ 1 P Q x)` tends along `Filter.cocompact` to
  `-6 * det (kansaMatrix φ 1 P Q) = 1^2 * (3 / 2) * (-4) * det (kansaMatrix φ 1 P Q)`;
* this limit differs from both `-4 * det (kansaMatrix φ 1 P Q)` (the 2D formula `ε^2 ℓ(0) det K_1`
  with the true `ℓ(0) = -4`) and `4 * det (kansaMatrix φ 1 P Q)` (with the printed `ℓ(0) = 4`). -/
theorem erratum1_limit_det_dim_three_counterexample :
    let E := EuclideanSpace ℝ (Fin 3)
    let Ω : Set E := Metric.ball 0 1
    let P₀ : E := 0
    let Q₀ : E := EuclideanSpace.single 0 1
    let P : Fin 1 → E := fun _ ↦ P₀
    let Q : Fin 1 → E := fun _ ↦ Q₀
    let φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2)
    IsOpen Ω ∧
    IsConnected Ω ∧
    Bornology.IsBounded Ω ∧
    P₀ ∈ Ω ∧
    Q₀ ∈ frontier Ω ∧
    Function.Injective P ∧
    Function.Injective Q ∧
    (kansaMatrix φ 1 P Q).det = 2 * Real.exp (-2) - 6 ∧
    (kansaMatrix φ 1 P Q).det ≠ 0 ∧
    Tendsto (fun x : E ↦ (borderKansaMatrix φ 1 P Q x).det) (cocompact E)
      (𝓝 (-6 * (kansaMatrix φ 1 P Q).det)) ∧
    -6 * (kansaMatrix φ 1 P Q).det ≠ (1 : ℝ) ^ 2 * (-4 : ℝ) * (kansaMatrix φ 1 P Q).det ∧
    -6 * (kansaMatrix φ 1 P Q).det ≠ (1 : ℝ) ^ 2 * (4 : ℝ) * (kansaMatrix φ 1 P Q).det := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 3)
  let Ω : Set E := Metric.ball 0 1
  let P₀ : E := 0
  let Q₀ : E := EuclideanSpace.single 0 1
  let P : Fin 1 → E := fun _ ↦ P₀
  let Q : Fin 1 → E := fun _ ↦ Q₀
  let φ : ℝ → ℝ := fun r ↦ Real.exp (-r ^ 2)
  have hΩ_conn : IsConnected Ω :=
    (convex_ball (0 : E) 1).isConnected (Metric.nonempty_ball.mpr one_pos)
  have hP₀_mem : P₀ ∈ Ω := Metric.mem_ball_self one_pos
  have hQ₀_norm : ‖Q₀‖ = 1 := by
    dsimp [Q₀]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 3)).norm_eq_one 0
  have hQ₀_front : Q₀ ∈ frontier Ω := by
    rw [show frontier Ω = Metric.sphere (0 : E) 1 from frontier_ball 0 one_ne_zero,
      mem_sphere_zero_iff_norm]
    exact hQ₀_norm
  have hP_inj : Function.Injective P := fun i j _ ↦ Fin.ext (by lia)
  have hQ_inj : Function.Injective Q := fun i j _ ↦ Fin.ext (by lia)
  have hcd : ContDiffOn ℝ 2 φ (Ici 0) := contDiff_exp_neg_sq.contDiffOn
  have hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 (-4)) :=
    tendsto_radialLaplacian2D_exp_neg_sq_nhdsGT_zero
  have hQ₀_ne : Q₀ ≠ 0 := by
    refine norm_ne_zero_iff.mp ?_
    rw [hQ₀_norm]
    exact one_ne_zero
  have h00 : kansaMatrix φ 1 P Q (finOneSumEquiv.symm 0) (finOneSumEquiv.symm 0) = -6 := by
    change Δ (kansaBasis φ 1 (0 : E)) 0 = -6
    rw [kansaBasis_laplacian_self_eq_dim_div_two hcd hL one_pos (0 : E)]
    norm_num
  have h01 : kansaMatrix φ 1 P Q (finOneSumEquiv.symm 0) (finOneSumEquiv.symm 1) =
      -2 * Real.exp (-1) := by
    change Δ (kansaBasis φ 1 Q₀) 0 = -2 * Real.exp (-1)
    rw [laplacian_kansaBasis_comm φ 1 Q₀ 0,
      kansaBasis_laplacian_eq_off_center hcd one_pos hQ₀_ne, sub_zero, hQ₀_norm, mul_one,
      deriv_deriv_gaussian_profile_one, deriv_gaussian_profile]
    norm_num
    ring
  have h10 : kansaMatrix φ 1 P Q (finOneSumEquiv.symm 1) (finOneSumEquiv.symm 0) =
      Real.exp (-1) := by
    change kansaBasis φ 1 0 Q₀ = Real.exp (-1)
    rw [kansaBasis_def, sub_zero, hQ₀_norm, mul_one]
    dsimp [φ]
    norm_num
  have h11 : kansaMatrix φ 1 P Q (finOneSumEquiv.symm 1) (finOneSumEquiv.symm 1) = 1 := by
    change kansaBasis φ 1 Q₀ Q₀ = 1
    simp [kansaBasis_self, φ]
  have hdet1 : (kansaMatrix φ 1 P Q).det = 2 * Real.exp (-2) - 6 := by
    rw [← Matrix.det_reindex_self finOneSumEquiv (kansaMatrix φ 1 P Q), Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [h00, h01, h10, h11]
    have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    linear_combination 2 * hexp
  have hdet1_ne : (kansaMatrix φ 1 P Q).det ≠ 0 := by
    have hexp_le : Real.exp (-2) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    linarith [hdet1]
  have htend := tendsto_det_borderKansaMatrix_cocompact (E := E) hcd
    tendsto_exp_neg_sq_atTop hL tendsto_radialLaplacian2D_exp_neg_sq_atTop one_pos P Q
  rw [finrank_euclideanSpace_fin] at htend
  have hcoef : (1 : ℝ) ^ 2 * (((3 : ℕ) : ℝ) / 2) * (-4) = -6 := by norm_num
  rw [hcoef] at htend
  refine ⟨Metric.isOpen_ball, hΩ_conn, Metric.isBounded_ball, hP₀_mem, hQ₀_front, hP_inj, hQ_inj,
    hdet1, hdet1_ne, htend, ?_, ?_⟩
  · intro heq
    apply hdet1_ne
    linarith
  · intro heq
    apply hdet1_ne
    linarith

/-! ### 2. Discrepancy 2: Sign of `ℓ(0)` for Gaussians (`main.tex` line 230) -/

/-- **Counterexample to the sign of `ℓ(0)` for Gaussians**: for `φ(r) = exp(-r^2)` with
`ℓ(r) = 4 exp(-r^2)(r^2 - 1)`, evaluating at `0` gives `-4 ≠ 4`, and the 2D radial Laplacian
`φ''(r) + φ'(r)/r` converges to `-4` as `r → 0⁺` and does not converge to `4`. -/
theorem erratum2_gaussian_origin_limit_sign :
    4 * Real.exp (-(0 : ℝ) ^ 2) * ((0 : ℝ) ^ 2 - 1) = -4 ∧
    (-4 : ℝ) ≠ 4 ∧
    Tendsto
      (fun r : ℝ ↦
        deriv (deriv (fun t : ℝ ↦ Real.exp (-t ^ 2))) r +
          deriv (fun t : ℝ ↦ Real.exp (-t ^ 2)) r / r)
      (𝓝[>] 0) (𝓝 (-4)) ∧
    ¬ Tendsto
      (fun r : ℝ ↦
        deriv (deriv (fun t : ℝ ↦ Real.exp (-t ^ 2))) r +
          deriv (fun t : ℝ ↦ Real.exp (-t ^ 2)) r / r)
      (𝓝[>] 0) (𝓝 4) := by
  refine ⟨by norm_num, by norm_num, tendsto_radialLaplacian2D_exp_neg_sq_nhdsGT_zero, fun h4 ↦ ?_⟩
  have h_eq := tendsto_nhds_unique tendsto_radialLaplacian2D_exp_neg_sq_nhdsGT_zero h4
  norm_num at h_eq

/-! ### 3. Discrepancy 3: Singular Set of `det K(P)` Omits Boundary Centers (`main.tex` line 196) -/

private def erratum3Equiv : (Fin 1 ⊕ Fin 1) ⊕ Unit ≃ Fin 3 where
  toFun := Sum.elim (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1)) (fun _ ↦ 2)
  invFun i :=
    if i = 0 then Sum.inl (Sum.inl 0)
    else if i = 1 then Sum.inl (Sum.inr 0)
    else Sum.inr ()
  left_inv x := by
    rcases x with (i | h) | u
    · fin_cases i
      rfl
    · fin_cases h
      rfl
    · rfl
  right_inv i := by
    fin_cases i
    · rfl
    · rfl
    · rfl

private lemma matern32_eqOn_Ioi :
    EqOn (fun r : ℝ ↦ Real.maternCorrelation (3 / 2) 1 r)
      (fun r : ℝ ↦ (1 + r) * Real.exp (-r)) (Ioi 0) := by
  intro r (hr : 0 < r)
  dsimp only
  rw [Real.maternCorrelation_three_halves one_pos r, Real.norm_eq_abs, abs_of_pos hr]
  ring_nf

private lemma hasDerivAt_matern32_branch (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s) * Real.exp (-s)) (-r * Real.exp (-r)) r := by
  have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 r := by
    simpa using (hasDerivAt_id r).const_add (1 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r :=
    (hasDerivAt_neg r).exp.congr_deriv (by ring)
  exact (h1.mul h2).congr_deriv (by ring)

private lemma deriv_matern32_of_pos {r : ℝ} (hr : 0 < r) :
    deriv (fun s : ℝ ↦ Real.maternCorrelation (3 / 2) 1 s) r = -r * Real.exp (-r) := by
  have heq : (fun s : ℝ ↦ Real.maternCorrelation (3 / 2) 1 s) =ᶠ[𝓝 r]
      fun s : ℝ ↦ (1 + s) * Real.exp (-s) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) matern32_eqOn_Ioi
  rw [heq.deriv_eq]
  exact (hasDerivAt_matern32_branch r).deriv

private lemma deriv_deriv_matern32_of_pos {r : ℝ} (hr : 0 < r) :
    deriv (deriv (fun s : ℝ ↦ Real.maternCorrelation (3 / 2) 1 s)) r =
      (r - 1) * Real.exp (-r) := by
  have heq : deriv (fun s : ℝ ↦ Real.maternCorrelation (3 / 2) 1 s) =ᶠ[𝓝 r]
      fun s : ℝ ↦ -s * Real.exp (-s) :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds hr) fun _ hs ↦ deriv_matern32_of_pos hs
  rw [heq.deriv_eq]
  have h1 : HasDerivAt (fun s : ℝ ↦ -s) (-1) r := hasDerivAt_neg r
  have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-r)) r :=
    (hasDerivAt_neg r).exp.congr_deriv (by ring)
  exact ((h1.mul h2).congr_deriv (by ring)).deriv

private lemma laplacian_kansaBasis_matern32 (A x : EuclideanSpace ℝ (Fin 2)) :
    Δ (kansaBasis (fun r : ℝ ↦ Real.maternCorrelation (3 / 2) 1 r) 1 A) x =
      (‖x - A‖ - 2) * Real.exp (-‖x - A‖) := by
  let φ : ℝ → ℝ := fun r ↦ Real.maternCorrelation (3 / 2) 1 r
  have hcd : ContDiffOn ℝ 2 φ (Ici 0) :=
    (Real.contDiff_maternCorrelation (ν := 3 / 2) (a := 1) (by norm_num) one_pos).contDiffOn
  have hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 (-2)) := by
    have h := Real.tendsto_radialLaplacian2D_maternCorrelation_one_nhdsGT_zero (ν := 3 / 2)
      (by norm_num)
    rwa [show (1 : ℝ) / (1 - (3 / 2 : ℝ)) = -2 by norm_num] at h
  by_cases hx : x = A
  · subst hx
    simp only [sub_self, norm_zero, zero_sub, neg_zero, Real.exp_zero, mul_one]
    rw [kansaBasis_laplacian_self_eq_dim_div_two hcd hL one_pos x]
    norm_num
  · have hpos : 0 < ‖x - A‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
    change Δ (kansaBasis φ 1 A) x = (‖x - A‖ - 2) * Real.exp (-‖x - A‖)
    rw [kansaBasis_laplacian_eq_off_center hcd one_pos hx, one_mul,
      deriv_deriv_matern32_of_pos hpos, deriv_matern32_of_pos hpos]
    field_simp [hpos.ne']
    ring

private noncomputable def erratum3RayExpr (t : ℝ) : ℝ :=
  let a := (t - 1) * Real.exp (-(1 + t))
  let b := (1 + |t|) * Real.exp (-|t|)
  let c := (|t| - 2) * Real.exp (-|t|)
  (4 - 4 * Real.exp (-2) - Real.exp (-1) * (b * a) - a ^ 2) +
    (2 * b + 2 * Real.exp (-1) * a) * c

private lemma erratum3_ray_det_of_gt_neg_one {t : ℝ} (ht : -1 < t) :
    let E := EuclideanSpace ℝ (Fin 2)
    let Q₀ : E := EuclideanSpace.single 0 1
    let P : Fin 1 → E := fun _ ↦ 0
    let Q : Fin 1 → E := fun _ ↦ Q₀
    let φ : ℝ → ℝ := fun r ↦ Real.maternCorrelation (3 / 2) 1 r
    (borderKansaMatrix φ 1 P Q (Q₀ + t • Q₀)).det = erratum3RayExpr t := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let Q₀ : E := EuclideanSpace.single 0 1
  let P : Fin 1 → E := fun _ ↦ 0
  let Q : Fin 1 → E := fun _ ↦ Q₀
  let φ : ℝ → ℝ := fun r ↦ Real.maternCorrelation (3 / 2) 1 r
  let x : E := Q₀ + t • Q₀
  have hQ₀_norm : ‖Q₀‖ = 1 := by
    dsimp [Q₀]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have hx0_norm : ‖x - 0‖ = 1 + t := by
    have h1t : 0 < 1 + t := by linarith
    have hsub : x - 0 = (1 + t) • Q₀ := by
      dsimp [x]
      rw [sub_zero, add_smul, one_smul]
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos h1t, hQ₀_norm, mul_one]
  have hxQ_norm : ‖x - Q₀‖ = |t| := by
    have hsub : x - Q₀ = t • Q₀ := by simp [x]
    rw [hsub, norm_smul, Real.norm_eq_abs, hQ₀_norm, mul_one]
  have h0Q_norm : ‖(0 : E) - Q₀‖ = 1 := by
    rw [zero_sub, norm_neg, hQ₀_norm]
  have hm00 : borderKansaMatrix φ 1 P Q x (erratum3Equiv.symm 0) (erratum3Equiv.symm 0) = -2 := by
    change Δ (kansaBasis φ 1 (0 : E)) 0 = -2
    rw [laplacian_kansaBasis_matern32 (0 : E) 0]
    norm_num
  have hm01 : borderKansaMatrix φ 1 P Q x (erratum3Equiv.symm 0) (erratum3Equiv.symm 1) =
      -Real.exp (-1) := by
    change Δ (kansaBasis φ 1 Q₀) 0 = -Real.exp (-1)
    rw [laplacian_kansaBasis_matern32 Q₀ 0, h0Q_norm]
    ring
  have hm02 : borderKansaMatrix φ 1 P Q x (erratum3Equiv.symm 0) (erratum3Equiv.symm 2) =
      (t - 1) * Real.exp (-(1 + t)) := by
    change Δ (kansaBasis φ 1 (0 : E)) x = (t - 1) * Real.exp (-(1 + t))
    rw [laplacian_kansaBasis_matern32 (0 : E) x, hx0_norm]
    ring
  have hm10 : borderKansaMatrix φ 1 P Q x (erratum3Equiv.symm 1) (erratum3Equiv.symm 0) =
      2 * Real.exp (-1) := by
    change kansaBasis φ 1 0 Q₀ = 2 * Real.exp (-1)
    rw [kansaBasis_def, sub_zero, hQ₀_norm, mul_one]
    dsimp [φ]
    rw [Real.maternCorrelation_three_halves one_pos (1 : ℝ)]
    norm_num
  have hm11 : borderKansaMatrix φ 1 P Q x (erratum3Equiv.symm 1) (erratum3Equiv.symm 1) = 1 := by
    change kansaBasis φ 1 Q₀ Q₀ = 1
    simp [kansaBasis_self, φ]
  have hm12 : borderKansaMatrix φ 1 P Q x (erratum3Equiv.symm 1) (erratum3Equiv.symm 2) =
      (1 + |t|) * Real.exp (-|t|) := by
    change kansaBasis φ 1 Q₀ x = (1 + |t|) * Real.exp (-|t|)
    rw [kansaBasis_def, one_mul, hxQ_norm]
    dsimp [φ]
    rw [Real.maternCorrelation_three_halves one_pos |t|, Real.norm_eq_abs, abs_abs]
    ring_nf
  have hm20 : borderKansaMatrix φ 1 P Q x (erratum3Equiv.symm 2) (erratum3Equiv.symm 0) =
      (t - 1) * Real.exp (-(1 + t)) := hm02
  have hm21 : borderKansaMatrix φ 1 P Q x (erratum3Equiv.symm 2) (erratum3Equiv.symm 1) =
      (|t| - 2) * Real.exp (-|t|) := by
    change Δ (kansaBasis φ 1 Q₀) x = (|t| - 2) * Real.exp (-|t|)
    rw [laplacian_kansaBasis_matern32 Q₀ x, hxQ_norm]
  have hm22 : borderKansaMatrix φ 1 P Q x (erratum3Equiv.symm 2) (erratum3Equiv.symm 2) = -2 := by
    change Δ (kansaBasis φ 1 x) x = -2
    rw [laplacian_kansaBasis_matern32 x x, sub_self, norm_zero]
    norm_num
  change (borderKansaMatrix φ 1 P Q x).det = erratum3RayExpr t
  rw [← Matrix.det_reindex_self erratum3Equiv (borderKansaMatrix φ 1 P Q x),
    Matrix.det_fin_three]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  rw [hm00, hm01, hm02, hm10, hm11, hm12, hm20, hm21, hm22]
  dsimp only [erratum3RayExpr]
  have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  linear_combination -4 * hexp

private lemma hasDerivAt_erratum3_a :
    HasDerivAt (fun t : ℝ ↦ (t - 1) * Real.exp (-(1 + t))) (2 * Real.exp (-1)) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t - 1) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).sub_const (1 : ℝ)
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-(1 + t))) (-Real.exp (-1)) 0 := by
    have hlin : HasDerivAt (fun t : ℝ ↦ -(1 + t)) (-1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_add (1 : ℝ)).fun_neg
    exact hlin.exp.congr_deriv (by norm_num)
  refine (h1.mul h2).congr_deriv ?_
  norm_num
  ring

private lemma hasDerivWithinAt_erratum3_expr_right :
    HasDerivWithinAt erratum3RayExpr (6 - 12 * Real.exp (-2)) (Ici 0) 0 := by
  let a : ℝ → ℝ := fun t ↦ (t - 1) * Real.exp (-(1 + t))
  let b : ℝ → ℝ := fun t ↦ (1 + |t|) * Real.exp (-|t|)
  let c : ℝ → ℝ := fun t ↦ (|t| - 2) * Real.exp (-|t|)
  have ha : HasDerivWithinAt a (2 * Real.exp (-1)) (Ici 0) 0 :=
    hasDerivAt_erratum3_a.hasDerivWithinAt
  have hb : HasDerivWithinAt b 0 (Ici 0) 0 := by
    have heq : EqOn b (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
      dsimp only [b]
      rw [abs_of_nonneg ht]
    have hd : HasDerivAt (fun t : ℝ ↦ (1 + t) * Real.exp (-t)) 0 0 :=
      (hasDerivAt_matern32_branch 0).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.congr heq (heq self_mem_Ici)
  have hc : HasDerivWithinAt c 3 (Ici 0) 0 := by
    have heq : EqOn c (fun t : ℝ ↦ (t - 2) * Real.exp (-t)) (Ici 0) := fun t (ht : 0 ≤ t) ↦ by
      dsimp only [c]
      rw [abs_of_nonneg ht]
    have h1 : HasDerivAt (fun t : ℝ ↦ t - 2) 1 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).sub_const (2 : ℝ)
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.exp (-t)) (-1) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).exp
    have hd : HasDerivAt (fun t : ℝ ↦ (t - 2) * Real.exp (-t)) 3 0 :=
      (h1.mul h2).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.congr heq (heq self_mem_Ici)
  have ha0 : a 0 = -Real.exp (-1) := by
    dsimp [a]
    norm_num
  have hb0 : b 0 = 1 := by
    dsimp [b]
    norm_num
  have hc0 : c 0 = -2 := by
    dsimp [c]
    norm_num
  have hG : HasDerivWithinAt
      (fun t : ℝ ↦ 4 - 4 * Real.exp (-2) - Real.exp (-1) * (b t * a t) - a t ^ 2)
      (2 * Real.exp (-2)) (Ici 0) 0 := by
    have hba := (hb.mul ha).const_mul (Real.exp (-1))
    have ha2 := ha.pow 2
    have hsub := ((hasDerivWithinAt_const (0 : ℝ) (Ici 0) (4 - 4 * Real.exp (-2))).sub hba).sub ha2
    refine hsub.congr_deriv ?_
    rw [ha0, hb0]
    have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    linear_combination 2 * hexp
  have hH : HasDerivWithinAt
      (fun t : ℝ ↦ 2 * b t + 2 * Real.exp (-1) * a t)
      (4 * Real.exp (-2)) (Ici 0) 0 := by
    refine ((hb.const_mul 2).add (ha.const_mul (2 * Real.exp (-1)))).congr_deriv ?_
    have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    linear_combination 4 * hexp
  refine (hG.add (hH.mul hc)).congr_deriv ?_
  rw [ha0, hb0, hc0]
  have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  linear_combination -6 * hexp

private lemma hasDerivWithinAt_erratum3_expr_left :
    HasDerivWithinAt erratum3RayExpr (-6) (Iic 0) 0 := by
  let a : ℝ → ℝ := fun t ↦ (t - 1) * Real.exp (-(1 + t))
  let b : ℝ → ℝ := fun t ↦ (1 + |t|) * Real.exp (-|t|)
  let c : ℝ → ℝ := fun t ↦ (|t| - 2) * Real.exp (-|t|)
  have ha : HasDerivWithinAt a (2 * Real.exp (-1)) (Iic 0) 0 :=
    hasDerivAt_erratum3_a.hasDerivWithinAt
  have hb : HasDerivWithinAt b 0 (Iic 0) 0 := by
    have heq : EqOn b (fun t : ℝ ↦ (1 - t) * Real.exp t) (Iic 0) := fun t (ht : t ≤ 0) ↦ by
      dsimp only [b]
      rw [abs_of_nonpos ht]
      ring_nf
    have h1 : HasDerivAt (fun t : ℝ ↦ 1 - t) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub (1 : ℝ)
    have h2 : HasDerivAt Real.exp 1 0 := by
      simpa using Real.hasDerivAt_exp 0
    have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) * Real.exp t) 0 0 :=
      (h1.mul h2).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.congr heq (heq self_mem_Iic)
  have hc : HasDerivWithinAt c (-3) (Iic 0) 0 := by
    have heq : EqOn c (fun t : ℝ ↦ (-t - 2) * Real.exp t) (Iic 0) := fun t (ht : t ≤ 0) ↦ by
      dsimp only [c]
      rw [abs_of_nonpos ht]
      ring_nf
    have h1 : HasDerivAt (fun t : ℝ ↦ -t - 2) (-1) 0 := by
      simpa using (hasDerivAt_neg (0 : ℝ)).sub_const (2 : ℝ)
    have h2 : HasDerivAt Real.exp 1 0 := by
      simpa using Real.hasDerivAt_exp 0
    have hd : HasDerivAt (fun t : ℝ ↦ (-t - 2) * Real.exp t) (-3) 0 :=
      (h1.mul h2).congr_deriv (by norm_num)
    exact hd.hasDerivWithinAt.congr heq (heq self_mem_Iic)
  have ha0 : a 0 = -Real.exp (-1) := by
    dsimp [a]
    norm_num
  have hb0 : b 0 = 1 := by
    dsimp [b]
    norm_num
  have hc0 : c 0 = -2 := by
    dsimp [c]
    norm_num
  have hG : HasDerivWithinAt
      (fun t : ℝ ↦ 4 - 4 * Real.exp (-2) - Real.exp (-1) * (b t * a t) - a t ^ 2)
      (2 * Real.exp (-2)) (Iic 0) 0 := by
    have hba := (hb.mul ha).const_mul (Real.exp (-1))
    have ha2 := ha.pow 2
    have hsub := ((hasDerivWithinAt_const (0 : ℝ) (Iic 0) (4 - 4 * Real.exp (-2))).sub hba).sub ha2
    refine hsub.congr_deriv ?_
    rw [ha0, hb0]
    have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    linear_combination 2 * hexp
  have hH : HasDerivWithinAt
      (fun t : ℝ ↦ 2 * b t + 2 * Real.exp (-1) * a t)
      (4 * Real.exp (-2)) (Iic 0) 0 := by
    refine ((hb.const_mul 2).add (ha.const_mul (2 * Real.exp (-1)))).congr_deriv ?_
    have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    linear_combination 4 * hexp
  refine (hG.add (hH.mul hc)).congr_deriv ?_
  rw [ha0, hb0, hc0]
  have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
    rw [← Real.exp_add]
    norm_num
  linear_combination 6 * hexp

private lemma matern32_rbfInterpMatrix_det_ne_zero {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {m : ℕ} (Q : Fin m → E) (hQ : Function.Injective Q) :
    (rbfInterpMatrix (fun r : ℝ ↦ Real.maternCorrelation (3 / 2) 1 r) 1 Q).det ≠ 0 := by
  have hspd := Real.isStrictlyPosDefKernel_maternCorrelation (V := E) (ν := 3 / 2) (a := 1)
    (by norm_num) one_pos
  have hmat : rbfInterpMatrix (fun r : ℝ ↦ Real.maternCorrelation (3 / 2) 1 r) 1 Q =
      Matrix.of fun h k ↦ Real.maternCorrelation (3 / 2) 1 (Q h - Q k) := by
    ext h k
    rw [rbfInterpMatrix_apply, kansaBasis_def, Matrix.of_apply, one_mul,
      Real.maternCorrelation_three_halves one_pos ‖Q h - Q k‖,
      Real.maternCorrelation_three_halves one_pos (Q h - Q k), Real.norm_eq_abs,
      abs_of_nonneg (norm_nonneg _)]
  rw [hmat]
  exact (hspd.posDef_of_injective hQ).det_pos.ne'

/-- **Counterexample to omitting `{Q₁, ..., Qₘ}` from the singular set of `det K(P)`**:
on `E = EuclideanSpace ℝ (Fin 2)` with bounded connected open unit ball `Ω = Metric.ball 0 1`,
interior center `P₀ = 0 ∈ Ω` (`n = 1`), boundary center
`Q₀ = EuclideanSpace.single 0 1 ∈ frontier Ω` (`m = 1`), `P : Fin 1 → E := fun _ ↦ P₀`,
`Q : Fin 1 → E := fun _ ↦ Q₀`, and Matérn-`3/2` profile `φ(r) = Real.maternCorrelation (3 / 2) 1 r`:
* all standing hypotheses of Theorem 1 hold (`Ω` is open, connected, and bounded, `P₀ ∈ Ω`,
  `Q₀ ∈ frontier Ω`, `P` and `Q` are injective, `φ` satisfies `(i)`–`(iii)` with `L = -2 ≠ 0`, and
  `(kansaMatrix φ 1 P Q).det = 2 * exp(-2) - 2 ≠ 0`);
* `Q₀ ∈ (Set.range P)ᶜ`, yet along the ray `t ↦ Q₀ + t • Q₀`, the function
  `t ↦ det (borderKansaMatrix φ 1 P Q (Q₀ + t • Q₀))` has right derivative `6 - 12 * exp(-2)` and
  left derivative `-6` at `t = 0` (`6 - 12 * exp(-2) ≠ -6`);
* consequently `x ↦ det (borderKansaMatrix φ 1 P Q x)` is neither differentiable nor real-analytic
  at `Q₀`, whereas it is real-analytic on the repaired open set `(Set.range P ∪ Set.range Q)ᶜ`. -/
theorem erratum3_singular_set_boundary_counterexample :
    let E := EuclideanSpace ℝ (Fin 2)
    let Ω : Set E := Metric.ball 0 1
    let P₀ : E := 0
    let Q₀ : E := EuclideanSpace.single 0 1
    let P : Fin 1 → E := fun _ ↦ P₀
    let Q : Fin 1 → E := fun _ ↦ Q₀
    let φ : ℝ → ℝ := fun r ↦ Real.maternCorrelation (3 / 2) 1 r
    IsOpen Ω ∧
    IsConnected Ω ∧
    Bornology.IsBounded Ω ∧
    P₀ ∈ Ω ∧
    Q₀ ∈ frontier Ω ∧
    Function.Injective P ∧
    Function.Injective Q ∧
    Q₀ ∈ (Set.range P)ᶜ ∧
    ContDiffOn ℝ 2 φ (Ici 0) ∧
    AnalyticOnNhd ℝ φ (Ioi 0) ∧
    Tendsto φ atTop (𝓝 0) ∧
    Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 (-2)) ∧
    (-2 : ℝ) ≠ 0 ∧
    Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0) ∧
    Matrix.IsStrictlyPosDefKernel (fun x y : E ↦ kansaBasis φ 1 y x) ∧
    (∀ (m : ℕ) (R : Fin m → E), Function.Injective R → (rbfInterpMatrix φ 1 R).det ≠ 0) ∧
    (kansaMatrix φ 1 P Q).det = 2 * Real.exp (-2) - 2 ∧
    (kansaMatrix φ 1 P Q).det ≠ 0 ∧
    HasDerivWithinAt
      (fun t : ℝ ↦ (borderKansaMatrix φ 1 P Q (Q₀ + t • Q₀)).det)
      (6 - 12 * Real.exp (-2)) (Ici 0) 0 ∧
    HasDerivWithinAt
      (fun t : ℝ ↦ (borderKansaMatrix φ 1 P Q (Q₀ + t • Q₀)).det)
      (-6) (Iic 0) 0 ∧
    6 - 12 * Real.exp (-2) ≠ (-6 : ℝ) ∧
    ¬ DifferentiableAt ℝ (fun x : E ↦ (borderKansaMatrix φ 1 P Q x).det) Q₀ ∧
    ¬ AnalyticAt ℝ (fun x : E ↦ (borderKansaMatrix φ 1 P Q x).det) Q₀ ∧
    AnalyticOnNhd ℝ (fun x : E ↦ (borderKansaMatrix φ 1 P Q x).det)
      (Set.range P ∪ Set.range Q)ᶜ := by
  dsimp only
  let E := EuclideanSpace ℝ (Fin 2)
  let Ω : Set E := Metric.ball 0 1
  let P₀ : E := 0
  let Q₀ : E := EuclideanSpace.single 0 1
  let P : Fin 1 → E := fun _ ↦ P₀
  let Q : Fin 1 → E := fun _ ↦ Q₀
  let φ : ℝ → ℝ := fun r ↦ Real.maternCorrelation (3 / 2) 1 r
  have hΩ_conn : IsConnected Ω :=
    (convex_ball (0 : E) 1).isConnected (Metric.nonempty_ball.mpr one_pos)
  have hP₀_mem : P₀ ∈ Ω := Metric.mem_ball_self one_pos
  have hQ₀_norm : ‖Q₀‖ = 1 := by
    dsimp [Q₀]
    exact (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).norm_eq_one 0
  have hQ₀_front : Q₀ ∈ frontier Ω := by
    rw [show frontier Ω = Metric.sphere (0 : E) 1 from frontier_ball 0 one_ne_zero,
      mem_sphere_zero_iff_norm]
    exact hQ₀_norm
  have hP_inj : Function.Injective P := fun i j _ ↦ Fin.ext (by lia)
  have hQ_inj : Function.Injective Q := fun i j _ ↦ Fin.ext (by lia)
  have hQ₀_notP : Q₀ ∈ (Set.range P)ᶜ := by
    rintro ⟨i, hi⟩
    have h0 : ‖Q₀‖ = 0 := by
      rw [← hi]
      simp [P, P₀]
    linarith [hQ₀_norm, h0]
  have hcd : ContDiffOn ℝ 2 φ (Ici 0) :=
    (Real.contDiff_maternCorrelation (ν := 3 / 2) (a := 1) (by norm_num) one_pos).contDiffOn
  have hana : AnalyticOnNhd ℝ φ (Ioi 0) :=
    Real.analyticOnNhd_maternCorrelation_Ioi (ν := 3 / 2) (a := 1) (by norm_num) one_pos
  have hinf : Tendsto φ atTop (𝓝 0) :=
    Real.tendsto_maternCorrelation_atTop (ν := 3 / 2) (a := 1) (by norm_num) one_pos
  have hL : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) (𝓝[>] 0) (𝓝 (-2)) := by
    have h := Real.tendsto_radialLaplacian2D_maternCorrelation_one_nhdsGT_zero (ν := 3 / 2)
      (by norm_num)
    rwa [show (1 : ℝ) / (1 - (3 / 2 : ℝ)) = -2 by norm_num] at h
  have hL_inf : Tendsto (fun r : ℝ ↦ deriv (deriv φ) r + deriv φ r / r) atTop (𝓝 0) :=
    Real.tendsto_radialLaplacian2D_maternCorrelation_atTop (ν := 3 / 2) (a := 1) (by norm_num)
      one_pos
  have hspd : Matrix.IsStrictlyPosDefKernel (fun x y : E ↦ kansaBasis φ 1 y x) := by
    have heq : (fun x y : E ↦ kansaBasis φ 1 y x) =
        fun x y : E ↦ Real.maternCorrelation (3 / 2) 1 (x - y) := by
      ext x y
      rw [kansaBasis_def, one_mul]
      dsimp [φ]
      rw [Real.maternCorrelation_three_halves one_pos ‖x - y‖,
        Real.maternCorrelation_three_halves one_pos (x - y), Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact Real.isStrictlyPosDefKernel_maternCorrelation (V := E) (ν := 3 / 2) (a := 1)
      (by norm_num) one_pos
  have hk00 : kansaMatrix φ 1 P Q (finOneSumEquiv.symm 0) (finOneSumEquiv.symm 0) = -2 := by
    change Δ (kansaBasis φ 1 (0 : E)) 0 = -2
    rw [laplacian_kansaBasis_matern32 (0 : E) 0]
    norm_num
  have hk01 : kansaMatrix φ 1 P Q (finOneSumEquiv.symm 0) (finOneSumEquiv.symm 1) =
      -Real.exp (-1) := by
    change Δ (kansaBasis φ 1 Q₀) 0 = -Real.exp (-1)
    rw [laplacian_kansaBasis_matern32 Q₀ 0, zero_sub, norm_neg, hQ₀_norm]
    ring
  have hk10 : kansaMatrix φ 1 P Q (finOneSumEquiv.symm 1) (finOneSumEquiv.symm 0) =
      2 * Real.exp (-1) := by
    change kansaBasis φ 1 0 Q₀ = 2 * Real.exp (-1)
    rw [kansaBasis_def, sub_zero, hQ₀_norm, mul_one]
    dsimp [φ]
    rw [Real.maternCorrelation_three_halves one_pos (1 : ℝ)]
    norm_num
  have hk11 : kansaMatrix φ 1 P Q (finOneSumEquiv.symm 1) (finOneSumEquiv.symm 1) = 1 := by
    change kansaBasis φ 1 Q₀ Q₀ = 1
    simp [kansaBasis_self, φ]
  have hdet_K_eq : (kansaMatrix φ 1 P Q).det = 2 * Real.exp (-2) - 2 := by
    rw [← Matrix.det_reindex_self finOneSumEquiv (kansaMatrix φ 1 P Q), Matrix.det_fin_two]
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [hk00, hk01, hk10, hk11]
    have hexp : Real.exp (-1) * Real.exp (-1) = Real.exp (-2) := by
      rw [← Real.exp_add]
      norm_num
    linear_combination 2 * hexp
  have hexp_lt : Real.exp (-2) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hdet_K : (kansaMatrix φ 1 P Q).det ≠ 0 := by
    linarith [hdet_K_eq, hexp_lt]
  have hev_nhds : (fun t : ℝ ↦ (borderKansaMatrix φ 1 P Q (Q₀ + t • Q₀)).det) =ᶠ[𝓝 0]
      erratum3RayExpr := by
    filter_upwards [isOpen_Ioi.mem_nhds (by norm_num : (-1 : ℝ) < 0)] with t ht
    exact erratum3_ray_det_of_gt_neg_one ht
  have h0_eq : (borderKansaMatrix φ 1 P Q (Q₀ + (0 : ℝ) • Q₀)).det = erratum3RayExpr 0 :=
    erratum3_ray_det_of_gt_neg_one (by norm_num)
  have hright : HasDerivWithinAt
      (fun t : ℝ ↦ (borderKansaMatrix φ 1 P Q (Q₀ + t • Q₀)).det)
      (6 - 12 * Real.exp (-2)) (Ici 0) 0 :=
    hasDerivWithinAt_erratum3_expr_right.congr_of_eventuallyEq
      (hev_nhds.filter_mono nhdsWithin_le_nhds) h0_eq
  have hleft : HasDerivWithinAt
      (fun t : ℝ ↦ (borderKansaMatrix φ 1 P Q (Q₀ + t • Q₀)).det)
      (-6) (Iic 0) 0 :=
    hasDerivWithinAt_erratum3_expr_left.congr_of_eventuallyEq
      (hev_nhds.filter_mono nhdsWithin_le_nhds) h0_eq
  have hslopes_ne : 6 - 12 * Real.exp (-2) ≠ (-6 : ℝ) := by
    linarith [hexp_lt]
  have hnot_diff : ¬ DifferentiableAt ℝ (fun x : E ↦ (borderKansaMatrix φ 1 P Q x).det) Q₀ := by
    intro hdiff
    let F : E → ℝ := fun x ↦ (borderKansaMatrix φ 1 P Q x).det
    have hline_diff : DifferentiableAt ℝ (fun t : ℝ ↦ Q₀ + t • Q₀) 0 :=
      (differentiableAt_const Q₀).add (differentiableAt_id.smul_const Q₀)
    have hdiff0 : DifferentiableAt ℝ F (Q₀ + (0 : ℝ) • Q₀) := by
      simpa [F] using hdiff
    have hcomp : DifferentiableAt ℝ (F ∘ fun t : ℝ ↦ Q₀ + t • Q₀) 0 :=
      hdiff0.comp (0 : ℝ) hline_diff
    have hdr : derivWithin (fun t : ℝ ↦ (borderKansaMatrix φ 1 P Q (Q₀ + t • Q₀)).det)
        (Ici 0) 0 = deriv (F ∘ fun t : ℝ ↦ Q₀ + t • Q₀) 0 :=
      (hcomp.hasDerivAt.hasDerivWithinAt (s := Ici 0)).derivWithin (uniqueDiffWithinAt_Ici 0)
    have hdl : derivWithin (fun t : ℝ ↦ (borderKansaMatrix φ 1 P Q (Q₀ + t • Q₀)).det)
        (Iic 0) 0 = deriv (F ∘ fun t : ℝ ↦ Q₀ + t • Q₀) 0 :=
      (hcomp.hasDerivAt.hasDerivWithinAt (s := Iic 0)).derivWithin (uniqueDiffWithinAt_Iic 0)
    apply hslopes_ne
    linarith [hright.derivWithin (uniqueDiffWithinAt_Ici 0),
      hleft.derivWithin (uniqueDiffWithinAt_Iic 0), hdr, hdl]
  refine ⟨Metric.isOpen_ball, hΩ_conn, Metric.isBounded_ball, hP₀_mem, hQ₀_front, hP_inj, hQ_inj,
    hQ₀_notP, hcd, hana, hinf, hL, by norm_num, hL_inf, hspd,
    fun m R hR ↦ matern32_rbfInterpMatrix_det_ne_zero R hR, hdet_K_eq, hdet_K,
    hright, hleft, hslopes_ne, hnot_diff, fun ha ↦ hnot_diff ha.differentiableAt,
    analyticOnNhd_det_borderKansaMatrix hana one_pos P Q⟩

end Papers.arxiv_2405_18550
