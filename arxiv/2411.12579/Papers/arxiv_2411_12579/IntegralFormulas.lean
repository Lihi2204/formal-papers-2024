module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Defant, Daniel Galicer, Martín
   Mansilla, Mieczysław Mastyło, Santiago Muro, "Ryll-Wojtaszczyk Formulas for bihomogeneous
   polynomials on the sphere", arXiv:2411.12579 (v2), https://arxiv.org/abs/2411.12579v2, DOI:
   https://doi.org/10.1016/j.jfa.2026.111360. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_12579.LegendreKoornwinder
public import Papers.arxiv_2411_12579.SphereRudinTriple

import PaperLib.Analysis.OrthogonalPolynomials.JacobiAsymptotics

/-!
# Reproducing Kernels, Accessibility, and Weighted Jacobi Integral Formulas on the Complex Sphere

Formalizes under standard Lean axioms the reproducing-kernel and accessibility results for
`(p, q)`-bihomogeneous spherical harmonics `ℋ_{p, q}(S^{2n-1})` and bihomogeneous spherical
polynomials `𝔓_{p, q}(S^{2n-1})` (`n ≥ 2`), their spherical integral projection-constant
identities, the Ryll–Wojtaszczyk holomorphic specialization (`q = 0`), and the explicit weighted
`L¹`-norm Jacobi polynomial integral formulas on `[0, 1]` and `[-1, 1]`.

## Main declarations

* `Papers.arxiv_2411_12579.reproducingKernel_biharmonicSphere`,
  `Papers.arxiv_2411_12579.reproducingKernel_biharmonicSphere_e1`
* `Papers.arxiv_2411_12579.biharmonicSphereSubmodule_isStronglyAccessible`,
  `Papers.arxiv_2411_12579.biharmonicSphereSubmodule_isAccessible`,
  `Papers.arxiv_2411_12579.bihomogeneousSphereSubmodule_isAccessible`,
  `Papers.arxiv_2411_12579.reproducingKernel_bihomogeneousSphere_e1`
* `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_eq_integral_legendreDiamond`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_eq_integral_legendreDiamond`
* `Papers.arxiv_2411_12579.jacobiPrefactor`, `Papers.arxiv_2411_12579.jacobiPrefactor_def`,
  `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_eq_integral_zero_one`,
  `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_eq_integral_neg_one_one`,
  `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_neg_one_one_erratum`
* `Papers.arxiv_2411_12579.bihomogeneousSphereSubmodule_zero_right`,
  `Papers.arxiv_2411_12579.projectionConstant_biharmonicSphere_zero_right`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_zero_right_eq_biharmonic`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_zero_right`
* `Papers.arxiv_2411_12579.reproducingKernel_bihomogeneousSphere_e1_eq_jacobiPoly`,
  `Papers.arxiv_2411_12579.reproducingKernel_bihomogeneousSphere_start_erratum`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_eq_integral_zero_one`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_eq_integral_neg_one_one`,
  `Papers.arxiv_2411_12579.projectionConstant_bihomogeneousSphere_neg_one_one_erratum`

## Source correspondence

* `JFA_revised__1_.tex` (`arXiv:2411.12579v2`):
  * Lemma 4.3: `reproducingKernel_biharmonicSphere`,
    `reproducingKernel_biharmonicSphere_e1`
  * Lemma 4.4: `biharmonicSphereSubmodule_isStronglyAccessible`,
    `biharmonicSphereSubmodule_isAccessible`, `bihomogeneousSphereSubmodule_isAccessible`,
    `reproducingKernel_bihomogeneousSphere_e1`
  * Theorem 4.5: `projectionConstant_biharmonicSphere_eq_integral_legendreDiamond`,
    `projectionConstant_bihomogeneousSphere_eq_integral_legendreDiamond`
  * Remark 5.1, Equation (4): `bihomogeneousSphereSubmodule_zero_right`,
    `projectionConstant_biharmonicSphere_zero_right`,
    `projectionConstant_bihomogeneousSphere_zero_right_eq_biharmonic`,
    `projectionConstant_bihomogeneousSphere_zero_right`
  * Theorem 5.2: `jacobiPrefactor`, `jacobiPrefactor_def`,
    `projectionConstant_biharmonicSphere_eq_integral_zero_one`,
    `projectionConstant_biharmonicSphere_eq_integral_neg_one_one`,
    `projectionConstant_biharmonicSphere_neg_one_one_erratum`
  * Equation (14), Theorem 5.3: `reproducingKernel_bihomogeneousSphere_e1_eq_jacobiPoly`,
    `reproducingKernel_bihomogeneousSphere_start_erratum`,
    `projectionConstant_bihomogeneousSphere_eq_integral_zero_one`,
    `projectionConstant_bihomogeneousSphere_eq_integral_neg_one_one`,
    `projectionConstant_bihomogeneousSphere_neg_one_one_erratum`

## Formalization notes

* In Theorems 5.2 and 5.3 (`arXiv:2411.12579v2`, lines 1582 and 1634), the change of variables
  `s = 2 t - 1` from `[0, 1]` to `[-1, 1]` produces the denominator `2 ^ (n - 1 + |p - q| / 2)`
  (contributing `2 ^ (n - 2)` from `(1 - t) ^ (n - 2)`, `2 ^ (|p - q| / 2)` from
  `t ^ (|p - q| / 2)`, and `2` from `dt = ds / 2`), whereas the source writes
  `2 ^ (n + |p - q| / 2)`. Both amended identities are proved in
  `projectionConstant_biharmonicSphere_eq_integral_neg_one_one` and
  `projectionConstant_bihomogeneousSphere_eq_integral_neg_one_one`, and the `n = 2, p = q = 0`
  discrepancy (`1 / 2 ≠ 1`) is recorded in
  `projectionConstant_biharmonicSphere_neg_one_one_erratum` and
  `projectionConstant_bihomogeneousSphere_neg_one_one_erratum`.
* In Equation (14) (`arXiv:2411.12579v2`, line 1655), the reproducing-kernel prefactor is
  written with `min p q` in `Γ(min p q + n) / (Γ(n) Γ(1 + min p q))` (and Jacobi second parameter
  `q - p`), whereas the derivation on line 1747 gives `max p q` (and `|p - q|`). The unified
  identity for all `p, q : ℕ` is proved in
  `reproducingKernel_bihomogeneousSphere_e1_eq_jacobiPoly`, and the `n = 2, p = 0, q = 2`
  discrepancy (`1 ≠ 3`) is recorded in `reproducingKernel_bihomogeneousSphere_start_erratum`.
-/

public section

open Filter MeasureTheory Metric Module ProbabilityTheory Set Topology
open scoped BigOperators ComplexConjugate ENNReal Matrix MvPolynomial NNReal Submodule

namespace Papers.arxiv_2411_12579

/-! ### Section 1: Reproducing kernels and accessibility of biharmonic and bihomogeneous spaces -/

section ReproducingKernelsAndAccessibility

private lemma isAccessible_of_eq {n : ℕ} [NeZero n]
    {S T : Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] (hST : S = T)
    (h : (isRudinTriple_complexSphere n).IsAccessible S) :
    (isRudinTriple_complexSphere n).IsAccessible T := by
  subst hST; exact h

private lemma reproducingKernel_of_eq {n : ℕ} [NeZero n]
    {S T : Submodule ℂ C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ)}
    [FiniteDimensional ℂ S] [FiniteDimensional ℂ T] (hST : S = T)
    (p : sphere (0 : EuclideanSpace ℂ (Fin n)) 1 × sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (isRudinTriple_complexSphere n).reproducingKernel S p =
      (isRudinTriple_complexSphere n).reproducingKernel T p := by
  subst hST; rfl

private lemma inner_e1_apply {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    inner ℂ (e1 n : EuclideanSpace ℂ (Fin n)) η.1 = η.1 ⟨0, by omega⟩ := by
  rw [coe_e1, EuclideanSpace.inner_single_left, map_one, one_mul]

private lemma smul_eq_self_of_mem_unitaryStabilizer {n : ℕ}
    {ξ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1} {A : Matrix.unitaryGroup (Fin n) ℂ}
    (hA : A ∈ unitaryStabilizer n ξ) : A • ξ = ξ := by
  apply Subtype.ext
  rw [MvPolynomial.unitaryGroup_smul_sphere_eq, MvPolynomial.coe_unitarySphereHomeomorph_apply]
  exact mem_unitaryStabilizer_iff.mp hA

private lemma finrank_biharmonicSphere_pos {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    0 < Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) := by
  have hreal : (0 : ℝ) < (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) := by
    rw [finrank_biharmonicSphere_eq_factorial hn p q]
    have h1 : (0 : ℝ) < ((n + p + q - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  exact_mod_cast hreal

/-- **Zonal reproducing kernel formula for biharmonic spherical harmonics**: for `n ≥ 2`,
`p, q : ℕ`, and `ξ, η ∈ S^{2n-1}`, the reproducing kernel of `ℋ_{p, q}(S^{2n-1})` equals
`dim_ℂ(ℋ_{p, q}(S^{2n-1})) * L_{n, p, q}^⋄(⟪ξ, η⟫_ℂ)`. -/
theorem reproducingKernel_biharmonicSphere {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p q : ℕ)
    (ξ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (isRudinTriple_complexSphere n).reproducingKernel
        (MvPolynomial.biharmonicSphereSubmodule n p q) (ξ, η) =
      (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℂ) *
        legendreDiamond n p q (inner ℂ ξ.1 η.1) := by
  let hR := isRudinTriple_complexSphere n
  let S := MvPolynomial.biharmonicSphereSubmodule n p q
  have hinv : ∀ A ∈ unitaryStabilizer n ξ,
      ∀ ζ : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        hR.reproducingKernelSection S ξ (MvPolynomial.unitarySphereHomeomorph A ζ) =
          hR.reproducingKernelSection S ξ ζ := fun A hA ζ ↦ by
    rw [hR.reproducingKernelSection_apply, hR.reproducingKernelSection_apply]
    have hAξ : A • ξ = ξ := smul_eq_self_of_mem_unitaryStabilizer hA
    have hAζ : MvPolynomial.unitarySphereHomeomorph A ζ = A • ζ := rfl
    rw [hAζ, ← hAξ, hR.reproducingKernel_smul S (biharmonicSphereSubmodule_isSmulInvariant n p q),
      hAξ]
  have hzonal := (biharmonicSphere_stabilizer_invariant_iff hn
    (hR.reproducingKernel_mem S ξ) ξ).mp hinv η
  rw [hR.reproducingKernelSection_apply, hR.reproducingKernelSection_apply,
    hR.reproducingKernel_diag S (biharmonicSphereSubmodule_isSmulInvariant n p q) ξ] at hzonal
  exact hzonal

/-- **Basepoint `e₁` reproducing kernel formula for biharmonic spherical harmonics**: for `n ≥ 2`,
`p, q : ℕ`, and `η ∈ S^{2n-1}`, `k_{ℋ_{p, q}}(e₁, η) = dim_ℂ(ℋ_{p, q}) * L_{n, p, q}^⋄(η₀)`. -/
theorem reproducingKernel_biharmonicSphere_e1 {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p q : ℕ)
    (η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (isRudinTriple_complexSphere n).reproducingKernel
        (MvPolynomial.biharmonicSphereSubmodule n p q) (e1 n, η) =
      (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℂ) *
        legendreDiamond n p q (η.1 ⟨0, by omega⟩) := by
  rw [reproducingKernel_biharmonicSphere hn p q (e1 n) η, inner_e1_apply hn η]

/-- Every `(p, q)`-bihomogeneous spherical harmonic subspace `ℋ_{p, q}(S^{2n-1})` (`n ≥ 2`) is
strongly accessible on the complex sphere Rudin triple. -/
theorem biharmonicSphereSubmodule_isStronglyAccessible {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p q : ℕ) :
    (isRudinTriple_complexSphere n).IsStronglyAccessible
      (MvPolynomial.biharmonicSphereSubmodule n p q) := by
  let hR := isRudinTriple_complexSphere n
  let S := MvPolynomial.biharmonicSphereSubmodule n p q
  rw [hR.isStronglyAccessible_iff]
  refine ⟨e1 n, ?_⟩
  rw [hR.isStronglyAccessibleAt_iff]
  refine ⟨biharmonicSphereSubmodule_isSmulInvariant n p q, fun f hf hfix ↦ ?_⟩
  have hstab : ∀ A ∈ unitaryStabilizer n (e1 n),
      ∀ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        f (MvPolynomial.unitarySphereHomeomorph A η) = f η := fun A hA η ↦ by
    have hcomp := hfix A (smul_eq_self_of_mem_unitaryStabilizer hA)
    have hval := congrArg (fun g : C(sphere (0 : EuclideanSpace ℂ (Fin n)) 1, ℂ) ↦ g η) hcomp
    simpa [ContinuousMap.compSmulCLM_apply, MvPolynomial.unitaryGroup_smul_sphere_eq] using hval
  have hzonal := (biharmonicSphere_stabilizer_invariant_iff hn hf (e1 n)).mp hstab
  have hdim_ne : (Module.finrank ℂ S : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (finrank_biharmonicSphere_pos hn p q).ne'
  refine ⟨f (e1 n) / (Module.finrank ℂ S : ℂ), ?_⟩
  ext η
  rw [ContinuousMap.smul_apply, smul_eq_mul, hR.reproducingKernelSection_apply,
    reproducingKernel_biharmonicSphere hn p q (e1 n) η, hzonal η, ← mul_assoc,
    div_mul_cancel₀ _ hdim_ne]

/-- Every `(p, q)`-bihomogeneous spherical harmonic subspace `ℋ_{p, q}(S^{2n-1})` (`n ≥ 2`) is
accessible on the complex sphere Rudin triple. -/
theorem biharmonicSphereSubmodule_isAccessible {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p q : ℕ) :
    (isRudinTriple_complexSphere n).IsAccessible
      (MvPolynomial.biharmonicSphereSubmodule n p q) :=
  (biharmonicSphereSubmodule_isStronglyAccessible hn p q).isAccessible

/-- Every `(p, q)`-bihomogeneous spherical polynomial subspace `𝔓_{p, q}(S^{2n-1})` (`n ≥ 2`) is
accessible on the complex sphere Rudin triple. -/
theorem bihomogeneousSphereSubmodule_isAccessible {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p q : ℕ) :
    (isRudinTriple_complexSphere n).IsAccessible
      (MvPolynomial.bihomogeneousSphereSubmodule n p q) := by
  obtain ⟨hdecomp, _, horth⟩ := bihomogeneousSphereSubmodule_eq_orthogonal_decomp (n := n) p q
  exact isAccessible_of_eq hdecomp.symm <|
    (isRudinTriple_complexSphere n).isAccessible_biSup_orthogonal (Finset.range (min p q + 1))
      (fun j ↦ MvPolynomial.biharmonicSphereSubmodule n (p - j) (q - j))
      (fun j _ ↦ biharmonicSphereSubmodule_isAccessible hn (p - j) (q - j)) horth

/-- **Basepoint `e₁` reproducing kernel expansion for bihomogeneous spherical polynomials**: for
`n ≥ 2`, `p, q : ℕ`, and `η ∈ S^{2n-1}`, `k_{𝔓_{p, q}}(e₁, η)` equals the orthogonal sum
`∑_{j = 0}^{min p q} dim_ℂ(ℋ_{p - j, q - j}) * L_{n, p - j, q - j}^⋄(η₀)`. -/
theorem reproducingKernel_bihomogeneousSphere_e1 {n : ℕ} [NeZero n] (hn : 2 ≤ n) (p q : ℕ)
    (η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) :
    (isRudinTriple_complexSphere n).reproducingKernel
        (MvPolynomial.bihomogeneousSphereSubmodule n p q) (e1 n, η) =
      ∑ j ∈ Finset.range (min p q + 1),
        (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n (p - j) (q - j)) : ℂ) *
          legendreDiamond n (p - j) (q - j) (η.1 ⟨0, by omega⟩) := by
  obtain ⟨hdecomp, _, horth⟩ := bihomogeneousSphereSubmodule_eq_orthogonal_decomp (n := n) p q
  rw [reproducingKernel_of_eq hdecomp,
    (isRudinTriple_complexSphere n).reproducingKernel_biSup_orthogonal (Finset.range (min p q + 1))
      (fun j ↦ MvPolynomial.biharmonicSphereSubmodule n (p - j) (q - j)) horth (e1 n) η]
  exact Finset.sum_congr rfl fun j _ ↦
    reproducingKernel_biharmonicSphere_e1 hn (p - j) (q - j) η

/-- **Spherical integral formula for the projection constant of biharmonic spherical harmonics**:
for `n ≥ 2` and `p, q : ℕ`,
`λ(ℋ_{p, q}(S^{2n-1})) = dim_ℂ(ℋ_{p, q}) * ∫_{S^{2n-1}} |L_{n, p, q}^⋄(η₀)| dσ_n(η)`. -/
theorem projectionConstant_biharmonicSphere_eq_integral_legendreDiamond {n : ℕ} (hn : 2 ≤ n)
    (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal =
      (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) *
        ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
          ‖legendreDiamond n p q (η.1 ⟨0, by omega⟩)‖
          ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [projectionConstant_complexSphere_e1 (biharmonicSphereSubmodule_isAccessible hn p q)]
  simp_rw [reproducingKernel_biharmonicSphere_e1 hn p q, norm_mul, Complex.norm_natCast]
  rw [integral_const_mul]

/-- **Spherical integral formula for the projection constant of bihomogeneous spherical
polynomials**: for `n ≥ 2` and `p, q : ℕ`, `λ(𝔓_{p, q}(S^{2n-1}))` equals
`∫_{S^{2n-1}} |∑_{j = 0}^{min p q} dim_ℂ(ℋ_{p - j, q - j}) L^⋄_{n, p - j, q - j}(η₀)| dσ_n(η)`. -/
theorem projectionConstant_bihomogeneousSphere_eq_integral_legendreDiamond {n : ℕ} (hn : 2 ≤ n)
    (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal =
      ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        ‖∑ j ∈ Finset.range (min p q + 1),
          (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n (p - j) (q - j)) : ℂ) *
            legendreDiamond n (p - j) (q - j) (η.1 ⟨0, by omega⟩)‖
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) := by
  have _ : NeZero n := ⟨by omega⟩
  rw [projectionConstant_complexSphere_e1 (bihomogeneousSphereSubmodule_isAccessible hn p q)]
  simp_rw [reproducingKernel_bihomogeneousSphere_e1 hn p q]

end ReproducingKernelsAndAccessibility

/-! ### Section 2: Shared radial, substitution, and factorial-Gamma reduction helpers -/

section IntegralHelpers

private lemma continuous_rpow_nonneg_const {c : ℝ} (hc : 0 ≤ c) :
    Continuous (fun t : ℝ ↦ t ^ c) := by
  rcases eq_or_lt_of_le hc with rfl | hpos
  · exact continuous_const.congr fun t ↦ (Real.rpow_zero t).symm
  · exact continuous_id.rpow_const fun _ ↦ Or.inr hpos.le

private lemma sq_rpow_half_nat_eq_pow {r : ℝ} (hr : 0 ≤ r) (b : ℕ) :
    (r ^ 2) ^ ((b : ℝ) / 2) = r ^ b := by
  rw [← Real.rpow_natCast r 2, ← Real.rpow_mul hr,
    show ((2 : ℕ) : ℝ) * ((b : ℝ) / 2) = (b : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma integral_sphere_radial_eq_zero_one {n : ℕ} (hn : 2 ≤ n) (b : ℕ)
    {f : ℂ → ℝ} (hf : Continuous f) {Q : ℝ → ℝ} (hQ : Continuous Q)
    (hval : ∀ r : ℝ, 0 ≤ r → ∀ θ : ℝ,
      f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = r ^ b * |Q (2 * r ^ 2 - 1)|) :
    ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1,
        f (η.1 ⟨0, by omega⟩)
        ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) =
      ((n : ℝ) - 1) *
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * |Q (2 * t - 1)| := by
  rw [MvPolynomial.integral_complexSphere_firstCoord_eq hn hf, smul_eq_mul]
  have hθ : ∫ r in (0 : ℝ)..1, ∫ θ in (-Real.pi)..Real.pi,
        ((1 - r ^ 2) ^ (n - 2) * r) • f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      2 * Real.pi *
        ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (n - 2) * r ^ b * |Q (2 * r ^ 2 - 1)| * r := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    rw [show (fun θ : ℝ ↦
          ((1 - r ^ 2) ^ (n - 2) * r) • f ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))) =
        fun _ : ℝ ↦ (1 - r ^ 2) ^ (n - 2) * r ^ b * |Q (2 * r ^ 2 - 1)| * r from
      funext fun θ ↦ by rw [smul_eq_mul, hval r hr.1 θ]; ring,
      intervalIntegral.integral_const, smul_eq_mul]; ring
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * |Q (2 * t - 1)|
  have hg_cont : Continuous g := by
    refine (((continuous_const.sub continuous_id).pow (n - 2)).mul
      (continuous_rpow_nonneg_const (by positivity))).mul ?_
    exact continuous_abs.comp (hQ.comp ((continuous_const.mul continuous_id).sub continuous_const))
  have hsub : 2 * ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (n - 2) * r ^ b * |Q (2 * r ^ 2 - 1)| * r =
      ∫ t in (0 : ℝ)..1, g t := by
    have hcomp := intervalIntegral.integral_comp_mul_deriv (f := fun r : ℝ ↦ r ^ 2)
      (f' := fun r : ℝ ↦ 2 * r) (g := g) (a := 0) (b := 1)
      (fun r _ ↦ by simpa using hasDerivAt_pow 2 r) (by fun_prop) hg_cont
    simp only [zero_pow two_ne_zero, one_pow] at hcomp
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le zero_le_one] at hr
    dsimp only [g, Function.comp_def]
    rw [sq_rpow_half_nat_eq_pow hr.1 b]; ring
  rw [hθ, show (((n : ℝ) - 1) / Real.pi) *
      (2 * Real.pi * ∫ r in (0 : ℝ)..1, (1 - r ^ 2) ^ (n - 2) * r ^ b * |Q (2 * r ^ 2 - 1)| * r) =
      ((n : ℝ) - 1) * (2 * ∫ r in (0 : ℝ)..1,
        (1 - r ^ 2) ^ (n - 2) * r ^ b * |Q (2 * r ^ 2 - 1)| * r) by
      field_simp [Real.pi_ne_zero],
    hsub]

private lemma integral_zero_one_eq_div_two_pow_mul_integral_neg_one_one {n : ℕ} (hn : 2 ≤ n)
    (b : ℕ) {Q : ℝ → ℝ} (hQ : Continuous Q) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * |Q (2 * t - 1)| =
      ((2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + (b : ℝ) / 2))⁻¹ *
        ∫ s in (-1 : ℝ)..1, (1 - s) ^ (n - 2) * (1 + s) ^ ((b : ℝ) / 2) * |Q s| := by
  let F : ℝ → ℝ := fun s ↦ (1 - s) ^ (n - 2) * (1 + s) ^ ((b : ℝ) / 2) * |Q s|
  have hF_cont : Continuous F := by
    refine (((continuous_const.sub continuous_id).pow (n - 2)).mul ?_).mul (continuous_abs.comp hQ)
    exact (continuous_rpow_nonneg_const (by positivity)).comp (continuous_const.add continuous_id)
  have hcomp := intervalIntegral.integral_comp_mul_deriv (f := fun t : ℝ ↦ 2 * t - 1)
    (f' := fun _ : ℝ ↦ (2 : ℝ)) (g := F) (a := 0) (b := 1)
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).sub_const 1)
    continuous_const.continuousOn hF_cont
  rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * 1 - 1 = 1 by norm_num] at hcomp
  have hpow2 : (2 : ℝ) ^ (n - 2) * (2 : ℝ) ^ ((b : ℝ) / 2) * 2 =
      (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + (b : ℝ) / 2) := by
    rw [← Real.rpow_natCast (2 : ℝ) (n - 2), ← Real.rpow_add zero_lt_two,
      ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]
    congr 1
    rw [show n - 1 = (n - 2) + 1 by omega]; push_cast; ring
  have hscale : ∫ s in (-1 : ℝ)..1, F s =
      (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + (b : ℝ) / 2) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * |Q (2 * t - 1)| := by
    rw [← hcomp, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [uIcc_of_le zero_le_one] at ht
    dsimp only [F, Function.comp_def]
    rw [show 1 - (2 * t - 1) = 2 * (1 - t) by ring, show 1 + (2 * t - 1) = 2 * t by ring,
      mul_pow, Real.mul_rpow zero_le_two ht.1, ← hpow2]
    ring
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + (b : ℝ) / 2) :=
    Real.rpow_pos_of_pos zero_lt_two _
  rw [hscale, inv_mul_cancel_left₀ h2pos.ne']

private lemma finrank_biharmonicSphere_mul_koornwinder_coeff {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) *
        (((min p q).factorial * (n - 2).factorial : ℝ) /
          ((min p q + (n - 2)).factorial : ℝ)) =
      ((n + p + q - 1 : ℕ) : ℝ) * Real.Gamma ((n + max p q - 1 : ℕ) : ℝ) /
        (Real.Gamma (n : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ)) := by
  let m := min p q; let M := max p q
  have hpq_fac : p.factorial * q.factorial = m.factorial * M.factorial := by
    dsimp only [m, M]
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have hnpq_fac : (n - 2 + p).factorial * (n - 2 + q).factorial =
      (n - 2 + m).factorial * (n - 2 + M).factorial := by
    dsimp only [m, M]
    rcases le_total p q with h | h
    · rw [min_eq_left h, max_eq_right h]
    · rw [min_eq_right h, max_eq_left h, mul_comm]
  have hG_num : Real.Gamma ((n + M - 1 : ℕ) : ℝ) = ((n - 2 + M).factorial : ℝ) := by
    rw [show n + M - 1 = (n - 2 + M) + 1 by omega, Nat.cast_add, Nat.cast_one,
      Real.Gamma_nat_eq_factorial]
  have hG_n : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    conv_lhs => rw [show n = (n - 1) + 1 by omega]
    rw [Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hG_M : Real.Gamma ((1 + M : ℕ) : ℝ) = (M.factorial : ℝ) := by
    rw [show 1 + M = M + 1 by omega, Nat.cast_add, Nat.cast_one, Real.Gamma_nat_eq_factorial]
  have hpqR : (p.factorial : ℝ) * q.factorial = (m.factorial : ℝ) * M.factorial := by
    exact_mod_cast hpq_fac
  have hnpqR : ((n - 2 + p).factorial : ℝ) * (n - 2 + q).factorial =
      ((n - 2 + m).factorial : ℝ) * (n - 2 + M).factorial := by
    exact_mod_cast hnpq_fac
  rw [finrank_biharmonicSphere_eq_factorial hn p q, hG_num, hG_n, hG_M,
    show m + (n - 2) = n - 2 + m by omega]
  have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have h2 : (M.factorial : ℝ) ≠ 0 := by positivity
  have h3 : ((n - 1).factorial : ℝ) ≠ 0 := by positivity
  have h4 : ((n - 2).factorial : ℝ) ≠ 0 := by positivity
  have h5 : ((n - 2 + m).factorial : ℝ) ≠ 0 := by positivity
  rw [show ((n + p + q - 1 : ℕ) : ℝ) * (n - 2 + p).factorial * (n - 2 + q).factorial =
      ((n + p + q - 1 : ℕ) : ℝ) * (((n - 2 + p).factorial : ℝ) * (n - 2 + q).factorial) by ring,
    show (p.factorial : ℝ) * q.factorial * (n - 1).factorial * (n - 2).factorial =
      ((p.factorial : ℝ) * q.factorial) * (n - 1).factorial * (n - 2).factorial by ring,
    hnpqR, hpqR]
  change _ * ((m.factorial : ℝ) * (n - 2).factorial / (n - 2 + m).factorial) = _
  field_simp [h1, h2, h3, h4, h5]

private lemma norm_exp_int_mul_I (k : ℤ) (θ : ℝ) :
    ‖Complex.exp ((k : ℂ) * ((θ : ℂ) * Complex.I))‖ = 1 := by
  rw [show (k : ℂ) * ((θ : ℂ) * Complex.I) = (((k : ℝ) * θ : ℝ) : ℂ) * Complex.I by
      push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma gamma_nat_eq_sub_one_mul {n : ℕ} (hn : 2 ≤ n) :
    Real.Gamma (n : ℝ) = ((n : ℝ) - 1) * Real.Gamma ((n - 1 : ℕ) : ℝ) := by
  have h1 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h2 := Real.Gamma_add_one h1
  rw [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring,
    Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h2
  rwa [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]

end IntegralHelpers

/-! ### Section 3: Weighted Jacobi integral formulas for biharmonic spherical harmonics -/

section BiharmonicJacobiFormulas

/-- Explicit Gamma-function prefactor
`c(p, q, n) = (n + p + q - 1) * Γ(n + max p q - 1) / (Γ(n - 1) * Γ(1 + max p q))`
appearing in the weighted Jacobi integral formula for `λ(ℋ_{p, q}(S^{2n-1}))`. -/
noncomputable def jacobiPrefactor (p q n : ℕ) : ℝ :=
  ((n + p + q - 1 : ℕ) : ℝ) * Real.Gamma ((n + max p q - 1 : ℕ) : ℝ) /
    (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ))

/-- Defining formula for `jacobiPrefactor`. -/
theorem jacobiPrefactor_def (p q n : ℕ) :
    jacobiPrefactor p q n =
      ((n + p + q - 1 : ℕ) : ℝ) * Real.Gamma ((n + max p q - 1 : ℕ) : ℝ) /
        (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ)) := by
  rfl

/-- **Weighted `[0, 1]` Jacobi integral formula for biharmonic spherical harmonics**: for `n ≥ 2`
and `p, q : ℕ`, `λ(ℋ_{p, q}(S^{2n-1}))` equals
`c(p, q, n) ∫_0^1 (1 - t)^(n - 2) t^(|p - q| / 2) |P_{min p q}^{(n - 2, |p - q|)}(2 t - 1)| dt`. -/
theorem projectionConstant_biharmonicSphere_eq_integral_zero_one {n : ℕ} (hn : 2 ≤ n) (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal =
      jacobiPrefactor p q n *
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ (n - 2) * t ^ ((Int.natAbs ((p : ℤ) - q) : ℝ) / 2) *
            |(Polynomial.jacobiPoly ℝ ((n - 2 : ℕ) : ℝ)
              ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ) (min p q)).eval (2 * t - 1)| := by
  let b := Int.natAbs ((p : ℤ) - q)
  let cK : ℝ := ((min p q).factorial * (n - 2).factorial : ℝ) /
    ((min p q + (n - 2)).factorial : ℝ)
  let P : Polynomial ℝ := Polynomial.jacobiPoly ℝ ((n - 2 : ℕ) : ℝ) (b : ℝ) (min p q)
  have hcK_nn : 0 ≤ cK := by positivity
  have hrad := integral_sphere_radial_eq_zero_one hn b
    (f := fun w : ℂ ↦ ‖legendreDiamond n p q w‖)
    ((continuous_legendreDiamond n p q).norm)
    (Q := fun s : ℝ ↦ cK * P.eval s)
    (continuous_const.mul P.continuous)
    (fun r hr θ ↦ by
      rw [legendreDiamond_eq_jacobiPoly hn hr θ, norm_mul, norm_mul, norm_mul, norm_pow,
        norm_exp_int_mul_I, mul_one, ← Complex.ofReal_div,
        Complex.norm_real, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr,
        abs_mul, abs_of_nonneg hcK_nn]
      dsimp only [cK, b, P]; ring)
  rw [projectionConstant_biharmonicSphere_eq_integral_legendreDiamond hn p q, hrad]
  have hpull : ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * |cK * P.eval (2 * t - 1)| =
      cK * ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * |P.eval (2 * t - 1)| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [abs_mul, abs_of_nonneg hcK_nn]; ring
  rw [hpull, ← mul_assoc, ← mul_assoc, mul_right_comm _ ((n : ℝ) - 1) cK]
  congr 1
  have hmul := finrank_biharmonicSphere_mul_koornwinder_coeff hn p q
  have hGn := gamma_nat_eq_sub_one_mul hn
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hGnm1 : Real.Gamma ((n - 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hGM : Real.Gamma ((1 + max p q : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  rw [jacobiPrefactor_def]
  change (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n p q) : ℝ) * cK *
    ((n : ℝ) - 1) = _
  rw [hmul, hGn]; field_simp [hnm1, hGnm1, hGM]

/-- **Weighted `[-1, 1]` Jacobi integral formula for biharmonic spherical harmonics** (with the
corrected normalization factor `2 ^ (n - 1 + |p - q| / 2)`): for `n ≥ 2` and `p, q : ℕ`,
`λ(ℋ_{p, q}(S^{2n-1}))` equals `c(p, q, n) / 2^(n - 1 + |p - q| / 2)` times
`∫_{-1}^1 (1 - s)^(n - 2) (1 + s)^(|p - q| / 2) |P_{min p q}^{(n - 2, |p - q|)}(s)| ds`. -/
theorem projectionConstant_biharmonicSphere_eq_integral_neg_one_one {n : ℕ} (hn : 2 ≤ n)
    (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p q)).toReal =
      (jacobiPrefactor p q n /
          (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + (Int.natAbs ((p : ℤ) - q) : ℝ) / 2)) *
        ∫ s in (-1 : ℝ)..1,
          (1 - s) ^ (n - 2) * (1 + s) ^ ((Int.natAbs ((p : ℤ) - q) : ℝ) / 2) *
            |(Polynomial.jacobiPoly ℝ ((n - 2 : ℕ) : ℝ)
              ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ) (min p q)).eval s| := by
  rw [projectionConstant_biharmonicSphere_eq_integral_zero_one hn p q,
    integral_zero_one_eq_div_two_pow_mul_integral_neg_one_one hn (Int.natAbs ((p : ℤ) - q))
      (Polynomial.jacobiPoly ℝ ((n - 2 : ℕ) : ℝ)
        ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ) (min p q)).continuous]
  ring

/-- Concrete witness at `n = 2, p = 0, q = 0` documenting the factor-of-`2` discrepancy in the
`[-1, 1]` weighted Jacobi formula for biharmonic spherical harmonics (`arXiv:2411.12579v2`):
using denominator `2 ^ (n + |p - q| / 2)` yields `1 / 2`, whereas `λ(ℋ_{0, 0}(S³)) = 1`. -/
theorem projectionConstant_biharmonicSphere_neg_one_one_erratum :
    (jacobiPrefactor 0 0 2 /
        (2 : ℝ) ^ ((2 : ℝ) + (Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2)) *
      ∫ s in (-1 : ℝ)..1,
        (1 - s) ^ (2 - 2) * (1 + s) ^ ((Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2) *
          |(Polynomial.jacobiPoly ℝ ((2 - 2 : ℕ) : ℝ)
            ((Int.natAbs ((0 : ℤ) - 0) : ℕ) : ℝ) (min 0 0)).eval s| = 1 / 2 ∧
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule 2 0 0)).toReal = 1 ∧
    (jacobiPrefactor 0 0 2 /
        (2 : ℝ) ^ ((2 : ℝ) + (Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2)) *
      ∫ s in (-1 : ℝ)..1,
        (1 - s) ^ (2 - 2) * (1 + s) ^ ((Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2) *
          |(Polynomial.jacobiPoly ℝ ((2 - 2 : ℕ) : ℝ)
            ((Int.natAbs ((0 : ℤ) - 0) : ℕ) : ℝ) (min 0 0)).eval s| ≠
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule 2 0 0)).toReal := by
  have hjac00 : jacobiPrefactor 0 0 2 = 1 := by
    rw [jacobiPrefactor_def]; norm_num [Real.Gamma_one]
  have hint : ∫ s in (-1 : ℝ)..1,
      (1 - s) ^ (2 - 2) * (1 + s) ^ ((Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2) *
        |(Polynomial.jacobiPoly ℝ ((2 - 2 : ℕ) : ℝ)
          ((Int.natAbs ((0 : ℤ) - 0) : ℕ) : ℝ) (min 0 0)).eval s| = 2 := by
    simp only [Nat.sub_self, pow_zero, sub_self, Int.natAbs_zero, Nat.cast_zero, zero_div,
      Real.rpow_zero, min_self, Polynomial.jacobiPoly_zero, Polynomial.eval_one, abs_one, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hpaper : (jacobiPrefactor 0 0 2 /
        (2 : ℝ) ^ ((2 : ℝ) + (Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2)) *
      ∫ s in (-1 : ℝ)..1,
        (1 - s) ^ (2 - 2) * (1 + s) ^ ((Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2) *
          |(Polynomial.jacobiPoly ℝ ((2 - 2 : ℕ) : ℝ)
            ((Int.natAbs ((0 : ℤ) - 0) : ℕ) : ℝ) (min 0 0)).eval s| = 1 / 2 := by
    rw [hjac00, hint]; norm_num
  have htrue : (NormedSpace.projectionConstant ℂ
        (MvPolynomial.biharmonicSphereSubmodule 2 0 0)).toReal = 1 := by
    rw [projectionConstant_biharmonicSphere_eq_integral_neg_one_one le_rfl 0 0, hjac00]
    simp only [Nat.cast_zero, hint]
    norm_num
  exact ⟨hpaper, htrue, by rw [hpaper, htrue]; norm_num⟩

end BiharmonicJacobiFormulas

/-! ### Section 4: Ryll–Wojtaszczyk holomorphic specialization (`q = 0`) -/

section RyllWojtaszczykSpecialization

private lemma integral_beta_half_nat {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((p : ℝ) / 2) =
      Real.Gamma (1 + (p : ℝ) / 2) * Real.Gamma ((n - 1 : ℕ) : ℝ) /
        Real.Gamma ((n : ℝ) + (p : ℝ) / 2) := by
  have ha : (0 : ℝ) < 1 + (p : ℝ) / 2 := by positivity
  have hb : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbeta := ProbabilityTheory.beta_eq_betaIntegralReal (1 + (p : ℝ) / 2) ((n - 1 : ℕ) : ℝ)
    ha hb
  rw [ProbabilityTheory.beta,
    show 1 + (p : ℝ) / 2 + ((n - 1 : ℕ) : ℝ) = (n : ℝ) + (p : ℝ) / 2 by
      rw [Nat.cast_sub (by omega : 1 ≤ n)]; push_cast; ring] at hbeta
  rw [hbeta, Complex.betaIntegral]
  let u : ℂ := ((1 + (p : ℝ) / 2 : ℝ) : ℂ)
  let v : ℂ := (((n - 1 : ℕ) : ℝ) : ℂ)
  have hint_c := Complex.betaIntegral_convergent (u := u) (v := v)
    (by simp [u]; linarith) (by simp [v]; linarith)
  have hre_comm : (∫ x : ℝ in (0 : ℝ)..1,
        (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)).re =
      ∫ x : ℝ in (0 : ℝ)..1, ((x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)).re := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one]
    exact (integral_re hint_c.1).symm
  change ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((p : ℝ) / 2) =
    (∫ x : ℝ in (0 : ℝ)..1, (x : ℂ) ^ (u - 1) * (1 - (x : ℂ)) ^ (v - 1)).re
  rw [hre_comm, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
  dsimp only [u, v]
  rw [show (((1 + (p : ℝ) / 2 : ℝ) : ℂ) - 1) = (((p : ℝ) / 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_cpow ht.1.le,
    show ((((n - 1 : ℕ) : ℝ) : ℂ) - 1) = ((n - 2 : ℕ) : ℂ) by
      rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_sub hn]; push_cast; ring,
    Complex.cpow_natCast,
    show (1 : ℂ) - (t : ℂ) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re, mul_comm]

/-- Holomorphic (`q = 0`) bihomogeneous spherical polynomials coincide with `(p, 0)`-biharmonic
spherical harmonics: `𝔓_{p, 0}(S^{2n-1}) = ℋ_{p, 0}(S^{2n-1})`. -/
theorem bihomogeneousSphereSubmodule_zero_right (n p : ℕ) :
    MvPolynomial.bihomogeneousSphereSubmodule n p 0 =
      MvPolynomial.biharmonicSphereSubmodule n p 0 := by
  rw [MvPolynomial.bihomogeneousSphereSubmodule_def, MvPolynomial.biharmonicSphereSubmodule_def,
    MvPolynomial.biharmonicSubmodule_zero_right]

/-- Equality of projection constants `λ(𝔓_{p, 0}(S^{2n-1})) = λ(ℋ_{p, 0}(S^{2n-1}))`. -/
theorem projectionConstant_bihomogeneousSphere_zero_right_eq_biharmonic (n p : ℕ) :
    NormedSpace.projectionConstant ℂ (MvPolynomial.bihomogeneousSphereSubmodule n p 0) =
      NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p 0) := by
  rw [bihomogeneousSphereSubmodule_zero_right]

/-- **Ryll–Wojtaszczyk formula for `(p, 0)`-biharmonic spherical harmonics**: for `n ≥ 2` and
`p : ℕ`, `λ(ℋ_{p, 0}(S^{2n-1}))` equals both
`(Γ(n + p) / (Γ(n - 1) Γ(1 + p))) ∫_0^1 (1 - t)^(n-2) t^(p/2) dt` and the closed Gamma ratio
`Γ(n + p) Γ(1 + p / 2) / (Γ(1 + p) Γ(n + p / 2))`. -/
theorem projectionConstant_biharmonicSphere_zero_right {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p 0)).toReal =
      (Real.Gamma ((n + p : ℕ) : ℝ) /
        (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + p : ℕ) : ℝ))) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((p : ℝ) / 2) ∧
    (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p 0)).toReal =
      Real.Gamma ((n + p : ℕ) : ℝ) * Real.Gamma (1 + (p : ℝ) / 2) /
        (Real.Gamma ((1 + p : ℕ) : ℝ) * Real.Gamma ((n : ℝ) + (p : ℝ) / 2)) := by
  have hint_form :
      (NormedSpace.projectionConstant ℂ (MvPolynomial.biharmonicSphereSubmodule n p 0)).toReal =
        (Real.Gamma ((n + p : ℕ) : ℝ) /
          (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + p : ℕ) : ℝ))) *
          ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((p : ℝ) / 2) := by
    rw [projectionConstant_biharmonicSphere_eq_integral_zero_one hn p 0, jacobiPrefactor_def,
      max_eq_left (Nat.zero_le p), min_eq_right (Nat.zero_le p)]
    simp only [Nat.add_zero, Nat.cast_zero, sub_zero, Int.natAbs_natCast,
      Polynomial.jacobiPoly_zero, Polynomial.eval_one, abs_one, mul_one]
    have hnp_ne : ((n + p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hGnp : ((n + p - 1 : ℕ) : ℝ) * Real.Gamma ((n + p - 1 : ℕ) : ℝ) =
        Real.Gamma ((n + p : ℕ) : ℝ) := by
      have h := (Real.Gamma_add_one hnp_ne).symm
      rwa [show ((n + p - 1 : ℕ) : ℝ) + 1 = ((n + p : ℕ) : ℝ) by
        rw [Nat.cast_sub (by omega : 1 ≤ n + p)]; push_cast; ring] at h
    rw [hGnp]
  refine ⟨hint_form, ?_⟩
  rw [hint_form, integral_beta_half_nat hn p]
  have hGnm1 : Real.Gamma ((n - 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hG1p : Real.Gamma ((1 + p : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hGnp2 : Real.Gamma ((n : ℝ) + (p : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by
      have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
      linarith [Nat.cast_nonneg (α := ℝ) p])).ne'
  field_simp [hGnm1, hG1p, hGnp2]

/-- **Ryll–Wojtaszczyk formula for holomorphic `(p, 0)`-bihomogeneous spherical polynomials**: for
`n ≥ 2` and `p : ℕ`, `λ(𝔓_{p, 0}(S^{2n-1}))` equals both
`(Γ(n + p) / (Γ(n - 1) Γ(1 + p))) ∫_0^1 (1 - t)^(n-2) t^(p/2) dt` and
`Γ(n + p) Γ(1 + p / 2) / (Γ(1 + p) Γ(n + p / 2))`. -/
theorem projectionConstant_bihomogeneousSphere_zero_right {n : ℕ} (hn : 2 ≤ n) (p : ℕ) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p 0)).toReal =
      (Real.Gamma ((n + p : ℕ) : ℝ) /
        (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + p : ℕ) : ℝ))) *
        ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((p : ℝ) / 2) ∧
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p 0)).toReal =
      Real.Gamma ((n + p : ℕ) : ℝ) * Real.Gamma (1 + (p : ℝ) / 2) /
        (Real.Gamma ((1 + p : ℕ) : ℝ) * Real.Gamma ((n : ℝ) + (p : ℝ) / 2)) := by
  rw [projectionConstant_bihomogeneousSphere_zero_right_eq_biharmonic]
  exact projectionConstant_biharmonicSphere_zero_right hn p

end RyllWojtaszczykSpecialization

/-! ### Section 5: Reproducing kernel and weighted Jacobi formulas for bihomogeneous polynomials -/

section BihomogeneousJacobiFormulas

private lemma sum_finrank_mul_legendreDiamond_eq_jacobiPoly {n : ℕ} (hn : 2 ≤ n) (p q : ℕ)
    {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    ∑ j ∈ Finset.range (min p q + 1),
      (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n (p - j) (q - j)) : ℂ) *
        legendreDiamond n (p - j) (q - j) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((r : ℝ) ^ (Int.natAbs ((p : ℤ) - q)) : ℂ) *
        Complex.exp ((((p : ℤ) - q : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) *
        ((Real.Gamma ((n + max p q : ℕ) : ℝ) /
          (Real.Gamma (n : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ)) : ℝ) : ℂ) *
        (((Polynomial.jacobiPoly ℝ ((n - 1 : ℕ) : ℝ) ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ)
          (min p q)).eval (2 * r ^ 2 - 1) : ℝ) : ℂ) := by
  let m := min p q
  let M := max p q
  let b := Int.natAbs ((p : ℤ) - q)
  have hm_add_b : m + b = M := by
    dsimp only [m, M, b]
    rcases le_total p q with h | h <;>
      [rw [min_eq_left h, max_eq_right h]; rw [min_eq_right h, max_eq_left h]] <;> omega
  have hterm : ∀ j ∈ Finset.range (m + 1),
      (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n (p - j) (q - j)) : ℂ) *
        legendreDiamond n (p - j) (q - j) ((r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      ((r : ℝ) ^ b : ℂ) * Complex.exp ((((p : ℤ) - q : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) *
        (((((n + (p - j) + (q - j) - 1 : ℕ) : ℝ) *
            Real.Gamma ((n + max (p - j) (q - j) - 1 : ℕ) : ℝ) /
            (Real.Gamma (n : ℝ) * Real.Gamma ((1 + max (p - j) (q - j) : ℕ) : ℝ))) *
          (Polynomial.jacobiPoly ℝ ((n - 2 : ℕ) : ℝ) (b : ℝ) (m - j)).eval (2 * r ^ 2 - 1) :
            ℝ) : ℂ) := fun j hj ↦ by
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjp : j ≤ p := hjm.trans (min_le_left p q)
    have hjq : j ≤ q := hjm.trans (min_le_right p q)
    have hdiff : ((p - j : ℕ) : ℤ) - ((q - j : ℕ) : ℤ) = (p : ℤ) - q := by omega
    have hmin_j : min (p - j) (q - j) = m - j := by
      dsimp only [m]
      rcases le_total p q with h | h <;>
        [rw [min_eq_left h, min_eq_left (Nat.sub_le_sub_right h j)];
         rw [min_eq_right h, min_eq_right (Nat.sub_le_sub_right h j)]]
    rw [legendreDiamond_eq_jacobiPoly hn hr θ, hdiff, hmin_j, ← Complex.ofReal_div]
    have hcoeff := congrArg (fun x : ℝ ↦ (x : ℂ))
      (finrank_biharmonicSphere_mul_koornwinder_coeff hn (p - j) (q - j))
    rw [hmin_j, Complex.ofReal_mul] at hcoeff
    rw [Complex.ofReal_mul, ← hcoeff]
    dsimp only [b]; simp only [Complex.ofReal_natCast]; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Complex.ofReal_sum]
  have hreal_sum :
      ∑ j ∈ Finset.range (m + 1),
        (((n + (p - j) + (q - j) - 1 : ℕ) : ℝ) *
            Real.Gamma ((n + max (p - j) (q - j) - 1 : ℕ) : ℝ) /
            (Real.Gamma (n : ℝ) * Real.Gamma ((1 + max (p - j) (q - j) : ℕ) : ℝ))) *
          (Polynomial.jacobiPoly ℝ ((n - 2 : ℕ) : ℝ) (b : ℝ) (m - j)).eval (2 * r ^ 2 - 1) =
      (Real.Gamma ((n + M : ℕ) : ℝ) / (Real.Gamma (n : ℝ) * Real.Gamma ((1 + M : ℕ) : ℝ))) *
        (Polynomial.jacobiPoly ℝ ((n - 1 : ℕ) : ℝ) (b : ℝ) m).eval (2 * r ^ 2 - 1) := by
    let α : ℝ := ((n - 2 : ℕ) : ℝ)
    let β : ℝ := (b : ℝ)
    have hα : -1 < α := by dsimp only [α]; linarith [Nat.cast_nonneg (α := ℝ) (n - 2)]
    have hβ : -1 < β := by dsimp only [β]; linarith [Nat.cast_nonneg (α := ℝ) b]
    have hαβ : α + β + 1 ≠ 0 := by
      dsimp only [α, β]
      linarith [Nat.cast_nonneg (α := ℝ) (n - 2), Nat.cast_nonneg (α := ℝ) b]
    have hszego := Polynomial.sum_jacobiPoly_eq_jacobiPoly_add_one hα hβ hαβ m (2 * r ^ 2 - 1)
    have hGn_ne : Real.Gamma (n : ℝ) ≠ 0 :=
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
    have hrefl :
        ∑ j ∈ Finset.range (m + 1),
          (((n + (p - j) + (q - j) - 1 : ℕ) : ℝ) *
              Real.Gamma ((n + max (p - j) (q - j) - 1 : ℕ) : ℝ) /
              (Real.Gamma (n : ℝ) * Real.Gamma ((1 + max (p - j) (q - j) : ℕ) : ℝ))) *
            (Polynomial.jacobiPoly ℝ α β (m - j)).eval (2 * r ^ 2 - 1) =
        (Real.Gamma (n : ℝ))⁻¹ *
          ∑ ν ∈ Finset.range (m + 1),
            ((2 * (ν : ℝ) + α + β + 1) * Real.Gamma ((ν : ℝ) + α + β + 1) /
              Real.Gamma ((ν : ℝ) + β + 1)) *
            (Polynomial.jacobiPoly ℝ α β ν).eval (2 * r ^ 2 - 1) := by
      rw [← Finset.sum_range_reflect (fun ν ↦
        ((2 * (ν : ℝ) + α + β + 1) * Real.Gamma ((ν : ℝ) + α + β + 1) /
          Real.Gamma ((ν : ℝ) + β + 1)) *
        (Polynomial.jacobiPoly ℝ α β ν).eval (2 * r ^ 2 - 1)) (m + 1), Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hmax_j : max (p - j) (q - j) = m - j + b := by
        have h1 : max (p - j) (q - j) = M - j := by
          dsimp only [M]
          rcases le_total p q with h | h <;>
            [rw [max_eq_right h, max_eq_right (Nat.sub_le_sub_right h j)];
             rw [max_eq_left h, max_eq_left (Nat.sub_le_sub_right h j)]]
        rw [h1, ← hm_add_b]; omega
      have hsum_j : (p - j) + (q - j) = 2 * (m - j) + b := by
        have hjp : j ≤ p := hjm.trans (min_le_left p q)
        have hjq : j ≤ q := hjm.trans (min_le_right p q)
        have hpq : p + q = m + M := (min_add_max p q).symm
        omega
      rw [show m + 1 - 1 - j = m - j by omega, hmax_j]
      have h1 : ((n + (p - j) + (q - j) - 1 : ℕ) : ℝ) = 2 * ((m - j : ℕ) : ℝ) + α + β + 1 := by
        rw [show n + (p - j) + (q - j) - 1 = 2 * (m - j) + (n - 2) + b + 1 by omega]
        dsimp only [α, β]; push_cast; ring
      have h2 : ((n + (m - j + b) - 1 : ℕ) : ℝ) = ((m - j : ℕ) : ℝ) + α + β + 1 := by
        rw [show n + (m - j + b) - 1 = (m - j) + (n - 2) + b + 1 by omega]
        dsimp only [α, β]; push_cast; ring
      have h3 : ((1 + (m - j + b) : ℕ) : ℝ) = ((m - j : ℕ) : ℝ) + β + 1 := by
        dsimp only [β]; push_cast; ring
      rw [h1, h2, h3]; ring
    rw [show Polynomial.jacobiPoly ℝ ((n - 2 : ℕ) : ℝ) (b : ℝ) = Polynomial.jacobiPoly ℝ α β from
        rfl,
      hrefl, hszego]
    rw [show α + 1 = ((n - 1 : ℕ) : ℝ) by
        dsimp only [α]; rw [show n - 1 = (n - 2) + 1 by omega]; push_cast; ring,
      show (m : ℝ) + α + β + 2 = ((n + M : ℕ) : ℝ) by
        dsimp only [α, β]; rw [show n + M = m + (n - 2) + b + 2 by omega]; push_cast; ring,
      show (m : ℝ) + β + 1 = ((1 + M : ℕ) : ℝ) by
        dsimp only [β]; rw [show 1 + M = m + b + 1 by omega]; push_cast; ring]
    ring
  rw [hreal_sum, Complex.ofReal_mul]; dsimp only [m, M, b]; ring

/-- **Closed-form reproducing kernel of bihomogeneous spherical polynomials** (unified for all
`p, q : ℕ`, with `max p q` in the Gamma ratio and `|p - q|` as the second Jacobi parameter): for
`n ≥ 2`, `p, q : ℕ`, and `η ∈ S^{2n-1}` with `η₀ = r e^{i θ}` (`r ≥ 0`), `k_{𝔓_{p, q}}(e₁, η)`
equals `r^{|p - q|} e^{i (p - q) θ} (Γ(n + max p q) / (Γ(n) Γ(1 + max p q)))` times
`P_{min p q}^{(n - 1, |p - q|)}(2 r² - 1)`. -/
theorem reproducingKernel_bihomogeneousSphere_e1_eq_jacobiPoly {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (p q : ℕ) (η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1) {r θ : ℝ} (hr : 0 ≤ r)
    (hη : η.1 ⟨0, by omega⟩ = (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) :
    (isRudinTriple_complexSphere n).reproducingKernel
        (MvPolynomial.bihomogeneousSphereSubmodule n p q) (e1 n, η) =
      ((r : ℝ) ^ (Int.natAbs ((p : ℤ) - q)) : ℂ) *
        Complex.exp ((((p : ℤ) - q : ℤ) : ℂ) * ((θ : ℂ) * Complex.I)) *
        ((Real.Gamma ((n + max p q : ℕ) : ℝ) /
          (Real.Gamma (n : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ)) : ℝ) : ℂ) *
        (((Polynomial.jacobiPoly ℝ ((n - 1 : ℕ) : ℝ) ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ)
          (min p q)).eval (2 * r ^ 2 - 1) : ℝ) : ℂ) := by
  rw [reproducingKernel_bihomogeneousSphere_e1 hn p q η, hη,
    sum_finrank_mul_legendreDiamond_eq_jacobiPoly hn p q hr θ]

/-- Concrete witness at `n = 2, p = 0, q = 2, η = e₁` documenting the `min p q` vs `max p q`
discrepancy in the bihomogeneous reproducing-kernel display (`arXiv:2411.12579v2`): replacing
`max p q` by `min p q` in the Gamma ratio yields `1`, whereas `k_{𝔓_{0, 2}}(e₁, e₁) = 3`. -/
theorem reproducingKernel_bihomogeneousSphere_start_erratum :
    (((1 : ℝ) ^ (Int.natAbs ((0 : ℤ) - 2)) : ℂ) *
        Complex.exp ((((0 : ℤ) - 2 : ℤ) : ℂ) * ((0 : ℂ) * Complex.I)) *
        ((Real.Gamma ((min 0 2 + 2 : ℕ) : ℝ) /
          (Real.Gamma (2 : ℝ) * Real.Gamma ((1 + min 0 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
        (((Polynomial.jacobiPoly ℝ ((2 - 1 : ℕ) : ℝ) ((2 - 0 : ℕ) : ℝ) (min 0 2)).eval
          (2 * (1 : ℝ) ^ 2 - 1) : ℝ) : ℂ) = 1) ∧
    ((isRudinTriple_complexSphere 2).reproducingKernel
        (MvPolynomial.bihomogeneousSphereSubmodule 2 0 2) (e1 2, e1 2) = 3) ∧
    (((1 : ℝ) ^ (Int.natAbs ((0 : ℤ) - 2)) : ℂ) *
        Complex.exp ((((0 : ℤ) - 2 : ℤ) : ℂ) * ((0 : ℂ) * Complex.I)) *
        ((Real.Gamma ((min 0 2 + 2 : ℕ) : ℝ) /
          (Real.Gamma (2 : ℝ) * Real.Gamma ((1 + min 0 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
        (((Polynomial.jacobiPoly ℝ ((2 - 1 : ℕ) : ℝ) ((2 - 0 : ℕ) : ℝ) (min 0 2)).eval
          (2 * (1 : ℝ) ^ 2 - 1) : ℝ) : ℂ) ≠
      (isRudinTriple_complexSphere 2).reproducingKernel
        (MvPolynomial.bihomogeneousSphereSubmodule 2 0 2) (e1 2, e1 2)) := by
  have hpaper :
      (((1 : ℝ) ^ (Int.natAbs ((0 : ℤ) - 2)) : ℂ) *
          Complex.exp ((((0 : ℤ) - 2 : ℤ) : ℂ) * ((0 : ℂ) * Complex.I)) *
          ((Real.Gamma ((min 0 2 + 2 : ℕ) : ℝ) /
            (Real.Gamma (2 : ℝ) * Real.Gamma ((1 + min 0 2 : ℕ) : ℝ)) : ℝ) : ℂ) *
          (((Polynomial.jacobiPoly ℝ ((2 - 1 : ℕ) : ℝ) ((2 - 0 : ℕ) : ℝ) (min 0 2)).eval
            (2 * (1 : ℝ) ^ 2 - 1) : ℝ) : ℂ) = 1) := by
    rw [min_eq_left (Nat.zero_le 2)]
    simp only [zero_add, Nat.add_zero, Polynomial.jacobiPoly_zero,
      Polynomial.eval_one, Real.Gamma_two]
    norm_num
  have htrue : (isRudinTriple_complexSphere 2).reproducingKernel
      (MvPolynomial.bihomogeneousSphereSubmodule 2 0 2) (e1 2, e1 2) = 3 := by
    rw [(isRudinTriple_complexSphere 2).reproducingKernel_diag _
        (bihomogeneousSphereSubmodule_isSmulInvariant 2 0 2) (e1 2),
      MvPolynomial.finrank_bihomogeneousSphereSubmodule]
    norm_num [Nat.choose]
  exact ⟨hpaper, htrue, by rw [hpaper, htrue]; norm_num⟩

/-- **Weighted `[0, 1]` Jacobi integral formula for bihomogeneous spherical polynomials**: for
`n ≥ 2` and `p, q : ℕ`, `λ(𝔓_{p, q}(S^{2n-1}))` equals
`Γ(n + max p q) / (Γ(n - 1) Γ(1 + max p q))` times
`∫_0^1 (1 - t)^(n - 2) t^(|p - q| / 2) |P_{min p q}^{(n - 1, |p - q|)}(2 t - 1)| dt`. -/
theorem projectionConstant_bihomogeneousSphere_eq_integral_zero_one {n : ℕ} (hn : 2 ≤ n)
    (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal =
      (Real.Gamma ((n + max p q : ℕ) : ℝ) /
        (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ))) *
        ∫ t in (0 : ℝ)..1,
          (1 - t) ^ (n - 2) * t ^ ((Int.natAbs ((p : ℤ) - q) : ℝ) / 2) *
            |(Polynomial.jacobiPoly ℝ ((n - 1 : ℕ) : ℝ)
              ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ) (min p q)).eval (2 * t - 1)| := by
  let b := Int.natAbs ((p : ℤ) - q)
  let cG : ℝ := Real.Gamma ((n + max p q : ℕ) : ℝ) /
    (Real.Gamma (n : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ))
  let P : Polynomial ℝ := Polynomial.jacobiPoly ℝ ((n - 1 : ℕ) : ℝ) (b : ℝ) (min p q)
  have hcG_nn : 0 ≤ cG := by
    dsimp only [cG]
    exact div_nonneg
      (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).le
      (mul_nonneg (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).le
        (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).le)
  let f : ℂ → ℝ := fun w ↦
    ‖∑ j ∈ Finset.range (min p q + 1),
      (Module.finrank ℂ (MvPolynomial.biharmonicSphereSubmodule n (p - j) (q - j)) : ℂ) *
        legendreDiamond n (p - j) (q - j) w‖
  have hf_cont : Continuous f := by
    dsimp only [f]
    fun_prop
  have hrad := integral_sphere_radial_eq_zero_one hn b (f := f) hf_cont
    (Q := fun s : ℝ ↦ cG * P.eval s) (continuous_const.mul P.continuous)
    (fun r hr θ ↦ by
      dsimp only [f]
      rw [sum_finrank_mul_legendreDiamond_eq_jacobiPoly hn p q hr θ, norm_mul, norm_mul, norm_mul,
        norm_pow, norm_exp_int_mul_I, mul_one, Complex.norm_real, Complex.norm_real,
        Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hr,
        abs_mul, abs_of_nonneg hcG_nn]
      dsimp only [cG, b, P]; ring)
  rw [projectionConstant_bihomogeneousSphere_eq_integral_legendreDiamond hn p q]
  change ∫ η : sphere (0 : EuclideanSpace ℂ (Fin n)) 1, f (η.1 ⟨0, by omega⟩)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℂ (Fin n)) = _
  rw [hrad]
  have hpull : ∫ t in (0 : ℝ)..1,
        (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * |cG * P.eval (2 * t - 1)| =
      cG * ∫ t in (0 : ℝ)..1, (1 - t) ^ (n - 2) * t ^ ((b : ℝ) / 2) * |P.eval (2 * t - 1)| := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    rw [abs_mul, abs_of_nonneg hcG_nn]; ring
  rw [hpull, ← mul_assoc]
  congr 1
  have hGn := gamma_nat_eq_sub_one_mul hn
  have hnm1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn; linarith
  have hGnm1 : Real.Gamma ((n - 1 : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  have hGM : Real.Gamma ((1 + max p q : ℕ) : ℝ) ≠ 0 :=
    (Real.Gamma_pos_of_pos (Nat.cast_pos.mpr (by omega))).ne'
  dsimp only [cG]; rw [hGn]; field_simp [hnm1, hGnm1, hGM]

/-- **Weighted `[-1, 1]` Jacobi integral formula for bihomogeneous spherical polynomials** (with the
corrected normalization factor `2 ^ (n - 1 + |p - q| / 2)`): for `n ≥ 2` and `p, q : ℕ`,
`λ(𝔓_{p, q}(S^{2n-1}))` equals
`(1 / 2^(n - 1 + |p - q| / 2)) * (Γ(n + max p q) / (Γ(n - 1) Γ(1 + max p q)))` times
`∫_{-1}^1 (1 - s)^(n - 2) (1 + s)^(|p - q| / 2) |P_{min p q}^{(n - 1, |p - q|)}(s)| ds`. -/
theorem projectionConstant_bihomogeneousSphere_eq_integral_neg_one_one {n : ℕ} (hn : 2 ≤ n)
    (p q : ℕ) :
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule n p q)).toReal =
      (1 / (2 : ℝ) ^ (((n - 1 : ℕ) : ℝ) + (Int.natAbs ((p : ℤ) - q) : ℝ) / 2)) *
        (Real.Gamma ((n + max p q : ℕ) : ℝ) /
          (Real.Gamma ((n - 1 : ℕ) : ℝ) * Real.Gamma ((1 + max p q : ℕ) : ℝ))) *
        ∫ s in (-1 : ℝ)..1,
          (1 - s) ^ (n - 2) * (1 + s) ^ ((Int.natAbs ((p : ℤ) - q) : ℝ) / 2) *
            |(Polynomial.jacobiPoly ℝ ((n - 1 : ℕ) : ℝ)
              ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ) (min p q)).eval s| := by
  rw [projectionConstant_bihomogeneousSphere_eq_integral_zero_one hn p q,
    integral_zero_one_eq_div_two_pow_mul_integral_neg_one_one hn (Int.natAbs ((p : ℤ) - q))
      (Polynomial.jacobiPoly ℝ ((n - 1 : ℕ) : ℝ)
        ((Int.natAbs ((p : ℤ) - q) : ℕ) : ℝ) (min p q)).continuous]
  ring

/-- Concrete witness at `n = 2, p = 0, q = 0` documenting the factor-of-`2` discrepancy in the
`[-1, 1]` weighted Jacobi formula for bihomogeneous spherical polynomials (`arXiv:2411.12579v2`):
using denominator `2 ^ (n + |p - q| / 2)` yields `1 / 2`, whereas `λ(𝔓_{0, 0}(S³)) = 1`. -/
theorem projectionConstant_bihomogeneousSphere_neg_one_one_erratum :
    (1 / (2 : ℝ) ^ ((2 : ℝ) + (Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2)) *
      (Real.Gamma ((2 + max 0 0 : ℕ) : ℝ) /
        (Real.Gamma ((2 - 1 : ℕ) : ℝ) * Real.Gamma ((1 + max 0 0 : ℕ) : ℝ))) *
      ∫ s in (-1 : ℝ)..1,
        (1 - s) ^ (2 - 2) * (1 + s) ^ ((Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2) *
          |(Polynomial.jacobiPoly ℝ ((2 - 1 : ℕ) : ℝ)
            ((Int.natAbs ((0 : ℤ) - 0) : ℕ) : ℝ) (min 0 0)).eval s| = 1 / 2 ∧
    (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule 2 0 0)).toReal = 1 ∧
    (1 / (2 : ℝ) ^ ((2 : ℝ) + (Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2)) *
      (Real.Gamma ((2 + max 0 0 : ℕ) : ℝ) /
        (Real.Gamma ((2 - 1 : ℕ) : ℝ) * Real.Gamma ((1 + max 0 0 : ℕ) : ℝ))) *
      ∫ s in (-1 : ℝ)..1,
        (1 - s) ^ (2 - 2) * (1 + s) ^ ((Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2) *
          |(Polynomial.jacobiPoly ℝ ((2 - 1 : ℕ) : ℝ)
            ((Int.natAbs ((0 : ℤ) - 0) : ℕ) : ℝ) (min 0 0)).eval s| ≠
      (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule 2 0 0)).toReal := by
  have hint : ∫ s in (-1 : ℝ)..1,
      (1 - s) ^ (2 - 2) * (1 + s) ^ ((Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2) *
        |(Polynomial.jacobiPoly ℝ ((2 - 1 : ℕ) : ℝ)
          ((Int.natAbs ((0 : ℤ) - 0) : ℕ) : ℝ) (min 0 0)).eval s| = 2 := by
    simp only [Nat.sub_self, pow_zero, sub_self, Int.natAbs_zero, Nat.cast_zero, zero_div,
      Real.rpow_zero, min_self, Polynomial.jacobiPoly_zero, Polynomial.eval_one, abs_one, mul_one,
      intervalIntegral.integral_const, smul_eq_mul]
    norm_num
  have hpaper : (1 / (2 : ℝ) ^ ((2 : ℝ) + (Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2)) *
      (Real.Gamma ((2 + max 0 0 : ℕ) : ℝ) /
        (Real.Gamma ((2 - 1 : ℕ) : ℝ) * Real.Gamma ((1 + max 0 0 : ℕ) : ℝ))) *
      ∫ s in (-1 : ℝ)..1,
        (1 - s) ^ (2 - 2) * (1 + s) ^ ((Int.natAbs ((0 : ℤ) - 0) : ℝ) / 2) *
          |(Polynomial.jacobiPoly ℝ ((2 - 1 : ℕ) : ℝ)
            ((Int.natAbs ((0 : ℤ) - 0) : ℕ) : ℝ) (min 0 0)).eval s| = 1 / 2 := by
    rw [hint]; norm_num [Real.Gamma_one, Real.Gamma_two]
  have htrue : (NormedSpace.projectionConstant ℂ
        (MvPolynomial.bihomogeneousSphereSubmodule 2 0 0)).toReal = 1 := by
    rw [projectionConstant_bihomogeneousSphere_eq_integral_neg_one_one le_rfl 0 0]
    simp only [Nat.cast_zero, hint]
    norm_num [Real.Gamma_one, Real.Gamma_two]
  exact ⟨hpaper, htrue, by rw [hpaper, htrue]; norm_num⟩

end BihomogeneousJacobiFormulas

end Papers.arxiv_2411_12579
