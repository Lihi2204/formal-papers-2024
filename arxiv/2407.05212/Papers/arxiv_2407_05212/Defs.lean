module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Fritz Gesztesy, Michael M. H. Pang, and Jonathan Stanfill,
"Logarithmic Refinements of a Power Weighted Hardy--Rellich-Type Inequality",
arXiv:2407.05212 (v1, 2024-07-06 preprint), https://arxiv.org/abs/2407.05212v2.
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Geometry.Hyperbolic.SphericalHarmonic

import PaperLib.Geometry.Riemannian.SphereLaplacian
import Mathlib.Analysis.RCLike.Lemmas

/-!
# Definitions, Constants, Spherical Harmonic Modes, and Gradient Norms

This module defines the sharp constants, spherical harmonic mode basis, spherical Fourier modes,
and ambient/spherical gradient squared norms needed for the logarithmic refinement of the power
weighted Hardy--Rellich inequality on $n$-dimensional balls (`arXiv:2407.05212v2`).

## Main declarations

* `Papers.arxiv_2407_05212.sphericalHarmonicEigenvalue`,
  `Papers.arxiv_2407_05212.sphericalHarmonicEigenvalue_def`,
  `Papers.arxiv_2407_05212.sphericalHarmonicEigenvalue_zero`,
  `Papers.arxiv_2407_05212.sphericalHarmonicEigenvalue_one`,
  `Papers.arxiv_2407_05212.sphericalHarmonicEigenvalue_nonneg`,
  `Papers.arxiv_2407_05212.sphericalHarmonicEigenvalue_pos`,
  `Papers.arxiv_2407_05212.sphericalHarmonicEigenvalue_mono`,
  `Papers.arxiv_2407_05212.sphericalHarmonicEigenvalue_eq_sphereEigenvalue`:
  eigenvalues $\lambda_j = j(j + n - 2)$ of $-\Delta_{\mathbb{S}^{n-1}}$.
* `Papers.arxiv_2407_05212.caldiroliMusinaTerm`, `Papers.arxiv_2407_05212.caldiroliMusinaConst`,
  `Papers.arxiv_2407_05212.caldiroliMusinaConst_nonneg`,
  `Papers.arxiv_2407_05212.caldiroliMusinaConst_le`,
  `Papers.arxiv_2407_05212.exists_min_caldiroliMusinaTerm`:
  Caldiroli--Musina weighted Rellich constant $C_{n,\gamma}$.
* `Papers.arxiv_2407_05212.sphericalHarmonicMultiplicity`,
  `Papers.arxiv_2407_05212.sphericalHarmonicMultiplicity_zero`,
  `Papers.arxiv_2407_05212.sphericalHarmonicMultiplicity_one`,
  `Papers.arxiv_2407_05212.sphericalHarmonicMultiplicity_pos`,
  `Papers.arxiv_2407_05212.sphericalHarmonicMultiplicity_mul_eq`,
  `Papers.arxiv_2407_05212.sphericalHarmonicMultiplicity_eq_div`:
  multiplicities $m(\lambda_j)$ of spherical harmonic eigenspaces on $\mathbb{S}^{n-1}$.
* `Papers.arxiv_2407_05212.hardyRellichModeCoeff`, `Papers.arxiv_2407_05212.hardyRellichConst`,
  `Papers.arxiv_2407_05212.exists_min_hardyRellichModeCoeff`,
  `Papers.arxiv_2407_05212.hardyRellichConst_nonneg`,
  `Papers.arxiv_2407_05212.hardyRellichConst_le`,
  `Papers.arxiv_2407_05212.hardyRellichConst_le_zero`,
  `Papers.arxiv_2407_05212.hardyRellichConst_two_zero`,
  `Papers.arxiv_2407_05212.hardyRellichConst_three_zero`,
  `Papers.arxiv_2407_05212.hardyRellichConst_four_zero`,
  `Papers.arxiv_2407_05212.hardyRellichConst_of_five_le_zero`,
  `Papers.arxiv_2407_05212.four_inv_sub_add_eigen_pos_of_ne`:
  mode coefficients $\alpha_{n,\gamma,\lambda_j}$ and optimal Hardy--Rellich constant
  $A_{n,\gamma}$, including the unweighted evaluations $A_{n,0}$.
* `Papers.arxiv_2407_05212.sphericalHarmonicModeBasis`,
  `Papers.arxiv_2407_05212.sphericalHarmonicModeBasis_mem`,
  `Papers.arxiv_2407_05212.contMDiff_sphericalHarmonicModeBasis`,
  `Papers.arxiv_2407_05212.laplaceBeltrami_sphericalHarmonicModeBasis`,
  `Papers.arxiv_2407_05212.integral_sphericalHarmonicModeBasis_mul`:
  orthonormal spherical harmonic basis $\varphi_{j,\ell}$ on $\mathbb{S}^{n-1}$.
* `Papers.arxiv_2407_05212.sphericalFourierMode`,
  `Papers.arxiv_2407_05212.re_sphericalFourierMode`,
  `Papers.arxiv_2407_05212.im_sphericalFourierMode`:
  spherical harmonic Fourier coefficients $F_{f,j,\ell}(r)$.
* `Papers.arxiv_2407_05212.gradNormSq`, `Papers.arxiv_2407_05212.gradNormSq_nonneg`,
  `Papers.arxiv_2407_05212.gradNormSq_eq_sum_orthonormalBasis`,
  `Papers.arxiv_2407_05212.gradNormSq_eq_re_add_im`,
  `Papers.arxiv_2407_05212.gradNormSq_real`:
  Euclidean gradient squared norm $|\nabla f(x)|^2$ for `RCLike`-valued functions.
* `Papers.arxiv_2407_05212.sphereGradNormSq`, `Papers.arxiv_2407_05212.sphereGradNormSq_nonneg`,
  `Papers.arxiv_2407_05212.sphereGradNormSq_eq_re_add_im`,
  `Papers.arxiv_2407_05212.sphereGradNormSq_real`,
  `Papers.arxiv_2407_05212.sphereGradNormSq_smul`:
  spherical gradient squared norm $|\nabla_{\mathbb{S}^{n-1}} f(r,\cdot)(\theta)|^2$.
* `Papers.arxiv_2407_05212.sphericalHarmonicMultiplicity_two_zero_witness`:
  concrete sanity check on $\mathbb{S}^1 \subset \mathbb{R}^2$.

## Source correspondence

* `main.tex` (`arXiv:2407.05212v2`, Section 1–2):
  * `(1.2)`: `Papers.arxiv_2407_05212.caldiroliMusinaTerm`,
    `Papers.arxiv_2407_05212.caldiroliMusinaConst`.
  * `(1.4)`–`(1.5)` / `(2.8a)`–`(2.8b)`: `Papers.arxiv_2407_05212.hardyRellichModeCoeff`,
    `Papers.arxiv_2407_05212.hardyRellichConst`.
  * `(1.6)`: `Papers.arxiv_2407_05212.hardyRellichConst_two_zero`,
    `Papers.arxiv_2407_05212.hardyRellichConst_three_zero`,
    `Papers.arxiv_2407_05212.hardyRellichConst_four_zero`,
    `Papers.arxiv_2407_05212.hardyRellichConst_of_five_le_zero`.
  * `(2.3)`–`(2.6)`: `Papers.arxiv_2407_05212.sphericalHarmonicEigenvalue`,
    `Papers.arxiv_2407_05212.sphericalHarmonicMultiplicity`,
    `Papers.arxiv_2407_05212.sphericalHarmonicModeBasis`,
    `Papers.arxiv_2407_05212.sphericalFourierMode`.
  * `(2.5a)`: `Papers.arxiv_2407_05212.gradNormSq`, `Papers.arxiv_2407_05212.sphereGradNormSq`.

## Formalization Notes

None.
-/

@[expose] public section

open Bundle Filter Manifold Metric Module MvPolynomial Set Topology
open scoped ContDiff Gradient InnerProductSpace Manifold RealInnerProductSpace

noncomputable section

namespace Papers.arxiv_2407_05212

open MeasureTheory

/-! ### Section 1: Spherical harmonic eigenvalues and Caldiroli--Musina constant -/

section Eigenvalues

/-- Eigenvalue `j * (j + n - 2)` of the nonnegative spherical Laplace--Beltrami operator
`-Δ_{S^{n-1}}` on the unit sphere `S^{n-1} ⊂ ℝⁿ` for degree `j : ℕ`. -/
def sphericalHarmonicEigenvalue (n j : ℕ) : ℝ :=
  (j : ℝ) * ((j : ℝ) + (n : ℝ) - 2)

/-- Definitional unfolding of `sphericalHarmonicEigenvalue`. -/
theorem sphericalHarmonicEigenvalue_def (n j : ℕ) :
    sphericalHarmonicEigenvalue n j = (j : ℝ) * ((j : ℝ) + (n : ℝ) - 2) := rfl

@[simp, grind =]
theorem sphericalHarmonicEigenvalue_zero (n : ℕ) :
    sphericalHarmonicEigenvalue n 0 = 0 := by
  simp [sphericalHarmonicEigenvalue_def]

@[simp, grind =]
theorem sphericalHarmonicEigenvalue_one (n : ℕ) :
    sphericalHarmonicEigenvalue n 1 = (n : ℝ) - 1 := by
  simp [sphericalHarmonicEigenvalue_def]
  ring

/-- For `2 ≤ n`, every spherical harmonic eigenvalue `j * (j + n - 2)` is nonnegative. -/
theorem sphericalHarmonicEigenvalue_nonneg {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    0 ≤ sphericalHarmonicEigenvalue n j := by
  rw [sphericalHarmonicEigenvalue_def]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

/-- For `2 ≤ n` and `1 ≤ j`, the spherical harmonic eigenvalue `j * (j + n - 2)` is strictly
positive. -/
theorem sphericalHarmonicEigenvalue_pos {n j : ℕ} (hn : 2 ≤ n) (hj : 1 ≤ j) :
    0 < sphericalHarmonicEigenvalue n j := by
  rw [sphericalHarmonicEigenvalue_def]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
  nlinarith

/-- For `2 ≤ n`, `sphericalHarmonicEigenvalue n` is monotone in the degree `j`. -/
theorem sphericalHarmonicEigenvalue_mono {n : ℕ} (hn : 2 ≤ n) {j₁ j₂ : ℕ} (hj : j₁ ≤ j₂) :
    sphericalHarmonicEigenvalue n j₁ ≤ sphericalHarmonicEigenvalue n j₂ := by
  rw [sphericalHarmonicEigenvalue_def, sphericalHarmonicEigenvalue_def]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj₁' : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg j₁
  have hj' : (j₁ : ℝ) ≤ j₂ := Nat.cast_le.mpr hj
  nlinarith

/-- For `2 ≤ n`, `sphericalHarmonicEigenvalue n j` equals
`TauCeti.Mostow.sphereEigenvalue (n - 1) j`. -/
theorem sphericalHarmonicEigenvalue_eq_sphereEigenvalue {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    sphericalHarmonicEigenvalue n j = TauCeti.Mostow.sphereEigenvalue (n - 1) j := by
  rw [sphericalHarmonicEigenvalue_def, TauCeti.Mostow.sphereEigenvalue_def]
  have hn1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  rw [hn1]
  ring

private lemma sq_le_sphericalHarmonicEigenvalue {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    (j : ℝ) ^ 2 ≤ sphericalHarmonicEigenvalue n j := by
  rw [sphericalHarmonicEigenvalue_def]
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hj' : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  nlinarith

private lemma exists_min_of_tendsto_atTop {f : ℕ → ℝ} (hf : Tendsto f atTop atTop) :
    ∃ j₀ : ℕ, sInf (Set.range f) = f j₀ ∧ ∀ j : ℕ, sInf (Set.range f) ≤ f j := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (Filter.tendsto_atTop.mp hf (f 0))
  have hmem0 : (0 : ℕ) ∈ Finset.range (N + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ N)
  obtain ⟨j₀, hj₀mem, hj₀min⟩ := Finset.exists_min_image (Finset.range (N + 1)) f ⟨0, hmem0⟩
  have hle : ∀ j : ℕ, f j₀ ≤ f j := fun j ↦ by
    by_cases hj : j < N + 1
    · exact hj₀min j (Finset.mem_range.mpr hj)
    · exact (hj₀min 0 hmem0).trans (hN j (by omega))
  have hinf : sInf (Set.range f) = f j₀ :=
    le_antisymm (csInf_le ⟨f j₀, by rintro _ ⟨j, rfl⟩; exact hle j⟩ ⟨j₀, rfl⟩)
      (le_csInf (Set.range_nonempty f) (by rintro _ ⟨j, rfl⟩; exact hle j))
  exact ⟨j₀, hinf, fun j ↦ hinf ▸ hle j⟩

end Eigenvalues

section CaldiroliMusina

/-- Mode term `(((n - 2)² / 4 - (γ - 2)² / 4) + λ_j)²` appearing in the Caldiroli--Musina
weighted Rellich constant `C_{n,γ}`. -/
def caldiroliMusinaTerm (n : ℕ) (γ : ℝ) (j : ℕ) : ℝ :=
  (((n : ℝ) - 2) ^ 2 / 4 - (γ - 2) ^ 2 / 4 + sphericalHarmonicEigenvalue n j) ^ 2

/-- Definitional unfolding of `caldiroliMusinaTerm`. -/
theorem caldiroliMusinaTerm_def (n : ℕ) (γ : ℝ) (j : ℕ) :
    caldiroliMusinaTerm n γ j =
      (((n : ℝ) - 2) ^ 2 / 4 - (γ - 2) ^ 2 / 4 + sphericalHarmonicEigenvalue n j) ^ 2 := rfl

@[simp, grind =]
theorem caldiroliMusinaTerm_zero (n : ℕ) (γ : ℝ) :
    caldiroliMusinaTerm n γ 0 = (((n : ℝ) - 2) ^ 2 / 4 - (γ - 2) ^ 2 / 4) ^ 2 := by
  simp [caldiroliMusinaTerm_def]

/-- Every mode term `caldiroliMusinaTerm n γ j` is nonnegative. -/
theorem caldiroliMusinaTerm_nonneg (n : ℕ) (γ : ℝ) (j : ℕ) :
    0 ≤ caldiroliMusinaTerm n γ j :=
  sq_nonneg _

/-- Optimal Caldiroli--Musina weighted Rellich constant
`C_{n,γ} = inf_{j ∈ ℕ} caldiroliMusinaTerm n γ j`. -/
def caldiroliMusinaConst (n : ℕ) (γ : ℝ) : ℝ :=
  sInf (Set.range (caldiroliMusinaTerm n γ))

/-- Definitional unfolding of `caldiroliMusinaConst`. -/
theorem caldiroliMusinaConst_def (n : ℕ) (γ : ℝ) :
    caldiroliMusinaConst n γ = sInf (Set.range (caldiroliMusinaTerm n γ)) := rfl

/-- The Caldiroli--Musina constant `caldiroliMusinaConst n γ` is always nonnegative. -/
theorem caldiroliMusinaConst_nonneg (n : ℕ) (γ : ℝ) : 0 ≤ caldiroliMusinaConst n γ := by
  rw [caldiroliMusinaConst_def]
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨j, rfl⟩
  exact caldiroliMusinaTerm_nonneg n γ j

/-- For every `j : ℕ`, `caldiroliMusinaConst n γ ≤ caldiroliMusinaTerm n γ j`. -/
theorem caldiroliMusinaConst_le (n : ℕ) (γ : ℝ) (j : ℕ) :
    caldiroliMusinaConst n γ ≤ caldiroliMusinaTerm n γ j := by
  rw [caldiroliMusinaConst_def]
  exact csInf_le ⟨0, by rintro _ ⟨k, rfl⟩; exact caldiroliMusinaTerm_nonneg n γ k⟩ ⟨j, rfl⟩

/-- For `2 ≤ n` and any `γ : ℝ`, the infimum defining `caldiroliMusinaConst n γ` is attained at
some mode `j₀ : ℕ`. -/
theorem exists_min_caldiroliMusinaTerm {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    ∃ j₀ : ℕ, caldiroliMusinaConst n γ = caldiroliMusinaTerm n γ j₀ ∧
      ∀ j : ℕ, caldiroliMusinaConst n γ ≤ caldiroliMusinaTerm n γ j := by
  set c : ℝ := ((n : ℝ) - 2) ^ 2 / 4 - (γ - 2) ^ 2 / 4
  have htend : Tendsto (caldiroliMusinaTerm n γ) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    obtain ⟨N, hN⟩ := exists_nat_gt (|c| + |M| + 1)
    refine Filter.eventually_atTop.mpr ⟨N, fun j hj ↦ ?_⟩
    have hj_real : |c| + |M| + 1 < (j : ℝ) := hN.trans_le (Nat.cast_le.mpr hj)
    have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
      have hj1 : (1 : ℝ) ≤ j := by linarith [abs_nonneg c, abs_nonneg M]
      nlinarith
    have hlam : c + sphericalHarmonicEigenvalue n j ≥ (j : ℝ) - |c| := by
      have := sq_le_sphericalHarmonicEigenvalue hn j
      linarith [neg_abs_le c]
    have hpos : 0 ≤ (j : ℝ) - |c| := by linarith [abs_nonneg M]
    have hsq1 : (j : ℝ) - |c| ≤ ((j : ℝ) - |c|) ^ 2 := by
      have : (1 : ℝ) ≤ (j : ℝ) - |c| := by linarith [abs_nonneg M]
      nlinarith
    have hsq2 : ((j : ℝ) - |c|) ^ 2 ≤ caldiroliMusinaTerm n γ j := by
      rw [caldiroliMusinaTerm_def]
      exact pow_le_pow_left₀ hpos hlam 2
    linarith [le_abs_self M]
  exact exists_min_of_tendsto_atTop htend

end CaldiroliMusina

/-! ### Section 2: Spherical harmonic multiplicities -/

section Multiplicity

/-- Multiplicity `m(λ_j)` of the degree-`j` spherical harmonic eigenspace on `S^{n-1} ⊂ ℝⁿ`. -/
def sphericalHarmonicMultiplicity (n j : ℕ) : ℕ :=
  Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) j)

/-- Definitional unfolding of `sphericalHarmonicMultiplicity`. -/
theorem sphericalHarmonicMultiplicity_def (n j : ℕ) :
    sphericalHarmonicMultiplicity n j =
      Module.finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) j) := rfl

/-- For `1 ≤ n`, the degree-`0` spherical harmonic subspace on `S^{n-1}` is `1`-dimensional. -/
@[simp, grind =]
theorem sphericalHarmonicMultiplicity_zero {n : ℕ} (hn : 1 ≤ n) :
    sphericalHarmonicMultiplicity n 0 = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sphericalHarmonicMultiplicity_def,
    TauCeti.Mostow.finrank_sphericalHarmonicToSphereLpSubmodule_zero]

/-- For `1 ≤ n`, the degree-`1` spherical harmonic subspace on `S^{n-1} ⊂ ℝⁿ` has dimension `n`. -/
@[simp, grind =]
theorem sphericalHarmonicMultiplicity_one {n : ℕ} (hn : 1 ≤ n) :
    sphericalHarmonicMultiplicity n 1 = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [sphericalHarmonicMultiplicity_def,
    TauCeti.Mostow.finrank_sphericalHarmonicToSphereLpSubmodule_one]

/-- For `2 ≤ n` and every `j : ℕ`, the degree-`j` spherical harmonic subspace on `S^{n-1}` has
strictly positive dimension. -/
theorem sphericalHarmonicMultiplicity_pos {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    0 < sphericalHarmonicMultiplicity n j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  rcases j with _ | _ | k
  · simp [sphericalHarmonicMultiplicity_zero (by omega : 1 ≤ m + 1)]
  · rw [sphericalHarmonicMultiplicity_one (by omega : 1 ≤ m + 1)]; omega
  · rw [sphericalHarmonicMultiplicity_def,
      TauCeti.Mostow.finrank_sphericalHarmonicToSphereLpSubmodule_of_two_le m (by omega)]
    have hlt : (m + k).choose k < (m + (k + 2)).choose (k + 2) := by
      have h1 : (m + k).choose k ≤ (m + k + 1).choose (k + 1) := by
        calc
          (m + k).choose k ≤ (m + k).choose k + (m + k).choose (k + 1) := Nat.le_add_right _ _
          _ = (m + k + 1).choose (k + 1) := (Nat.choose_succ_succ (m + k) k).symm
      have h2 : (m + k + 1).choose (k + 1) < (m + k + 2).choose (k + 2) := by
        have hpos : 0 < (m + k + 1).choose (k + 2) := Nat.choose_pos (by omega)
        calc
          (m + k + 1).choose (k + 1)
            < (m + k + 1).choose (k + 1) + (m + k + 1).choose (k + 2) :=
              Nat.lt_add_of_pos_right hpos
          _ = (m + k + 2).choose (k + 2) :=
              (Nat.choose_succ_succ (m + k + 1) (k + 1)).symm
      rw [show m + (k + 2) = m + k + 2 by ring]
      exact lt_of_le_of_lt h1 h2
    rw [show m + (k + 2) - 2 = m + k by omega, show k + 2 - 2 = k by omega]
    exact Nat.sub_pos_of_lt hlt

/-- For `2 ≤ n` and every `j : ℕ`, the spherical harmonic multiplicity satisfies
`(j + n - 2) * m(λ_j) = (2j + n - 2) * C(j + n - 2, n - 2)`. -/
theorem sphericalHarmonicMultiplicity_mul_eq {n : ℕ} (hn : 2 ≤ n) (j : ℕ) :
    ((j : ℝ) + (n : ℝ) - 2) * (sphericalHarmonicMultiplicity n j : ℝ) =
      (2 * (j : ℝ) + (n : ℝ) - 2) * (((j + n - 2).choose (n - 2) : ℕ) : ℝ) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨e, rfl⟩ : ∃ e, m = e + 1 := ⟨m - 1, by omega⟩
  have hcast : ((j + (e + 1 + 1) - 2 : ℕ) : ℝ) = (j : ℝ) + (e : ℝ) := by
    have : j + (e + 1 + 1) - 2 = j + e := by omega
    rw [this, Nat.cast_add]
  rcases j with _ | _ | k
  · simp [sphericalHarmonicMultiplicity_zero (by omega : 1 ≤ e + 1 + 1),
      show e + 1 + 1 - 2 = e by omega]
  · rw [sphericalHarmonicMultiplicity_one (by omega : 1 ≤ e + 1 + 1)]
    have h1 : 1 + (e + 1 + 1) - 2 = e + 1 := by omega
    have h2 : e + 1 + 1 - 2 = e := by omega
    rw [h1, h2, Nat.choose_symm_of_eq_add (show e + 1 = e + 1 by rfl), Nat.choose_one_right]
    push_cast
    ring
  · rw [sphericalHarmonicMultiplicity_def,
      TauCeti.Mostow.finrank_sphericalHarmonicToSphereLpSubmodule_of_two_le (e + 1) (by omega)]
    have hle : (e + 1 + k).choose k ≤ (e + 1 + (k + 2)).choose (k + 2) := by
      have h1 : (e + 1 + k).choose k ≤ (e + 1 + k + 1).choose (k + 1) := by
        calc
          (e + 1 + k).choose k
            ≤ (e + 1 + k).choose k + (e + 1 + k).choose (k + 1) := Nat.le_add_right _ _
          _ = (e + 1 + k + 1).choose (k + 1) := (Nat.choose_succ_succ (e + 1 + k) k).symm
      have h2 : (e + 1 + k + 1).choose (k + 1) ≤ (e + 1 + k + 2).choose (k + 2) := by
        calc
          (e + 1 + k + 1).choose (k + 1)
            ≤ (e + 1 + k + 1).choose (k + 1) + (e + 1 + k + 1).choose (k + 2) :=
              Nat.le_add_right _ _
          _ = (e + 1 + k + 2).choose (k + 2) :=
              (Nat.choose_succ_succ (e + 1 + k + 1) (k + 1)).symm
      rw [show e + 1 + (k + 2) = e + 1 + k + 2 by ring]
      exact h1.trans h2
    have hsub1 : e + 1 + (k + 2) - 2 = e + 1 + k := by omega
    have hsub2 : k + 2 - 2 = k := by omega
    have hsub3 : k + 2 + (e + 1 + 1) - 2 = k + e + 2 := by omega
    have hsub4 : e + 1 + 1 - 2 = e := by omega
    rw [hsub1, hsub2, hsub3, hsub4, Nat.cast_sub hle]
    have hsym1 : (e + 1 + (k + 2)).choose (k + 2) = (k + e + 3).choose (e + 1) := by
      rw [show e + 1 + (k + 2) = k + e + 3 by ring,
        ← Nat.choose_symm (by omega : k + 2 ≤ k + e + 3),
        show k + e + 3 - (k + 2) = e + 1 by omega]
    have hsym2 : (e + 1 + k).choose k = (k + e + 1).choose (e + 1) := by
      rw [show e + 1 + k = k + e + 1 by ring,
        ← Nat.choose_symm (by omega : k ≤ k + e + 1),
        show k + e + 1 - k = e + 1 by omega]
    have hrec1 : (k + e + 3).choose (e + 1) =
        (k + e + 2).choose (e + 1) + (k + e + 2).choose e := by
      rw [show k + e + 3 = (k + e + 2) + 1 by ring, Nat.choose_succ_succ, add_comm]
    have hrec2 : (k + e + 2).choose (e + 1) =
        (k + e + 1).choose (e + 1) + (k + e + 1).choose e := by
      rw [show k + e + 2 = (k + e + 1) + 1 by ring, Nat.choose_succ_succ, add_comm]
    have hmul_nat : (k + 2) * (k + e + 2).choose e = (k + e + 2) * (k + e + 1).choose e := by
      have h1 := Nat.choose_succ_right_eq (k + e + 2) e
      have h2 := Nat.choose_succ_right_eq (k + e + 1) e
      rw [show k + e + 2 - e = k + 2 by omega] at h1
      rw [show k + e + 1 - e = k + 1 by omega] at h2
      have h3 : (k + e + 2).choose (e + 1) * (e + 1) =
          (k + e + 1).choose (e + 1) * (e + 1) + (k + e + 1).choose e * (e + 1) := by
        rw [hrec2, add_mul]
      rw [h1, h2] at h3
      linarith
    have hid3_r : ((k : ℝ) + 2) * (((k + e + 2).choose e : ℕ) : ℝ) =
        ((k : ℝ) + (e : ℝ) + 2) * (((k + e + 1).choose e : ℕ) : ℝ) := by
      exact_mod_cast hmul_nat
    have hLHS : ((k + 2 : ℕ) : ℝ) + ((e + 1 + 1 : ℕ) : ℝ) - 2 = (k : ℝ) + (e : ℝ) + 2 := by
      push_cast; ring
    have hRHS_f : 2 * ((k + 2 : ℕ) : ℝ) + ((e + 1 + 1 : ℕ) : ℝ) - 2 =
        2 * (k : ℝ) + (e : ℝ) + 4 := by
      push_cast; ring
    rw [hsym1, hsym2, hrec1, hrec2, hLHS, hRHS_f]
    push_cast
    have hk2 : (k : ℝ) + 2 ≠ 0 := by positivity
    apply mul_left_cancel₀ hk2
    linear_combination -((k : ℝ) + 2) * hid3_r

/-- For `2 ≤ n` and `2 < n ∨ 0 < j`, the spherical harmonic multiplicity equals
`(2j + n - 2) / (j + n - 2) * C(j + n - 2, n - 2)`. -/
theorem sphericalHarmonicMultiplicity_eq_div {n j : ℕ} (hn : 2 ≤ n) (hnj : 2 < n ∨ 0 < j) :
    (sphericalHarmonicMultiplicity n j : ℝ) =
      (2 * (j : ℝ) + (n : ℝ) - 2) / ((j : ℝ) + (n : ℝ) - 2) *
        (((j + n - 2).choose (n - 2) : ℕ) : ℝ) := by
  have hne : (j : ℝ) + (n : ℝ) - 2 ≠ 0 := by
    rcases hnj with hn2 | hj0
    · have : (3 : ℝ) ≤ n := by exact_mod_cast hn2
      have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
      linarith
    · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      have : (1 : ℝ) ≤ j := by exact_mod_cast hj0
      linarith
  have hmul := sphericalHarmonicMultiplicity_mul_eq hn j
  field_simp [hne]
  linarith

end Multiplicity

/-! ### Section 3: Hardy--Rellich mode coefficients and optimal constant -/

section HardyRellichConst

/-- Mode-`j` coefficient `α_{n,γ,λ_j}` in the Hardy--Rellich constant minimization. -/
def hardyRellichModeCoeff (n : ℕ) (γ : ℝ) (j : ℕ) : ℝ :=
  if j = 0 then ((n : ℝ) - γ) ^ 2 / 4
  else (((n : ℝ) + γ - 4) * ((n : ℝ) - γ) / 4 + sphericalHarmonicEigenvalue n j) ^ 2 /
    (((n : ℝ) + γ - 4) ^ 2 / 4 + sphericalHarmonicEigenvalue n j)

/-- Definitional unfolding of `hardyRellichModeCoeff`. -/
theorem hardyRellichModeCoeff_def (n : ℕ) (γ : ℝ) (j : ℕ) :
    hardyRellichModeCoeff n γ j =
      if j = 0 then ((n : ℝ) - γ) ^ 2 / 4
      else (((n : ℝ) + γ - 4) * ((n : ℝ) - γ) / 4 + sphericalHarmonicEigenvalue n j) ^ 2 /
        (((n : ℝ) + γ - 4) ^ 2 / 4 + sphericalHarmonicEigenvalue n j) := rfl

@[simp, grind =]
theorem hardyRellichModeCoeff_zero (n : ℕ) (γ : ℝ) :
    hardyRellichModeCoeff n γ 0 = ((n : ℝ) - γ) ^ 2 / 4 := by
  simp [hardyRellichModeCoeff_def]

@[simp, grind =]
theorem hardyRellichModeCoeff_of_pos (n : ℕ) (γ : ℝ) {j : ℕ} (hj : 0 < j) :
    hardyRellichModeCoeff n γ j =
      (((n : ℝ) + γ - 4) * ((n : ℝ) - γ) / 4 + sphericalHarmonicEigenvalue n j) ^ 2 /
        (((n : ℝ) + γ - 4) ^ 2 / 4 + sphericalHarmonicEigenvalue n j) := by
  simp [hardyRellichModeCoeff_def, hj.ne']

/-- For `2 ≤ n`, every mode coefficient `hardyRellichModeCoeff n γ j` is nonnegative. -/
theorem hardyRellichModeCoeff_nonneg {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) (j : ℕ) :
    0 ≤ hardyRellichModeCoeff n γ j := by
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [hardyRellichModeCoeff_zero]
    positivity
  · rw [hardyRellichModeCoeff_of_pos n γ hj]
    have hlam := sphericalHarmonicEigenvalue_pos hn hj
    positivity

/-- For `2 ≤ n`, `hardyRellichModeCoeff n γ j → +∞` as `j → ∞`. -/
theorem tendsto_hardyRellichModeCoeff_atTop {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    Tendsto (hardyRellichModeCoeff n γ) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro M
  set a : ℝ := ((n : ℝ) + γ - 4) * ((n : ℝ) - γ) / 4
  set b : ℝ := ((n : ℝ) + γ - 4) ^ 2 / 4
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * |a| + b + 9 * |M| + 2)
  refine Filter.eventually_atTop.mpr ⟨max N 1, fun j hj ↦ ?_⟩
  have hj1 : 1 ≤ j := le_trans (le_max_right N 1) hj
  have hjN : (N : ℝ) ≤ j := Nat.cast_le.mpr (le_trans (le_max_left N 1) hj)
  have hj_sq : (j : ℝ) ≤ (j : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj1
    nlinarith
  have hlam : (j : ℝ) ^ 2 ≤ sphericalHarmonicEigenvalue n j :=
    sq_le_sphericalHarmonicEigenvalue hn j
  set lam : ℝ := sphericalHarmonicEigenvalue n j
  have hb_nonneg : 0 ≤ b := by dsimp [b]; positivity
  have hlam_ge : 2 * |a| + b + 9 * |M| + 2 < lam := by linarith
  have hnum_ge : lam / 2 ≤ a + lam := by linarith [neg_abs_le a, abs_nonneg M, hb_nonneg]
  have hnum_pos : 0 ≤ lam / 2 := by
    linarith [abs_nonneg a, abs_nonneg M, hb_nonneg]
  have hden_pos : 0 < b + lam := by
    linarith [abs_nonneg a, abs_nonneg M, hb_nonneg]
  have hden_le : b + lam ≤ 2 * lam := by linarith [abs_nonneg a, abs_nonneg M, hb_nonneg]
  have hcoeff : lam / 8 ≤ hardyRellichModeCoeff n γ j := by
    rw [hardyRellichModeCoeff_of_pos n γ hj1]
    calc lam / 8 = (lam / 2) ^ 2 / (2 * lam) := by
          have hlam_ne : lam ≠ 0 := (sphericalHarmonicEigenvalue_pos hn hj1).ne'
          field_simp [hlam_ne]
          ring
      _ ≤ (a + lam) ^ 2 / (b + lam) := by
          gcongr
  linarith [abs_nonneg a, hb_nonneg, le_abs_self M, abs_nonneg M]

/-- Optimal power-weighted Hardy--Rellich constant
`A_{n,γ} = inf_{j ∈ ℕ} hardyRellichModeCoeff n γ j`. -/
def hardyRellichConst (n : ℕ) (γ : ℝ) : ℝ :=
  sInf (Set.range (hardyRellichModeCoeff n γ))

/-- Definitional unfolding of `hardyRellichConst`. -/
theorem hardyRellichConst_def (n : ℕ) (γ : ℝ) :
    hardyRellichConst n γ = sInf (Set.range (hardyRellichModeCoeff n γ)) := rfl

/-- For `2 ≤ n` and any `γ : ℝ`, the infimum defining `hardyRellichConst n γ` is attained at some
mode `j₀ : ℕ`. -/
theorem exists_min_hardyRellichModeCoeff {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    ∃ j₀ : ℕ, hardyRellichConst n γ = hardyRellichModeCoeff n γ j₀ ∧
      ∀ j : ℕ, hardyRellichConst n γ ≤ hardyRellichModeCoeff n γ j := by
  rw [hardyRellichConst_def]
  exact exists_min_of_tendsto_atTop (tendsto_hardyRellichModeCoeff_atTop hn γ)

/-- For `2 ≤ n`, `hardyRellichConst n γ` is nonnegative. -/
theorem hardyRellichConst_nonneg {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    0 ≤ hardyRellichConst n γ := by
  obtain ⟨j₀, hj₀, -⟩ := exists_min_hardyRellichModeCoeff hn γ
  rw [hj₀]
  exact hardyRellichModeCoeff_nonneg hn γ j₀

/-- For `2 ≤ n` and every `j : ℕ`, `hardyRellichConst n γ ≤ hardyRellichModeCoeff n γ j`. -/
theorem hardyRellichConst_le {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) (j : ℕ) :
    hardyRellichConst n γ ≤ hardyRellichModeCoeff n γ j :=
  (exists_min_hardyRellichModeCoeff hn γ).choose_spec.2 j

/-- For `2 ≤ n`, `hardyRellichConst n γ ≤ (n - γ)² / 4`. -/
theorem hardyRellichConst_le_zero {n : ℕ} (hn : 2 ≤ n) (γ : ℝ) :
    hardyRellichConst n γ ≤ ((n : ℝ) - γ) ^ 2 / 4 := by
  simpa using hardyRellichConst_le hn γ 0

private lemma hardyRellichModeCoeff_two_zero_of_pos {j : ℕ} (hj : 1 ≤ j) :
    hardyRellichModeCoeff 2 0 j = ((j : ℝ) ^ 2 - 1) ^ 2 / ((j : ℝ) ^ 2 + 1) := by
  rw [hardyRellichModeCoeff_of_pos 2 0 hj, sphericalHarmonicEigenvalue_def]
  have hj0 : (j : ℝ) ^ 2 + 1 ≠ 0 := by positivity
  have h1 : (((2 : ℕ) : ℝ) + 0 - 4) * (((2 : ℕ) : ℝ) - 0) / 4 +
      (j : ℝ) * ((j : ℝ) + ((2 : ℕ) : ℝ) - 2) = (j : ℝ) ^ 2 - 1 := by
    push_cast; ring
  have h2 : (((2 : ℕ) : ℝ) + 0 - 4) ^ 2 / 4 +
      (j : ℝ) * ((j : ℝ) + ((2 : ℕ) : ℝ) - 2) = (j : ℝ) ^ 2 + 1 := by
    push_cast; ring
  rw [h1, h2]

@[simp]
theorem hardyRellichConst_two_zero : hardyRellichConst 2 0 = 0 := by
  refine le_antisymm ?_ (hardyRellichConst_nonneg (by omega) 0)
  have hle := hardyRellichConst_le (by omega : 2 ≤ 2) 0 1
  rw [hardyRellichModeCoeff_two_zero_of_pos le_rfl] at hle
  norm_num at hle
  exact hle

private lemma hardyRellichModeCoeff_three_zero_of_pos {j : ℕ} (hj : 1 ≤ j) :
    hardyRellichModeCoeff 3 0 j =
      ((j : ℝ) * ((j : ℝ) + 1) - 3 / 4) ^ 2 / ((j : ℝ) * ((j : ℝ) + 1) + 1 / 4) := by
  rw [hardyRellichModeCoeff_of_pos 3 0 hj, sphericalHarmonicEigenvalue_def]
  push_cast
  ring

@[simp]
theorem hardyRellichConst_three_zero : hardyRellichConst 3 0 = 25 / 36 := by
  have hj1 : hardyRellichModeCoeff 3 0 1 = 25 / 36 := by
    rw [hardyRellichModeCoeff_three_zero_of_pos le_rfl]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [← hj1]
    exact hardyRellichConst_le (by omega) 0 1
  · obtain ⟨j₀, hj₀, hmin⟩ := exists_min_hardyRellichModeCoeff (by omega : 2 ≤ 3) 0
    rw [hj₀]
    rcases j₀ with _ | _ | k
    · rw [hardyRellichModeCoeff_zero]; norm_num
    · rw [hj1]
    · rw [hardyRellichModeCoeff_three_zero_of_pos (by omega)]
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hden : 0 < (((k + 2 : ℕ) : ℝ) * (((k + 2 : ℕ) : ℝ) + 1) + 1 / 4) := by
        push_cast; nlinarith
      rw [le_div_iff₀ hden]
      push_cast
      nlinarith [sq_nonneg (k : ℝ)]

private lemma hardyRellichModeCoeff_four_zero_of_pos {j : ℕ} (hj : 1 ≤ j) :
    hardyRellichModeCoeff 4 0 j = (j : ℝ) * ((j : ℝ) + 2) := by
  rw [hardyRellichModeCoeff_of_pos 4 0 hj, sphericalHarmonicEigenvalue_def]
  have hden : (((4 : ℕ) : ℝ) + 0 - 4) ^ 2 / 4 +
      (j : ℝ) * ((j : ℝ) + ((4 : ℕ) : ℝ) - 2) = (j : ℝ) * ((j : ℝ) + 2) := by
    push_cast; ring
  have hnum : (((4 : ℕ) : ℝ) + 0 - 4) * (((4 : ℕ) : ℝ) - 0) / 4 +
      (j : ℝ) * ((j : ℝ) + ((4 : ℕ) : ℝ) - 2) = (j : ℝ) * ((j : ℝ) + 2) := by
    push_cast; ring
  rw [hnum, hden, sq]
  have hj_pos : (0 : ℝ) < (j : ℝ) * ((j : ℝ) + 2) := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  exact mul_div_cancel_right₀ _ hj_pos.ne'

@[simp]
theorem hardyRellichConst_four_zero : hardyRellichConst 4 0 = 3 := by
  have hj1 : hardyRellichModeCoeff 4 0 1 = 3 := by
    rw [hardyRellichModeCoeff_four_zero_of_pos le_rfl]
    norm_num
  refine le_antisymm ?_ ?_
  · rw [← hj1]
    exact hardyRellichConst_le (by omega) 0 1
  · obtain ⟨j₀, hj₀, -⟩ := exists_min_hardyRellichModeCoeff (by omega : 2 ≤ 4) 0
    rw [hj₀]
    rcases Nat.eq_zero_or_pos j₀ with rfl | hj0
    · rw [hardyRellichModeCoeff_zero]; norm_num
    · rw [hardyRellichModeCoeff_four_zero_of_pos hj0]
      have hj0' : (1 : ℝ) ≤ j₀ := by exact_mod_cast hj0
      nlinarith

/-- For `5 ≤ n`, the unweighted Hardy--Rellich constant equals `n² / 4`. -/
theorem hardyRellichConst_of_five_le_zero {n : ℕ} (hn : 5 ≤ n) :
    hardyRellichConst n 0 = (n : ℝ) ^ 2 / 4 := by
  have hn2 : 2 ≤ n := by omega
  refine le_antisymm ?_ ?_
  · simpa using hardyRellichConst_le_zero hn2 0
  · obtain ⟨j₀, hj₀, -⟩ := exists_min_hardyRellichModeCoeff hn2 0
    rw [hj₀]
    rcases Nat.eq_zero_or_pos j₀ with rfl | hj0
    · rw [hardyRellichModeCoeff_zero]; ring_nf; rfl
    · rw [hardyRellichModeCoeff_of_pos n 0 hj0]
      set lam : ℝ := sphericalHarmonicEigenvalue n j₀
      have hlam_ge : (n : ℝ) - 1 ≤ lam := by
        rw [← sphericalHarmonicEigenvalue_one n]
        exact sphericalHarmonicEigenvalue_mono hn2 hj0
      have hden_pos : 0 < ((n : ℝ) + 0 - 4) ^ 2 / 4 + lam := by
        have : 0 < lam := sphericalHarmonicEigenvalue_pos hn2 hj0
        positivity
      rw [le_div_iff₀ hden_pos]
      have hn' : (5 : ℝ) ≤ n := by exact_mod_cast hn
      have hdiff : (((n : ℝ) + 0 - 4) * ((n : ℝ) - 0) / 4 + lam) ^ 2 -
          (n : ℝ) ^ 2 / 4 * (((n : ℝ) + 0 - 4) ^ 2 / 4 + lam) =
          lam * (lam + ((n : ℝ) ^ 2 - 8 * (n : ℝ)) / 4) := by ring
      have hnonneg : 0 ≤ lam * (lam + ((n : ℝ) ^ 2 - 8 * (n : ℝ)) / 4) := by
        have h1 : 0 ≤ lam := sphericalHarmonicEigenvalue_nonneg hn2 j₀
        have h2 : 0 ≤ lam + ((n : ℝ) ^ 2 - 8 * (n : ℝ)) / 4 := by
          nlinarith [sq_nonneg ((n : ℝ) - 2)]
        exact mul_nonneg h1 h2
      linarith

/-- Excluding the two critical cases `(n = 2, γ = 2)` and `(n = 3, γ = 1)`, any minimizing mode
`j₀` of `hardyRellichModeCoeff n γ` satisfies `0 < (n + γ - 4)² / 4 + λ_{j₀}`. -/
theorem four_inv_sub_add_eigen_pos_of_ne {n : ℕ} (hn : 2 ≤ n) (γ : ℝ)
    (h22 : ¬(n = 2 ∧ γ = 2)) (h31 : ¬(n = 3 ∧ γ = 1)) {j₀ : ℕ}
    (hj₀ : hardyRellichConst n γ = hardyRellichModeCoeff n γ j₀) :
    0 < ((n : ℝ) + γ - 4) ^ 2 / 4 + sphericalHarmonicEigenvalue n j₀ := by
  by_contra! hle
  have hnonneg1 : 0 ≤ ((n : ℝ) + γ - 4) ^ 2 / 4 := by positivity
  have hnonneg2 : 0 ≤ sphericalHarmonicEigenvalue n j₀ := sphericalHarmonicEigenvalue_nonneg hn j₀
  have hgam : (n : ℝ) + γ - 4 = 0 := by nlinarith [sq_nonneg ((n : ℝ) + γ - 4)]
  have heig : sphericalHarmonicEigenvalue n j₀ = 0 := by linarith
  have hj₀_zero : j₀ = 0 := by
    by_contra hj_ne
    have := sphericalHarmonicEigenvalue_pos hn (Nat.pos_of_ne_zero hj_ne)
    linarith
  subst hj₀_zero
  have hmin1 : hardyRellichModeCoeff n γ 0 ≤ hardyRellichModeCoeff n γ 1 := by
    rw [← hj₀]
    exact hardyRellichConst_le hn γ 1
  have h0 : hardyRellichModeCoeff n γ 0 = ((n : ℝ) - 2) ^ 2 := by
    rw [hardyRellichModeCoeff_zero]
    have hng : (n : ℝ) - γ = 2 * ((n : ℝ) - 2) := by linarith
    rw [hng]; ring
  have h1 : hardyRellichModeCoeff n γ 1 = (n : ℝ) - 1 := by
    rw [hardyRellichModeCoeff_of_pos n γ one_pos, sphericalHarmonicEigenvalue_one]
    have hng : (n : ℝ) + γ - 4 = 0 := hgam
    have hn1 : (0 : ℝ) < (n : ℝ) - 1 := by
      have : (2 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    rw [hng]
    simp only [zero_mul, zero_div, zero_add, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow]
    rw [sq, mul_div_cancel_right₀ _ hn1.ne']
  rw [h0, h1] at hmin1
  have hn_lt : n < 4 := by
    by_contra! hn4
    have : (4 : ℝ) ≤ n := by exact_mod_cast hn4
    nlinarith
  interval_cases n
  · apply h22
    refine ⟨rfl, ?_⟩
    norm_num at hgam
    linarith
  · apply h31
    refine ⟨rfl, ?_⟩
    norm_num at hgam
    linarith

end HardyRellichConst

/-! ### Section 4: Spherical harmonic basis and Fourier modes -/

section BasisAndFourierModes

/-- Canonical continuous (and smooth) representative of the `(j, ℓ)`-th orthonormal spherical
harmonic on `S^{n-1} ⊂ ℝⁿ` for `1 ≤ n`, and `0` when `n = 0`. -/
def sphericalHarmonicModeBasis (n j : ℕ) (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ) :=
  if hn : 1 ≤ n then
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
      (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin n) ⟨j, ℓ⟩)).choose
  else 0

/-- Definitional unfolding of `sphericalHarmonicModeBasis`. -/
theorem sphericalHarmonicModeBasis_def (n j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    sphericalHarmonicModeBasis n j ℓ =
      if hn : 1 ≤ n then
        let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
        (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
          (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin n) ⟨j, ℓ⟩)).choose
      else 0 := rfl

/-- For `1 ≤ n`, `sphericalHarmonicModeBasis n j ℓ` belongs to `sphericalHarmonicSubmodule` of
pure degree `j`. -/
theorem sphericalHarmonicModeBasis_mem {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    sphericalHarmonicModeBasis n j ℓ ∈ MvPolynomial.sphericalHarmonicSubmodule (Fin n) j := by
  rw [sphericalHarmonicModeBasis_def, dite_eq_left hn]
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin n) ⟨j, ℓ⟩)).choose_spec.1

/-- For `1 ≤ n`, the `L²(volume.toSphere)` image of `sphericalHarmonicModeBasis n j ℓ` equals
`MvPolynomial.sphericalHarmonicToSphereHilbertBasis ⟨j, ℓ⟩`. -/
theorem toLp_sphericalHarmonicModeBasis {n : ℕ} (hn : 1 ≤ n) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
    ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ
        (sphericalHarmonicModeBasis n j ℓ) =
      MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n) ⟨j, ℓ⟩ := by
  rw [sphericalHarmonicModeBasis_def, dite_eq_left hn]
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  exact (MvPolynomial.mem_sphericalHarmonicToSphereLpSubmodule_iff.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis_mem (σ := Fin n) ⟨j, ℓ⟩)).choose_spec.2

/-- For `2 ≤ n`, every spherical harmonic basis function `sphericalHarmonicModeBasis n j ℓ` is
smooth (`C^∞`) on `S^{n-1}`. -/
theorem contMDiff_sphericalHarmonicModeBasis {n : ℕ} (hn : 2 ≤ n) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    ContMDiff (𝓡 (n - 1)) 𝓘(ℝ) ∞
      (sphericalHarmonicModeBasis n j ℓ :
        Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) := by
  have hmem := sphericalHarmonicModeBasis_mem (by omega : 1 ≤ n) j ℓ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact MvPolynomial.contMDiff_of_mem_sphericalHarmonicSubmodule hmem

/-- For `2 ≤ n`, `sphericalHarmonicModeBasis n j ℓ` is an eigenfunction of the spherical
Laplace--Beltrami operator on `S^{n-1}` with eigenvalue `-sphericalHarmonicEigenvalue n j`. -/
theorem laplaceBeltrami_sphericalHarmonicModeBasis {n : ℕ} (hn : 2 ≤ n) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j))
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    TauCeti.Manifold.laplaceBeltrami (𝓡 (n - 1))
        (sphericalHarmonicModeBasis n j ℓ :
          Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → ℝ) θ =
      -sphericalHarmonicEigenvalue n j * sphericalHarmonicModeBasis n j ℓ θ := by
  have hmem := sphericalHarmonicModeBasis_mem (by omega : 1 ≤ n) j ℓ
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have heig := MvPolynomial.laplaceBeltrami_of_mem_sphericalHarmonicSubmodule hmem θ
  have hm1 : (m + 1) - 1 = m := Nat.add_sub_cancel m 1
  dsimp only
  rw [show (-((j : ℝ) * ((j : ℝ) + (m : ℝ) - 1)) * sphericalHarmonicModeBasis (m + 1) j ℓ θ) =
      -sphericalHarmonicEigenvalue (m + 1) j * sphericalHarmonicModeBasis (m + 1) j ℓ θ from by
        rw [sphericalHarmonicEigenvalue_def]; push_cast; ring] at heig
  convert heig

private lemma inner_toLp_toSphere_eq_integral_fin (n : ℕ)
    (f g : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, ℝ)) :
    ⟪ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ f,
      ContinuousMap.toLp 2 (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere ℝ g⟫_ℝ =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1, f θ * g θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards
    [f.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere,
     g.coeFn_toAEEqFun (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere] with θ h₁ h₂
  simp [h₁, h₂, mul_comm]

/-- For `1 ≤ n`, the spherical harmonic basis `sphericalHarmonicModeBasis n` is orthonormal in
`L²(S^{n-1}; volume.toSphere)`. -/
theorem integral_sphericalHarmonicModeBasis_mul {n : ℕ} (hn : 1 ≤ n) (j₁ j₂ : ℕ)
    (ℓ₁ : Fin (sphericalHarmonicMultiplicity n j₁))
    (ℓ₂ : Fin (sphericalHarmonicMultiplicity n j₂)) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        sphericalHarmonicModeBasis n j₁ ℓ₁ θ * sphericalHarmonicModeBasis n j₂ ℓ₂ θ
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere =
      if (⟨j₁, ℓ₁⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) = ⟨j₂, ℓ₂⟩
      then 1 else 0 := by
  classical
  let _ : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rw [← inner_toLp_toSphere_eq_integral_fin,
    toLp_sphericalHarmonicModeBasis hn j₁ ℓ₁,
    toLp_sphericalHarmonicModeBasis hn j₂ ℓ₂]
  have horth := orthonormal_iff_ite.mp
    (MvPolynomial.sphericalHarmonicToSphereHilbertBasis (σ := Fin n)).orthonormal
    ⟨j₁, ℓ₁⟩ ⟨j₂, ℓ₂⟩
  rcases eq_or_ne j₁ j₂ with rfl | hj
  · rcases eq_or_ne ℓ₁ ℓ₂ with rfl | hℓ
    · simpa using horth
    · have hne1 : (⟨j₁, ℓ₁⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) ≠ ⟨j₁, ℓ₂⟩ :=
        fun h ↦ hℓ (eq_of_heq (Sigma.ext_iff.mp h).2)
      have hne2 : (⟨j₁, ℓ₁⟩ : Σ d : ℕ,
          Fin (finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) d))) ≠
          ⟨j₁, ℓ₂⟩ :=
        fun h ↦ hℓ (eq_of_heq (Sigma.ext_iff.mp h).2)
      simpa [hne1, hne2] using horth
  · have hne1 : (⟨j₁, ℓ₁⟩ : Σ d : ℕ, Fin (sphericalHarmonicMultiplicity n d)) ≠ ⟨j₂, ℓ₂⟩ :=
      fun h ↦ hj (congrArg Sigma.fst h)
    have hne2 : (⟨j₁, ℓ₁⟩ : Σ d : ℕ,
        Fin (finrank ℝ (MvPolynomial.sphericalHarmonicToSphereLpSubmodule (Fin n) d))) ≠
        ⟨j₂, ℓ₂⟩ :=
      fun h ↦ hj (congrArg Sigma.fst h)
    simpa [hne1, hne2] using horth

/-- Spherical harmonic Fourier coefficient `F_{f,j,ℓ}(r)` of `f : ℝⁿ → 𝕜` at radius `r : ℝ`. -/
def sphericalFourierMode (n : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (r : ℝ) : 𝕜 :=
  ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
    RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
      f (r • (θ : EuclideanSpace ℝ (Fin n)))
    ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere

/-- Definitional unfolding of `sphericalFourierMode`. -/
theorem sphericalFourierMode_def (n : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) (r : ℝ) :
    sphericalFourierMode n f j ℓ r =
      ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
        RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
          f (r • (θ : EuclideanSpace ℝ (Fin n)))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := rfl

private lemma integrable_mode_mul_slice (n : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) {r : ℝ}
    (hf : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (r • (θ : EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
        f (r • (θ : EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere := by
  have hcont : Continuous (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      RCLike.ofReal (K := 𝕜) (sphericalHarmonicModeBasis n j ℓ θ)) :=
    RCLike.continuous_ofReal.comp (sphericalHarmonicModeBasis n j ℓ).continuous
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hcont.continuousOn
  exact hf.bdd_mul hcont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun θ ↦ hC θ (Set.mem_univ θ))

/-- Real part of `sphericalFourierMode` equals `sphericalFourierMode` of the real part when the
spherical slice at radius `r` is integrable. -/
theorem re_sphericalFourierMode (n : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) {r : ℝ}
    (hf : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (r • (θ : EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    RCLike.re (sphericalFourierMode n f j ℓ r) =
      sphericalFourierMode n (fun x ↦ RCLike.re (f x)) j ℓ r := by
  rw [sphericalFourierMode_def, sphericalFourierMode_def]
  change (RCLike.reCLM (K := 𝕜)) _ = _
  rw [← RCLike.reCLM.integral_comp_comm (integrable_mode_mul_slice n j ℓ hf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  change RCLike.re (RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
      f (r • (θ : EuclideanSpace ℝ (Fin n)))) =
    RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
      RCLike.re (f (r • (θ : EuclideanSpace ℝ (Fin n))))
  rw [RCLike.re_ofReal_mul, RCLike.ofReal_real_eq_id, id_eq]

/-- Imaginary part of `sphericalFourierMode` equals `sphericalFourierMode` of the imaginary part
when the spherical slice at radius `r` is integrable. -/
theorem im_sphericalFourierMode (n : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    {f : EuclideanSpace ℝ (Fin n) → 𝕜} (j : ℕ)
    (ℓ : Fin (sphericalHarmonicMultiplicity n j)) {r : ℝ}
    (hf : Integrable (fun θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
      f (r • (θ : EuclideanSpace ℝ (Fin n))))
      (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere) :
    RCLike.im (sphericalFourierMode n f j ℓ r) =
      sphericalFourierMode n (fun x ↦ RCLike.im (f x)) j ℓ r := by
  rw [sphericalFourierMode_def, sphericalFourierMode_def]
  change (RCLike.imCLM (K := 𝕜)) _ = _
  rw [← RCLike.imCLM.integral_comp_comm (integrable_mode_mul_slice n j ℓ hf)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun θ ↦ ?_)
  change RCLike.im (RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
      f (r • (θ : EuclideanSpace ℝ (Fin n)))) =
    RCLike.ofReal (sphericalHarmonicModeBasis n j ℓ θ) *
      RCLike.im (f (r • (θ : EuclideanSpace ℝ (Fin n))))
  rw [RCLike.im_ofReal_mul, RCLike.ofReal_real_eq_id, id_eq]

end BasisAndFourierModes

/-! ### Section 5: Ambient and spherical gradient squared norms -/

section GradientNorms

/-- Euclidean squared gradient norm `|(∇ f)(x)|² = ∑ᵢ ‖Df(x)(eᵢ)‖²` for an `RCLike`-valued
function on a finite-dimensional real inner product space. -/
def gradNormSq {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [RCLike 𝕜] (f : E → 𝕜) (x : E) : ℝ :=
  ∑ i, ‖fderiv ℝ f x (stdOrthonormalBasis ℝ E i)‖ ^ 2

/-- Definitional unfolding of `gradNormSq`. -/
theorem gradNormSq_def {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [RCLike 𝕜] (f : E → 𝕜) (x : E) :
    gradNormSq f x = ∑ i, ‖fderiv ℝ f x (stdOrthonormalBasis ℝ E i)‖ ^ 2 := rfl

/-- `gradNormSq f x` is always nonnegative. -/
theorem gradNormSq_nonneg {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [RCLike 𝕜] (f : E → 𝕜) (x : E) :
    0 ≤ gradNormSq f x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_norm_clm_apply_sq_eq {E 𝕜 ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [RCLike 𝕜] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] 𝕜) :
    ∑ i, ‖L (b i)‖ ^ 2 =
      ‖(InnerProductSpace.toDual ℝ E).symm ((RCLike.reCLM (K := 𝕜)).comp L)‖ ^ 2 +
        ‖(InnerProductSpace.toDual ℝ E).symm ((RCLike.imCLM (K := 𝕜)).comp L)‖ ^ 2 := by
  have hpt (v : E) : ‖L v‖ ^ 2 =
      ⟪(InnerProductSpace.toDual ℝ E).symm ((RCLike.reCLM (K := 𝕜)).comp L), v⟫_ℝ ^ 2 +
        ⟪(InnerProductSpace.toDual ℝ E).symm ((RCLike.imCLM (K := 𝕜)).comp L), v⟫_ℝ ^ 2 := by
    rw [InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      RCLike.reCLM_apply, RCLike.imCLM_apply, RCLike.norm_sq_eq_def]
    ring
  simp_rw [hpt, Finset.sum_add_distrib, b.sum_sq_inner_left]

/-- `gradNormSq f x` is independent of the choice of orthonormal basis of `E`. -/
theorem gradNormSq_eq_sum_orthonormalBasis {E 𝕜 ι : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [RCLike 𝕜] [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (f : E → 𝕜) (x : E) :
    gradNormSq f x = ∑ i, ‖fderiv ℝ f x (b i)‖ ^ 2 := by
  rw [gradNormSq_def, sum_norm_clm_apply_sq_eq (stdOrthonormalBasis ℝ E) (fderiv ℝ f x),
    sum_norm_clm_apply_sq_eq b (fderiv ℝ f x)]

/-- When `f : E → 𝕜` is ℝ-differentiable at `x`, `gradNormSq f x` splits into the squared norms of
the real gradients of `RCLike.re ∘ f` and `RCLike.im ∘ f`. -/
theorem gradNormSq_eq_re_add_im {E 𝕜 : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [RCLike 𝕜] {f : E → 𝕜} {x : E} (hf : DifferentiableAt ℝ f x) :
    gradNormSq f x =
      ‖gradient (fun y ↦ RCLike.re (f y)) x‖ ^ 2 +
        ‖gradient (fun y ↦ RCLike.im (f y)) x‖ ^ 2 := by
  rw [gradNormSq_def, sum_norm_clm_apply_sq_eq (stdOrthonormalBasis ℝ E) (fderiv ℝ f x)]
  have hre : (RCLike.reCLM (K := 𝕜)).comp (fderiv ℝ f x) =
      fderiv ℝ (fun y ↦ RCLike.re (f y)) x :=
    ((RCLike.reCLM (K := 𝕜)).hasFDerivAt.comp x hf.hasFDerivAt).fderiv.symm
  have him : (RCLike.imCLM (K := 𝕜)).comp (fderiv ℝ f x) =
      fderiv ℝ (fun y ↦ RCLike.im (f y)) x :=
    ((RCLike.imCLM (K := 𝕜)).hasFDerivAt.comp x hf.hasFDerivAt).fderiv.symm
  rw [hre, him]
  rfl

/-- For real-valued functions, `gradNormSq f x` equals `‖gradient f x‖²` unconditionally. -/
@[simp]
theorem gradNormSq_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → ℝ) (x : E) :
    gradNormSq f x = ‖gradient f x‖ ^ 2 := by
  rw [gradNormSq_def]
  have hpt (i : Fin (Module.finrank ℝ E)) :
      ‖fderiv ℝ f x (stdOrthonormalBasis ℝ E i)‖ ^ 2 =
        ⟪gradient f x, stdOrthonormalBasis ℝ E i⟫_ℝ ^ 2 := by
    rw [inner_gradient_left, Real.norm_eq_abs, sq_abs]
  simp_rw [hpt, (stdOrthonormalBasis ℝ E).sum_sq_inner_left]

/-- Squared norm `|(∇_{S^{n-1}} f(r, ·))(θ)|²` of the spherical gradient of `f : ℝⁿ → 𝕜` at
`x = r • θ` (with `r = ‖x‖` and `θ = ‖x‖⁻¹ • x`) when `2 ≤ n` and `x ≠ 0`, and `0` otherwise. -/
def sphereGradNormSq (n : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if h : 2 ≤ n ∧ x ≠ 0 then
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    let θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h.2)])⟩
    ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          RCLike.re (f (‖x‖ • (q : EuclideanSpace ℝ (Fin n))))) θ‖ ^ 2 +
      ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          RCLike.im (f (‖x‖ • (q : EuclideanSpace ℝ (Fin n))))) θ‖ ^ 2
  else 0

/-- Definitional unfolding of `sphereGradNormSq`. -/
theorem sphereGradNormSq_def (n : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    sphereGradNormSq n f x =
      if h : 2 ≤ n ∧ x ≠ 0 then
        let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
          ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
        let θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
          ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr h.2)])⟩
        ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
            (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              RCLike.re (f (‖x‖ • (q : EuclideanSpace ℝ (Fin n))))) θ‖ ^ 2 +
          ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
            (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
              RCLike.im (f (‖x‖ • (q : EuclideanSpace ℝ (Fin n))))) θ‖ ^ 2
      else 0 := rfl

/-- `sphereGradNormSq n f x` is always nonnegative. -/
theorem sphereGradNormSq_nonneg (n : ℕ) {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) (x : EuclideanSpace ℝ (Fin n)) :
    0 ≤ sphereGradNormSq n f x := by
  rw [sphereGradNormSq_def]
  split_ifs with h
  · positivity
  · exact le_rfl

/-- For `2 ≤ n` and `x ≠ 0`, `sphereGradNormSq n f x` splits into the squared spherical gradient
norms of the real and imaginary slices at radius `‖x‖`. -/
theorem sphereGradNormSq_eq_re_add_im {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    let θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    sphereGradNormSq n f x =
      ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            RCLike.re (f (‖x‖ • (q : EuclideanSpace ℝ (Fin n))))) θ‖ ^ 2 +
        ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            RCLike.im (f (‖x‖ • (q : EuclideanSpace ℝ (Fin n))))) θ‖ ^ 2 := by
  rw [sphereGradNormSq_def, dite_eq_left ⟨hn, hx⟩]

/-- For real-valued functions, `2 ≤ n`, and `x ≠ 0`, `sphereGradNormSq n f x` simplifies to the
squared norm of the spherical gradient of `q ↦ f (‖x‖ • q)`. -/
@[simp]
theorem sphereGradNormSq_real {n : ℕ} (hn : 2 ≤ n)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    let θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 :=
      ⟨‖x‖⁻¹ • x, mem_sphere_zero_iff_norm.mpr (by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)])⟩
    sphereGradNormSq n f x =
      ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          f (‖x‖ • (q : EuclideanSpace ℝ (Fin n)))) θ‖ ^ 2 := by
  intro _ θ
  rw [sphereGradNormSq_eq_re_add_im hn f hx]
  simp only [RCLike.re_to_real, RCLike.im_to_real]
  rw [TauCeti.Manifold.mgradient_const, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, add_zero]

/-- Polar evaluation of `sphereGradNormSq`: for `2 ≤ n`, `0 < r`, and `θ` on the unit sphere,
`sphereGradNormSq n f (r • θ)` equals the sum of squared spherical gradient norms of the real and
imaginary slices `q ↦ f (r • q)` at `θ`. -/
theorem sphereGradNormSq_smul {n : ℕ} (hn : 2 ≤ n) {𝕜 : Type*} [RCLike 𝕜]
    (f : EuclideanSpace ℝ (Fin n) → 𝕜) {r : ℝ} (hr : 0 < r)
    (θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) :
    let _ : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = (n - 1) + 1) :=
      ⟨by rw [finrank_euclideanSpace_fin]; omega⟩
    sphereGradNormSq n f (r • (θ : EuclideanSpace ℝ (Fin n))) =
      ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            RCLike.re (f (r • (q : EuclideanSpace ℝ (Fin n))))) θ‖ ^ 2 +
        ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
          (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
            RCLike.im (f (r • (q : EuclideanSpace ℝ (Fin n))))) θ‖ ^ 2 := by
  intro _
  have hnorm : ‖r • (θ : EuclideanSpace ℝ (Fin n))‖ = r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le, norm_eq_of_mem_sphere θ, mul_one]
  have hx : r • (θ : EuclideanSpace ℝ (Fin n)) ≠ 0 := by
    rw [← norm_ne_zero_iff, hnorm]
    exact hr.ne'
  have hθ : ∀ hp, (⟨‖r • (θ : EuclideanSpace ℝ (Fin n))‖⁻¹ • (r • (θ : EuclideanSpace ℝ (Fin n))),
      hp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1) = θ := fun _ ↦ by
    apply Subtype.ext
    dsimp only
    rw [hnorm, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  rw [sphereGradNormSq_eq_re_add_im hn f hx]
  simp only [hnorm]
  exact congrArg (fun p : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
    ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          RCLike.re (f (r • (q : EuclideanSpace ℝ (Fin n))))) p‖ ^ 2 +
      ‖TauCeti.Manifold.mgradient (𝓡 (n - 1))
        (fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 ↦
          RCLike.im (f (r • (q : EuclideanSpace ℝ (Fin n))))) p‖ ^ 2) (hθ _)

end GradientNorms

/-! ### Section 6: Concrete sanity checks -/

section Witnesses

/-- Sanity check on `S¹ ⊂ ℝ²`: the degree-`0`, degree-`1`, and degree-`2` spherical harmonic
multiplicities equal `1`, `2`, and `2` respectively, matching `(2j + n - 2)/(j + n - 2) *
C(j + n - 2, n - 2)` where defined (`j ≥ 1`) and `1` at `j = 0`. -/
theorem sphericalHarmonicMultiplicity_two_zero_witness :
    sphericalHarmonicMultiplicity 2 0 = 1 ∧
      sphericalHarmonicMultiplicity 2 1 = 2 ∧
      sphericalHarmonicMultiplicity 2 2 = 2 := by
  refine ⟨sphericalHarmonicMultiplicity_zero (by omega),
    sphericalHarmonicMultiplicity_one (by omega), ?_⟩
  have h := sphericalHarmonicMultiplicity_eq_div (n := 2) (j := 2) (by omega) (Or.inr (by omega))
  norm_num at h
  exact_mod_cast h

end Witnesses

end Papers.arxiv_2407_05212
