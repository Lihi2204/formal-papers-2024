module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Théophile Dolmaire, Juan J. L. Velázquez,
   "Collapse of inelastic hard spheres in dimension $d \geq 2$", arXiv:2402.13803,
   https://arxiv.org/abs/2402.13803, DOI: https://doi.org/10.1007/s00332-024-10082-y. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2402_13803.LimitingCubic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Eigenspace.Zero
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Spectrum and Admissible Cones of the Limiting Velocity Matrix

Formalization of the complex characteristic polynomial factorization, distinct eigenvalues,
open-unit-disk spectral gap, geometric multiplicities, unit eigenspace, and pre-collisional
velocity cones $\mathcal{C}_1, \mathcal{C}_2$ of the restricted limiting velocity matrix
$\overline{\mathfrak{A}}_\infty$ from Section 3.5 of Théophile Dolmaire and Juan J. L. Velázquez,
*Collapse of inelastic hard spheres in dimension $d \geq 2$* (`arXiv:2402.13803v1`), proved under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2402_13803.charpoly_map_restrictedLimitingMat`, `limitingEigenvalues`,
  `limitingEigenvalues_def`, `injective_limitingEigenvalues`,
  `isRoot_charpoly_map_restrictedLimitingMat_iff`, `norm_lt_one_iff_ne_one_of_isRoot_charpoly`,
  `finrank_complex_eigenspace_restrictedLimitingMat`.
- `Papers.arxiv_2402_13803.mulVec_restrictedLimitingMat_eigenvec_one`,
  `mulVec_restrictedLimitingMat_eq_self_iff`, `eigenspace_restrictedLimitingOp_one`.
- `Papers.arxiv_2402_13803.admissibleCone₁`, `admissibleCone₁_def`, `admissibleCone₂`,
  `admissibleCone₂_def`, `mulVec_restrictedLimitingMat_zero_gt`,
  `mulVec_restrictedLimitingMat_two_gt`, `mem_admissibleCone₂_of_mulVec_mem_admissibleCone₁`,
  `forall_pow_mulVec_mem_admissibleCone₂`, `exists_mem_admissibleCone₁_and_mulVec_mem`.

## Source correspondence

Corresponds to `main.tex`, Section 3.5:
- Spectrum, simple eigenspaces, and $1$-eigenspace `\label{THEORSS3.5SpectMatricVitLm}`,
  `\eqref{EQUATSS3.5Alim_EspPp_L=1_}`: `charpoly_map_restrictedLimitingMat`,
  `injective_limitingEigenvalues`, `norm_lt_one_iff_ne_one_of_isRoot_charpoly`,
  `finrank_complex_eigenspace_restrictedLimitingMat`, `mulVec_restrictedLimitingMat_eq_self_iff`,
  `eigenspace_restrictedLimitingOp_one`.
- Pre-collisional velocity cones $\mathcal{C}_1$, $\mathcal{C}_2$ and lower bounds
  `\eqref{EQUATSS3.5Minor_z'__Triag}` (`main.tex`, lines 2085–2123):
  `admissibleCone₁`, `admissibleCone₂`, `mulVec_restrictedLimitingMat_zero_gt`,
  `mulVec_restrictedLimitingMat_two_gt`, `mem_admissibleCone₂_of_mulVec_mem_admissibleCone₁`,
  `forall_pow_mulVec_mem_admissibleCone₂`, `exists_mem_admissibleCone₁_and_mulVec_mem`.
-/

public section

namespace Papers.arxiv_2402_13803

open Polynomial

section SpectrumAndCones

private theorem restrictedLimitingMat_entries (r : ℝ) :
    restrictedLimitingMat r 0 0 = (-r ^ 3 + 5 * r ^ 2 - 59 * r - 1) / 64 ∧
    restrictedLimitingMat r 0 1 = Real.sqrt 3 * (r + 1) / 8 ∧
    restrictedLimitingMat r 0 2 = (r ^ 2 - 4 * r - 5) / 16 ∧
    restrictedLimitingMat r 0 3 = -(Real.sqrt 3 * (r + 1) / 8) ∧
    restrictedLimitingMat r 1 0 = Real.sqrt 3 * (r ^ 3 + 3 * r ^ 2 + 11 * r + 9) / 64 ∧
    restrictedLimitingMat r 1 1 = (5 - 3 * r) / 8 ∧
    restrictedLimitingMat r 1 2 = -(Real.sqrt 3 * (r ^ 2 + 4 * r + 3) / 16) ∧
    restrictedLimitingMat r 1 3 = (3 * r + 3) / 8 ∧
    restrictedLimitingMat r 2 0 = (-r ^ 3 + 17 * r ^ 2 + 13 * r - 5) / 64 ∧
    restrictedLimitingMat r 2 1 = Real.sqrt 3 * (r + 1) / 8 ∧
    restrictedLimitingMat r 2 2 = (r ^ 2 - 16 * r - 1) / 16 ∧
    restrictedLimitingMat r 2 3 = -(Real.sqrt 3 * (r + 1) / 8) ∧
    restrictedLimitingMat r 3 0 = Real.sqrt 3 * (-r ^ 3 + r ^ 2 + 13 * r + 11) / 64 ∧
    restrictedLimitingMat r 3 1 = (3 * r + 3) / 8 ∧
    restrictedLimitingMat r 3 2 = Real.sqrt 3 * (r ^ 2 - 1) / 16 ∧
    restrictedLimitingMat r 3 3 = (5 - 3 * r) / 8 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Complete factorization over `ℂ` of the characteristic polynomial of `restrictedLimitingMat r`
for `r ∈ [0, 1]`. -/
theorem charpoly_map_restrictedLimitingMat {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    ((restrictedLimitingMat r).map (algebraMap ℝ ℂ)).charpoly =
      (X - 1) * (X - C (limitingRealRoot r : ℂ)) * (X - C (limitingComplexRootPlus r)) *
        (X - C (limitingComplexRootMinus r)) := by
  rw [Matrix.charpoly_map, charpoly_restrictedLimitingMat, Polynomial.map_mul,
    map_limitingCubicPoly_eq_mul_roots hr]
  simp [mul_assoc]

/-- The four complex eigenvalues $(1, \lambda_0(r), \lambda_i^+(r), \lambda_i^-(r))$ of
`restrictedLimitingMat r`. -/
noncomputable def limitingEigenvalues (r : ℝ) : Fin 4 → ℂ :=
  ![1, (limitingRealRoot r : ℂ), limitingComplexRootPlus r, limitingComplexRootMinus r]

theorem limitingEigenvalues_def (r : ℝ) :
    limitingEigenvalues r =
      ![1, (limitingRealRoot r : ℂ), limitingComplexRootPlus r, limitingComplexRootMinus r] := by
  rfl

@[simp] theorem limitingEigenvalues_zero (r : ℝ) : limitingEigenvalues r 0 = 1 := by
  simp [limitingEigenvalues_def]

@[simp] theorem limitingEigenvalues_one (r : ℝ) :
    limitingEigenvalues r 1 = (limitingRealRoot r : ℂ) := by
  simp [limitingEigenvalues_def]

@[simp] theorem limitingEigenvalues_two (r : ℝ) :
    limitingEigenvalues r 2 = limitingComplexRootPlus r := by
  simp [limitingEigenvalues_def]

@[simp] theorem limitingEigenvalues_three (r : ℝ) :
    limitingEigenvalues r 3 = limitingComplexRootMinus r := by
  simp [limitingEigenvalues_def]

/-- Pairwise distinctness of the four eigenvalues `limitingEigenvalues r` for `0 < r < 1`. -/
theorem injective_limitingEigenvalues {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    Function.Injective (limitingEigenvalues r) := by
  have hb := limitingRealRoot_bounds hr₀ hr₁
  have him_pos := limitingComplexRootPlus_im_pos ⟨hr₀.le, hr₁.le⟩
  have him_neg := limitingComplexRootMinus_im_neg ⟨hr₀.le, hr₁.le⟩
  have h01 : (1 : ℂ) ≠ (limitingRealRoot r : ℂ) := by
    intro h; have hre := congrArg Complex.re h; simp at hre; linarith
  have h02 : (1 : ℂ) ≠ limitingComplexRootPlus r := by
    intro h; have him := congrArg Complex.im h; rw [Complex.one_im] at him; linarith
  have h03 : (1 : ℂ) ≠ limitingComplexRootMinus r := by
    intro h; have him := congrArg Complex.im h; rw [Complex.one_im] at him; linarith
  have h12 : (limitingRealRoot r : ℂ) ≠ limitingComplexRootPlus r := by
    intro h; have him := congrArg Complex.im h; rw [Complex.ofReal_im] at him; linarith
  have h13 : (limitingRealRoot r : ℂ) ≠ limitingComplexRootMinus r := by
    intro h; have him := congrArg Complex.im h; rw [Complex.ofReal_im] at him; linarith
  have h23 : limitingComplexRootPlus r ≠ limitingComplexRootMinus r := by
    intro h; have him := congrArg Complex.im h; linarith
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all

/-- Exact root characterization of the complex characteristic polynomial of
`restrictedLimitingMat r` for `0 < r < 1`. -/
theorem isRoot_charpoly_map_restrictedLimitingMat_iff {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (z : ℂ) :
    ((restrictedLimitingMat r).map (algebraMap ℝ ℂ)).charpoly.IsRoot z ↔
      z = 1 ∨ z = (limitingRealRoot r : ℂ) ∨ z = limitingComplexRootPlus r ∨
        z = limitingComplexRootMinus r := by
  rw [charpoly_map_restrictedLimitingMat ⟨hr₀.le, hr₁.le⟩]
  simp only [Polynomial.IsRoot.def, eval_mul, eval_sub, eval_X, eval_one, eval_C,
    mul_eq_zero, sub_eq_zero]
  tauto

/-- Among the roots of the complex characteristic polynomial of `restrictedLimitingMat r` for
`0 < r < 1`, every root except `1` lies in the open unit disk `{z : ℂ | ‖z‖ < 1}`. -/
theorem norm_lt_one_iff_ne_one_of_isRoot_charpoly {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {z : ℂ}
    (hz : ((restrictedLimitingMat r).map (algebraMap ℝ ℂ)).charpoly.IsRoot z) :
    ‖z‖ < 1 ↔ z ≠ 1 := by
  rcases (isRoot_charpoly_map_restrictedLimitingMat_iff hr₀ hr₁ z).mp hz with
    rfl | rfl | rfl | rfl
  · simp
  · have hb := limitingRealRoot_bounds hr₀ hr₁
    have hne : (limitingRealRoot r : ℂ) ≠ 1 := by
      intro h; have hre := congrArg Complex.re h; simp at hre; linarith
    simp only [Complex.norm_real, Real.norm_eq_abs, ne_eq, hne, not_false_eq_true, iff_true]
    rw [abs_of_neg (by linarith)]
    linarith
  · rcases limitingComplexRoots_bounds hr₀ hr₁ with ⟨_, _, _, hlt⟩
    have hne : limitingComplexRootPlus r ≠ 1 := by
      intro h; have him := congrArg Complex.im h; rw [Complex.one_im] at him
      linarith [limitingComplexRootPlus_im_pos ⟨hr₀.le, hr₁.le⟩]
    exact ⟨fun _ ↦ hne, fun _ ↦ hlt⟩
  · rcases limitingComplexRoots_bounds hr₀ hr₁ with ⟨_, _, heq, hlt⟩
    have hne : limitingComplexRootMinus r ≠ 1 := by
      intro h; have him := congrArg Complex.im h; rw [Complex.one_im] at him
      linarith [limitingComplexRootMinus_im_neg ⟨hr₀.le, hr₁.le⟩]
    exact ⟨fun _ ↦ hne, fun _ ↦ heq ▸ hlt⟩

private theorem finrank_eigenspace_eq_one_of_rootMultiplicity_eq_one
    {K M : Type*} [Field K] [AddCommGroup M] [Module K M] [Module.Finite K M]
    (φ : Module.End K M) (μ : K) (hmult : φ.charpoly.rootMultiplicity μ = 1) :
    Module.finrank K (φ.eigenspace μ) = 1 := by
  have hle : Module.finrank K (φ.eigenspace μ) ≤ 1 :=
    hmult ▸ LinearMap.finrank_eigenspace_le φ μ
  have hne_bot : φ.eigenspace μ ≠ ⊥ := by
    intro hbot
    have hker : LinearMap.ker (φ - μ • 1) = ⊥ := by
      rwa [← Module.End.eigenspace_def]
    have hmax_bot : φ.maxGenEigenspace μ = ⊥ := by
      rw [eq_bot_iff]
      intro x hx
      rw [Module.End.mem_maxGenEigenspace] at hx
      rcases hx with ⟨n, hn⟩
      have hpow : ∀ k : ℕ, ∀ y : M, ((φ - μ • 1) ^ k) y = 0 → y = 0 := by
        intro k
        induction k with
        | zero => intro y hy; simpa using hy
        | succ k ih =>
          intro y hy
          rw [pow_succ, mul_apply_eq_comp] at hy
          have h1 : y ∈ LinearMap.ker (φ - μ • 1) := ih ((φ - μ • 1) y) hy
          rwa [hker, Submodule.mem_bot] at h1
      simpa using hpow n x hn
    have hmax_rank := LinearMap.finrank_maxGenEigenspace_eq φ μ
    rw [hmult, hmax_bot, finrank_bot] at hmax_rank
    exact zero_ne_one hmax_rank
  have hpos : 0 < Module.finrank K (φ.eigenspace μ) :=
    Nat.pos_of_ne_zero (fun h0 ↦ hne_bot ((Submodule.finrank_eq_zero).mp h0))
  omega

private theorem rootMultiplicity_four_linear {a b c d x : ℂ}
    (hx : (x = a ∧ x ≠ b ∧ x ≠ c ∧ x ≠ d) ∨ (x ≠ a ∧ x = b ∧ x ≠ c ∧ x ≠ d) ∨
      (x ≠ a ∧ x ≠ b ∧ x = c ∧ x ≠ d) ∨ (x ≠ a ∧ x ≠ b ∧ x ≠ c ∧ x = d)) :
    ((X - C a) * (X - C b) * (X - C c) * (X - C d)).rootMultiplicity x = 1 := by
  have hna : X - C a ≠ 0 := Polynomial.X_sub_C_ne_zero a
  have hnb : X - C b ≠ 0 := Polynomial.X_sub_C_ne_zero b
  have hnc : X - C c ≠ 0 := Polynomial.X_sub_C_ne_zero c
  have hnd : X - C d ≠ 0 := Polynomial.X_sub_C_ne_zero d
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero (mul_ne_zero hna hnb) hnc) hnd),
    Polynomial.rootMultiplicity_mul (mul_ne_zero (mul_ne_zero hna hnb) hnc),
    Polynomial.rootMultiplicity_mul (mul_ne_zero hna hnb),
    Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_X_sub_C, Polynomial.rootMultiplicity_X_sub_C]
  rcases hx with ⟨rfl, h2, h3, h4⟩ | ⟨h1, rfl, h3, h4⟩ | ⟨h1, h2, rfl, h4⟩ | ⟨h1, h2, h3, rfl⟩
  · simp [h2, h3, h4]
  · simp [h1, h3, h4]
  · simp [h1, h2, h4]
  · simp [h1, h2, h3]

/-- Geometric multiplicity equal to `1` for each of the four complex eigenvalues of
`restrictedLimitingMat r` when `0 < r < 1`. -/
theorem finrank_complex_eigenspace_restrictedLimitingMat {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    (i : Fin 4) :
    Module.finrank ℂ
      (Module.End.eigenspace (Matrix.toLin' ((restrictedLimitingMat r).map (algebraMap ℝ ℂ)))
        (limitingEigenvalues r i)) = 1 := by
  apply finrank_eigenspace_eq_one_of_rootMultiplicity_eq_one
  rw [Matrix.charpoly_toLin', charpoly_map_restrictedLimitingMat ⟨hr₀.le, hr₁.le⟩]
  have h1 : (X - (1 : Polynomial ℂ)) = X - C (limitingEigenvalues r 0) := by simp
  rw [h1, ← limitingEigenvalues_one, ← limitingEigenvalues_two, ← limitingEigenvalues_three]
  have hinj := injective_limitingEigenvalues hr₀ hr₁
  have hne : ∀ j k : Fin 4, j ≠ k → limitingEigenvalues r j ≠ limitingEigenvalues r k :=
    fun j k hjk h ↦ hjk (hinj h)
  apply rootMultiplicity_four_linear
  fin_cases i
  · exact Or.inl ⟨rfl, hne 0 1 (by decide), hne 0 2 (by decide), hne 0 3 (by decide)⟩
  · exact Or.inr (Or.inl ⟨hne 1 0 (by decide), rfl, hne 1 2 (by decide), hne 1 3 (by decide)⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨hne 2 0 (by decide), hne 2 1 (by decide), rfl, hne 2 3 (by decide)⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨hne 3 0 (by decide), hne 3 1 (by decide), hne 3 2 (by decide), rfl⟩))

/-- Direct verification that `![0, 1, 0, 1]` is fixed by `restrictedLimitingMat r` for every
`r : ℝ`. -/
theorem mulVec_restrictedLimitingMat_eigenvec_one (r : ℝ) :
    (restrictedLimitingMat r).mulVec ![0, 1, 0, 1] = ![0, 1, 0, 1] := by
  rcases restrictedLimitingMat_entries r with
    ⟨h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33⟩
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      h00, h01, h02, h03, h10, h11, h12, h13, h20, h21, h22, h23, h30, h31, h32, h33] <;>
    ring

private theorem rootMultiplicity_one_charpoly_real {r : ℝ} (hr₀ : 0 < r) :
    ((X - 1) * limitingCubicPoly r).rootMultiplicity 1 = 1 := by
  have hval : (limitingCubicPoly r).eval 1 = 27 / 32 * (r + 1) ^ 3 := by
    rw [eval_limitingCubicPoly]; ring
  have hne0 : (limitingCubicPoly r).eval 1 ≠ 0 := by
    rw [hval]; positivity
  have hq_ne : limitingCubicPoly r ≠ 0 := by
    intro h; apply hne0; simp [h]
  have hx1 : (X - (1 : Polynomial ℝ)) = X - C 1 := by simp
  rw [hx1, Polynomial.rootMultiplicity_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero 1) hq_ne),
    Polynomial.rootMultiplicity_X_sub_C,
    Polynomial.rootMultiplicity_eq_zero (by simpa [Polynomial.IsRoot.def] using hne0)]
  simp

/-- Exact characterization of the `1`-eigenspace of `restrictedLimitingMat r` as the span of
`![0, 1, 0, 1]` for `0 < r < 1`. -/
theorem mulVec_restrictedLimitingMat_eq_self_iff {r : ℝ} (hr₀ : 0 < r) (_hr₁ : r < 1)
    (v : Fin 4 → ℝ) :
    (restrictedLimitingMat r).mulVec v = v ↔ ∃ c : ℝ, v = c • ![0, 1, 0, 1] := by
  let φ : Module.End ℝ (Fin 4 → ℝ) := Matrix.toLin' (restrictedLimitingMat r)
  have hmult : φ.charpoly.rootMultiplicity 1 = 1 := by
    rw [Matrix.charpoly_toLin', charpoly_restrictedLimitingMat]
    exact rootMultiplicity_one_charpoly_real hr₀
  have hfin : Module.finrank ℝ (φ.eigenspace 1) ≤ 1 :=
    hmult ▸ LinearMap.finrank_eigenspace_le φ 1
  let w : Fin 4 → ℝ := ![0, 1, 0, 1]
  have hw_ne : w ≠ 0 := by
    intro h; have h1 := congrFun h 1; simp [w] at h1
  have hw_mem : w ∈ φ.eigenspace 1 := by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    exact mulVec_restrictedLimitingMat_eigenvec_one r
  have hspan_le : (ℝ ∙ w) ≤ φ.eigenspace 1 := (Submodule.span_singleton_le_iff_mem _ _).mpr hw_mem
  have hspan_eq : (ℝ ∙ w) = φ.eigenspace 1 :=
    Submodule.eq_of_le_of_finrank_le hspan_le (by rw [finrank_span_singleton hw_ne]; exact hfin)
  have hmem : v ∈ φ.eigenspace 1 ↔ (restrictedLimitingMat r).mulVec v = v := by
    rw [Module.End.mem_eigenspace_iff, one_smul]; rfl
  rw [← hmem, ← hspan_eq, Submodule.mem_span_singleton]
  exact ⟨fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩, fun ⟨c, hc⟩ ↦ ⟨c, hc.symm⟩⟩

/-- Exact `1`-eigenspace of `restrictedLimitingOp r ω₁ ω₂ ω₃ hω₃` on `planeSpanSubspace ω₁ ω₂`,
spanned by `equilateralPlaneBasis h₁ h₂ h₃ 1 + equilateralPlaneBasis h₁ h₂ h₃ 3`. -/
theorem eigenspace_restrictedLimitingOp_one {d : ℕ} {r : ℝ} (hr₀ : 0 < r) (_hr₁ : r < 1)
    {ω₁ ω₂ ω₃ : EuclideanSpace ℝ (Fin d)}
    (h₁ : ‖ω₁‖ = 1) (h₂ : ‖ω₂‖ = 1) (h₃ : ‖ω₂ - ω₁‖ = 1) (hω₃ : ω₃ = ω₂ - ω₁) :
    Module.End.eigenspace (restrictedLimitingOp r ω₁ ω₂ ω₃ hω₃) 1 =
      ℝ ∙ (equilateralPlaneBasis h₁ h₂ h₃ 1 + equilateralPlaneBasis h₁ h₂ h₃ 3) := by
  let b := equilateralPlaneBasis h₁ h₂ h₃
  let T := restrictedLimitingOp r ω₁ ω₂ ω₃ hω₃
  have : FiniteDimensional ℝ (planeSpanSubspace ω₁ ω₂) := Module.Finite.of_basis b
  have hmult : T.charpoly.rootMultiplicity 1 = 1 := by
    rw [charpoly_restrictedLimitingOp r h₁ h₂ h₃ hω₃]
    exact rootMultiplicity_one_charpoly_real hr₀
  have hfin : Module.finrank ℝ (T.eigenspace 1) ≤ 1 :=
    hmult ▸ LinearMap.finrank_eigenspace_le T 1
  let u := b 1 + b 3
  have hu_repr : b.equivFun u = ![0, 1, 0, 1] := by
    ext i
    simp only [u, map_add, Pi.add_apply, Module.Basis.equivFun_self]
    fin_cases i <;> simp
  have hu_ne : u ≠ 0 := by
    intro h
    have h1 := congrFun (congrArg b.equivFun h) 1
    rw [hu_repr, map_zero] at h1
    simp at h1
  have hu_mem : u ∈ T.eigenspace 1 := by
    rw [Module.End.mem_eigenspace_iff, one_smul]
    apply b.equivFun.injective
    have hmat := LinearMap.toMatrix_mulVec_repr b b T u
    change (LinearMap.toMatrix b b T).mulVec (b.equivFun u) = b.equivFun (T u) at hmat
    rw [← hmat, toMatrix_restrictedLimitingOp r h₁ h₂ h₃ hω₃, hu_repr]
    exact mulVec_restrictedLimitingMat_eigenvec_one r
  have hspan_le : (ℝ ∙ u) ≤ T.eigenspace 1 := (Submodule.span_singleton_le_iff_mem _ _).mpr hu_mem
  exact (Submodule.eq_of_le_of_finrank_le hspan_le
    (by rw [finrank_span_singleton hu_ne]; exact hfin)).symm

/-- Pre-collisional velocity cone
$\mathcal{C}_1 = \{(x, y, z, t) \mid x < 0 \land z < \frac{1+r}{4} x\}$
in coordinates of `equilateralPlaneBasis`. -/
def admissibleCone₁ (r : ℝ) : Set (Fin 4 → ℝ) :=
  {v | v 0 < 0 ∧ v 2 < (1 + r) / 4 * v 0}

/-- Restricted pre-collisional velocity cone
$\mathcal{C}_2 = \{(x, y, z, t) \mid x < 0 \land z < \frac{1+r}{4} x \land y < t\}$. -/
def admissibleCone₂ (r : ℝ) : Set (Fin 4 → ℝ) :=
  {v | v 0 < 0 ∧ v 2 < (1 + r) / 4 * v 0 ∧ v 1 < v 3}

theorem admissibleCone₁_def (r : ℝ) :
    admissibleCone₁ r = {v | v 0 < 0 ∧ v 2 < (1 + r) / 4 * v 0} := by
  rfl

theorem admissibleCone₂_def (r : ℝ) :
    admissibleCone₂ r = {v | v 0 < 0 ∧ v 2 < (1 + r) / 4 * v 0 ∧ v 1 < v 3} := by
  rfl

@[simp, grind =]
theorem mem_admissibleCone₁_iff (r : ℝ) (v : Fin 4 → ℝ) :
    v ∈ admissibleCone₁ r ↔ v 0 < 0 ∧ v 2 < (1 + r) / 4 * v 0 := by
  rfl

@[simp, grind =]
theorem mem_admissibleCone₂_iff (r : ℝ) (v : Fin 4 → ℝ) :
    v ∈ admissibleCone₂ r ↔ v 0 < 0 ∧ v 2 < (1 + r) / 4 * v 0 ∧ v 1 < v 3 := by
  rfl

theorem admissibleCone₂_subset_admissibleCone₁ (r : ℝ) :
    admissibleCone₂ r ⊆ admissibleCone₁ r :=
  fun _ hv ↦ ⟨((mem_admissibleCone₂_iff r _).mp hv).1, ((mem_admissibleCone₂_iff r _).mp hv).2.1⟩

/-- Lower bound on the first coordinate `x'` of `(restrictedLimitingMat r).mulVec v` for
`v ∈ admissibleCone₁ r` and `0 < r < 1`. -/
theorem mulVec_restrictedLimitingMat_zero_gt {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {v : Fin 4 → ℝ}
    (hv : v ∈ admissibleCone₁ r) :
    ((restrictedLimitingMat r).mulVec v) 0 >
      (2 * r ^ 2 - 68 * r - 6) / 64 * v 0 + Real.sqrt 3 / 8 * (r + 1) * (v 1 - v 3) := by
  rcases (mem_admissibleCone₁_iff r v).mp hv with ⟨_, hv2⟩
  rcases restrictedLimitingMat_entries r with ⟨h00, h01, h02, h03, _⟩
  have hmul0 : ((restrictedLimitingMat r).mulVec v) 0 =
      (-r ^ 3 + 5 * r ^ 2 - 59 * r - 1) / 64 * v 0 +
        (r ^ 2 - 4 * r - 5) / 16 * v 2 + Real.sqrt 3 / 8 * (r + 1) * (v 1 - v 3) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h00, h01, h02, h03]
    ring
  have hneg : (r ^ 2 - 4 * r - 5) / 16 < 0 := by
    have hfac : (r ^ 2 - 4 * r - 5) / 16 = (r - 5) * (r + 1) / 16 := by ring
    rw [hfac]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by norm_num)
  have hterm : (r ^ 2 - 4 * r - 5) / 16 * ((1 + r) / 4 * v 0) < (r ^ 2 - 4 * r - 5) / 16 * v 2 :=
    mul_lt_mul_of_neg_left hv2 hneg
  have hcomb : (-r ^ 3 + 5 * r ^ 2 - 59 * r - 1) / 64 * v 0 +
      (r ^ 2 - 4 * r - 5) / 16 * ((1 + r) / 4 * v 0) =
        (2 * r ^ 2 - 68 * r - 6) / 64 * v 0 := by ring
  linarith

/-- Lower bound on the third coordinate `z'` of `(restrictedLimitingMat r).mulVec v` for
`v ∈ admissibleCone₁ r` and `0 < r < 1`. -/
theorem mulVec_restrictedLimitingMat_two_gt {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {v : Fin 4 → ℝ}
    (hv : v ∈ admissibleCone₁ r) :
    ((restrictedLimitingMat r).mulVec v) 2 >
      (2 * r ^ 2 - 4 * r - 6) / 64 * v 0 + Real.sqrt 3 / 8 * (r + 1) * (v 1 - v 3) := by
  rcases (mem_admissibleCone₁_iff r v).mp hv with ⟨_, hv2⟩
  rcases restrictedLimitingMat_entries r with
    ⟨_, _, _, _, _, _, _, _, h20, h21, h22, h23, _⟩
  have hmul2 : ((restrictedLimitingMat r).mulVec v) 2 =
      (-r ^ 3 + 17 * r ^ 2 + 13 * r - 5) / 64 * v 0 +
        (r ^ 2 - 16 * r - 1) / 16 * v 2 + Real.sqrt 3 / 8 * (r + 1) * (v 1 - v 3) := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h20, h21, h22, h23]
    ring
  have hneg : (r ^ 2 - 16 * r - 1) / 16 < 0 := by nlinarith
  have hterm :
      (r ^ 2 - 16 * r - 1) / 16 * ((1 + r) / 4 * v 0) < (r ^ 2 - 16 * r - 1) / 16 * v 2 :=
    mul_lt_mul_of_neg_left hv2 hneg
  have hcomb : (-r ^ 3 + 17 * r ^ 2 + 13 * r - 5) / 64 * v 0 +
      (r ^ 2 - 16 * r - 1) / 16 * ((1 + r) / 4 * v 0) =
        (2 * r ^ 2 - 4 * r - 6) / 64 * v 0 := by ring
  linarith

/-- Necessary cone refinement: if `v ∈ admissibleCone₁ r` and its image under
`restrictedLimitingMat r` also belongs to `admissibleCone₁ r`, then `v ∈ admissibleCone₂ r`. -/
theorem mem_admissibleCone₂_of_mulVec_mem_admissibleCone₁ {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1)
    {v : Fin 4 → ℝ} (hv : v ∈ admissibleCone₁ r)
    (hAv : (restrictedLimitingMat r).mulVec v ∈ admissibleCone₁ r) :
    v ∈ admissibleCone₂ r := by
  have hz_gt := mulVec_restrictedLimitingMat_two_gt hr₀ hr₁ hv
  rcases (mem_admissibleCone₁_iff r v).mp hv with ⟨hv0, hv2⟩
  rcases (mem_admissibleCone₁_iff r _).mp hAv with ⟨hAv0, hAv2⟩
  have hz'_neg : ((restrictedLimitingMat r).mulVec v) 2 < 0 := by
    have h1 : (1 + r) / 4 * ((restrictedLimitingMat r).mulVec v) 0 < 0 :=
      mul_neg_of_pos_of_neg (by positivity) hAv0
    linarith
  have hcoeff_neg : (2 * r ^ 2 - 4 * r - 6) / 64 < 0 := by
    have hfac : (2 * r ^ 2 - 4 * r - 6) / 64 = (r - 3) * (r + 1) / 32 := by ring
    rw [hfac]
    exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) (by linarith)) (by norm_num)
  have hx_term_pos : 0 < (2 * r ^ 2 - 4 * r - 6) / 64 * v 0 :=
    mul_pos_of_neg_of_neg hcoeff_neg hv0
  have hyt_term_neg : Real.sqrt 3 / 8 * (r + 1) * (v 1 - v 3) < 0 := by linarith
  have hfactor_pos : 0 < Real.sqrt 3 / 8 * (r + 1) := by positivity
  have hdiff_neg : v 1 - v 3 < 0 := by
    by_contra hge
    have hnn : 0 ≤ Real.sqrt 3 / 8 * (r + 1) * (v 1 - v 3) :=
      mul_nonneg hfactor_pos.le (by linarith)
    linarith
  exact (mem_admissibleCone₂_iff r v).mpr ⟨hv0, hv2, by linarith⟩

/-- Any initial velocity vector whose forward orbit under `restrictedLimitingMat r` remains in
`admissibleCone₁ r` has its entire forward orbit contained in `admissibleCone₂ r`. -/
theorem forall_pow_mulVec_mem_admissibleCone₂ {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) {v : Fin 4 → ℝ}
    (horb : ∀ n : ℕ, ((restrictedLimitingMat r) ^ n).mulVec v ∈ admissibleCone₁ r) :
    ∀ n : ℕ, ((restrictedLimitingMat r) ^ n).mulVec v ∈ admissibleCone₂ r := by
  intro n
  refine mem_admissibleCone₂_of_mulVec_mem_admissibleCone₁ hr₀ hr₁ (horb n) ?_
  have hstep : (restrictedLimitingMat r).mulVec (((restrictedLimitingMat r) ^ n).mulVec v) =
      ((restrictedLimitingMat r) ^ (n + 1)).mulVec v := by
    rw [Matrix.mulVec_mulVec, ← pow_succ']
  rw [hstep]
  exact horb (n + 1)

/-- Joint satisfiability of the hypotheses of `mem_admissibleCone₂_of_mulVec_mem_admissibleCone₁`
for every `0 < r < 1`. -/
theorem exists_mem_admissibleCone₁_and_mulVec_mem {r : ℝ} (hr₀ : 0 < r) (hr₁ : r < 1) :
    ∃ v : Fin 4 → ℝ, v ∈ admissibleCone₁ r ∧
      (restrictedLimitingMat r).mulVec v ∈ admissibleCone₁ r := by
  refine ⟨![-1, -100, -1, 0], ?_, ?_⟩
  · rw [mem_admissibleCone₁_iff]
    simp
    linarith
  · rw [mem_admissibleCone₁_iff]
    rcases restrictedLimitingMat_entries r with
      ⟨h00, h01, h02, h03, _, _, _, _, h20, h21, h22, h23, _⟩
    have hs3 : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hA0 : ((restrictedLimitingMat r).mulVec ![-1, -100, -1, 0]) 0 =
        (r ^ 3 - 9 * r ^ 2 + 75 * r + 21) / 64 - 100 * Real.sqrt 3 * (r + 1) / 8 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h00, h01, h02, h03]
      simp; ring
    have hA2 : ((restrictedLimitingMat r).mulVec ![-1, -100, -1, 0]) 2 =
        (r ^ 3 - 21 * r ^ 2 + 51 * r + 9) / 64 - 100 * Real.sqrt 3 * (r + 1) / 8 := by
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_four, h20, h21, h22, h23]
      simp; ring
    have hr2 : 0 < r ^ 2 ∧ r ^ 2 < 1 :=
      ⟨pow_pos hr₀ 2, pow_lt_one₀ hr₀.le hr₁ (by decide)⟩
    have hr3 : 0 < r ^ 3 ∧ r ^ 3 < 1 :=
      ⟨pow_pos hr₀ 3, pow_lt_one₀ hr₀.le hr₁ (by decide)⟩
    have hr4 : 0 < r ^ 4 ∧ r ^ 4 < 1 :=
      ⟨pow_pos hr₀ 4, pow_lt_one₀ hr₀.le hr₁ (by decide)⟩
    have hs_mul1 : 1 * (r + 1) < Real.sqrt 3 * (r + 1) :=
      mul_lt_mul_of_pos_right hs3 (by linarith)
    have hs_mul2 : 1 * ((r + 1) * (3 - r)) < Real.sqrt 3 * ((r + 1) * (3 - r)) :=
      mul_lt_mul_of_pos_right hs3 (mul_pos (by linarith) (by linarith))
    rw [hA0, hA2]
    exact ⟨by linarith, by linarith⟩

end SpectrumAndCones

end Papers.arxiv_2402_13803
