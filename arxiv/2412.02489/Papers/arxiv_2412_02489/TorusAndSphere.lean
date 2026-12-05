module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felix Bartel, Lutz Kämmerer,
   Kateryna Pozharska, Martin Schäfer, Tino Ullrich, "Exact discretization, tight
   frames and recovery via D-optimal designs", arXiv:2412.02489 (v1),
   https://arxiv.org/abs/2412.02489, DOI: https://doi.org/10.5802/smai-jcm.136.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.Approximation.PositiveQuadrature
public import PaperLib.NumericalAnalysis.SphericalDesign.Basic
public import Papers.arxiv_2412_02489.TorusAliasing

import PaperLib.AlgebraicGeometry.Real.ConicCaratheodory
import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2412_02489.DiscreteOrthogonality
import TauCeti.Analysis.Fourier.Monomial

/-!
# Exact Marcinkiewicz–Zygmund Discretizations and Quadrature on the Torus and Sphere

This module formalizes Section 5 ("Specific examples") and Section 6's
concrete frequency-set benchmarks of Bartel, Kämmerer, Pozharska,
Schäfer, and Ullrich (`arXiv:2412.02489v1`), complementing
`Papers.arxiv_2412_02489.TorusAliasing`:

1. **Torus exact $L_2$-MZ discretization**: for nonempty `I ⊆ ℤᵈ` (`hI : I.Nonempty`, ensuring a
   unit-modulus monomial in `trigPolySubmodule I` and `(diffFinset I).card ≥ 1`; cf.
   `sum_weights_ne_one_diffFinset_empty`), conic Carathéodory subsampling gives
   `N = (diffFinset I).card ≤ I.card ^ 2 - I.card + 1` nodes and probability weights exact on
   `trigPolySubmodule I`, plus a strictly positive-weight variant (`1 ≤ K ≤ (diffFinset I).card`).
2. **Equidistant torus grids and Section 6 frequency sets**: `equidistantGridNodes` (`0 < q`) with
   equal weights `(q ^ d)⁻¹` is $L_2$-MZ exact when `|h j - k j| < q` (`freqCube d r`); for
   Section 6's sets (`exp1L1Ball`, `exp1HyperbolicCross`, `exp1BadFreq2D`, `exp3BadFreq1D`), we
   certify cardinalities (`41`, `33`, `10`, `10`) and difference-set / conjugate-product span
   dimensions (`91 = 10 ^ 2 - 10 + 1`).
3. **Spherical polynomials $\Pi_m$ and dimension bounds**: under the standing convention
   $\mathbb{N} = \{1, 2, \dots\}$ (`1 ≤ d`, `0 < p`), `finrank ℝ (unitSpherePolySubmodule d m)`
   equals `(m + d).choose d + (m + d - 1).choose d` (`1 ≤ d ∨ 1 ≤ m`), bounded by `(9 * m / d) ^ d`
   (`1 ≤ d ≤ m`), with `(m + 1) ^ 2` on $\mathbb{S}^2$ and `unitSphereComplexPolySubmodule`.
4. **Sphere exact even-$p$ MZ and quadrature**: conic Carathéodory reduction in `Module.Dual ℝ V`
   yields strictly positive probability weights on `UnitSphere d` for even-$p$ $L_p$-MZ
   (`1 ≤ N ≤ dim Π_{pm} ≤ (9 p m / d) ^ d`) and quadrature (`1 ≤ N ≤ dim Π_m ≤ (9 m / d) ^ d`).

## Main declarations

* `Papers.arxiv_2412_02489.exists_pos_exact_l2_mz_torus`,
  `Papers.arxiv_2412_02489.exists_exact_l2_mz_torus`,
  `Papers.arxiv_2412_02489.sum_weights_ne_one_diffFinset_empty`.
* `Papers.arxiv_2412_02489.equidistantGridNodes`,
  `Papers.arxiv_2412_02489.injective_equidistantGridNodes`,
  `Papers.arxiv_2412_02489.sum_fourier_div_natCast`,
  `Papers.arxiv_2412_02489.sum_mFourier_equidistantGridNodes`,
  `Papers.arxiv_2412_02489.equidistantGrid_exact_l2_mz`,
  `Papers.arxiv_2412_02489.freqCube`, `Papers.arxiv_2412_02489.card_freqCube`,
  `Papers.arxiv_2412_02489.equidistantGrid_exact_l2_mz_of_subset_freqCube`.
* `Papers.arxiv_2412_02489.exp1L1Ball`, `Papers.arxiv_2412_02489.card_exp1L1Ball`,
  `Papers.arxiv_2412_02489.exp1HyperbolicCross`,
  `Papers.arxiv_2412_02489.mem_exp1HyperbolicCross_iff`,
  `Papers.arxiv_2412_02489.card_exp1HyperbolicCross`,
  `Papers.arxiv_2412_02489.exp1BadFreq2D`, `Papers.arxiv_2412_02489.card_exp1BadFreq2D`,
  `Papers.arxiv_2412_02489.card_diffFinset_exp1BadFreq2D`,
  `Papers.arxiv_2412_02489.finrank_pairConjSpan_exp1BadFreq2D`,
  `Papers.arxiv_2412_02489.exp3BadFreq1D`, `Papers.arxiv_2412_02489.card_exp3BadFreq1D`,
  `Papers.arxiv_2412_02489.card_diffFinset_exp3BadFreq1D`,
  `Papers.arxiv_2412_02489.finrank_pairConjSpan_exp3BadFreq1D`.
* `Papers.arxiv_2412_02489.unitSpherePolySubmodule_eq_biSup_sphericalHarmonic`,
  `Papers.arxiv_2412_02489.finrank_unitSpherePolySubmodule_zero`,
  `Papers.arxiv_2412_02489.finrank_unitSpherePolySubmodule`,
  `Papers.arxiv_2412_02489.finrank_unitSpherePolySubmodule_two`,
  `Papers.arxiv_2412_02489.finrank_unitSpherePolySubmodule_le`,
  `Papers.arxiv_2412_02489.unitSphereComplexPolySubmodule`,
  `Papers.arxiv_2412_02489.finrank_unitSphereComplexPolySubmodule`.
* `Papers.arxiv_2412_02489.exists_conic_pos_quadrature_of_one_mem`,
  `Papers.arxiv_2412_02489.exists_exact_even_mz_sphere`,
  `Papers.arxiv_2412_02489.exists_exact_even_mz_sphere_complex`,
  `Papers.arxiv_2412_02489.exists_exact_l2_mz_sphere_two`,
  `Papers.arxiv_2412_02489.exists_exact_quadrature_sphere`,
  `Papers.arxiv_2412_02489.exists_exact_quadrature_sphere_complex`.

## Source correspondence

`arXiv:2412.02489v1`, Section 5 and Section 6:
* Corollary 5.1 (`\label{exactmz_torus}`, lines 1017–1025):
  `Papers.arxiv_2412_02489.exists_exact_l2_mz_torus`,
  `Papers.arxiv_2412_02489.exists_pos_exact_l2_mz_torus`.
* Equidistant torus grid and frequency cube (`\label{rank1}`, lines 1030–1040):
  `Papers.arxiv_2412_02489.equidistantGridNodes`,
  `Papers.arxiv_2412_02489.equidistantGrid_exact_l2_mz`,
  `Papers.arxiv_2412_02489.freqCube`,
  `Papers.arxiv_2412_02489.equidistantGrid_exact_l2_mz_of_subset_freqCube`.
* Spherical polynomial space $\Pi_m$ and dimension bounds (Section 5.2, lines 1116–1129):
  `Papers.arxiv_2412_02489.unitSphereComplexPolySubmodule`,
  `Papers.arxiv_2412_02489.finrank_unitSpherePolySubmodule`,
  `Papers.arxiv_2412_02489.finrank_unitSpherePolySubmodule_le`,
  `Papers.arxiv_2412_02489.finrank_unitSphereComplexPolySubmodule`.
* Theorem 5.4 (`\label{exactmz_sphere}`, lines 1131–1150) and $\mathbb{S}^2$ bound (line 1156):
  `Papers.arxiv_2412_02489.exists_exact_even_mz_sphere`,
  `Papers.arxiv_2412_02489.exists_exact_even_mz_sphere_complex`,
  `Papers.arxiv_2412_02489.exists_exact_l2_mz_sphere_two`.
* Theorem 5.5 (`\label{quadrature_sphere}`, lines 1173–1185):
  `Papers.arxiv_2412_02489.exists_exact_quadrature_sphere`,
  `Papers.arxiv_2412_02489.exists_exact_quadrature_sphere_complex`.
* Experiment 1 & Experiment 3 benchmark frequency sets (Section 6, lines 1231–1254, 1348–1351):
  `Papers.arxiv_2412_02489.exp1L1Ball`, `Papers.arxiv_2412_02489.card_exp1L1Ball`,
  `Papers.arxiv_2412_02489.exp1HyperbolicCross`,
  `Papers.arxiv_2412_02489.mem_exp1HyperbolicCross_iff`,
  `Papers.arxiv_2412_02489.card_exp1HyperbolicCross`,
  `Papers.arxiv_2412_02489.exp1BadFreq2D`, `Papers.arxiv_2412_02489.card_exp1BadFreq2D`,
  `Papers.arxiv_2412_02489.card_diffFinset_exp1BadFreq2D`,
  `Papers.arxiv_2412_02489.finrank_pairConjSpan_exp1BadFreq2D`,
  `Papers.arxiv_2412_02489.exp3BadFreq1D`, `Papers.arxiv_2412_02489.card_exp3BadFreq1D`,
  `Papers.arxiv_2412_02489.card_diffFinset_exp3BadFreq1D`,
  `Papers.arxiv_2412_02489.finrank_pairConjSpan_exp3BadFreq1D`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Complex UnitAddTorus Quadrature
open scoped ComplexConjugate Real RealInnerProductSpace MvPolynomial

namespace Papers.arxiv_2412_02489

/-! ### Section 5.1: Exact $L_2$-MZ discretization on $\mathbb{T}^d$ and equidistant grids -/

section TorusExactMZ

private lemma exact_l2_inner_trigPolySubmodule_of_mFourier {d : ℕ} {σ : Type*} [Fintype σ]
    {I : Finset (Fin d → ℤ)} {x : σ → UnitAddTorus (Fin d)} {w : σ → ℝ}
    (hm : ∀ k ∈ I, ∀ l ∈ I, (∫ y : UnitAddTorus (Fin d), mFourier k y * star (mFourier l y)) =
      ∑ i : σ, (w i : ℂ) * (mFourier k (x i) * star (mFourier l (x i))))
    {f g : C(UnitAddTorus (Fin d), ℂ)}
    (hf : f ∈ trigPolySubmodule I) (hg : g ∈ trigPolySubmodule I) :
    (∫ y : UnitAddTorus (Fin d), f y * star (g y)) =
      ∑ i : σ, (w i : ℂ) * (f (x i) * star (g (x i))) := by
  let cf : I → ℂ := (trigPolyBasis I).repr ⟨f, hf⟩
  let cg : I → ℂ := (trigPolyBasis I).repr ⟨g, hg⟩
  have hf_eq : f = ∑ k : I, cf k • mFourier k.1 := by
    simpa [cf] using (congrArg Subtype.val ((trigPolyBasis I).sum_repr ⟨f, hf⟩)).symm
  have hg_eq : g = ∑ l : I, cg l • mFourier l.1 := by
    simpa [cg] using (congrArg Subtype.val ((trigPolyBasis I).sum_repr ⟨g, hg⟩)).symm
  have hpoint (y : UnitAddTorus (Fin d)) : f y * star (g y) =
      ∑ k : I, ∑ l : I, (cf k * star (cg l)) * (mFourier k.1 y * star (mFourier l.1 y)) := by
    rw [hf_eq, hg_eq]
    simp only [ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
      star_sum, star_mul', Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  have hint_kl (k l : I) :
      Integrable (fun y : UnitAddTorus (Fin d) ↦ mFourier k.1 y * star (mFourier l.1 y)) volume :=
    ((mFourier k.1).continuous.mul (mFourier l.1).continuous.star).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun k _ ↦ integrable_finsetSum _ fun l _ ↦ (hint_kl k l).const_mul _]
  have hlhs : (∑ k : I, ∫ y : UnitAddTorus (Fin d),
        ∑ l : I, (cf k * star (cg l)) * (mFourier k.1 y * star (mFourier l.1 y))) =
      ∑ k : I, ∑ l : I, (cf k * star (cg l)) *
        ∑ i : σ, (w i : ℂ) * (mFourier k.1 (x i) * star (mFourier l.1 (x i))) :=
    Finset.sum_congr rfl fun k _ ↦ by
      rw [integral_finsetSum _ fun l _ ↦ (hint_kl k l).const_mul _]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [integral_const_mul, hm k.1 k.2 l.1 l.2]
  rw [hlhs]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring

private lemma exact_l2_mz_trigPolySubmodule_of_mFourier {d : ℕ} {σ : Type*} [Fintype σ]
    {I : Finset (Fin d → ℤ)} {x : σ → UnitAddTorus (Fin d)} {w : σ → ℝ}
    (hm : ∀ k ∈ I, ∀ l ∈ I, (∫ y : UnitAddTorus (Fin d), mFourier k y * star (mFourier l y)) =
      ∑ i : σ, (w i : ℂ) * (mFourier k (x i) * star (mFourier l (x i))))
    {f : C(UnitAddTorus (Fin d), ℂ)} (hf : f ∈ trigPolySubmodule I) :
    (∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2) = ∑ i : σ, w i * ‖f (x i)‖ ^ 2 := by
  have hinner := exact_l2_inner_trigPolySubmodule_of_mFourier hm hf hf
  have hsq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  simp_rw [hsq] at hinner
  have hint_c : Integrable (fun y : UnitAddTorus (Fin d) ↦ ((‖f y‖ ^ 2 : ℝ) : ℂ)) volume :=
    ((f.continuous.norm.pow 2).integrable_of_hasCompactSupport (.of_compactSpace _)).ofReal
  have hre := congrArg Complex.re hinner
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hint_c] at hre
  simpa only [Complex.reCLM_apply, Complex.ofReal_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_im, zero_mul, sub_zero] using hre

private lemma finrank_span_range_mFourier_pair {d : ℕ} (I : Finset (Fin d → ℤ))
    (e : Fin I.card ≃ I) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range fun p : Fin I.card × Fin I.card ↦
      fun y : UnitAddTorus (Fin d) ↦ mFourier (e p.1).1 y * star (mFourier (e p.2).1 y))) =
      (diffFinset I).card := by
  let coeLM : C(UnitAddTorus (Fin d), ℂ) →ₗ[ℂ] (UnitAddTorus (Fin d) → ℂ) :=
    { toFun := DFunLike.coe, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  have hspan_eq : Submodule.span ℂ (Set.range fun p : Fin I.card × Fin I.card ↦
      fun y : UnitAddTorus (Fin d) ↦ mFourier (e p.1).1 y * star (mFourier (e p.2).1 y)) =
        (trigPolySubmodule (diffFinset I)).map coeLM := by
    rw [trigPolySubmodule_def, Submodule.map_span]; congr 1; ext g
    simp only [Set.mem_range, Prod.exists, Set.mem_image, Finset.mem_coe, mem_diffFinset_iff]
    refine ⟨fun ⟨j₁, j₂, h⟩ ↦ ⟨mFourier ((e j₁).1 - (e j₂).1),
      ⟨_, ⟨(e j₁).1, (e j₁).2, (e j₂).1, (e j₂).2, rfl⟩, rfl⟩, h ▸ funext fun y ↦ ?_⟩,
      fun ⟨_, ⟨_, ⟨k, hk, l, hl, rfl⟩, rfl⟩, h⟩ ↦
        ⟨e.symm ⟨k, hk⟩, e.symm ⟨l, hl⟩, h ▸ funext fun y ↦ ?_⟩⟩
    · have hm := DFunLike.congr_fun (mFourier_mul_star (e j₁).1 (e j₂).1) y
      rwa [ContinuousMap.mul_apply, ContinuousMap.star_apply, eq_comm] at hm
    · have hm := DFunLike.congr_fun (mFourier_mul_star k l) y
      simpa only [coeLM, LinearMap.coe_mk, AddHom.coe_mk, Equiv.apply_symm_apply,
        ContinuousMap.mul_apply, ContinuousMap.star_apply] using hm
  rw [hspan_eq, ← (Submodule.equivMapOfInjective coeLM DFunLike.coe_injective _).finrank_eq,
    finrank_trigPolySubmodule]

/-- Strictly positive-weight exact $L_2$-MZ discretization on `UnitAddTorus (Fin d)`: for nonempty
`I ⊆ ℤᵈ`, `1 ≤ K ≤ (diffFinset I).card` nodes and strictly positive probability weights reproduce
the $L_2$ inner product and norm squared on `trigPolySubmodule I`. -/
theorem exists_pos_exact_l2_mz_torus {d : ℕ} (I : Finset (Fin d → ℤ)) (hI : I.Nonempty) :
    (diffFinset I).card ≤ I.card ^ 2 - I.card + 1 ∧
      ∃ (K : ℕ) (x : Fin K → UnitAddTorus (Fin d)) (w : Fin K → ℝ),
        1 ≤ K ∧ K ≤ (diffFinset I).card ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
        (∀ f ∈ trigPolySubmodule I, ∀ g ∈ trigPolySubmodule I,
          ∫ y : UnitAddTorus (Fin d), f y * star (g y) =
            ∑ i : Fin K, (w i : ℂ) * (f (x i) * star (g (x i)))) ∧
        (∀ f ∈ trigPolySubmodule I,
          ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 = ∑ i : Fin K, w i * ‖f (x i)‖ ^ 2) := by
  classical
  refine ⟨card_diffFinset_le hI, ?_⟩
  let e : Fin I.card ≃ I := I.equivFin.symm
  let φ : Fin I.card → C(UnitAddTorus (Fin d), ℂ) := fun j ↦ mFourier (e j).1
  have horth (j l : Fin I.card) :
      ∫ y : UnitAddTorus (Fin d), φ j y * star (φ l y) = if j = l then 1 else 0 := by
    dsimp only [φ]; rw [integral_mFourier_mul_star]
    simp [show (e j).1 = (e l).1 ↔ j = l from
      ⟨fun h ↦ e.injective (Subtype.ext h), fun h ↦ by rw [h]⟩]
  obtain ⟨x₀, w₀, hw₀, -, hgram₀⟩ := exists_discrete_orthonormal_of_measure
    (volume : Measure (UnitAddTorus (Fin d))) φ horth
  obtain ⟨K, hK_le, x, w, -, hw_pos, hgram_eq⟩ :=
    exists_pos_conic_caratheodory_gramian (fun j y ↦ φ j y) hw₀ x₀
  have hgram : discreteGramian (fun j y ↦ φ j y) w x = 1 := hgram_eq.symm.trans hgram₀
  have hK_le_diff : K ≤ (diffFinset I).card :=
    hK_le.trans_eq (finrank_span_range_mFourier_pair I e)
  obtain ⟨k₀, hk₀⟩ := hI; let j₀ : Fin I.card := e.symm ⟨k₀, hk₀⟩
  have hw_sum : ∑ i : Fin K, w i = 1 := by
    have hentry := congrArg (fun M : Matrix (Fin I.card) (Fin I.card) ℂ ↦ M j₀ j₀) hgram
    rw [discreteGramian_apply, Matrix.one_apply_eq] at hentry
    have hunit (i : Fin K) : φ j₀ (x i) * star (φ j₀ (x i)) = 1 := by
      rw [Complex.star_def, Complex.mul_conj', norm_mFourier_apply]; norm_num
    simp_rw [hunit, mul_one] at hentry
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hentry
  have hK_pos : 1 ≤ K := by
    by_contra h0; obtain rfl : K = 0 := by omega
    simp at hw_sum
  have hm (k : Fin d → ℤ) (hk : k ∈ I) (l : Fin d → ℤ) (hl : l ∈ I) :
      (∫ y : UnitAddTorus (Fin d), mFourier k y * star (mFourier l y)) =
        ∑ i : Fin K, (w i : ℂ) * (mFourier k (x i) * star (mFourier l (x i))) := by
    let jk : Fin I.card := e.symm ⟨k, hk⟩; let jl : Fin I.card := e.symm ⟨l, hl⟩
    have hentry := congrArg (fun M : Matrix (Fin I.card) (Fin I.card) ℂ ↦ M jk jl) hgram
    rw [discreteGramian_apply, Matrix.one_apply] at hentry
    have hkl : (jk = jl) ↔ (k = l) := by
      simp only [jk, jl, Equiv.symm_apply_eq, Equiv.apply_symm_apply, Subtype.mk.injEq]
    simp only [show φ jk = mFourier k by simp [φ, jk],
      show φ jl = mFourier l by simp [φ, jl], hkl] at hentry
    rw [integral_mFourier_mul_star, hentry]
  exact ⟨K, x, w, hK_pos, hK_le_diff, hw_pos, hw_sum,
    fun _ hf _ hg ↦ exact_l2_inner_trigPolySubmodule_of_mFourier hm hf hg,
    fun _ hf ↦ exact_l2_mz_trigPolySubmodule_of_mFourier hm hf⟩

/-- Exact $L_2$-MZ discretization on `UnitAddTorus (Fin d)` indexed by `Fin (diffFinset I).card`:
for nonempty `I ⊆ ℤᵈ`, `N = (diffFinset I).card ≤ I.card ^ 2 - I.card + 1` nodes and nonnegative
weights summing to `1` satisfy `∫ y, ‖f y‖ ^ 2 = ∑ i, w i * ‖f (x i)‖ ^ 2` on `trigPolySubmodule I`.
-/
theorem exists_exact_l2_mz_torus {d : ℕ} (I : Finset (Fin d → ℤ)) (hI : I.Nonempty) :
    let N := (diffFinset I).card
    N ≤ I.card ^ 2 - I.card + 1 ∧ ∃ (x : Fin N → UnitAddTorus (Fin d)) (w : Fin N → ℝ),
      (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1 ∧ ∀ f ∈ trigPolySubmodule I,
        ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 = ∑ i : Fin N, w i * ‖f (x i)‖ ^ 2 := by
  intro N
  obtain ⟨hcard, K, x₀, w₀, -, hKN, hw₀_pos, hw₀_sum, -, hmz⟩ := exists_pos_exact_l2_mz_torus I hI
  let x : Fin N → UnitAddTorus (Fin d) := fun i ↦ if hi : i.1 < K then x₀ ⟨i.1, hi⟩ else 0
  let w : Fin N → ℝ := fun i ↦ if hi : i.1 < K then w₀ ⟨i.1, hi⟩ else 0
  have hw_nonneg (i : Fin N) : 0 ≤ w i := by
    dsimp only [w]; split_ifs with hi <;> [exact (hw₀_pos ⟨i.1, hi⟩).le; exact le_rfl]
  have hsum_pad (g : UnitAddTorus (Fin d) → ℝ) :
      ∑ i : Fin N, w i * g (x i) = ∑ j : Fin K, w₀ j * g (x₀ j) :=
    (Fintype.sum_of_injective (Fin.castLEEmb hKN) (Fin.castLEEmb hKN).injective
      (fun j : Fin K ↦ w₀ j * g (x₀ j)) (fun i : Fin N ↦ w i * g (x i))
      (fun i hi ↦ by simp [w, show ¬ i.1 < K from fun hlt ↦ hi ⟨⟨i.1, hlt⟩, by ext; rfl⟩])
      (fun j ↦ by simp [w, x, j.2])).symm
  have hw_sum : ∑ i : Fin N, w i = 1 := by
    simpa only [mul_one] using (hsum_pad fun _ ↦ 1).trans (by simpa using hw₀_sum)
  exact ⟨hcard, x, w, hw_nonneg, hw_sum, fun f hf ↦ by rw [hmz f hf, ← hsum_pad (‖f ·‖ ^ 2)]⟩

/-- Sharpness of `I.Nonempty` for unit-sum weights indexed by `Fin (diffFinset I).card`: when
`I = ∅`, `(diffFinset ∅).card = 0` so no `w : Fin (diffFinset ∅).card → ℝ` has `∑ i, w i = 1`. -/
theorem sum_weights_ne_one_diffFinset_empty {d : ℕ}
    (w : Fin (diffFinset (∅ : Finset (Fin d → ℤ))).card → ℝ) : ∑ i, w i ≠ 1 := by
  have hEmpty : IsEmpty (Fin (diffFinset (∅ : Finset (Fin d → ℤ))).card) := by
    rw [show (diffFinset (∅ : Finset (Fin d → ℤ))).card = 0 by simp]; infer_instance
  simp

end TorusExactMZ

section EquidistantGrid

/-- The `q^d`-point equidistant grid `(k_1 / q, ..., k_d / q) mod 1` on `UnitAddTorus (Fin d)`. -/
def equidistantGridNodes {d q : ℕ} (k : Fin d → Fin q) : UnitAddTorus (Fin d) :=
  fun j ↦ (((k j : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle)

theorem equidistantGridNodes_def {d q : ℕ} (k : Fin d → Fin q) :
    equidistantGridNodes k = fun j ↦ (((k j : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle) := rfl

@[simp, grind =]
theorem equidistantGridNodes_apply {d q : ℕ} (k : Fin d → Fin q) (j : Fin d) :
    equidistantGridNodes k j = (((k j : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle) := rfl

/-- Every coordinate of `equidistantGridNodes k` belongs to `equidistantGrid1D q`. -/
theorem mem_equidistantGrid1D_equidistantGridNodes {d q : ℕ} (k : Fin d → Fin q) (j : Fin d) :
    equidistantGridNodes k j ∈ equidistantGrid1D q :=
  mem_equidistantGrid1D_iff.mpr ⟨(k j).1, (k j).2, rfl⟩

/-- The grid parameterization `equidistantGridNodes` is injective for every `d` and `q`. -/
theorem injective_equidistantGridNodes {d q : ℕ} :
    Function.Injective (equidistantGridNodes (d := d) (q := q)) := fun k₁ k₂ h ↦ funext fun j ↦ by
  have hq_pos : 0 < q := (k₁ j).2.bot_lt
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
  have hj := congr_fun h j; simp only [equidistantGridNodes_apply] at hj
  have hmem (l : Fin q) : (((l : ℕ) : ℝ) / (q : ℝ)) ∈ Set.Ico (0 : ℝ) (0 + 1) :=
    ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _), by
      rw [zero_add, div_lt_one (Nat.cast_pos.mpr hq_pos)]; exact_mod_cast l.2⟩
  rw [AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem (k₁ j)) (hmem (k₂ j))] at hj
  have hmul := congrArg (· * (q : ℝ)) hj
  simp only [div_mul_cancel₀ _ hq_ne] at hmul
  exact Fin.ext (Nat.cast_injective (R := ℝ) hmul)

private lemma fourier_nsmul_apply (m : ℤ) (u : UnitAddCircle) :
    ∀ l : ℕ, fourier m (l • u) = fourier m u ^ l
  | 0 => by simp
  | l + 1 => by rw [succ_nsmul, TauCeti.fourier_apply_add, fourier_nsmul_apply m u l, pow_succ]

/-- One-dimensional discrete Fourier geometric sum on `Fin q` (`0 < q`). -/
theorem sum_fourier_div_natCast {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ∑ l : Fin q, fourier m (((l : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle) =
      if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  let u : UnitAddCircle := ((1 : ℝ) / (q : ℝ) : UnitAddCircle)
  have hqR_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hterm (l : ℕ) : fourier m (((l : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) = fourier m u ^ l := by
    rw [show (((l : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) = l • u by
      dsimp only [u]; rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_one_div], fourier_nsmul_apply]
  have hpow_q : fourier m u ^ q = 1 := by
    rw [← fourier_nsmul_apply, show q • u = 0 by dsimp only [u]; rw [← AddCircle.coe_nsmul,
      nsmul_eq_mul, mul_one_div, div_self hqR_ne, AddCircle.coe_period], fourier_eval_zero]
  simp_rw [hterm]; rw [Fin.sum_univ_eq_sum_range (fun l : ℕ ↦ fourier m u ^ l) q]
  by_cases hdvd : (q : ℤ) ∣ m
  · obtain ⟨c, rfl⟩ := hdvd
    have hζ1 : fourier ((q : ℤ) * c) u = 1 := by
      dsimp only [u]; rw [fourier_coe_apply]
      rw [show (2 * Real.pi * Complex.I * (((q : ℤ) * c : ℤ) : ℂ) * ((1 : ℝ) / (q : ℝ) : ℝ) /
          (1 : ℝ) : ℂ) = (c : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hqC_ne],
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hζ1]
  · simp only [hdvd, ↓reduceIte]
    have hζ_ne : fourier m u ≠ 1 := fun h1 ↦ hdvd <| by
      dsimp only [u] at h1; rw [fourier_coe_apply, Complex.exp_eq_one_iff] at h1
      obtain ⟨c, hc⟩ := h1
      have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiv : (m : ℂ) / (q : ℂ) = (c : ℂ) :=
        mul_left_cancel₀ h2pi_ne (by push_cast at hc ⊢; linear_combination hc)
      rw [div_eq_iff hqC_ne] at hdiv
      have hmc : (m : ℂ) = (((q : ℤ) * c : ℤ) : ℂ) := by push_cast; linear_combination hdiv
      exact ⟨c, Int.cast_injective hmc⟩
    rw [geom_sum_eq hζ_ne, hpow_q, sub_self, zero_div]

/-- Multivariate discrete Fourier character sum over `equidistantGridNodes` (`0 < q`). -/
theorem sum_mFourier_equidistantGridNodes {d q : ℕ} (hq : 0 < q) (m : Fin d → ℤ) :
    ∑ k : Fin d → Fin q, mFourier m (equidistantGridNodes k) =
      if ∀ j : Fin d, (q : ℤ) ∣ m j then (q : ℂ) ^ d else 0 := by
  classical
  have hexp : (∑ k : Fin d → Fin q, mFourier m (equidistantGridNodes k)) =
      ∏ j : Fin d, ∑ l : Fin q, fourier (m j) (((l : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle) :=
    (Fintype.prod_sum fun (j : Fin d) (l : Fin q) ↦
      fourier (m j) (((l : ℕ) : ℝ) / (q : ℝ) : UnitAddCircle)).symm
  rw [hexp]; simp_rw [sum_fourier_div_natCast hq]
  by_cases hall : ∀ j : Fin d, (q : ℤ) ∣ m j
  · simp [hall]
  · simp only [hall, ↓reduceIte]; push Not at hall; obtain ⟨j₀, hj₀⟩ := hall
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (by simp [hj₀])

/-- **Equidistant grid exact $L_2$-MZ identity**: for `0 < q` and `I ⊆ ℤᵈ` with
`|h j - k j| < q` for all `h, k ∈ I`, `equidistantGridNodes` with equal weights `(q ^ d)⁻¹`
reproduces `∫ y, ‖f y‖ ^ 2` for every `f ∈ trigPolySubmodule I`. -/
theorem equidistantGrid_exact_l2_mz {d q : ℕ} (hq : 0 < q) {I : Finset (Fin d → ℤ)}
    (hI : ∀ h ∈ I, ∀ k ∈ I, ∀ j : Fin d, |h j - k j| < (q : ℤ))
    {f : C(UnitAddTorus (Fin d), ℂ)} (hf : f ∈ trigPolySubmodule I) :
    ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 =
      ((q ^ d : ℝ)⁻¹) * ∑ k : Fin d → Fin q, ‖f (equidistantGridNodes k)‖ ^ 2 := by
  have hm (h : Fin d → ℤ) (hh : h ∈ I) (l : Fin d → ℤ) (hl : l ∈ I) :
      (∫ y : UnitAddTorus (Fin d), mFourier h y * star (mFourier l y)) =
        ∑ k : Fin d → Fin q, (((q ^ d : ℝ)⁻¹ : ℝ) : ℂ) *
          (mFourier h (equidistantGridNodes k) * star (mFourier l (equidistantGridNodes k))) := by
    rw [integral_mFourier_mul_star, ← Finset.mul_sum]
    have hpoint (k : Fin d → Fin q) :
        mFourier h (equidistantGridNodes k) * star (mFourier l (equidistantGridNodes k)) =
          mFourier (h - l) (equidistantGridNodes k) := by
      have hm := DFunLike.congr_fun (mFourier_mul_star h l) (equidistantGridNodes k)
      rwa [ContinuousMap.mul_apply, ContinuousMap.star_apply] at hm
    simp_rw [hpoint]; rw [sum_mFourier_equidistantGridNodes hq (h - l)]
    by_cases hhl : h = l
    · subst hhl
      simp only [↓reduceIte, sub_self, Pi.zero_apply, dvd_zero, imp_true_iff, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_natCast]
      exact (inv_mul_cancel₀ (pow_ne_zero d (Nat.cast_ne_zero.mpr hq.ne'))).symm
    · have hnot : ¬ ∀ j : Fin d, (q : ℤ) ∣ (h - l) j := fun hall ↦ hhl <| funext fun j ↦ by
        obtain ⟨c, hc⟩ := hall j; by_contra hne
        have h1 : (1 : ℤ) ≤ |c| :=
          Int.one_le_abs fun hc0 ↦ sub_ne_zero.mpr hne (by simpa [hc0] using hc)
        have habs : |h j - l j| = (q : ℤ) * |c| := by
          change |(h - l) j| = _; rw [hc, abs_mul, abs_of_nonneg (Nat.cast_nonneg q)]
        exact not_lt_of_ge (by nlinarith) (hI h hh l hl j)
      simp only [hhl, hnot, ↓reduceIte, mul_zero]
  rw [exact_l2_mz_trigPolySubmodule_of_mFourier hm hf, Finset.mul_sum]

/-- The centered discrete frequency cube `{-r, ..., r - 1}^d ⊆ ℤᵈ` of side length `2 * r`. -/
def freqCube (d r : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(r : ℤ)) (r : ℤ)

theorem freqCube_def (d r : ℕ) :
    freqCube d r = Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-(r : ℤ)) (r : ℤ) := rfl

@[simp, grind =]
theorem mem_freqCube_iff {d r : ℕ} {k : Fin d → ℤ} :
    k ∈ freqCube d r ↔ ∀ j : Fin d, -(r : ℤ) ≤ k j ∧ k j < (r : ℤ) := by
  simp [freqCube_def, Fintype.mem_piFinset]

/-- Cardinality of `freqCube d r` equals `(2 * r) ^ d` (zero oversampling against `Fin (2 * r)`). -/
@[simp, grind =]
theorem card_freqCube (d r : ℕ) : (freqCube d r).card = (2 * r) ^ d := by
  rw [freqCube_def, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1; rw [Int.card_Ico]; omega

/-- Specialization of `equidistantGrid_exact_l2_mz` to `I ⊆ freqCube d r` (`0 < r`). -/
theorem equidistantGrid_exact_l2_mz_of_subset_freqCube {d r : ℕ} (hr : 0 < r)
    {I : Finset (Fin d → ℤ)} (hI : I ⊆ freqCube d r)
    {f : C(UnitAddTorus (Fin d), ℂ)} (hf : f ∈ trigPolySubmodule I) :
    ∫ y : UnitAddTorus (Fin d), ‖f y‖ ^ 2 =
      ((((2 * r : ℕ) : ℝ) ^ d)⁻¹) *
        ∑ k : Fin d → Fin (2 * r), ‖f (equidistantGridNodes k)‖ ^ 2 := by
  refine equidistantGrid_exact_l2_mz (Nat.mul_pos two_pos hr) (fun h hh k hk j ↦ ?_) hf
  obtain ⟨hh₁, hh₂⟩ := mem_freqCube_iff.mp (hI hh) j
  obtain ⟨hk₁, hk₂⟩ := mem_freqCube_iff.mp (hI hk) j
  rw [abs_lt]; push_cast; omega

end EquidistantGrid

/-! ### Section 6: Concrete numerical-experiment frequency sets -/

section NumericalBenchmarkFreqSets

private lemma card_diffFinset_of_fin_sidon {d n : ℕ} (hn : 0 < n) (v : Fin n → Fin d → ℤ)
    (hvinj : Function.Injective v) {I : Finset (Fin d → ℤ)} (hI : I = Finset.univ.image v)
    (hsidon : ∀ a b c e : Fin n, a ≠ b → c ≠ e → v a - v b = v c - v e → a = c ∧ b = e) :
    I.card = n ∧ (diffFinset I).card = n ^ 2 - n + 1 := by
  have hcard : I.card = n := by rw [hI, Finset.card_image_of_injective _ hvinj, Finset.card_fin]
  refine ⟨hcard, ?_⟩
  have h0 : (0 : Fin d → ℤ) ∉ I.offDiag.image fun p ↦ p.1 - p.2 := by
    simp only [Finset.mem_image, Finset.mem_offDiag, Prod.exists, not_exists, not_and]
    rintro u w ⟨_, _, huw⟩ h0; exact huw (sub_eq_zero.mp h0)
  have hinj : Set.InjOn (fun p : (Fin d → ℤ) × (Fin d → ℤ) ↦ p.1 - p.2) I.offDiag := by
    rintro ⟨u₁, u₂⟩ hu ⟨w₁, w₂⟩ hw huw
    rw [Finset.mem_coe, Finset.mem_offDiag, hI] at hu hw
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu hw
    obtain ⟨⟨a, rfl⟩, ⟨b, rfl⟩, hab⟩ := hu; obtain ⟨⟨c, rfl⟩, ⟨e, rfl⟩, hce⟩ := hw
    obtain ⟨rfl, rfl⟩ := hsidon a b c e (fun h ↦ hab (h ▸ rfl)) (fun h ↦ hce (h ▸ rfl)) huw; rfl
  rw [diffFinset_eq_insert_zero (Finset.card_pos.mp (hcard ▸ hn)), Finset.card_insert_of_notMem h0,
    Finset.card_image_of_injOn hinj, Finset.offDiag_card, hcard, sq]

/-- Two-dimensional $\ell_1$-ball frequency set
$I_1 = \{k \in \mathbb{Z}^2 : |k_0| + |k_1| \le 4\}$ in `Fin 2 → ℤ`. -/
def exp1L1Ball : Finset (Fin 2 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-4 : ℤ) 4).filter fun k ↦ |k 0| + |k 1| ≤ 4

theorem exp1L1Ball_def :
    exp1L1Ball =
      (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-4 : ℤ) 4).filter fun k ↦ |k 0| + |k 1| ≤ 4 :=
  rfl

@[simp, grind =]
theorem mem_exp1L1Ball_iff {k : Fin 2 → ℤ} : k ∈ exp1L1Ball ↔ |k 0| + |k 1| ≤ 4 := by
  simp only [exp1L1Ball_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hk j
  have h0 : -4 ≤ k 0 ∧ k 0 ≤ 4 := abs_le.mp (by have := abs_nonneg (k 1); omega)
  have h1 : -4 ≤ k 1 ∧ k 1 ≤ 4 := abs_le.mp (by have := abs_nonneg (k 0); omega)
  fin_cases j <;> [exact h0; exact h1]

/-- The $\ell_1$-ball `exp1L1Ball` has cardinality `41`. -/
@[simp]
theorem card_exp1L1Ball : exp1L1Ball.card = 41 := by
  let box9 : Fin 9 → ℤ := fun i ↦ (i : ℤ) - 4
  have hbox_inj : Function.Injective (fun p : Fin 9 × Fin 9 ↦ ![box9 p.1, box9 p.2]) :=
    fun p q h ↦ Prod.ext
      (Fin.ext <| by have hp := congr_fun h 0; dsimp only [box9] at hp; simp at hp; omega)
      (Fin.ext <| by have hp := congr_fun h 1; dsimp only [box9] at hp; simp at hp; omega)
  have heq : exp1L1Ball = ((Finset.univ : Finset (Fin 9 × Fin 9)).filter
      fun p ↦ |box9 p.1| + |box9 p.2| ≤ 4).image (fun p ↦ ![box9 p.1, box9 p.2]) := by
    ext k; simp only [mem_exp1L1Ball_iff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, Prod.exists]
    refine ⟨fun hk ↦ ?_, fun ⟨a, b, hab, h⟩ ↦ h ▸ hab⟩
    have h0 : -4 ≤ k 0 ∧ k 0 ≤ 4 := abs_le.mp (by have := abs_nonneg (k 1); omega)
    have h1 : -4 ≤ k 1 ∧ k 1 ≤ 4 := abs_le.mp (by have := abs_nonneg (k 0); omega)
    let i0 : Fin 9 := ⟨(k 0 + 4).toNat, by omega⟩; let i1 : Fin 9 := ⟨(k 1 + 4).toNat, by omega⟩
    have hi0 : box9 i0 = k 0 := by dsimp only [box9, i0]; omega
    have hi1 : box9 i1 = k 1 := by dsimp only [box9, i1]; omega
    exact ⟨i0, i1, by rwa [hi0, hi1], by rw [hi0, hi1]; funext j; fin_cases j <;> rfl⟩
  have hcard : ((Finset.univ : Finset (Fin 9 × Fin 9)).filter
      fun p ↦ |box9 p.1| + |box9 p.2| ≤ 4).card = 41 := by decide
  rw [heq, Finset.card_image_of_injective _ hbox_inj, hcard]

/-- Two-dimensional hyperbolic cross frequency set
$I_2 = \{k \in \mathbb{Z}^2 : (|k_0| + 1)(|k_1| + 1) \le 6\}$ in `Fin 2 → ℤ`. -/
def exp1HyperbolicCross : Finset (Fin 2 → ℤ) :=
  (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-5 : ℤ) 5).filter
    fun k ↦ (|k 0| + 1) * (|k 1| + 1) ≤ 6

theorem exp1HyperbolicCross_def :
    exp1HyperbolicCross =
      (Fintype.piFinset fun _ : Fin 2 ↦ Finset.Icc (-5 : ℤ) 5).filter
        fun k ↦ (|k 0| + 1) * (|k 1| + 1) ≤ 6 := rfl

/-- Equivalence of `exp1HyperbolicCross` membership with the unbounded hyperbolic-cross predicate
`(|k 0| + 1) * (|k 1| + 1) ≤ 6` (equivalently `∏ j : Fin 2, (|k j| + 1) ≤ 6`) on `Fin 2 → ℤ`. -/
@[simp, grind =]
theorem mem_exp1HyperbolicCross_iff {k : Fin 2 → ℤ} :
    k ∈ exp1HyperbolicCross ↔ (|k 0| + 1) * (|k 1| + 1) ≤ 6 := by
  simp only [exp1HyperbolicCross_def, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc,
    and_iff_right_iff_imp]
  intro hk j
  have h0 : 1 ≤ |k 0| + 1 := by have := abs_nonneg (k 0); omega
  have h1 : 1 ≤ |k 1| + 1 := by have := abs_nonneg (k 1); omega
  have hb0 : -5 ≤ k 0 ∧ k 0 ≤ 5 := abs_le.mp (by nlinarith)
  have hb1 : -5 ≤ k 1 ∧ k 1 ≤ 5 := abs_le.mp (by nlinarith)
  fin_cases j <;> [exact hb0; exact hb1]

/-- Product-over-coordinates form of `mem_exp1HyperbolicCross_iff`. -/
theorem mem_exp1HyperbolicCross_iff_prod {k : Fin 2 → ℤ} :
    k ∈ exp1HyperbolicCross ↔ ∏ j : Fin 2, (|k j| + 1) ≤ 6 := by
  rw [Fin.prod_univ_two, mem_exp1HyperbolicCross_iff]

/-- The hyperbolic cross `exp1HyperbolicCross` has cardinality `33`. -/
@[simp]
theorem card_exp1HyperbolicCross : exp1HyperbolicCross.card = 33 := by
  let box11 : Fin 11 → ℤ := fun i ↦ (i : ℤ) - 5
  have hbox_inj : Function.Injective (fun p : Fin 11 × Fin 11 ↦ ![box11 p.1, box11 p.2]) :=
    fun p q h ↦ Prod.ext
      (Fin.ext <| by have hp := congr_fun h 0; dsimp only [box11] at hp; simp at hp; omega)
      (Fin.ext <| by have hp := congr_fun h 1; dsimp only [box11] at hp; simp at hp; omega)
  have heq : exp1HyperbolicCross =
      ((Finset.univ : Finset (Fin 11 × Fin 11)).filter
        fun p ↦ (|box11 p.1| + 1) * (|box11 p.2| + 1) ≤ 6).image
        (fun p ↦ ![box11 p.1, box11 p.2]) := by
    ext k; simp only [mem_exp1HyperbolicCross_iff, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and, Prod.exists]
    refine ⟨fun hk ↦ ?_, fun ⟨a, b, hab, h⟩ ↦ h ▸ hab⟩
    have h0 : 1 ≤ |k 0| + 1 := by have := abs_nonneg (k 0); omega
    have h1 : 1 ≤ |k 1| + 1 := by have := abs_nonneg (k 1); omega
    have hb0 : -5 ≤ k 0 ∧ k 0 ≤ 5 := abs_le.mp (by nlinarith)
    have hb1 : -5 ≤ k 1 ∧ k 1 ≤ 5 := abs_le.mp (by nlinarith)
    let i0 : Fin 11 := ⟨(k 0 + 5).toNat, by omega⟩; let i1 : Fin 11 := ⟨(k 1 + 5).toNat, by omega⟩
    have hi0 : box11 i0 = k 0 := by dsimp only [box11, i0]; omega
    have hi1 : box11 i1 = k 1 := by dsimp only [box11, i1]; omega
    exact ⟨i0, i1, by rwa [hi0, hi1], by rw [hi0, hi1]; funext j; fin_cases j <;> rfl⟩
  have hcard : ((Finset.univ : Finset (Fin 11 × Fin 11)).filter
      fun p ↦ (|box11 p.1| + 1) * (|box11 p.2| + 1) ≤ 6).card = 33 := by decide
  rw [heq, Finset.card_image_of_injective _ hbox_inj, hcard]

private def exp1BadFreq2DVec : Fin 10 → ℤ × ℤ :=
  ![(0, 0), (2671704, 2671704), (-3111990, 3111990), (-4145974, -4145974), (4520742, -4520742),
    (-5553600, -5553600), (-6867835, 6867835), (18119640, 18119640), (39011940, -39011940),
    (-39021892, 39021892)]

/-- Two-dimensional aliasing-prone ("bad") `10`-element frequency set `I₃ ⊆ ℤ²` from Experiment 1.
-/
def exp1BadFreq2D : Finset (Fin 2 → ℤ) :=
  {![0, 0], ![2671704, 2671704], ![-3111990, 3111990], ![-4145974, -4145974],
    ![4520742, -4520742], ![-5553600, -5553600], ![-6867835, 6867835], ![18119640, 18119640],
    ![39011940, -39011940], ![-39021892, 39021892]}

theorem exp1BadFreq2D_def :
    exp1BadFreq2D =
      {![0, 0], ![2671704, 2671704], ![-3111990, 3111990], ![-4145974, -4145974],
        ![4520742, -4520742], ![-5553600, -5553600], ![-6867835, 6867835], ![18119640, 18119640],
        ![39011940, -39011940], ![-39021892, 39021892]} := rfl

private lemma exp1BadFreq2D_cards :
    exp1BadFreq2D.card = 10 ∧ (diffFinset exp1BadFreq2D).card = 91 := by
  let r2D : Fin 10 → Fin 13 × Fin 37 :=
    ![(0, 0), (9, 8), (2, 31), (12, 24), (5, 29), (0, 26), (0, 6), (6, 0), (6, 9), (0, 27)]
  have hr (i : Fin 10) : ((r2D i).1.1 : ℤ) = (exp1BadFreq2DVec i).1 % 13 ∧
      ((r2D i).2.1 : ℤ) = (exp1BadFreq2DVec i).2 % 37 := by
    fin_cases i <;> norm_num [r2D, exp1BadFreq2DVec]
  have hr_inj : Function.Injective r2D := by decide
  have hvinj : Function.Injective (fun i ↦ ![(exp1BadFreq2DVec i).1, (exp1BadFreq2DVec i).2]) :=
    fun i j hij ↦ hr_inj <| Prod.ext
      (Fin.ext <| Nat.cast_injective (R := ℤ) <| by
        rw [(hr i).1, (hr j).1]; exact congrArg (· % 13) (congr_fun hij 0))
      (Fin.ext <| Nat.cast_injective (R := ℤ) <| by
        rw [(hr i).2, (hr j).2]; exact congrArg (· % 37) (congr_fun hij 1))
  have himg : exp1BadFreq2D =
      Finset.univ.image (fun i ↦ ![(exp1BadFreq2DVec i).1, (exp1BadFreq2DVec i).2]) := by
    ext k; simp only [exp1BadFreq2D_def, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun hk ↦ ?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [exp1BadFreq2DVec]⟩
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ |
        exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩
  let d2D : Fin 10 × Fin 10 → Fin 13 × Fin 37 := fun p ↦
    (⟨((r2D p.1).1.1 + 13 - (r2D p.2).1.1) % 13, Nat.mod_lt _ (by decide)⟩,
     ⟨((r2D p.1).2.1 + 37 - (r2D p.2).2.1) % 37, Nat.mod_lt _ (by decide)⟩)
  have hd_inj : ∀ i₁ i₂ : Fin 10, i₁ ≠ i₂ →
      ∀ q : Fin 10 × Fin 10, q.1 ≠ q.2 → d2D (i₁, i₂) = d2D q → (i₁, i₂) = q := by
    intro i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> decide
  refine card_diffFinset_of_fin_sidon (by decide) _ hvinj himg fun a b c e hab hce heq ↦ ?_
  have hd_mod (p : Fin 10 × Fin 10) :
      ((d2D p).1.1 : ℤ) = ((exp1BadFreq2DVec p.1).1 - (exp1BadFreq2DVec p.2).1) % 13 ∧
      ((d2D p).2.1 : ℤ) = ((exp1BadFreq2DVec p.1).2 - (exp1BadFreq2DVec p.2).2) % 37 := by
    have h1 := (hr p.1).1; have h2 := (hr p.2).1; have h3 := (hr p.1).2; have h4 := (hr p.2).2
    have := (r2D p.2).1.2; have := (r2D p.2).2.2; dsimp only [d2D]; omega
  have hpq := hd_inj a b hab (c, e) hce <| by
    have h0 : (exp1BadFreq2DVec a).1 - (exp1BadFreq2DVec b).1 =
        (exp1BadFreq2DVec c).1 - (exp1BadFreq2DVec e).1 := congr_fun heq 0
    have h1 : (exp1BadFreq2DVec a).2 - (exp1BadFreq2DVec b).2 =
        (exp1BadFreq2DVec c).2 - (exp1BadFreq2DVec e).2 := congr_fun heq 1
    exact Prod.ext
      (Fin.ext <| Nat.cast_injective (R := ℤ) <| by rw [(hd_mod _).1, (hd_mod _).1]; dsimp; rw [h0])
      (Fin.ext <| Nat.cast_injective (R := ℤ) <| by rw [(hd_mod _).2, (hd_mod _).2]; dsimp; rw [h1])
  exact ⟨congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩

/-- The 2D bad frequency set `exp1BadFreq2D` has cardinality `10`. -/
@[simp] theorem card_exp1BadFreq2D : exp1BadFreq2D.card = 10 := exp1BadFreq2D_cards.1

/-- The difference set `diffFinset exp1BadFreq2D` has cardinality `91 = 10 ^ 2 - 10 + 1`. -/
@[simp] theorem card_diffFinset_exp1BadFreq2D : (diffFinset exp1BadFreq2D).card = 91 :=
  exp1BadFreq2D_cards.2

/-- The conjugate-product span of `trigPolySubmodule exp1BadFreq2D` has complex dimension `91`,
attaining `exp1BadFreq2D.card ^ 2 - exp1BadFreq2D.card + 1`. -/
theorem finrank_pairConjSpan_exp1BadFreq2D :
    Module.finrank ℂ (Submodule.span ℂ {h : C(UnitAddTorus (Fin 2), ℂ) |
      ∃ f ∈ trigPolySubmodule exp1BadFreq2D,
      ∃ g ∈ trigPolySubmodule exp1BadFreq2D, h = f * star g}) = 91 := by
  rw [finrank_pairConjSpan_trigPolySubmodule, card_diffFinset_exp1BadFreq2D]

private def exp3BadFreq1DVec : Fin 10 → ℤ :=
  ![0, 107062, 124928, 1033760, 1414818, 2142995, 2820145, 4210229, 4645143, 5264579]

/-- One-dimensional aliasing-prone ("bad") `10`-element frequency set `I₄ ⊆ ℤ¹` from Experiment 3.
-/
def exp3BadFreq1D : Finset (Fin 1 → ℤ) :=
  {![0], ![107062], ![124928], ![1033760], ![1414818], ![2142995], ![2820145], ![4210229],
    ![4645143], ![5264579]}

theorem exp3BadFreq1D_def :
    exp3BadFreq1D =
      {![0], ![107062], ![124928], ![1033760], ![1414818], ![2142995], ![2820145], ![4210229],
        ![4645143], ![5264579]} := rfl

private lemma exp3BadFreq1D_cards :
    exp3BadFreq1D.card = 10 ∧ (diffFinset exp3BadFreq1D).card = 91 := by
  let r1D : Fin 10 → Fin 10 × Fin 31 :=
    ![(0, 0), (2, 19), (8, 29), (0, 3), (8, 9), (5, 27), (5, 13), (9, 26), (3, 10), (9, 4)]
  have hr (i : Fin 10) : ((r1D i).1.1 : ℤ) = exp3BadFreq1DVec i % 10 ∧
      ((r1D i).2.1 : ℤ) = exp3BadFreq1DVec i % 31 := by
    fin_cases i <;> norm_num [r1D, exp3BadFreq1DVec]
  have hr_inj : Function.Injective r1D := by decide
  have hvinj : Function.Injective (fun i ↦ ![exp3BadFreq1DVec i]) :=
    fun i j hij ↦ hr_inj <| Prod.ext
      (Fin.ext <| Nat.cast_injective (R := ℤ) <| by
        rw [(hr i).1, (hr j).1]; exact congrArg (· % 10) (congr_fun hij 0))
      (Fin.ext <| Nat.cast_injective (R := ℤ) <| by
        rw [(hr i).2, (hr j).2]; exact congrArg (· % 31) (congr_fun hij 0))
  have himg : exp3BadFreq1D = Finset.univ.image (fun i ↦ ![exp3BadFreq1DVec i]) := by
    ext k; simp only [exp3BadFreq1D_def, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
      Finset.mem_univ, true_and]
    refine ⟨fun hk ↦ ?_, fun ⟨i, hi⟩ ↦ by subst hi; fin_cases i <;> simp [exp3BadFreq1DVec]⟩
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩ | exact ⟨3, rfl⟩ | exact ⟨4, rfl⟩ |
        exact ⟨5, rfl⟩ | exact ⟨6, rfl⟩ | exact ⟨7, rfl⟩ | exact ⟨8, rfl⟩ | exact ⟨9, rfl⟩
  let d1D : Fin 10 × Fin 10 → Fin 10 × Fin 31 := fun p ↦
    (⟨((r1D p.1).1.1 + 10 - (r1D p.2).1.1) % 10, Nat.mod_lt _ (by decide)⟩,
     ⟨((r1D p.1).2.1 + 31 - (r1D p.2).2.1) % 31, Nat.mod_lt _ (by decide)⟩)
  have hd_inj : ∀ i₁ i₂ : Fin 10, i₁ ≠ i₂ →
      ∀ q : Fin 10 × Fin 10, q.1 ≠ q.2 → d1D (i₁, i₂) = d1D q → (i₁, i₂) = q := by
    intro i₁ i₂; fin_cases i₁ <;> fin_cases i₂ <;> decide
  refine card_diffFinset_of_fin_sidon (by decide) _ hvinj himg fun a b c e hab hce heq ↦ ?_
  have hd_mod (p : Fin 10 × Fin 10) :
      ((d1D p).1.1 : ℤ) = (exp3BadFreq1DVec p.1 - exp3BadFreq1DVec p.2) % 10 ∧
      ((d1D p).2.1 : ℤ) = (exp3BadFreq1DVec p.1 - exp3BadFreq1DVec p.2) % 31 := by
    have h1 := (hr p.1).1; have h2 := (hr p.2).1; have h3 := (hr p.1).2; have h4 := (hr p.2).2
    have := (r1D p.2).1.2; have := (r1D p.2).2.2; dsimp only [d1D]; omega
  have hpq := hd_inj a b hab (c, e) hce <| by
    have h0 : exp3BadFreq1DVec a - exp3BadFreq1DVec b =
        exp3BadFreq1DVec c - exp3BadFreq1DVec e := congr_fun heq 0
    exact Prod.ext
      (Fin.ext <| Nat.cast_injective (R := ℤ) <| by rw [(hd_mod _).1, (hd_mod _).1]; dsimp; rw [h0])
      (Fin.ext <| Nat.cast_injective (R := ℤ) <| by rw [(hd_mod _).2, (hd_mod _).2]; dsimp; rw [h0])
  exact ⟨congrArg Prod.fst hpq, congrArg Prod.snd hpq⟩

/-- The 1D bad frequency set `exp3BadFreq1D` has cardinality `10`. -/
@[simp] theorem card_exp3BadFreq1D : exp3BadFreq1D.card = 10 := exp3BadFreq1D_cards.1

/-- The difference set `diffFinset exp3BadFreq1D` has cardinality `91 = 10 ^ 2 - 10 + 1`. -/
@[simp] theorem card_diffFinset_exp3BadFreq1D : (diffFinset exp3BadFreq1D).card = 91 :=
  exp3BadFreq1D_cards.2

/-- The conjugate-product span of `trigPolySubmodule exp3BadFreq1D` has complex dimension `91`,
attaining the Sidon upper bound `exp3BadFreq1D.card ^ 2 - exp3BadFreq1D.card + 1 = 91`. -/
theorem finrank_pairConjSpan_exp3BadFreq1D :
    Module.finrank ℂ (Submodule.span ℂ {h : C(UnitAddTorus (Fin 1), ℂ) |
      ∃ f ∈ trigPolySubmodule exp3BadFreq1D,
      ∃ g ∈ trigPolySubmodule exp3BadFreq1D, h = f * star g}) = 91 := by
  rw [finrank_pairConjSpan_trigPolySubmodule, card_diffFinset_exp3BadFreq1D]

end NumericalBenchmarkFreqSets

/-! ### Section 5.2: Spherical polynomial spaces $\Pi_m$, dimension bounds, and exact quadrature -/

section SpherePolyDimension

/-- Monotonicity of `Quadrature.unitSpherePolySubmodule` with respect to polynomial degree. -/
theorem unitSpherePolySubmodule_mono {d m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    unitSpherePolySubmodule d m₁ ≤ unitSpherePolySubmodule d m₂ := fun _ hf ↦ by
  obtain ⟨P, hP, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hf
  exact mem_unitSpherePolySubmodule_iff.mpr ⟨P, hP.trans hm, rfl⟩

/-- The constant function `1` belongs to `unitSpherePolySubmodule d m` for all `d, m : ℕ`. -/
theorem one_mem_unitSpherePolySubmodule (d m : ℕ) :
    (1 : C(UnitSphere d, ℝ)) ∈ unitSpherePolySubmodule d m :=
  mem_unitSpherePolySubmodule_iff.mpr ⟨1, by simp, map_one MvPolynomial.sphereEval⟩

/-- Pointwise multiplication maps `unitSpherePolySubmodule d m₁ × unitSpherePolySubmodule d m₂` into
`unitSpherePolySubmodule d (m₁ + m₂)`. -/
theorem mul_mem_unitSpherePolySubmodule {d m₁ m₂ : ℕ} {f g : C(UnitSphere d, ℝ)}
    (hf : f ∈ unitSpherePolySubmodule d m₁) (hg : g ∈ unitSpherePolySubmodule d m₂) :
    f * g ∈ unitSpherePolySubmodule d (m₁ + m₂) := by
  obtain ⟨P, hP, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hf
  obtain ⟨Q, hQ, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hg
  exact mem_unitSpherePolySubmodule_iff.mpr
    ⟨P * Q, (MvPolynomial.totalDegree_mul P Q).trans (Nat.add_le_add hP hQ),
      map_mul MvPolynomial.sphereEval P Q⟩

/-- Raising `f ∈ unitSpherePolySubmodule d m` to a natural power `q` lands in
`unitSpherePolySubmodule d (q * m)`. -/
theorem pow_mem_unitSpherePolySubmodule {d m : ℕ} {f : C(UnitSphere d, ℝ)}
    (hf : f ∈ unitSpherePolySubmodule d m) (q : ℕ) :
    f ^ q ∈ unitSpherePolySubmodule d (q * m) := by
  induction q with
  | zero => rw [pow_zero, zero_mul]; exact one_mem_unitSpherePolySubmodule d 0
  | succ q ih =>
    rw [pow_succ', show (q + 1) * m = m + q * m by ring]
    exact mul_mem_unitSpherePolySubmodule hf ih

/-- Spherical harmonic decomposition of `unitSpherePolySubmodule d m`: the space of polynomials of
degree at most `m` on `UnitSphere d` coincides with the supremum of
`MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k` over `k ≤ m`. -/
theorem unitSpherePolySubmodule_eq_biSup_sphericalHarmonic (d m : ℕ) :
    unitSpherePolySubmodule d m =
      ⨆ (k : ℕ) (_ : k ≤ m), MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k := by
  apply le_antisymm
  · intro f hf; obtain ⟨P, hP, rfl⟩ := mem_unitSpherePolySubmodule_iff.mp hf
    exact MvPolynomial.sphereEval_mem_biSup_sphericalHarmonicSubmodule hP
  · refine iSup_le fun k ↦ iSup_le fun hk f hf ↦ ?_
    obtain ⟨P, hP, rfl⟩ := MvPolynomial.mem_sphericalHarmonicSubmodule_iff.mp hf
    exact mem_unitSpherePolySubmodule_iff.mpr
      ⟨P, (MvPolynomial.mem_harmonicSubmodule_iff.mp hP).1.totalDegree_le.trans hk, rfl⟩

private lemma finrank_biSup_of_orthogonalFamily {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {W : ℕ → Submodule ℝ H} [∀ k, FiniteDimensional ℝ (W k)]
    (horth : OrthogonalFamily ℝ (fun k ↦ ↥(W k)) (fun k ↦ (W k).subtypeₗᵢ)) (s : Finset ℕ) :
    Module.finrank ℝ (↥(⨆ k ∈ s, W k)) = ∑ k ∈ s, Module.finrank ℝ (W k) := by
  classical
  suffices ∃ (_ : FiniteDimensional ℝ (↥(⨆ k ∈ s, W k))),
      Module.finrank ℝ (↥(⨆ k ∈ s, W k)) = ∑ k ∈ s, Module.finrank ℝ (W k) from this.2
  induction s using Finset.induction_on with
  | empty => rw [show (⨆ k ∈ (∅ : Finset ℕ), W k) = ⊥ by simp]; exact ⟨inferInstance, by simp⟩
  | insert a s ha ih =>
    obtain ⟨hfd_s, ih_eq⟩ := ih
    rw [Finset.iSup_insert, Finset.sum_insert ha, ← ih_eq]
    refine ⟨inferInstance, ?_⟩
    have hdisj : Disjoint (W a) (⨆ k ∈ s, W k) := by
      rw [Submodule.disjoint_def]; intro x hxa hxs
      let perp : Submodule ℝ H :=
        { carrier := {z : H | ⟪x, z⟫ = 0}, zero_mem' := inner_zero_right x,
          add_mem' := fun {u v} hu hv ↦ by
            change ⟪x, u + v⟫ = 0; rw [inner_add_right, hu, hv, add_zero],
          smul_mem' := fun c {z} hz ↦ by
            change ⟪x, c • z⟫ = 0; rw [real_inner_smul_right, hz, mul_zero] }
      have hle : (⨆ k ∈ s, W k) ≤ perp := iSup_le fun k ↦ iSup_le fun hk z hzk ↦
        horth (fun hka : a = k ↦ ha (hka.symm ▸ hk)) ⟨x, hxa⟩ ⟨z, hzk⟩
      exact inner_self_eq_zero.mp (hle hxs)
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq (W a) (⨆ k ∈ s, W k)
    rwa [hdisj.eq_bot, finrank_bot, add_zero] at hsup

private lemma finrank_unitSpherePolySubmodule_eq_sum_harmonic (d m : ℕ) :
    Module.finrank ℝ (unitSpherePolySubmodule d m) =
      ∑ k ∈ Finset.range (m + 1),
        Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) := by
  let μ := TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin (d + 1)))
  let toLpLM : C(UnitSphere d, ℝ) →ₗ[ℝ] Lp ℝ 2 μ :=
    (ContinuousMap.toLp (E := ℝ) 2 μ ℝ).toLinearMap
  have heq_fin := (Submodule.equivMapOfInjective toLpLM
    (ContinuousMap.toLp_injective (p := 2) (𝕜 := ℝ) μ) (unitSpherePolySubmodule d m)).finrank_eq
  rw [heq_fin, unitSpherePolySubmodule_eq_biSup_sphericalHarmonic]
  have hmap :
      (⨆ (k : ℕ) (_ : k ≤ m), MvPolynomial.sphericalHarmonicSubmodule (Fin (d + 1)) k).map toLpLM =
        ⨆ k ∈ Finset.range (m + 1), MvPolynomial.sphericalHarmonicLpSubmodule (Fin (d + 1)) k := by
    rw [Submodule.map_iSup]
    refine le_antisymm (iSup_le fun k ↦ ?_) (iSup_le fun k ↦ iSup_le fun hk ↦ ?_)
    · rw [Submodule.map_iSup]; refine iSup_le fun hk ↦ ?_
      rw [← MvPolynomial.sphericalHarmonicLpSubmodule_def]
      exact le_iSup₂_of_le k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)) le_rfl
    · refine le_iSup_of_le k ?_
      rw [Submodule.map_iSup, MvPolynomial.sphericalHarmonicLpSubmodule_def]
      exact le_iSup_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) le_rfl
  rw [hmap,
    finrank_biSup_of_orthogonalFamily MvPolynomial.orthogonalFamily_sphericalHarmonicLpSubmodule]
  exact Finset.sum_congr rfl fun k _ ↦ MvPolynomial.finrank_sphericalHarmonicLpSubmodule k

/-- For any `d : ℕ`, the degree-`0` space `unitSpherePolySubmodule d 0` has real dimension `1`. -/
@[simp]
theorem finrank_unitSpherePolySubmodule_zero (d : ℕ) :
    Module.finrank ℝ (unitSpherePolySubmodule d 0) = 1 := by
  rw [finrank_unitSpherePolySubmodule_eq_sum_harmonic, Finset.sum_range_one,
    MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1), Nat.multichoose_zero_right]

private lemma sum_finrank_harmonicSubmodule_of_pos (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.range (m + 1),
        Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin (d + 1)) ℝ k) =
      (d + 1).multichoose m + (d + 1).multichoose (m - 1) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction r with
  | zero =>
    rw [show 1 + 0 + 1 = 2 by rfl, Finset.sum_range_succ, Finset.sum_range_one, Nat.add_zero,
      Nat.sub_self, MvPolynomial.finrank_harmonicSubmodule_of_le_one (Nat.zero_le 1),
      MvPolynomial.finrank_harmonicSubmodule_of_le_one le_rfl, Fintype.card_fin, add_comm]
  | succ r ih =>
    have hstep := MvPolynomial.finrank_harmonicSubmodule_add_finrank (σ := Fin (d + 1)) (K := ℝ) r
    rw [TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
      TauCeti.finrank_homogeneousSubmodule_eq_multichoose, Fintype.card_fin] at hstep
    rw [show 1 + (r + 1) + 1 = (1 + r + 1) + 1 by omega, Finset.sum_range_succ,
      ih (Nat.le_add_right 1 r)]
    rw [show 1 + r + 1 = r + 2 by omega, show 1 + (r + 1) = r + 2 by omega,
      show 1 + r - 1 = r by omega, show r + 2 - 1 = 1 + r by omega]; omega

private lemma multichoose_succ_eq_choose (d k : ℕ) : (d + 1).multichoose k = (k + d).choose d := by
  rw [Nat.multichoose_eq, show d + 1 + k - 1 = d + k by omega, add_comm k d]
  exact (Nat.choose_symm_add (a := d) (b := k)).symm

/-- **Exact dimension of spherical polynomials $\Pi_m(\mathbb{S}^d)$**: whenever `1 ≤ d ∨ 1 ≤ m`,
`Module.finrank ℝ (unitSpherePolySubmodule d m) = (m + d).choose d + (m + d - 1).choose d`. -/
theorem finrank_unitSpherePolySubmodule {d m : ℕ} (h : 1 ≤ d ∨ 1 ≤ m) :
    Module.finrank ℝ (unitSpherePolySubmodule d m) = (m + d).choose d + (m + d - 1).choose d := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have hd : 1 ≤ d := h.resolve_right (by omega)
    rw [finrank_unitSpherePolySubmodule_zero, zero_add, Nat.choose_self,
      Nat.choose_eq_zero_of_lt (by omega : d - 1 < d), add_zero]
  · rw [finrank_unitSpherePolySubmodule_eq_sum_harmonic, sum_finrank_harmonicSubmodule_of_pos d hm,
      multichoose_succ_eq_choose, multichoose_succ_eq_choose, show m - 1 + d = m + d - 1 by omega]

/-- On $\mathbb{S}^2$ (`d = 2`), `unitSpherePolySubmodule 2 m` has real dimension `(m + 1) ^ 2`. -/
@[simp]
theorem finrank_unitSpherePolySubmodule_two (m : ℕ) :
    Module.finrank ℝ (unitSpherePolySubmodule 2 m) = (m + 1) ^ 2 := by
  rw [finrank_unitSpherePolySubmodule (Or.inl (by omega)), Nat.choose_two_right,
    Nat.choose_two_right, show (m + 2) * (m + 2 - 1) = (m + 2) * (m + 1) by rfl,
    show (m + 2 - 1) * (m + 2 - 1 - 1) = (m + 1) * m by
      rw [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega]]
  obtain ⟨a, ha⟩ : 2 ∣ (m + 2) * (m + 1) := (Nat.even_or_odd m).elim
    (fun ⟨k, hk⟩ ↦ ⟨(k + 1) * (2 * k + 1), by subst hk; ring⟩)
    (fun ⟨k, hk⟩ ↦ ⟨(2 * k + 3) * (k + 1), by subst hk; ring⟩)
  obtain ⟨b, hb⟩ : 2 ∣ (m + 1) * m := (Nat.even_or_odd m).elim
    (fun ⟨k, hk⟩ ↦ ⟨(2 * k + 1) * k, by subst hk; ring⟩)
    (fun ⟨k, hk⟩ ↦ ⟨(k + 1) * (2 * k + 1), by subst hk; ring⟩)
  have hab : a + b = (m + 1) ^ 2 :=
    Nat.eq_of_mul_eq_mul_left two_pos (by linear_combination ha.symm + hb.symm)
  rw [ha, hb, Nat.mul_div_right a two_pos, Nat.mul_div_right b two_pos, hab]

private lemma choose_le_exp_mul_div_pow (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    (n.choose d : ℝ) ≤ (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hfac_pos : (0 : ℝ) < d.factorial := Nat.cast_pos.mpr (Nat.factorial_pos d)
  have hdesc : (d.factorial : ℝ) * (n.choose d : ℝ) ≤ (n : ℝ) ^ d := by
    exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n d ▸ Nat.descFactorial_le_pow n d)
  have hchoose_le : (n.choose d : ℝ) ≤ (n : ℝ) ^ d / (d.factorial : ℝ) := by
    rwa [le_div_iff₀ hfac_pos, mul_comm]
  have hexp_d : (d : ℝ) ^ d / (d.factorial : ℝ) ≤ Real.exp 1 ^ d :=
    (Real.pow_div_factorial_le_exp (d : ℝ) hd_pos.le d).trans_eq (by simp)
  calc (n.choose d : ℝ) ≤ (n : ℝ) ^ d / (d.factorial : ℝ) := hchoose_le
    _ = ((n : ℝ) / (d : ℝ)) ^ d * ((d : ℝ) ^ d / (d.factorial : ℝ)) := by
        rw [div_pow]; field_simp [hd_pos.ne', hfac_pos.ne']
    _ ≤ ((n : ℝ) / (d : ℝ)) ^ d * Real.exp 1 ^ d := mul_le_mul_of_nonneg_left hexp_d (by positivity)
    _ = (Real.exp 1 * (n : ℝ) / (d : ℝ)) ^ d := by rw [← mul_pow]; congr 1; ring

/-- **Polynomial dimension bound on $\mathbb{S}^d$**: for `1 ≤ d` and `d ≤ m`,
`(Module.finrank ℝ (unitSpherePolySubmodule d m) : ℝ) ≤ (9 * m / d) ^ d`. -/
theorem finrank_unitSpherePolySubmodule_le {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    (Module.finrank ℝ (unitSpherePolySubmodule d m) : ℝ) ≤ (9 * (m : ℝ) / (d : ℝ)) ^ d := by
  rw [finrank_unitSpherePolySubmodule (Or.inl hd)]
  by_cases hd1 : d = 1
  · subst hd1; simp only [Nat.choose_one_right, show m + 1 - 1 = m by omega, pow_one, Nat.cast_one,
      div_one]; push_cast; linarith [show (1 : ℝ) ≤ m by exact_mod_cast hdm]
  · have hd2 : 2 ≤ d := by omega
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hexp_le : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    have hdmR : (d : ℝ) ≤ (m : ℝ) := by exact_mod_cast hdm
    have hmd_le : ((m + d : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by push_cast; linarith
    have hbase_le : Real.exp 1 * ((m + d : ℕ) : ℝ) / (d : ℝ) ≤ 6 * (m : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right ((mul_le_mul hexp_le hmd_le (Nat.cast_nonneg _)
        (by norm_num)).trans_eq (by ring)) hd_pos.le
    have hch1 : ((m + d).choose d : ℝ) ≤ (6 * (m : ℝ) / (d : ℝ)) ^ d :=
      (choose_le_exp_mul_div_pow (m + d) hd).trans (pow_le_pow_left₀ (by positivity) hbase_le d)
    have hch2 : ((m + d - 1).choose d : ℝ) ≤ (6 * (m : ℝ) / (d : ℝ)) ^ d :=
      (by exact_mod_cast Nat.choose_le_choose d (Nat.sub_le (m + d) 1) :
        ((m + d - 1).choose d : ℝ) ≤ _).trans hch1
    have htwo_le : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ d :=
      (by norm_num : (2 : ℝ) ≤ (3 / 2 : ℝ) ^ 2).trans (pow_le_pow_right₀ (by norm_num) hd2)
    push_cast
    calc ((m + d).choose d : ℝ) + ((m + d - 1).choose d : ℝ)
        ≤ 2 * (6 * (m : ℝ) / (d : ℝ)) ^ d := by linarith
      _ ≤ (3 / 2 : ℝ) ^ d * (6 * (m : ℝ) / (d : ℝ)) ^ d :=
        mul_le_mul_of_nonneg_right htwo_le (by positivity)
      _ = (9 * (m : ℝ) / (d : ℝ)) ^ d := by rw [← mul_pow]; congr 1; ring

end SpherePolyDimension

section ComplexSpherePoly

/-- Complexified space of polynomials of degree at most `m` restricted to `UnitSphere d`, defined as
`Quadrature.complexifySubmodule (Quadrature.unitSpherePolySubmodule d m)`. -/
def unitSphereComplexPolySubmodule (d m : ℕ) : Submodule ℂ C(UnitSphere d, ℂ) :=
  complexifySubmodule (unitSpherePolySubmodule d m)

theorem unitSphereComplexPolySubmodule_def (d m : ℕ) :
    unitSphereComplexPolySubmodule d m = complexifySubmodule (unitSpherePolySubmodule d m) := rfl

@[simp, grind =]
theorem mem_unitSphereComplexPolySubmodule_iff {d m : ℕ} {g : C(UnitSphere d, ℂ)} :
    g ∈ unitSphereComplexPolySubmodule d m ↔
      ⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩ ∈ unitSpherePolySubmodule d m ∧
        ⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩ ∈ unitSpherePolySubmodule d m :=
  Iff.rfl

/-- `unitSphereComplexPolySubmodule d m` equals the `ℂ`-linear span of `unitSpherePolySubmodule d m`
embedded into `C(UnitSphere d, ℂ)`. -/
theorem unitSphereComplexPolySubmodule_eq_span (d m : ℕ) :
    unitSphereComplexPolySubmodule d m = Submodule.span ℂ
      ((fun f : C(UnitSphere d, ℝ) ↦
        (⟨fun x ↦ (f x : ℂ), Complex.continuous_ofReal.comp f.continuous⟩ :
          C(UnitSphere d, ℂ))) '' (unitSpherePolySubmodule d m : Set C(UnitSphere d, ℝ))) :=
  complexifySubmodule_eq_span (unitSpherePolySubmodule d m)

/-- The constant function `1` belongs to `unitSphereComplexPolySubmodule d m` for all `d, m : ℕ`. -/
theorem one_mem_unitSphereComplexPolySubmodule (d m : ℕ) :
    (1 : C(UnitSphere d, ℂ)) ∈ unitSphereComplexPolySubmodule d m := by
  rw [mem_unitSphereComplexPolySubmodule_iff]
  exact ⟨by convert one_mem_unitSpherePolySubmodule d m using 1; ext x; simp,
    by convert (unitSpherePolySubmodule d m).zero_mem using 1; ext x; simp⟩

private noncomputable def complexifyBasis {X : Type*} [TopologicalSpace X]
    (V : Submodule ℝ C(X, ℝ)) [FiniteDimensional ℝ V] :
    Module.Basis (Fin (Module.finrank ℝ V)) ℂ (complexifySubmodule V) := by
  let b := Module.finBasis ℝ V
  let v : Fin (Module.finrank ℝ V) → complexifySubmodule V := fun j ↦
    ⟨⟨fun x ↦ ((b j : C(X, ℝ)) x : ℂ), Complex.continuous_ofReal.comp (b j : C(X, ℝ)).continuous⟩,
      mem_complexifySubmodule_iff.mpr
        ⟨by convert (b j).2 using 1, by convert V.zero_mem using 1; ext x; simp⟩⟩
  have hli : LinearIndependent ℂ v := Fintype.linearIndependent_iff.mpr fun c hc ↦ by
    have hre_sum : ∑ j, (c j).re • b j = 0 := Subtype.ext <| ContinuousMap.ext fun x ↦ by
      simpa only [Submodule.coe_sum, SetLike.val_smul, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, v, ContinuousMap.coe_mk, Complex.re_sum,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Submodule.coe_zero, ContinuousMap.zero_apply, Complex.zero_re] using
        congrArg (fun g : complexifySubmodule V ↦ ((g : C(X, ℂ)) x).re) hc
    have him_sum : ∑ j, (c j).im • b j = 0 := Subtype.ext <| ContinuousMap.ext fun x ↦ by
      simpa only [Submodule.coe_sum, SetLike.val_smul, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, v, ContinuousMap.coe_mk, Complex.im_sum,
        Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Submodule.coe_zero, ContinuousMap.zero_apply, Complex.zero_im] using
        congrArg (fun g : complexifySubmodule V ↦ ((g : C(X, ℂ)) x).im) hc
    exact fun j ↦ Complex.ext (Fintype.linearIndependent_iff.mp b.linearIndependent _ hre_sum j)
      (Fintype.linearIndependent_iff.mp b.linearIndependent _ him_sum j)
  refine Module.Basis.mk hli fun ⟨g, hg⟩ _ ↦ ?_
  rw [mem_complexifySubmodule_iff] at hg
  let gre : V := ⟨⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩, hg.1⟩
  let gim : V := ⟨⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩, hg.2⟩
  have hgre := congrArg Subtype.val (b.sum_repr gre)
  have hgim := congrArg Subtype.val (b.sum_repr gim)
  have hdecomp : (⟨g, hg⟩ : complexifySubmodule V) =
      ∑ j, ((b.repr gre j : ℂ) + (b.repr gim j : ℂ) * Complex.I) • v j := by
    apply Subtype.ext; ext x
    have hx_re := DFunLike.congr_fun hgre x; have hx_im := DFunLike.congr_fun hgim x
    simp only [Submodule.coe_sum, SetLike.val_smul, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, gre, gim, ContinuousMap.coe_mk] at hx_re hx_im
    simp only [Submodule.coe_sum, SetLike.val_smul, ContinuousMap.coe_sum, Finset.sum_apply,
      ContinuousMap.smul_apply, smul_eq_mul, v, ContinuousMap.coe_mk]
    rw [← Complex.re_add_im (g x), ← hx_re, ← hx_im]; push_cast
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hdecomp]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- Finite-dimensionality of `unitSphereComplexPolySubmodule d m` over `ℂ`. -/
instance instFiniteDimensionalUnitSphereComplexPolySubmodule (d m : ℕ) :
    FiniteDimensional ℂ (unitSphereComplexPolySubmodule d m) := by
  rw [unitSphereComplexPolySubmodule_def]
  exact Module.Finite.of_basis (complexifyBasis (unitSpherePolySubmodule d m))

/-- The complex dimension of `unitSphereComplexPolySubmodule d m` equals the real dimension of
`unitSpherePolySubmodule d m`. -/
@[simp]
theorem finrank_unitSphereComplexPolySubmodule (d m : ℕ) :
    Module.finrank ℂ (unitSphereComplexPolySubmodule d m) =
      Module.finrank ℝ (unitSpherePolySubmodule d m) := by
  rw [unitSphereComplexPolySubmodule_def,
    Module.finrank_eq_card_basis (complexifyBasis (unitSpherePolySubmodule d m)), Fintype.card_fin]

private lemma norm_even_pow_mem_unitSpherePolySubmodule_of_complex {d m p : ℕ} (hp : Even p)
    {f : C(UnitSphere d, ℂ)} (hf : f ∈ unitSphereComplexPolySubmodule d m) :
    (⟨fun y ↦ ‖f y‖ ^ p, f.continuous.norm.pow p⟩ : C(UnitSphere d, ℝ)) ∈
      unitSpherePolySubmodule d (p * m) := by
  obtain ⟨q, rfl⟩ := hp; rw [mem_unitSphereComplexPolySubmodule_iff] at hf
  let fre : C(UnitSphere d, ℝ) := ⟨fun y ↦ (f y).re, Complex.continuous_re.comp f.continuous⟩
  let fim : C(UnitSphere d, ℝ) := ⟨fun y ↦ (f y).im, Complex.continuous_im.comp f.continuous⟩
  have hsq : fre ^ 2 + fim ^ 2 ∈ unitSpherePolySubmodule d (2 * m) :=
    add_mem (pow_mem_unitSpherePolySubmodule hf.1 2) (pow_mem_unitSpherePolySubmodule hf.2 2)
  have hpow : (fre ^ 2 + fim ^ 2) ^ q ∈ unitSpherePolySubmodule d ((q + q) * m) := by
    rw [show (q + q) * m = q * (2 * m) by ring]; exact pow_mem_unitSpherePolySubmodule hsq q
  convert hpow using 1; ext y
  simp only [ContinuousMap.coe_mk, ContinuousMap.pow_apply, ContinuousMap.add_apply, fre, fim]
  rw [show q + q = 2 * q by ring, pow_mul, Complex.sq_norm, Complex.normSq_apply]; ring_nf

private lemma norm_even_pow_mem_unitSpherePolySubmodule {d m p : ℕ} (hp : Even p)
    {f : C(UnitSphere d, ℝ)} (hf : f ∈ unitSpherePolySubmodule d m) :
    (⟨fun y ↦ ‖f y‖ ^ p, f.continuous.norm.pow p⟩ : C(UnitSphere d, ℝ)) ∈
      unitSpherePolySubmodule d (p * m) := by
  obtain ⟨q, rfl⟩ := hp
  have hpow : f ^ (q + q) ∈ unitSpherePolySubmodule d ((q + q) * m) :=
    pow_mem_unitSpherePolySubmodule hf (q + q)
  convert hpow using 1; ext y
  simp only [ContinuousMap.coe_mk, ContinuousMap.pow_apply, Real.norm_eq_abs]
  rw [show q + q = 2 * q by ring, pow_mul, pow_mul, sq_abs]

end ComplexSpherePoly

section SphereDiscretizationAndQuadrature

/-- **Conic Carathéodory positive quadrature reduction**: on any compact `OpensMeasurableSpace` `Ω`
with a Borel probability measure `μ` and a finite-dimensional real subspace `V ≤ C(Ω, ℝ)` containing
`1`, applying `PointedCone.exists_linearIndependent_pos_sum_of_mem_hull` in `Module.Dual ℝ V`
produces `1 ≤ N ≤ Module.finrank ℝ V` nodes `x : Fin N → Ω` whose point-evaluation functionals on
`V` are `ℝ`-linearly independent, together with strictly positive probability weights exact on `V`.
-/
theorem exists_conic_pos_quadrature_of_one_mem {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω]
    [MeasurableSpace Ω] [OpensMeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (V : Submodule ℝ C(Ω, ℝ)) [FiniteDimensional ℝ V] (h1 : (1 : C(Ω, ℝ)) ∈ V) :
    ∃ (N : ℕ) (x : Fin N → Ω) (w : Fin N → ℝ),
      1 ≤ N ∧ N ≤ Module.finrank ℝ V ∧
      LinearIndependent ℝ
        (fun i : Fin N ↦ ((ContinuousMap.evalCLM ℝ (x i)).toLinearMap.comp V.subtype :
          Module.Dual ℝ V)) ∧
      (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧ IsExactQuadrature μ V x w ∧
      ∀ f ∈ V, ∫ y, f y ∂μ = ∑ i : Fin N, w i * f (x i) := by
  obtain ⟨M, x₀, w₀, -, -, hw₀_pos, -, hexact₀⟩ := exists_pos_exactQuadrature (μ := μ) V
  let evalV : Ω → Module.Dual ℝ V := fun y ↦ (ContinuousMap.evalCLM ℝ y).toLinearMap.comp V.subtype
  let intV : Module.Dual ℝ V :=
    { toFun := fun f ↦ ∫ y, (f : C(Ω, ℝ)) y ∂μ
      map_add' := fun f g ↦ integral_add
        ((f : C(Ω, ℝ)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
        ((g : C(Ω, ℝ)).continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
      map_smul' := fun c f ↦ by simp [integral_const_mul] }
  have hint_eq : intV = ∑ i : Fin M, w₀ i • evalV (x₀ i) := LinearMap.ext fun f ↦ by
    simp only [intV, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
      evalV, LinearMap.coe_comp, ContinuousLinearMap.coe_coe, Function.comp_apply,
      Submodule.coe_subtype, ContinuousMap.evalCLM_apply, smul_eq_mul]
    exact (hexact₀ f.1 f.2).symm
  have hmem_cone : intV ∈ PointedCone.hull ℝ (Set.range evalV) := hint_eq ▸
    Submodule.sum_mem (PointedCone.hull ℝ (Set.range evalV)) fun i _ ↦
      PointedCone.smul_mem _ (hw₀_pos i).le (PointedCone.subset_hull ⟨x₀ i, rfl⟩)
  obtain ⟨N, hN_dual, w, v, hw_pos, hv_mem, hli, hsum_v⟩ :=
    PointedCone.exists_linearIndependent_pos_sum_of_mem_hull hmem_cone
  choose x hx using hv_mem
  have hexact : IsExactQuadrature μ V x w := fun f hf ↦ by
    simpa only [LinearMap.sum_apply, LinearMap.smul_apply, ← hx, evalV, LinearMap.coe_comp,
      ContinuousLinearMap.coe_coe, Function.comp_apply, Submodule.coe_subtype,
      ContinuousMap.evalCLM_apply, smul_eq_mul, intV, LinearMap.coe_mk, AddHom.coe_mk,
      RCLike.ofReal_real_eq_id, id_eq] using congrArg (fun L : Module.Dual ℝ V ↦ L ⟨f, hf⟩) hsum_v
  have hw_sum : ∑ i : Fin N, w i = 1 := hexact.sum_weights_eq_one h1
  have hN_pos : 1 ≤ N := by
    by_contra h0; have hN0 : N = 0 := by omega
    subst hN0; simp at hw_sum
  exact ⟨N, x, w, hN_pos, hN_dual.trans_eq (Subspace.dual_finrank_eq (K := ℝ) (V := V)),
    (funext hx) ▸ hli, hw_pos, hw_sum, hexact, fun f hf ↦ (hexact f hf).symm⟩

private lemma sphere_mz_dim_bound {d m p N : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) (hp_pos : 0 < p)
    (hN_dim : N ≤ Module.finrank ℝ (unitSpherePolySubmodule d (p * m))) :
    (N : ℝ) ≤ (9 * (p : ℝ) * (m : ℝ) / (d : ℝ)) ^ d := by
  calc
    (N : ℝ) ≤ (Module.finrank ℝ (unitSpherePolySubmodule d (p * m)) : ℝ) := by exact_mod_cast hN_dim
    _ ≤ (9 * ((p * m : ℕ) : ℝ) / (d : ℝ)) ^ d :=
      finrank_unitSpherePolySubmodule_le hd (hdm.trans (Nat.le_mul_of_pos_left m hp_pos))
    _ = (9 * (p : ℝ) * (m : ℝ) / (d : ℝ)) ^ d := by push_cast; ring_nf

/-- **Exact even-$p$ Marcinkiewicz–Zygmund discretization on $\mathbb{S}^d$ (real form)**:
for `1 ≤ d`, `d ≤ m`, and positive even `p`, there exist `1 ≤ N ≤ dim Π_{pm} ≤ (9 p m / d) ^ d`
points on `UnitSphere d` and strictly positive probability weights exact for `‖f ·‖ ^ p` on
`unitSpherePolySubmodule d m`. -/
theorem exists_exact_even_mz_sphere {d m p : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m)
    (hp_pos : 0 < p) (hp_even : Even p) :
    ∃ (N : ℕ) (x : Fin N → UnitSphere d) (w : Fin N → ℝ),
      1 ≤ N ∧ N ≤ Module.finrank ℝ (unitSpherePolySubmodule d (p * m)) ∧
      (N : ℝ) ≤ (9 * (p : ℝ) * (m : ℝ) / (d : ℝ)) ^ d ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ f ∈ unitSpherePolySubmodule d m,
        ∫ y, ‖f y‖ ^ p ∂(sphereProbMeasure d) = ∑ i : Fin N, w i * ‖f (x i)‖ ^ p := by
  obtain ⟨N, x, w, hN1, hN_dim, -, hw_pos, hw_sum, -, hquad⟩ :=
    exists_conic_pos_quadrature_of_one_mem (sphereProbMeasure d)
      (unitSpherePolySubmodule d (p * m)) (one_mem_unitSpherePolySubmodule d (p * m))
  exact ⟨N, x, w, hN1, hN_dim, sphere_mz_dim_bound hd hdm hp_pos hN_dim, hw_pos, hw_sum,
    fun f hf ↦ hquad ⟨fun y ↦ ‖f y‖ ^ p, f.continuous.norm.pow p⟩
      (norm_even_pow_mem_unitSpherePolySubmodule hp_even hf)⟩

/-- **Exact even-$p$ Marcinkiewicz–Zygmund discretization on $\mathbb{S}^d$ (complex form)**:
for `1 ≤ d`, `d ≤ m`, and positive even `p`, there exist `1 ≤ N ≤ dim Π_{pm} ≤ (9 p m / d) ^ d`
points on `UnitSphere d` and strictly positive probability weights exact for `‖f ·‖ ^ p` on
`unitSphereComplexPolySubmodule d m`. -/
theorem exists_exact_even_mz_sphere_complex {d m p : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m)
    (hp_pos : 0 < p) (hp_even : Even p) :
    ∃ (N : ℕ) (x : Fin N → UnitSphere d) (w : Fin N → ℝ),
      1 ≤ N ∧ N ≤ Module.finrank ℝ (unitSpherePolySubmodule d (p * m)) ∧
      (N : ℝ) ≤ (9 * (p : ℝ) * (m : ℝ) / (d : ℝ)) ^ d ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      ∀ f ∈ unitSphereComplexPolySubmodule d m,
        ∫ y, ‖f y‖ ^ p ∂(sphereProbMeasure d) = ∑ i : Fin N, w i * ‖f (x i)‖ ^ p := by
  obtain ⟨N, x, w, hN1, hN_dim, -, hw_pos, hw_sum, -, hquad⟩ :=
    exists_conic_pos_quadrature_of_one_mem (sphereProbMeasure d)
      (unitSpherePolySubmodule d (p * m)) (one_mem_unitSpherePolySubmodule d (p * m))
  exact ⟨N, x, w, hN1, hN_dim, sphere_mz_dim_bound hd hdm hp_pos hN_dim, hw_pos, hw_sum,
    fun f hf ↦ hquad ⟨fun y ↦ ‖f y‖ ^ p, f.continuous.norm.pow p⟩
      (norm_even_pow_mem_unitSpherePolySubmodule_of_complex hp_even hf)⟩

/-- **Exact $L_2$ Marcinkiewicz–Zygmund discretization on $\mathbb{S}^2$ with at most
`(2 * m + 1) ^ 2` nodes** on `unitSpherePolySubmodule 2 m` and `unitSphereComplexPolySubmodule 2 m`.
-/
theorem exists_exact_l2_mz_sphere_two (m : ℕ) :
    ∃ (N : ℕ) (x : Fin N → UnitSphere 2) (w : Fin N → ℝ),
      1 ≤ N ∧ N ≤ (2 * m + 1) ^ 2 ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      (∀ f ∈ unitSpherePolySubmodule 2 m,
        ∫ y, ‖f y‖ ^ 2 ∂(sphereProbMeasure 2) = ∑ i : Fin N, w i * ‖f (x i)‖ ^ 2) ∧
      (∀ f ∈ unitSphereComplexPolySubmodule 2 m,
        ∫ y, ‖f y‖ ^ 2 ∂(sphereProbMeasure 2) = ∑ i : Fin N, w i * ‖f (x i)‖ ^ 2) := by
  obtain ⟨N, x, w, hN1, hN_dim, -, hw_pos, hw_sum, -, hquad⟩ :=
    exists_conic_pos_quadrature_of_one_mem (sphereProbMeasure 2)
      (unitSpherePolySubmodule 2 (2 * m)) (one_mem_unitSpherePolySubmodule 2 (2 * m))
  rw [finrank_unitSpherePolySubmodule_two] at hN_dim
  exact ⟨N, x, w, hN1, hN_dim, hw_pos, hw_sum,
    fun f hf ↦ hquad ⟨fun y ↦ ‖f y‖ ^ 2, f.continuous.norm.pow 2⟩
      (norm_even_pow_mem_unitSpherePolySubmodule even_two hf),
    fun f hf ↦ hquad ⟨fun y ↦ ‖f y‖ ^ 2, f.continuous.norm.pow 2⟩
      (norm_even_pow_mem_unitSpherePolySubmodule_of_complex even_two hf)⟩

/-- **Exact positive polynomial quadrature on $\mathbb{S}^d$ (real form)**:
for `1 ≤ d ≤ m`, there exist `1 ≤ N ≤ dim Π_m ≤ (9 m / d) ^ d` nodes on `UnitSphere d` and
strictly positive probability weights exact on `unitSpherePolySubmodule d m`. -/
theorem exists_exact_quadrature_sphere {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∃ (N : ℕ) (x : Fin N → UnitSphere d) (w : Fin N → ℝ),
      1 ≤ N ∧ N ≤ Module.finrank ℝ (unitSpherePolySubmodule d m) ∧
      (N : ℝ) ≤ (9 * (m : ℝ) / (d : ℝ)) ^ d ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      IsExactQuadrature (sphereProbMeasure d) (unitSpherePolySubmodule d m) x w ∧
      ∀ f ∈ unitSpherePolySubmodule d m,
        ∫ y, f y ∂(sphereProbMeasure d) = ∑ i : Fin N, w i * f (x i) := by
  obtain ⟨N, x, w, hN1, hN_dim, -, hw_pos, hw_sum, hexact, hquad⟩ :=
    exists_conic_pos_quadrature_of_one_mem (sphereProbMeasure d)
      (unitSpherePolySubmodule d m) (one_mem_unitSpherePolySubmodule d m)
  exact ⟨N, x, w, hN1, hN_dim, (by exact_mod_cast hN_dim : (N : ℝ) ≤ _).trans
    (finrank_unitSpherePolySubmodule_le hd hdm), hw_pos, hw_sum, hexact, hquad⟩

/-- **Exact positive polynomial quadrature on $\mathbb{S}^d$ (complex form)**:
for `1 ≤ d ≤ m`, there exist `1 ≤ N ≤ dim Π_m ≤ (9 m / d) ^ d` nodes on `UnitSphere d` and
strictly positive probability weights exact on `unitSphereComplexPolySubmodule d m`. -/
theorem exists_exact_quadrature_sphere_complex {d m : ℕ} (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∃ (N : ℕ) (x : Fin N → UnitSphere d) (w : Fin N → ℝ),
      1 ≤ N ∧ N ≤ Module.finrank ℝ (unitSpherePolySubmodule d m) ∧
      (N : ℝ) ≤ (9 * (m : ℝ) / (d : ℝ)) ^ d ∧ (∀ i, 0 < w i) ∧ ∑ i, w i = 1 ∧
      IsExactQuadrature (sphereProbMeasure d) (unitSphereComplexPolySubmodule d m) x w ∧
      ∀ f ∈ unitSphereComplexPolySubmodule d m,
        ∫ y, f y ∂(sphereProbMeasure d) = ∑ i : Fin N, (w i : ℂ) * f (x i) := by
  obtain ⟨N, x, w, hN1, hN_dim, hN_bound, hw_pos, hw_sum, hexact, -⟩ :=
    exists_exact_quadrature_sphere hd hdm
  have hexactC : IsExactQuadrature (sphereProbMeasure d)
      (unitSphereComplexPolySubmodule d m) x w := by
    rw [unitSphereComplexPolySubmodule_def]
    exact isExactQuadrature_complexifySubmodule_iff_of_compact.mpr hexact
  exact ⟨N, x, w, hN1, hN_dim, hN_bound, hw_pos, hw_sum, hexactC, fun f hf ↦ (hexactC f hf).symm⟩

end SphereDiscretizationAndQuadrature

end Papers.arxiv_2412_02489

end
