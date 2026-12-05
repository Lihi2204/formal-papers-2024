module

/-
Source paper attribution (adapted work):
  Title: Deep Koopman-layered Model with Universal Property Based on Toeplitz Matrices
  Authors: Yuka Hashimoto, Tomoharu Iwata
  Source: https://arxiv.org/abs/2410.02199 (arXiv:2410.02199v1)
  Copyright: Copyright (c) 2025 Yuka Hashimoto, Tomoharu Iwata (retained under CC BY 4.0)
  Source license: CC-BY-4.0 (https://creativecommons.org/licenses/by/4.0/)
  Disclaimer: Provided without warranties (https://creativecommons.org/licenses/by/4.0/legalcode)
  Formalization license: Apache-2.0
  Modifications: Formalized in Lean 4 for Formal Papers; adapted statements, definitions, and
    proofs. No
    endorsement by the original authors is implied. See Papers/arxiv-2410.02199/README.md.
-/

public import Papers.arxiv_2410_02199.Defs
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Analysis.InnerProductSpace.l2Space

import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Weighted Fourier Reproducing Kernel Hilbert Space and Finite Inclusion

This module formalizes Appendix E.1 and the RKHS construction of Appendix E.2
(`ap:generalization_details`) of Hashimoto–Iwata (`arXiv:2410.02199v1`), strictly inside
`namespace Papers.«arxiv-2410.02199»`.

## Main declarations

- `Papers.«arxiv-2410.02199».l1FreqNorm`, `rkhsFourierMode`, `alphaConst`,
  `summable_exp_neg_l1FreqNorm`, `alphaConst_eq`, `one_le_alphaConst`, `sqrt_alphaConst_le`:
  multi-index `ℓ¹` norm `‖j‖₁`, weighted Fourier modes `q̃_j(x) = e^{-τ‖j‖₁} q_j(x)`, and kernel
  diagonal constant `α = ∑_{j ∈ ℤ^d} e^{-2τ‖j‖₁} = ((1 + e^{-2τ}) / (1 - e^{-2τ}))^d ≥ 1`.
- `Papers.«arxiv-2410.02199».weightedFourierKernelVal`, `weightedFourierKernel`,
  `posSemidef_weightedFourierKernel`, `PosTau`, `WeightedFourierRKHS`,
  `reproducing_weightedFourierRKHS`, `rkhsEquivLp`, `rkhsHilbertBasis`: positive semidefinite
  weighted Fourier kernel `κ_τ`, `RKHS.OfKernel` Hilbert space `ℋ_κ`, reproducing property
  `⟪φ(x), f⟫ = f(x)`, unitary equivalence with `ℓ²(ℤ^d; ℂ)`, and complete orthonormal Hilbert
  basis `{q̃_j | j ∈ ℤ^d}`.
- `Papers.«arxiv-2410.02199».inclusionMap`, `inclusionMapVN`, `norm_inclusionMap_apply_le`,
  `norm_inclusionMap`, `norm_inclusionMapVN`: finite Fourier inclusions on `EuclideanSpace ℂ N`
  and `V_N` with exact operator norm `‖ι_N‖ = max_{j ∈ N} e^{τ‖j‖₁}`.

## Source correspondence (`main_arXiv_neurips.tex`, `v1`)

- Section 5 (L490) & Appendix E (L932–964): `l1FreqNorm`, `rkhsFourierMode`, `alphaConst`,
  `alphaConst_eq`, `weightedFourierKernel`, `posSemidef_weightedFourierKernel`,
  `WeightedFourierRKHS`, `reproducing_weightedFourierRKHS`, `rkhsHilbertBasis`, `inclusionMap`,
  `inclusionMapVN`, `norm_inclusionMap`, and `norm_inclusionMapVN`.

## Formalization notes

See `## Formalization Notes` in `Papers/arxiv-2410.02199/README.md`.
-/

public section
noncomputable section

namespace Papers.arxiv_2410_02199

open scoped BigOperators ComplexConjugate ENNReal InnerProductSpace Matrix Topology
open Complex Filter MeasureTheory Set

/-! ### 1. Multi-Index `ℓ¹` Norm, Geometric Series `α`, and Weighted Fourier Kernel -/

section WeightedFourierKernel

/-- Multi-index `ℓ¹` norm `‖j‖₁ = ∑_{k=1}^d |j_k|` for `j ∈ ℤ^d`. -/
@[expose] def l1FreqNorm {d : ℕ} (j : Fin d → ℤ) : ℕ :=
  ∑ k : Fin d, (j k).natAbs

lemma l1FreqNorm_def {d : ℕ} (j : Fin d → ℤ) :
    l1FreqNorm j = ∑ k : Fin d, (j k).natAbs := rfl

@[simp] lemma l1FreqNorm_zero {d : ℕ} : l1FreqNorm (0 : Fin d → ℤ) = 0 := by simp [l1FreqNorm]
@[simp] lemma l1FreqNorm_neg {d : ℕ} (j : Fin d → ℤ) : l1FreqNorm (-j) = l1FreqNorm j := by
  simp [l1FreqNorm]

lemma exp_sup'_nonneg {d : ℕ} {N : Finset (Fin d → ℤ)} (hN : N.Nonempty) (τ : ℝ) :
    0 ≤ N.sup' hN fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ)) :=
  let ⟨_, hj⟩ := hN
  (Real.exp_pos _).le.trans (Finset.le_sup' (fun j ↦ Real.exp (τ * (l1FreqNorm j : ℝ))) hj)

/-- Weighted Fourier mode `q̃_j(x) = e^{-τ‖j‖₁} q_j(x)` on `𝕋^d`. -/
@[expose] def rkhsFourierMode {d : ℕ} (τ : ℝ) (j : Fin d → ℤ) (x : Torus d) : ℂ :=
  Real.exp (-τ * (l1FreqNorm j : ℝ)) * fourierMode j x

lemma rkhsFourierMode_def {d : ℕ} (τ : ℝ) (j : Fin d → ℤ) (x : Torus d) :
    rkhsFourierMode τ j x = Real.exp (-τ * (l1FreqNorm j : ℝ)) * fourierMode j x := rfl

@[simp] lemma rkhsFourierMode_zero {d : ℕ} (τ : ℝ) (x : Torus d) :
    rkhsFourierMode τ (0 : Fin d → ℤ) x = 1 := by simp [rkhsFourierMode]

lemma norm_fourierMode_apply {d : ℕ} (j : Fin d → ℤ) (x : Torus d) :
    ‖fourierMode j x‖ = 1 := by
  rw [fourierMode_apply, UnitAddTorus.mFourier, ContinuousMap.coe_mk, norm_prod]
  simp [fourier_apply]

lemma norm_rkhsFourierMode {d : ℕ} (τ : ℝ) (j : Fin d → ℤ) (x : Torus d) :
    ‖rkhsFourierMode τ j x‖ = Real.exp (-τ * (l1FreqNorm j : ℝ)) := by
  rw [rkhsFourierMode, norm_mul, norm_fourierMode_apply, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]

/-- Kernel series constant `α = ∑_{j ∈ ℤ^d} e^{-2τ‖j‖₁}`. -/
@[expose] def alphaConst (d : ℕ) (τ : ℝ) : ℝ :=
  ∑' j : Fin d → ℤ, Real.exp (-2 * τ * (l1FreqNorm j : ℝ))

lemma alphaConst_def (d : ℕ) (τ : ℝ) :
    alphaConst d τ = ∑' j : Fin d → ℤ, Real.exp (-2 * τ * (l1FreqNorm j : ℝ)) := rfl

private lemma summable_exp_neg_two_mul_natAbs {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun z : ℤ ↦ Real.exp (-2 * τ * (z.natAbs : ℝ))) ∧
      (∑' z : ℤ, Real.exp (-2 * τ * (z.natAbs : ℝ))) =
        (1 + Real.exp (-2 * τ)) / (1 - Real.exp (-2 * τ)) := by
  let r : ℝ := Real.exp (-2 * τ)
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hterm : ∀ n : ℕ, Real.exp (-2 * τ * (n : ℝ)) = r ^ n := fun n ↦ by
    dsimp [r]; rw [← Real.exp_nat_mul]; ring_nf
  have hgeom : HasSum (fun n : ℕ ↦ Real.exp (-2 * τ * (n : ℝ))) (1 - r)⁻¹ := by
    simpa only [hterm] using hasSum_geometric_of_lt_one (Real.exp_pos _).le hr1
  have hneg : HasSum (fun n : ℕ ↦ Real.exp (-2 * τ * ((Int.negSucc n).natAbs : ℝ)))
      (r * (1 - r)⁻¹) := by
    simpa only [Int.natAbs_negSucc, hterm, pow_succ'] using hgeom.mul_left r
  have hz : HasSum (fun z : ℤ ↦ Real.exp (-2 * τ * (z.natAbs : ℝ))) ((1 - r)⁻¹ + r * (1 - r)⁻¹) :=
    (hgeom.int_rec hneg).congr_fun fun z ↦ by cases z <;> rfl
  refine ⟨hz.summable, hz.tsum_eq.trans ?_⟩
  have hne : 1 - r ≠ 0 := sub_ne_zero.mpr hr1.ne'
  dsimp only [r] at hne ⊢; field_simp

/-- Summability of `j ↦ e^{-2τ‖j‖₁}` over `ℤ^d` for `τ > 0`. -/
theorem summable_exp_neg_l1FreqNorm {d : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    Summable (fun j : Fin d → ℤ ↦ Real.exp (-2 * τ * (l1FreqNorm j : ℝ))) := by
  induction d with
  | zero => exact (hasSum_fintype _).summable
  | succ d ih =>
    have hprod := (summable_exp_neg_two_mul_natAbs hτ).1.mul_of_nonneg ih
      (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
    let e : (Fin (d + 1) → ℤ) ≃ ℤ × (Fin d → ℤ) := (Fin.consEquiv fun _ ↦ ℤ).symm
    refine (e.summable_iff.mpr hprod).congr fun j ↦ ?_
    dsimp [e, Fin.consEquiv]; rw [← Real.exp_add, l1FreqNorm, l1FreqNorm, Fin.sum_univ_succ]
    simp only [Fin.tail, Nat.cast_add]; ring_nf

/-- Closed-form evaluation `α = ((1 + e^{-2τ}) / (1 - e^{-2τ}))^d` for `τ > 0`. -/
theorem alphaConst_eq (d : ℕ) {τ : ℝ} (hτ : 0 < τ) :
    alphaConst d τ = ((1 + Real.exp (-2 * τ)) / (1 - Real.exp (-2 * τ))) ^ d := by
  rw [alphaConst_def]
  induction d with
  | zero =>
    have huniv : (Finset.univ : Finset (Fin 0 → ℤ)) = {0} := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim j 0
    rw [tsum_fintype, pow_zero, huniv, Finset.sum_singleton, l1FreqNorm_zero]; simp
  | succ d ih =>
    let f₁ : ℤ → ℝ := fun z ↦ Real.exp (-2 * τ * (z.natAbs : ℝ))
    let f₂ : (Fin d → ℤ) → ℝ := fun j ↦ Real.exp (-2 * τ * (l1FreqNorm j : ℝ))
    have hf₁ := summable_exp_neg_two_mul_natAbs hτ
    have hf₂ := summable_exp_neg_l1FreqNorm (d := d) hτ
    let e : ℤ × (Fin d → ℤ) ≃ (Fin (d + 1) → ℤ) := Fin.consEquiv fun _ ↦ ℤ
    have hcongr : ∀ p : ℤ × (Fin d → ℤ),
        Real.exp (-2 * τ * (l1FreqNorm (e p) : ℝ)) = f₁ p.1 * f₂ p.2 := fun p ↦ by
      dsimp [e, f₁, f₂]; rw [← Real.exp_add, l1FreqNorm, l1FreqNorm, Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Nat.cast_add]; ring_nf
    rw [← e.tsum_eq, tsum_congr hcongr,
      ← tsum_mul_tsum_of_summable_norm (by simpa [f₁, abs_of_pos (Real.exp_pos _)] using hf₁.1)
        (by simpa [f₂, abs_of_pos (Real.exp_pos _)] using hf₂), hf₁.2, ih, pow_succ']

/-- For `τ > 0`, the series constant satisfies `1 ≤ α` (hence `√α ≤ α`). -/
theorem one_le_alphaConst {d : ℕ} {τ : ℝ} (hτ : 0 < τ) : 1 ≤ alphaConst d τ := by
  rw [alphaConst_def]
  have h0 : Real.exp (-2 * τ * (l1FreqNorm (0 : Fin d → ℤ) : ℝ)) = 1 := by simp
  exact h0 ▸ (summable_exp_neg_l1FreqNorm hτ).le_tsum (0 : Fin d → ℤ) fun _ _ ↦ (Real.exp_pos _).le

lemma sqrt_alphaConst_le {d : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    √(alphaConst d τ) ≤ alphaConst d τ := by
  have h1 := one_le_alphaConst (d := d) hτ
  exact Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩

/-- Scalar weighted Fourier kernel `κ_τ(x, y) = ∑_{j ∈ ℤ^d} conj(q̃_j(x)) q̃_j(y)`. -/
@[expose] def weightedFourierKernelVal {d : ℕ} (τ : ℝ) (x y : Torus d) : ℂ :=
  ∑' j : Fin d → ℤ, conj (rkhsFourierMode τ j x) * rkhsFourierMode τ j y

lemma weightedFourierKernelVal_def {d : ℕ} (τ : ℝ) (x y : Torus d) :
    weightedFourierKernelVal τ x y =
      ∑' j : Fin d → ℤ, conj (rkhsFourierMode τ j x) * rkhsFourierMode τ j y := rfl

lemma summable_weightedFourierKernelVal {d : ℕ} {τ : ℝ} (hτ : 0 < τ) (x y : Torus d) :
    Summable (fun j : Fin d → ℤ ↦ conj (rkhsFourierMode τ j x) * rkhsFourierMode τ j y) := by
  refine Summable.of_norm_bounded (summable_exp_neg_l1FreqNorm (d := d) hτ) fun j ↦ ?_
  rw [norm_mul, RCLike.norm_conj, norm_rkhsFourierMode, norm_rkhsFourierMode, ← Real.exp_add]
  ring_nf; exact le_rfl

@[simp] lemma weightedFourierKernelVal_diag {d : ℕ} (τ : ℝ) (x : Torus d) :
    weightedFourierKernelVal τ x x = alphaConst d τ := by
  rw [weightedFourierKernelVal_def, alphaConst_def, Complex.ofReal_tsum]
  refine tsum_congr fun j ↦ ?_
  rw [RCLike.conj_mul, norm_rkhsFourierMode]
  refine (Complex.ofReal_pow _ 2).symm.trans (congrArg Complex.ofReal ?_)
  simp only [Algebra.algebraMap_self, RingHom.id_apply, ← Real.exp_nat_mul]
  congr 1; ring

/-- Operator-valued kernel matrix on `𝕋^d` associated with `weightedFourierKernelVal` for
`RKHS.OfKernel`. -/
@[expose] def weightedFourierKernel {d : ℕ} (τ : ℝ) : Matrix (Torus d) (Torus d) (ℂ →L[ℂ] ℂ) :=
  Matrix.of fun x y ↦ weightedFourierKernelVal τ x y • ContinuousLinearMap.id ℂ ℂ

lemma weightedFourierKernel_def {d : ℕ} (τ : ℝ) :
    weightedFourierKernel (d := d) τ =
      Matrix.of fun x y ↦ weightedFourierKernelVal τ x y • ContinuousLinearMap.id ℂ ℂ := rfl

@[simp] lemma weightedFourierKernel_apply {d : ℕ} (τ : ℝ) (x y : Torus d) :
    weightedFourierKernel τ x y =
      weightedFourierKernelVal τ x y • ContinuousLinearMap.id ℂ ℂ := rfl

/-- Positive semidefiniteness of `weightedFourierKernel τ` for `τ > 0`. -/
theorem posSemidef_weightedFourierKernel {d : ℕ} {τ : ℝ} (hτ : 0 < τ) :
    (weightedFourierKernel (d := d) τ).PosSemidef := by
  rw [RKHS.posSemidef_iff_re_sum_kernel']
  refine ⟨?_, fun vv ↦ ?_⟩
  · ext x y
    have hconj : conj (weightedFourierKernelVal τ y x) = weightedFourierKernelVal τ x y := by
      rw [weightedFourierKernelVal_def, weightedFourierKernelVal_def]
      change Complex.conjCLE (∑' j, conj (rkhsFourierMode τ j y) * rkhsFourierMode τ j x) = _
      rw [Complex.conjCLE.map_tsum]; exact tsum_congr fun j ↦ by simp [mul_comm]
    simp [Matrix.conjTranspose_apply, ContinuousLinearMap.star_eq_adjoint, hconj,
      ContinuousLinearMap.adjoint_id]
  · have hentry : ∀ (x x' : Torus d) (w w' : ℂ),
        ⟪weightedFourierKernel τ x' x w, w'⟫_ℂ =
          ∑' j : Fin d → ℤ,
            conj (w * rkhsFourierMode τ j x) * (w' * rkhsFourierMode τ j x') := fun x x' w w' ↦ by
      simp only [weightedFourierKernel_apply, smul_apply, ContinuousLinearMap.id_apply,
        smul_eq_mul, RCLike.inner_apply, map_mul, weightedFourierKernelVal_def]
      change w' * (Complex.conjCLE (∑' j, conj (rkhsFourierMode τ j x') *
        rkhsFourierMode τ j x) * conj w) = _
      rw [Complex.conjCLE.map_tsum, ← tsum_mul_right, ← tsum_mul_left]
      exact tsum_congr fun j ↦ by
        simp only [Complex.conjCLE_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]
        ring
    have hsumm : ∀ x x' : Torus d,
        Summable (fun j : Fin d → ℤ ↦
          conj (vv x * rkhsFourierMode τ j x) * (vv x' * rkhsFourierMode τ j x')) := fun x x' ↦
      ((summable_weightedFourierKernelVal hτ x x').mul_left (conj (vv x) * vv x')).congr fun j ↦ by
        simp only [map_mul]; ring
    have hsum_eq : (vv.sum fun x w ↦ vv.sum fun x' w' ↦ ⟪weightedFourierKernel τ x' x w, w'⟫_ℂ) =
        ∑' j : Fin d → ℤ, (((‖vv.sum fun x w ↦ w * rkhsFourierMode τ j x‖ ^ 2 : ℝ) : ℂ)) := by
      simp_rw [hentry, Finsupp.sum]
      rw [Finset.sum_congr rfl fun x _ ↦ (Summable.tsum_finsetSum fun x' _ ↦ hsumm x x').symm,
        ← Summable.tsum_finsetSum fun x _ ↦ summable_sum fun x' _ ↦ hsumm x x']
      refine tsum_congr fun j ↦ ?_
      have hfac : (∑ x ∈ vv.support, ∑ x' ∈ vv.support,
            conj (vv x * rkhsFourierMode τ j x) * (vv x' * rkhsFourierMode τ j x')) =
          conj (∑ x ∈ vv.support, vv x * rkhsFourierMode τ j x) *
            (∑ x' ∈ vv.support, vv x' * rkhsFourierMode τ j x') := by
        rw [map_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm
      rw [hfac, RCLike.conj_mul]
      exact (Complex.ofReal_pow _ 2).symm
    rw [hsum_eq, ← Complex.ofReal_tsum]
    simpa only [RCLike.re_to_complex, Complex.ofReal_re] using tsum_nonneg fun _ ↦ sq_nonneg _

/-- Paper-scoped wrapper bundling a positive decay parameter `τ > 0` so `Fact PosSemidef` is
attached cleanly without orphan instances on `ℝ`. -/
structure PosTau where
  /-- Underlying positive real parameter `τ`. -/
  val : ℝ
  /-- Positivity proof `0 < τ`. -/
  pos : 0 < val

instance instFactPosSemidefWeightedFourierKernel {d : ℕ} (τ : PosTau) :
    Fact (weightedFourierKernel (d := d) τ.val).PosSemidef :=
  ⟨posSemidef_weightedFourierKernel τ.pos⟩

/-- The weighted Fourier reproducing kernel Hilbert space `ℋ_κ` on `𝕋^d` built via
`RKHS.OfKernel`. -/
abbrev WeightedFourierRKHS (d : ℕ) (τ : PosTau) : Type :=
  RKHS.OfKernel (weightedFourierKernel (d := d) τ.val)

/-- Reproducing property `⟪φ(x), f⟫ = f(x)` in `WeightedFourierRKHS d τ` (Appendix E.1, L951). -/
theorem reproducing_weightedFourierRKHS {d : ℕ} (τ : PosTau) (x : Torus d)
    (f : WeightedFourierRKHS d τ) :
    ⟪RKHS.kerFun (WeightedFourierRKHS d τ) x 1, f⟫_ℂ = f x := by
  simp

end WeightedFourierKernel

/-! ### 2. Unitary `ℓ²(ℤ^d)` Realization and Finite Fourier Inclusion `ι_N` -/

section InclusionAndNorm

/-- The `ℓ²(ℤ^d; ℂ)` evaluation weight sequence `j ↦ q̃_j(x)` for `WeightedFourierRKHS d τ`. -/
@[expose] def weightedFreqSeq {d : ℕ} (τ : PosTau) (x : Torus d) : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 :=
  ⟨fun j ↦ rkhsFourierMode τ.val j x, by
    change Memℓp (fun j : Fin d → ℤ ↦ rkhsFourierMode τ.val j x) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    refine (summable_exp_neg_l1FreqNorm (d := d) τ.pos).congr fun j ↦ ?_
    norm_num [norm_rkhsFourierMode, ← Real.exp_nat_mul]; ring_nf⟩

lemma weightedFreqSeq_apply {d : ℕ} (τ : PosTau) (x : Torus d) (j : Fin d → ℤ) :
    weightedFreqSeq τ x j = rkhsFourierMode τ.val j x := rfl

private def seqEvalCLM {d : ℕ} (τ : PosTau) (x : Torus d) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] ℂ :=
  { toFun := fun a ↦ ⟪weightedFreqSeq τ x, a⟫_ℂ
    map_add' := fun a b ↦ inner_add_right _ a b
    map_smul' := fun c a ↦ inner_smul_right _ a c
    cont := continuous_const.inner continuous_id }

private lemma seqEvalCLM_injective {d : ℕ} (τ : PosTau) :
    Function.Injective (fun (a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (x : Torus d) ↦
      seqEvalCLM τ x a) := by
  intro a b hab
  have hsub : ∀ x : Torus d, seqEvalCLM τ x (a - b) = 0 := fun x ↦ by
    have hx : seqEvalCLM τ x a = seqEvalCLM τ x b := congrFun hab x
    rw [map_sub, hx, sub_self]
  ext j
  have hsum : Summable (fun m : Fin d → ℤ ↦
      ((a - b) m * (Real.exp (-τ.val * (l1FreqNorm m : ℝ)) : ℂ)) • fourierMode (-m)) := by
    have hdom : Summable (fun m : Fin d → ℤ ↦
        ‖(a - b) m‖ * Real.exp (-τ.val * (l1FreqNorm m : ℝ))) := by
      have hpq : (2 : ℝ≥0∞).toReal.HolderConjugate (2 : ℝ≥0∞).toReal := by
        rw [Real.holderConjugate_iff]; norm_num
      exact (lp.summable_mul hpq (a - b) (weightedFreqSeq τ 0)).congr fun m ↦ by
        simp [weightedFreqSeq_apply, norm_rkhsFourierMode]
    refine Summable.of_norm_bounded hdom fun m ↦ ?_
    rw [norm_smul, fourierMode_norm, mul_one, Complex.norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
  let F : C(Torus d, ℂ) :=
    ∑' m, ((a - b) m * (Real.exp (-τ.val * (l1FreqNorm m : ℝ)) : ℂ)) • fourierMode (-m)
  have hF_zero : F = 0 := by
    ext x
    rw [show F x = ContinuousMap.evalCLM ℂ x F from rfl,
      (ContinuousMap.evalCLM ℂ x).map_tsum hsum, ContinuousMap.zero_apply, ← hsub x]
    change _ = ∑' m : Fin d → ℤ, ⟪rkhsFourierMode τ.val m x, (a - b) m⟫_ℂ
    exact tsum_congr fun m ↦ by
      simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply, smul_eq_mul,
        RCLike.inner_apply, rkhsFourierMode_def, map_mul, Complex.conj_ofReal, ← fourierMode_neg]
      ring
  let toL2 : C(Torus d, ℂ) →L[ℂ] L2Torus d := ContinuousMap.toLp 2 (torusMeasure d) ℂ
  have hL2_tsum : toL2 F = ∑' m : Fin d → ℤ,
      ((a - b) m * (Real.exp (-τ.val * (l1FreqNorm m : ℝ)) : ℂ)) • fourierModeLp (-m) :=
    toL2.map_tsum hsum
  have hinner_tsum : ⟪fourierModeLp (-j), toL2 F⟫_ℂ =
      ∑' m : Fin d → ℤ,
        ⟪fourierModeLp (-j),
          ((a - b) m * (Real.exp (-τ.val * (l1FreqNorm m : ℝ)) : ℂ)) • fourierModeLp (-m)⟫_ℂ := by
    rw [hL2_tsum]
    exact ContinuousLinearMap.map_tsum (innerSL ℂ (fourierModeLp (-j)))
      (hsum.map toL2 toL2.continuous)
  have hterm : (∑' m : Fin d → ℤ,
      ⟪fourierModeLp (-j),
        ((a - b) m * (Real.exp (-τ.val * (l1FreqNorm m : ℝ)) : ℂ)) • fourierModeLp (-m)⟫_ℂ) =
      (a - b) j * Real.exp (-τ.val * (l1FreqNorm j : ℝ)) := by
    rw [tsum_eq_single j]
    · rw [inner_smul_right, inner_fourierModeLp, ite_eq_left rfl, mul_one]
    · intro m hmj
      have hneg_ne : -j ≠ -m := fun h ↦ hmj (neg_inj.mp h).symm
      simp [inner_smul_right, inner_fourierModeLp, hneg_ne]
  have hprod0 : (a - b) j * Real.exp (-τ.val * (l1FreqNorm j : ℝ)) = 0 := by
    rw [← hterm, ← hinner_tsum, hF_zero, map_zero, inner_zero_right]
  have hdiff0 := (mul_eq_zero.mp hprod0).resolve_right
    (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne')
  exact sub_eq_zero.mp (by simpa [lp.coeFn_sub] using hdiff0)

@[instance_reducible]
private def lpRKHSInst {d : ℕ} (τ : PosTau) :
    RKHS ℂ (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (Torus d) ℂ :=
  { coeCLM := ContinuousLinearMap.pi (seqEvalCLM τ)
    coeCLM_injective := seqEvalCLM_injective τ }

private lemma kernel_seqSpace_eq {d : ℕ} (τ : PosTau) :
    @RKHS.kernel ℂ _ (Torus d) ℂ _ _ (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) _ _ (lpRKHSInst τ) _ _ =
      weightedFourierKernel (d := d) τ.val := by
  let _ : RKHS ℂ (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) (Torus d) ℂ := lpRKHSInst τ
  ext x y
  refine ext_inner_right ℂ fun w ↦ ?_
  have hker : ∀ (z : Torus d) (c : ℂ),
      RKHS.kerFun (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) z c = c • weightedFreqSeq τ z := fun z c ↦ by
    refine ext_inner_left ℂ fun a ↦ ?_
    rw [RKHS.inner_kerFun, inner_smul_right]
    change ⟪seqEvalCLM τ z a, c⟫_ℂ = c * ⟪a, weightedFreqSeq τ z⟫_ℂ
    simp [seqEvalCLM, RCLike.inner_apply, inner_conj_symm]
  rw [RKHS.kernel_inner, hker y 1, hker x w, one_smul, inner_smul_right]
  simp only [weightedFourierKernel_apply, smul_apply, ContinuousLinearMap.id_apply,
    smul_eq_mul, mul_one, RCLike.inner_apply, lp.inner_eq_tsum, weightedFreqSeq_apply,
    weightedFourierKernelVal_def]
  change w * ∑' j, rkhsFourierMode τ.val j x * conj (rkhsFourierMode τ.val j y) =
    w * Complex.conjCLE (∑' j, conj (rkhsFourierMode τ.val j x) * rkhsFourierMode τ.val j y)
  rw [Complex.conjCLE.map_tsum]; congr 1
  exact tsum_congr fun j ↦ by
    simp only [Complex.conjCLE_apply, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply]

/-- Canonical unitary equivalence between `ℓ²(ℤ^d; ℂ)` and `WeightedFourierRKHS d τ` built via
`RKHS.equiv`. -/
def rkhsEquivLp {d : ℕ} (τ : PosTau) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] WeightedFourierRKHS d τ :=
  @RKHS.equiv ℂ _ (Torus d) ℂ _ _ (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) _ _
    (lpRKHSInst τ) _ _ (WeightedFourierRKHS d τ) _ _ _ _
    (by rw [kernel_seqSpace_eq τ, RKHS.OfKernel.kernel_ofKernel])

lemma rkhsEquivLp_apply_eval {d : ℕ} (τ : PosTau) (a : lp (fun _ : Fin d → ℤ ↦ ℂ) 2)
    (x : Torus d) :
    rkhsEquivLp τ a x = ⟪weightedFreqSeq τ x, a⟫_ℂ :=
  congrFun (@RKHS.coe_equiv ℂ _ (Torus d) ℂ _ _ (lp (fun _ : Fin d → ℤ ↦ ℂ) 2) _ _
    (lpRKHSInst τ) _ _ (WeightedFourierRKHS d τ) _ _ _ _
    (by rw [kernel_seqSpace_eq τ, RKHS.OfKernel.kernel_ofKernel]) a) x

private def lpNegEquiv (d : ℕ) :
    lp (fun _ : Fin d → ℤ ↦ ℂ) 2 ≃ₗᵢ[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 where
  toFun a := ⟨fun j ↦ a (-j), by
    change Memℓp (fun j : Fin d → ℤ ↦ a (-j)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (Equiv.neg (Fin d → ℤ)).summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp a.2)⟩
  map_add' _ _ := by ext j; rfl
  map_smul' _ _ := by ext j; rfl
  invFun a := ⟨fun j ↦ a (-j), by
    change Memℓp (fun j : Fin d → ℤ ↦ a (-j)) 2
    rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
    exact (Equiv.neg (Fin d → ℤ)).summable_iff.mpr
      ((memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp a.2)⟩
  left_inv a := by ext j; simp
  right_inv a := by ext j; simp
  norm_map' a := by
    refine (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _)
      (by norm_num : (2 : ℝ≥0∞).toReal ≠ 0)).mp ?_
    rw [lp.norm_rpow_eq_tsum (by norm_num), lp.norm_rpow_eq_tsum (by norm_num)]
    exact (Equiv.neg (Fin d → ℤ)).tsum_eq fun j ↦ ‖a j‖ ^ (2 : ℝ≥0∞).toReal

/-- Complete orthonormal Hilbert basis `{q̃_j | j ∈ ℤ^d}` of `WeightedFourierRKHS d τ`
(Appendix E.2, L959). -/
def rkhsHilbertBasis {d : ℕ} (τ : PosTau) :
    HilbertBasis (Fin d → ℤ) ℂ (WeightedFourierRKHS d τ) :=
  HilbertBasis.ofRepr ((rkhsEquivLp τ).symm.trans (lpNegEquiv d))

@[simp]
theorem rkhsHilbertBasis_eval {d : ℕ} (τ : PosTau) (j : Fin d → ℤ) (x : Torus d) :
    rkhsHilbertBasis τ j x = rkhsFourierMode τ.val j x := by
  classical
  rw [← (rkhsHilbertBasis τ).repr_symm_single j]
  change rkhsEquivLp τ ((lpNegEquiv d).symm (lp.single 2 j (1 : ℂ))) x = _
  rw [rkhsEquivLp_apply_eval]
  have hsingle : (lpNegEquiv d).symm (lp.single 2 j (1 : ℂ)) = lp.single 2 (-j) (1 : ℂ) := by
    ext m
    change (lp.single 2 j (1 : ℂ) : (Fin d → ℤ) → ℂ) (-m) =
      (lp.single 2 (-j) (1 : ℂ) : (Fin d → ℤ) → ℂ) m
    by_cases hm : m = -j
    · have hj : -m = j := by rw [hm, neg_neg]
      rw [lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply,
        ite_eq_left hj, ite_eq_left hm]
    · have hj : -m ≠ j := fun h ↦ hm (by rw [← h, neg_neg])
      rw [lp.single_apply, lp.single_apply, Pi.single_apply, Pi.single_apply,
        ite_eq_right hj, ite_eq_right hm]
  rw [hsingle, lp.inner_single_right]
  simp only [weightedFreqSeq_apply, RCLike.inner_apply, one_mul, rkhsFourierMode_def,
    l1FreqNorm_neg, fourierMode_neg, map_mul, Complex.conj_ofReal, conj_conj]

private def inclusionToLp {d : ℕ} (N : Finset (Fin d → ℤ)) (τ : PosTau) :
    EuclideanSpace ℂ N →L[ℂ] lp (fun _ : Fin d → ℤ ↦ ℂ) 2 := by
  classical
  exact ∑ n : N,
    (Real.exp (τ.val * (l1FreqNorm n.1 : ℝ)) : ℂ) •
      (lp.singleContinuousLinearMap ℂ (fun _ : Fin d → ℤ ↦ ℂ) 2 (-n.1)).comp
        (EuclideanSpace.proj n)

/-- Continuous linear inclusion `ι_N : EuclideanSpace ℂ N →L[ℂ] WeightedFourierRKHS d τ` sending
Fourier coefficient vectors `c` of `G = ∑_{n ∈ N} c_n q_n ∈ V_N` to their realization in `ℋ_κ`. -/
def inclusionMap {d : ℕ} (N : Finset (Fin d → ℤ)) (τ : PosTau) :
    EuclideanSpace ℂ N →L[ℂ] WeightedFourierRKHS d τ :=
  (rkhsEquivLp τ).toLinearIsometry.toContinuousLinearMap.comp (inclusionToLp N τ)

/-- Pointwise reproducing evaluation of `inclusionMap`: `(ι_N c)(x) = ∑_{n ∈ N} c_n q_n(x)`. -/
@[simp] theorem inclusionMap_apply_eval {d : ℕ} (N : Finset (Fin d → ℤ)) (τ : PosTau)
    (c : EuclideanSpace ℂ N) (x : Torus d) :
    inclusionMap N τ c x = ∑ n : N, c n * fourierMode n.1 x := by
  classical
  change rkhsEquivLp τ (inclusionToLp N τ c) x = _
  rw [rkhsEquivLp_apply_eval, inclusionToLp]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, inner_sum, inner_smul_right, lp.inner_single_right]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hproj : EuclideanSpace.proj n c = c n := rfl
  rw [hproj]
  simp only [weightedFreqSeq_apply, rkhsFourierMode_def, l1FreqNorm_neg, fourierMode_neg,
    RCLike.inner_apply, map_mul, Complex.conj_ofReal, conj_conj]
  have hexp : (Real.exp (τ.val * (l1FreqNorm n.1 : ℝ)) : ℂ) *
      (Real.exp (-τ.val * (l1FreqNorm n.1 : ℝ)) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]; simp
  calc _ = c n * ((Real.exp (τ.val * (l1FreqNorm n.1 : ℝ)) : ℂ) *
            (Real.exp (-τ.val * (l1FreqNorm n.1 : ℝ)) : ℂ)) * fourierMode n.1 x := by ring
    _ = c n * fourierMode n.1 x := by rw [hexp, mul_one]

/-- Pointwise agreement between `inclusionMap N τ (deepKoopmanCoeffs N L v)` and
`deepKoopmanEval N L v`. -/
theorem inclusionMap_deepKoopmanCoeffs_eval {d : ℕ} (N : Finset (Fin d → ℤ)) (τ : PosTau)
    (L : List (Matrix N N ℂ)) (v : L2Torus d) (x : Torus d) :
    inclusionMap N τ (deepKoopmanCoeffs N L v) x = deepKoopmanEval N L v x := by
  rw [inclusionMap_apply_eval, deepKoopmanEval_apply]

private lemma norm_inclusionMap_sq {d : ℕ} (N : Finset (Fin d → ℤ)) (τ : PosTau)
    (c : EuclideanSpace ℂ N) :
    ‖inclusionMap N τ c‖ ^ 2 =
      ∑ n : N, (Real.exp (τ.val * (l1FreqNorm n.1 : ℝ)) * ‖c n‖) ^ 2 := by
  classical
  change ‖rkhsEquivLp τ (inclusionToLp N τ c)‖ ^ 2 = _
  rw [LinearIsometryEquiv.norm_map, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
  dsimp only [inclusionToLp]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply,
    lp.singleContinuousLinearMap_apply, sum_inner, inner_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [Finset.sum_eq_single n]
  · have hproj : EuclideanSpace.proj n c = c n := rfl
    simp only [inner_smul_left, inner_smul_right, lp.inner_single_left, lp.single_apply_self,
      hproj, RCLike.inner_apply, Complex.conj_ofReal]
    rw [Complex.mul_conj']
    simp only [RCLike.re_to_complex, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  · intro m _ hmn
    have hneg_ne : -m.1 ≠ -n.1 := fun h ↦ hmn (Subtype.ext (neg_inj.mp h))
    simp only [inner_smul_left, inner_smul_right, lp.inner_single_left, lp.single_apply,
      Pi.single_eq_of_ne hneg_ne, inner_zero_right, mul_zero, map_zero]
  · simp

/-- Norm bound `‖ι_N c‖ ≤ (max_{j ∈ N} e^{τ‖j‖₁}) ‖c‖` for nonempty `N`. -/
theorem norm_inclusionMap_apply_le {d : ℕ} {N : Finset (Fin d → ℤ)} (hN : N.Nonempty)
    (τ : PosTau) (c : EuclideanSpace ℂ N) :
    ‖inclusionMap N τ c‖ ≤
      (N.sup' hN fun j ↦ Real.exp (τ.val * (l1FreqNorm j : ℝ))) * ‖c‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (exp_sup'_nonneg hN τ.val) (norm_nonneg _))).mp ?_
  rw [norm_inclusionMap_sq, mul_pow, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun n _ ↦ ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.exp_pos _).le
    (Finset.le_sup' (fun j ↦ Real.exp (τ.val * (l1FreqNorm j : ℝ))) n.2) 2) (sq_nonneg _)

/-- Exact operator norm `‖ι_N‖ = max_{j ∈ N} e^{τ‖j‖₁}` on nonempty `N`. -/
theorem norm_inclusionMap {d : ℕ} {N : Finset (Fin d → ℤ)} (hN : N.Nonempty) (τ : PosTau) :
    ‖inclusionMap N τ‖ = N.sup' hN fun j ↦ Real.exp (τ.val * (l1FreqNorm j : ℝ)) := by
  let M : ℝ := N.sup' hN fun j ↦ Real.exp (τ.val * (l1FreqNorm j : ℝ))
  have hM_nn : 0 ≤ M := exp_sup'_nonneg hN τ.val
  refine le_antisymm
    (ContinuousLinearMap.opNorm_le_bound _ hM_nn (norm_inclusionMap_apply_le hN τ)) ?_
  obtain ⟨j₀, hj₀, hsup⟩ := N.exists_mem_eq_sup' hN fun j ↦ Real.exp (τ.val * (l1FreqNorm j : ℝ))
  classical
  let e₀ : EuclideanSpace ℂ N := EuclideanSpace.single ⟨j₀, hj₀⟩ (1 : ℂ)
  have hval_sq : ‖inclusionMap N τ e₀‖ ^ 2 = M ^ 2 := by
    rw [norm_inclusionMap_sq, Finset.sum_eq_single ⟨j₀, hj₀⟩]
    · simp [e₀, M, hsup]
    · intro m _ hm; simp [e₀, hm]
    · simp
  calc M = ‖inclusionMap N τ e₀‖ := ((sq_eq_sq₀ (norm_nonneg _) hM_nn).mp hval_sq).symm
    _ ≤ ‖inclusionMap N τ‖ * ‖e₀‖ := ContinuousLinearMap.le_opNorm _ _
    _ = ‖inclusionMap N τ‖ := by simp [e₀]

/-- Direct subspace inclusion `ι_N : V_N →L[ℂ] WeightedFourierRKHS d τ` sending `g ∈ V_N` to its
realization in `ℋ_κ`, with `ι_N q_j = e^{τ ‖j‖₁} q̃_j` (Appendix E.2, L962–963). -/
def inclusionMapVN {d : ℕ} (N : Finset (Fin d → ℤ)) (τ : PosTau) :
    ↥(VN d N) →L[ℂ] WeightedFourierRKHS d τ :=
  (inclusionMap N τ).comp ((analysisMap d N).comp (VN d N).subtypeL)

@[simp]
theorem inclusionMapVN_fourierModeLp_eval {d : ℕ} (N : Finset (Fin d → ℤ)) (τ : PosTau)
    {j : Fin d → ℤ} (hj : j ∈ N) (x : Torus d) :
    inclusionMapVN N τ ⟨fourierModeLp j, fourierModeLp_mem_VN hj⟩ x =
      Real.exp (τ.val * (l1FreqNorm j : ℝ)) * rkhsFourierMode τ.val j x := by
  change inclusionMap N τ (analysisMap d N (fourierModeLp j)) x = _
  rw [inclusionMap_apply_eval, Finset.sum_eq_single ⟨j, hj⟩]
  · rw [analysisMap_apply_coord, inner_fourierModeLp, ite_eq_left rfl, one_mul,
      rkhsFourierMode_def, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add]
    simp
  · intro m _ hm
    have hjm : m.1 ≠ j := fun h ↦ hm (Subtype.ext h)
    simp [analysisMap_apply_coord, inner_fourierModeLp, hjm]
  · simp

/-- Exact operator norm `‖ι_N‖ = max_{j ∈ N} e^{τ ‖j‖₁}` on the subspace `V_N` (Appendix E.2,
L963). -/
theorem norm_inclusionMapVN {d : ℕ} {N : Finset (Fin d → ℤ)} (hN : N.Nonempty) (τ : PosTau) :
    ‖inclusionMapVN N τ‖ = N.sup' hN fun j ↦ Real.exp (τ.val * (l1FreqNorm j : ℝ)) := by
  rw [← norm_inclusionMap hN τ]
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
    calc ‖inclusionMapVN N τ v‖
        = ‖inclusionMap N τ (analysisMap d N v.1)‖ := rfl
      _ ≤ ‖inclusionMap N τ‖ * ‖analysisMap d N v.1‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖inclusionMap N τ‖ * (‖analysisMap d N‖ * ‖v.1‖) :=
          mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
      _ ≤ ‖inclusionMap N τ‖ * (1 * ‖v‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (opNorm_analysisMap_le N) (norm_nonneg v)) (norm_nonneg _)
      _ = ‖inclusionMap N τ‖ * ‖v‖ := by ring
  · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c ↦ ?_
    let v : ↥(VN d N) := ⟨synthesisMap d N c, synthesisMap_mem_VN N c⟩
    have hv_eq : inclusionMapVN N τ v = inclusionMap N τ c := by
      change inclusionMap N τ (analysisMap d N (synthesisMap d N c)) = _
      rw [analysisMap_comp_synthesisMap]
    have hv_norm : ‖v‖ = ‖c‖ := (synthesisMap d N).norm_map c
    rw [← hv_eq, ← hv_norm]
    exact ContinuousLinearMap.le_opNorm (inclusionMapVN N τ) v

end InclusionAndNorm

end Papers.arxiv_2410_02199
