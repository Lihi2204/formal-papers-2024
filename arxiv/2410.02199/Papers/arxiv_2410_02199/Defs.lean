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

public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Core Fourier Spaces, Multi-Index Toeplitz Matrices, and Deep Koopman-Layered Model

This module defines the canonical torus Fourier spaces, multi-index Toeplitz matrices, diagonal
differentiation matrices, generator family, and the deep Koopman-layered model from Hashimoto–Iwata
(`arXiv:2410.02199v1`), strictly inside `namespace Papers.«arxiv-2410.02199»`.

## Main declarations

- `Papers.«arxiv-2410.02199».Torus`, `L2Torus`, `L2ZeroTorus`, `fourierMode`, `fourierModeLp`:
  `UnitAddTorus (Fin d)` with normalized Haar probability measure, Fourier basis `q_n`, and the
  zero-mean subspace `L_0^2(𝕋^d)`.
- `Papers.«arxiv-2410.02199».VN`, `synthesisMap`, `analysisMap`, `projVN`: finite-dimensional
  Fourier subspace `V_N = span {q_n | n ∈ N}`, isometric synthesis
  `Q_N : EuclideanSpace ℂ N →ₗᵢ[ℂ] L^2`, and orthogonal analysis map
  `Q_N^* : L^2 → EuclideanSpace ℂ N`.
- `Papers.«arxiv-2410.02199».IsMultiToeplitz`, `multiToeplitz`, `diagFreqMat`, `KoopmanGenSet`,
  `zero_mem_koopmanGenSet`, `mem_koopmanGenSet_iff_nonempty_factors`, `deepKoopmanCoeffs`,
  `deepKoopmanModel`, `deepKoopmanEval`, `deepKoopmanModel_eq_exp_conjugate`,
  `deepKoopmanModel_eq_exp_conjugate_list`, `exp_conjugate_list_eq_deepKoopmanModel_iff`:
  multi-index `N`-Toeplitz matrices, diagonal differentiation matrices `D_k`, generator family
  `T(N, ℂ)`, and the deep Koopman-layered model `Q_N e^{L_1} ⋯ e^{L_J} Q_N^* v`.

## Source correspondence (`main_arXiv_neurips.tex`, `v1`)

- Section 2 (L211–217), Section 3.2 (L298–351), & Section 4 (L427–428): `fourierMode`,
  `L2ZeroTorus`, `VN`, `synthesisMap`, `analysisMap`, `projVN`, `IsMultiToeplitz`, `diagFreqMat`,
  `KoopmanGenSet`, `deepKoopmanModel`, `deepKoopmanModel_eq_exp_conjugate`,
  `deepKoopmanModel_eq_exp_conjugate_list`, and `exp_conjugate_list_eq_deepKoopmanModel_iff`
  (`eq:koopman_layered`).

## Formalization notes

On the full space `L^2(𝕋^d)`, the `0`-th term of the operator exponential `e^{Q_N M Q_N^*}` is the
ambient identity `I`, so `e^{Q_N L_1 Q_N^*} ⋯ e^{Q_N L_J Q_N^*} v` equals
`(v - Q_N Q_N^* v) + Q_N e^{L_1} ⋯ e^{L_J} Q_N^* v` (`deepKoopmanModel_eq_exp_conjugate_list`), and
coincides with `Q_N e^{L_1} ⋯ e^{L_J} Q_N^* v` if and only if `v ∈ V_N`
(`exp_conjugate_list_eq_deepKoopmanModel_iff`). See `## Formalization Notes` in
`Papers/arxiv-2410.02199/README.md`.

-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2410_02199

open scoped ComplexConjugate ENNReal BigOperators InnerProductSpace Matrix
open Complex MeasureTheory Submodule

/-! ### 1. Multi-Dimensional Torus and Fourier Function Spaces -/

section FourierSpace

/-- The `d`-dimensional additive torus `𝕋^d = UnitAddTorus (Fin d)` equipped with normalized Haar
probability measure. -/
abbrev Torus (d : ℕ) : Type := UnitAddTorus (Fin d)

/-- The normalized product Haar probability measure on `Torus d`, identical to the measure used by
`UnitAddTorus.mFourierBasis`. -/
abbrev torusMeasure (d : ℕ) : Measure (Torus d) :=
  Measure.pi fun _ : Fin d ↦ AddCircle.haarAddCircle

/-- The Hilbert space `L^2(𝕋^d; ℂ)` with respect to the normalized Haar probability measure. -/
abbrev L2Torus (d : ℕ) : Type := Lp ℂ 2 (torusMeasure d)

/-- The `n`-th continuous Fourier character `q_n : 𝕋^d → ℂ`, `q_n(x) = exp(2πi n · x)` on the
normalized torus `UnitAddTorus (Fin d)`. -/
def fourierMode {d : ℕ} (n : Fin d → ℤ) : C(Torus d, ℂ) :=
  UnitAddTorus.mFourier n

lemma fourierMode_def {d : ℕ} (n : Fin d → ℤ) : fourierMode n = UnitAddTorus.mFourier n := rfl

lemma fourierMode_apply {d : ℕ} (n : Fin d → ℤ) (x : Torus d) :
    fourierMode n x = UnitAddTorus.mFourier n x := rfl

@[simp]
lemma fourierMode_zero {d : ℕ} : fourierMode (0 : Fin d → ℤ) = 1 :=
  UnitAddTorus.mFourier_zero

@[simp]
lemma fourierMode_add {d : ℕ} (m n : Fin d → ℤ) (x : Torus d) :
    fourierMode (m + n) x = fourierMode m x * fourierMode n x :=
  UnitAddTorus.mFourier_add

@[simp]
lemma fourierMode_neg {d : ℕ} (n : Fin d → ℤ) (x : Torus d) :
    fourierMode (-n) x = conj (fourierMode n x) :=
  UnitAddTorus.mFourier_neg

lemma fourierMode_norm {d : ℕ} (n : Fin d → ℤ) : ‖fourierMode n‖ = 1 :=
  UnitAddTorus.mFourier_norm

/-- The `n`-th Fourier mode regarded as an element of `L^2(𝕋^d)`. -/
def fourierModeLp {d : ℕ} (n : Fin d → ℤ) : L2Torus d :=
  UnitAddTorus.mFourierLp 2 n

lemma fourierModeLp_def {d : ℕ} (n : Fin d → ℤ) :
    fourierModeLp n = UnitAddTorus.mFourierLp 2 n := rfl

lemma fourierModeLp_eq_mFourierBasis {d : ℕ} (n : Fin d → ℤ) :
    fourierModeLp n = UnitAddTorus.mFourierBasis n := by
  simp [fourierModeLp]

lemma orthonormal_fourierModeLp {d : ℕ} : Orthonormal ℂ (fourierModeLp (d := d)) :=
  UnitAddTorus.orthonormal_mFourier

@[simp]
lemma inner_fourierModeLp {d : ℕ} (n m : Fin d → ℤ) :
    ⟪fourierModeLp n, fourierModeLp m⟫_ℂ = if n = m then 1 else 0 :=
  orthonormal_iff_ite.mp (orthonormal_fourierModeLp (d := d)) n m

/-- The closed zero-mean subspace `L_0^2(𝕋^d) = \overline{span\{q_n \mid n \neq 0\}}`. -/
def L2ZeroTorus (d : ℕ) : Submodule ℂ (L2Torus d) :=
  (Submodule.span ℂ {f : L2Torus d |
    ∃ n : Fin d → ℤ, n ≠ 0 ∧ f = fourierModeLp n}).topologicalClosure

lemma L2ZeroTorus_def (d : ℕ) :
    L2ZeroTorus d =
      (Submodule.span ℂ {f : L2Torus d |
        ∃ n : Fin d → ℤ, n ≠ 0 ∧ f = fourierModeLp n}).topologicalClosure := rfl

lemma fourierModeLp_mem_L2ZeroTorus {d : ℕ} {n : Fin d → ℤ} (hn : n ≠ 0) :
    fourierModeLp n ∈ L2ZeroTorus d :=
  subset_closure (subset_span ⟨n, hn, rfl⟩)

lemma mem_L2ZeroTorus_iff_zero_coeff_eq_zero {d : ℕ} (v : L2Torus d) :
    v ∈ L2ZeroTorus d ↔ UnitAddTorus.mFourierBasis.repr v 0 = 0 := by
  let S : Set (L2Torus d) := {f : L2Torus d | ∃ n : Fin d → ℤ, n ≠ 0 ∧ f = fourierModeLp n}
  have hL : L2ZeroTorus d = (Submodule.span ℂ S).topologicalClosure := rfl
  rw [hL]
  constructor
  · intro hv
    let proj0 : lp (fun _ : Fin d → ℤ ↦ ℂ) 2 →L[ℂ] ℂ :=
      { toFun := fun x ↦ x 0
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl
        cont := (LipschitzWith.of_dist_le_mul (K := 1) fun x y ↦ by
          simpa [dist_eq_norm] using
            lp.norm_apply_le_norm (p := 2) (by norm_num) (x - y) 0).continuous }
    let eval0 : L2Torus d →L[ℂ] ℂ :=
      { toFun := fun f ↦ UnitAddTorus.mFourierBasis.repr f 0
        map_add' := fun f g ↦ by simp
        map_smul' := fun c f ↦ by simp
        cont := proj0.continuous.comp UnitAddTorus.mFourierBasis.repr.continuous }
    have hker : L2ZeroTorus d ≤ LinearMap.ker eval0.toLinearMap := by
      rw [hL]
      refine Submodule.topologicalClosure_minimal _ ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro f ⟨n, hn, rfl⟩
        change eval0 (fourierModeLp n) = 0
        simp only [eval0, ContinuousLinearMap.coe_mk', LinearMap.coe_mk, AddHom.coe_mk]
        rw [fourierModeLp_eq_mFourierBasis, UnitAddTorus.mFourierBasis.repr_self, lp.single_apply]
        simp [Pi.single_eq_of_ne hn.symm]
      · exact eval0.isClosed_ker
    exact hker hv
  · intro h0
    have hsum : HasSum (fun i : Fin d → ℤ ↦
        UnitAddTorus.mFourierBasis.repr v i • fourierModeLp i) v := by
      simpa only [fourierModeLp_eq_mFourierBasis] using UnitAddTorus.mFourierBasis.hasSum_repr v
    have hmem : ∀ s : Finset (Fin d → ℤ),
        (∑ i ∈ s, UnitAddTorus.mFourierBasis.repr v i • fourierModeLp i) ∈
          Submodule.span ℂ S := by
      intro s
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : i = 0
      · subst hi; simp [h0]
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
    exact mem_closure_of_tendsto hsum (Filter.Eventually.of_forall hmem)

/-- Finite-dimensional Fourier subspace `V_N = span {q_n | n ∈ N}` in `L^2(𝕋^d)`. -/
def VN (d : ℕ) (N : Finset (Fin d → ℤ)) : Submodule ℂ (L2Torus d) :=
  Submodule.span ℂ (Set.range (fun n : N ↦ fourierModeLp n.1))

lemma VN_def (d : ℕ) (N : Finset (Fin d → ℤ)) :
    VN d N = Submodule.span ℂ (Set.range (fun n : N ↦ fourierModeLp n.1)) := rfl

lemma fourierModeLp_mem_VN {d : ℕ} {N : Finset (Fin d → ℤ)} {n : Fin d → ℤ} (hn : n ∈ N) :
    fourierModeLp n ∈ VN d N :=
  Submodule.subset_span ⟨⟨n, hn⟩, rfl⟩

/-- The finite-dimensional synthesis operator `Q_N : EuclideanSpace ℂ N →ₗᵢ[ℂ] L^2(𝕋^d)`,
mapping `c ↦ ∑ n : N, c n • q_n`. -/
def synthesisMap (d : ℕ) (N : Finset (Fin d → ℤ)) :
    EuclideanSpace ℂ N →ₗᵢ[ℂ] L2Torus d where
  toLinearMap :=
    { toFun := fun c ↦ ∑ n : N, c n • fourierModeLp n.1
      map_add' := fun c c' ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun a c ↦ by
        simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply, Finset.smul_sum] }
  norm_map' := fun c ↦ by
    have hnorm : Orthonormal ℂ (fun n : N ↦ fourierModeLp n.1) :=
      orthonormal_fourierModeLp.comp _ Subtype.val_injective
    have hsq : ‖∑ n : N, c n • fourierModeLp n.1‖ ^ 2 = ∑ n : N, ‖c n‖ ^ 2 := by
      have h1 : ‖∑ n : N, c n • fourierModeLp n.1‖ ^ 2 =
          RCLike.re ⟪∑ n : N, c n • fourierModeLp n.1,
            ∑ m : N, c m • fourierModeLp m.1⟫_ℂ :=
        (inner_self_eq_norm_sq _).symm
      rw [h1, hnorm.inner_sum c c Finset.univ, map_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [RCLike.conj_mul, ← map_pow, RCLike.ofReal_re]
    change ‖∑ n : N, c n • fourierModeLp n.1‖ = ‖c‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), hsq, EuclideanSpace.norm_sq_eq]

lemma synthesisMap_apply {d : ℕ} (N : Finset (Fin d → ℤ)) (c : EuclideanSpace ℂ N) :
    synthesisMap d N c = ∑ n : N, c n • fourierModeLp n.1 := rfl

@[simp]
lemma synthesisMap_basis {d : ℕ} (N : Finset (Fin d → ℤ)) (n : N) :
    synthesisMap d N (PiLp.single 2 n (1 : ℂ)) = fourierModeLp n.1 := by
  rw [synthesisMap_apply]
  refine (Finset.sum_eq_single n ?_ (by simp)).trans (by simp)
  intro m _ hm
  simp [hm]

lemma synthesisMap_mem_VN {d : ℕ} (N : Finset (Fin d → ℤ)) (c : EuclideanSpace ℂ N) :
    synthesisMap d N c ∈ VN d N :=
  Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (fourierModeLp_mem_VN n.2)

lemma range_synthesisMap_eq_VN {d : ℕ} (N : Finset (Fin d → ℤ)) :
    LinearMap.range (synthesisMap d N).toLinearMap = VN d N := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact synthesisMap_mem_VN N c
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    exact ⟨PiLp.single 2 n (1 : ℂ), synthesisMap_basis N n⟩

/-- The analysis map `Q_N^* : L^2(𝕋^d) →L[ℂ] EuclideanSpace ℂ N` extracting the Fourier
coefficients `(⟨q_n, v⟩)_{n ∈ N}`. -/
def analysisMap (d : ℕ) (N : Finset (Fin d → ℤ)) :
    L2Torus d →L[ℂ] EuclideanSpace ℂ N :=
  ContinuousLinearMap.adjoint (synthesisMap d N).toContinuousLinearMap

lemma analysisMap_def (d : ℕ) (N : Finset (Fin d → ℤ)) :
    analysisMap d N = ContinuousLinearMap.adjoint (synthesisMap d N).toContinuousLinearMap := rfl

@[simp]
lemma analysisMap_apply_coord {d : ℕ} (N : Finset (Fin d → ℤ)) (v : L2Torus d) (n : N) :
    analysisMap d N v n = ⟪fourierModeLp n.1, v⟫_ℂ := by
  have h1 : ⟪EuclideanSpace.single n (1 : ℂ), analysisMap d N v⟫_ℂ = analysisMap d N v n := by
    simp [EuclideanSpace.inner_single_left]
  rw [← h1, analysisMap_def, ContinuousLinearMap.adjoint_inner_right,
    LinearIsometry.coe_toContinuousLinearMap]
  exact congrArg (⟪·, v⟫_ℂ) (synthesisMap_basis N n)

lemma analysisMap_comp_synthesisMap {d : ℕ} (N : Finset (Fin d → ℤ)) (c : EuclideanSpace ℂ N) :
    analysisMap d N (synthesisMap d N c) = c := by
  ext n
  rw [analysisMap_apply_coord, synthesisMap_apply, inner_sum]
  refine (Finset.sum_eq_single n ?_ (by simp)).trans ?_
  · intro m _ hm
    rw [inner_smul_right, inner_fourierModeLp]
    split_ifs with h
    · exact absurd (Subtype.ext h) hm.symm
    · rw [mul_zero]
  · rw [inner_smul_right, inner_fourierModeLp]
    simp

lemma analysisMap_fourierModeLp {d : ℕ} (N : Finset (Fin d → ℤ)) {l : Fin d → ℤ} (hl : l ∈ N) :
    analysisMap d N (fourierModeLp l) = WithLp.toLp 2 (Pi.single ⟨l, hl⟩ (1 : ℂ)) := by
  ext n
  rw [analysisMap_apply_coord, inner_fourierModeLp, PiLp.toLp_apply, Pi.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (Subtype.ext h1) h2
  · exact absurd (congrArg Subtype.val h2) h1
  · rfl

lemma synthesisMap_analysisMap_eq_on_VN {d : ℕ} (N : Finset (Fin d → ℤ)) {v : L2Torus d}
    (hv : v ∈ VN d N) : synthesisMap d N (analysisMap d N v) = v := by
  obtain ⟨c, rfl⟩ := (range_synthesisMap_eq_VN N).ge hv
  change synthesisMap d N (analysisMap d N (synthesisMap d N c)) = synthesisMap d N c
  rw [analysisMap_comp_synthesisMap]

lemma analysisMap_eq_mFourierBasis_repr {d : ℕ} (N : Finset (Fin d → ℤ)) (v : L2Torus d)
    (n : N) : analysisMap d N v n = UnitAddTorus.mFourierBasis.repr v n.1 := by
  rw [analysisMap_apply_coord, fourierModeLp_eq_mFourierBasis,
    UnitAddTorus.mFourierBasis.repr_apply_apply]

lemma synthesisMap_analysisMap_tendsto {d : ℕ} (v : L2Torus d) :
    ∀ ε > 0, ∃ N : Finset (Fin d → ℤ),
      ‖v - synthesisMap d N (analysisMap d N v)‖ < ε := by
  intro ε hε
  have hsum : HasSum (fun n : Fin d → ℤ ↦ UnitAddTorus.mFourierBasis.repr v n •
      fourierModeLp n) v := by
    simpa only [fourierModeLp_eq_mFourierBasis] using UnitAddTorus.mFourierBasis.hasSum_repr v
  rw [HasSum] at hsum
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hsum ε hε
  refine ⟨N, ?_⟩
  rw [norm_sub_rev, ← dist_eq_norm]
  have hS : (∑ n ∈ N, UnitAddTorus.mFourierBasis.repr v n • fourierModeLp n) =
      synthesisMap d N (analysisMap d N v) := by
    rw [synthesisMap_apply]
    refine Finset.sum_bij (fun n hn ↦ ⟨n, hn⟩) (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun n _ ↦ ⟨n.1, n.2, Subtype.eta n n.2⟩)
      fun n _ ↦ ?_
    rw [analysisMap_eq_mFourierBasis_repr]
  rw [← hS]
  exact hN N le_rfl

lemma synthesisMap_analysisMap_tendsto_zeroFree {d : ℕ} {v : L2Torus d}
    (hv : v ∈ L2ZeroTorus d) :
    ∀ ε > 0, ∃ N : Finset (Fin d → ℤ), (∀ n ∈ N, n ≠ 0) ∧
      ‖v - synthesisMap d N (analysisMap d N v)‖ < ε := by
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := synthesisMap_analysisMap_tendsto v ε hε
  let N := N₀.erase 0
  refine ⟨N, fun n hn ↦ Finset.ne_of_mem_erase hn, ?_⟩
  have h0 : UnitAddTorus.mFourierBasis.repr v 0 = 0 :=
    (mem_L2ZeroTorus_iff_zero_coeff_eq_zero v).mp hv
  have hrepr : ∀ (M : Finset (Fin d → ℤ)),
      synthesisMap d M (analysisMap d M v) =
        ∑ n ∈ M, UnitAddTorus.mFourierBasis.repr v n • fourierModeLp n := fun M ↦ by
    rw [synthesisMap_apply]
    refine Finset.sum_bij (fun n _ ↦ n.1) (fun n _ ↦ n.2) (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun n hn ↦ ⟨⟨n, hn⟩, Finset.mem_univ _, rfl⟩) fun n _ ↦ ?_
    rw [analysisMap_eq_mFourierBasis_repr]
  have hsub : synthesisMap d N (analysisMap d N v) = synthesisMap d N₀ (analysisMap d N₀ v) := by
    rw [hrepr N, hrepr N₀]
    dsimp only [N]
    by_cases hmem : (0 : Fin d → ℤ) ∈ N₀
    · rw [Finset.sum_erase_eq_sub hmem, h0, zero_smul, sub_zero]
    · rw [Finset.erase_eq_of_notMem hmem]
  rwa [hsub]

/-- Orthogonal projection onto `V_N` given by `Q_N Q_N^*`. -/
def projVN (d : ℕ) (N : Finset (Fin d → ℤ)) : L2Torus d →L[ℂ] L2Torus d :=
  (synthesisMap d N).toContinuousLinearMap.comp (analysisMap d N)

lemma projVN_def (d : ℕ) (N : Finset (Fin d → ℤ)) :
    projVN d N = (synthesisMap d N).toContinuousLinearMap.comp (analysisMap d N) := rfl

@[simp]
lemma projVN_apply {d : ℕ} (N : Finset (Fin d → ℤ)) (v : L2Torus d) :
    projVN d N v = synthesisMap d N (analysisMap d N v) := rfl

lemma opNorm_synthesisMap_le {d : ℕ} (N : Finset (Fin d → ℤ)) :
    ‖(synthesisMap d N).toContinuousLinearMap‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ by
    rw [LinearIsometry.coe_toContinuousLinearMap, (synthesisMap d N).norm_map, one_mul]

lemma opNorm_analysisMap_le {d : ℕ} (N : Finset (Fin d → ℤ)) :
    ‖analysisMap d N‖ ≤ 1 := by
  rw [analysisMap_def, ContinuousLinearMap.adjoint.norm_map]
  exact opNorm_synthesisMap_le N

end FourierSpace

/-! ### 2. Multi-Index Toeplitz Matrices, Frequency Diagonals, and Deep Koopman-Layered Model -/

section MultiToeplitzAndModel

/-- A matrix `A : Matrix N N ℂ` indexed by a finite subset `N ⊂ ℤ^d` is **multi-index Toeplitz**
if its `(n, l)`-entry depends only on `n - l`. -/
def IsMultiToeplitz {d : ℕ} {N : Finset (Fin d → ℤ)} (A : Matrix N N ℂ) : Prop :=
  ∀ n₁ l₁ n₂ l₂ : N, n₁.1 - l₁.1 = n₂.1 - l₂.1 → A n₁ l₁ = A n₂ l₂

lemma isMultiToeplitz_def {d : ℕ} {N : Finset (Fin d → ℤ)} (A : Matrix N N ℂ) :
    IsMultiToeplitz A ↔ ∀ n₁ l₁ n₂ l₂ : N, n₁.1 - l₁.1 = n₂.1 - l₂.1 → A n₁ l₁ = A n₂ l₂ :=
  Iff.rfl

/-- Construct an `N × N` multi-index Toeplitz matrix from its symbol `c : (Fin d → ℤ) → ℂ`. -/
def multiToeplitz {d : ℕ} (N : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) : Matrix N N ℂ :=
  Matrix.of fun n l ↦ c (n.1 - l.1)

lemma multiToeplitz_def {d : ℕ} (N : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    multiToeplitz N c = Matrix.of fun n l ↦ c (n.1 - l.1) := rfl

@[simp]
lemma multiToeplitz_apply {d : ℕ} (N : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) (n l : N) :
    multiToeplitz N c n l = c (n.1 - l.1) := rfl

lemma isMultiToeplitz_multiToeplitz {d : ℕ} (N : Finset (Fin d → ℤ)) (c : (Fin d → ℤ) → ℂ) :
    IsMultiToeplitz (multiToeplitz N c) := by
  intro n₁ l₁ n₂ l₂ h
  simp [h]

lemma isMultiToeplitz_one {d : ℕ} {N : Finset (Fin d → ℤ)} :
    IsMultiToeplitz (1 : Matrix N N ℂ) := by
  intro n₁ l₁ n₂ l₂ h
  by_cases h₁ : n₁ = l₁
  · subst h₁
    have h₂ : n₂ = l₂ := Subtype.ext (eq_of_sub_eq_zero (by simpa using h.symm))
    subst h₂
    simp
  · have h₂ : n₂ ≠ l₂ := fun heq ↦ h₁ (Subtype.ext (eq_of_sub_eq_zero (by
      rw [heq, sub_self] at h
      exact h)))
    simp [Matrix.one_apply_ne h₁, Matrix.one_apply_ne h₂]

lemma isMultiToeplitz_zero {d : ℕ} {N : Finset (Fin d → ℤ)} :
    IsMultiToeplitz (0 : Matrix N N ℂ) :=
  fun _ _ _ _ _ ↦ rfl

lemma IsMultiToeplitz.add {d : ℕ} {N : Finset (Fin d → ℤ)} {A B : Matrix N N ℂ}
    (hA : IsMultiToeplitz A) (hB : IsMultiToeplitz B) : IsMultiToeplitz (A + B) :=
  fun n₁ l₁ n₂ l₂ h ↦ congrArg₂ (· + ·) (hA n₁ l₁ n₂ l₂ h) (hB n₁ l₁ n₂ l₂ h)

lemma IsMultiToeplitz.smul {d : ℕ} {N : Finset (Fin d → ℤ)} (c : ℂ) {A : Matrix N N ℂ}
    (hA : IsMultiToeplitz A) : IsMultiToeplitz (c • A) :=
  fun n₁ l₁ n₂ l₂ h ↦ congrArg (c • ·) (hA n₁ l₁ n₂ l₂ h)

/-- Bridge between 1D multi-index Toeplitz matrices on `N ⊂ ℤ^1` with consecutive indices
and `Matrix.IsToeplitz` in `PaperLib.Analysis.Toeplitz.Basic`. -/
lemma isToeplitz_reindex_iff_isMultiToeplitz {m : ℕ}
    (N : Finset (Fin 1 → ℤ)) (e : N ≃ Fin m)
    (he : ∀ a b : N, a.1 0 - b.1 0 = (e a : ℤ) - e b)
    (A : Matrix N N ℂ) :
    IsMultiToeplitz A ↔ Matrix.IsToeplitz (Matrix.reindex e e A) := by
  rw [isMultiToeplitz_def, Matrix.isToeplitz_iff]
  constructor
  · intro hA i j i' j' hij
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
    refine hA (e.symm i) (e.symm j) (e.symm i') (e.symm j') ?_
    ext k
    fin_cases k
    have h1 := he (e.symm i) (e.symm j)
    have h2 := he (e.symm i') (e.symm j')
    simp only [Equiv.apply_symm_apply] at h1 h2
    exact (h1.trans hij).trans h2.symm
  · intro hA n₁ l₁ n₂ l₂ h
    have h' : ((e n₁ : ℤ) - e l₁) = (e n₂ : ℤ) - e l₂ := by
      rw [← he n₁ l₁, ← he n₂ l₂]
      exact congrArg (· 0) h
    have heq := hA (e n₁) (e l₁) (e n₂) (e l₂) h'
    simpa only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply] using heq

/-- Diagonal differentiation matrix `(D_k)_{l, l} = i * l_k` indexed by `N ⊂ ℤ^d`. -/
def diagFreqMat (d : ℕ) (N : Finset (Fin d → ℤ)) (k : Fin d) : Matrix N N ℂ :=
  Matrix.diagonal fun l : N ↦ Complex.I * (l.1 k : ℂ)

lemma diagFreqMat_def (d : ℕ) (N : Finset (Fin d → ℤ)) (k : Fin d) :
    diagFreqMat d N k = Matrix.diagonal fun l : N ↦ Complex.I * (l.1 k : ℂ) := rfl

@[simp]
lemma diagFreqMat_apply_eq {d : ℕ} (N : Finset (Fin d → ℤ)) (k : Fin d) (l : N) :
    diagFreqMat d N k l l = Complex.I * (l.1 k : ℂ) := by
  simp [diagFreqMat_def]

@[simp]
lemma diagFreqMat_apply_ne {d : ℕ} (N : Finset (Fin d → ℤ)) (k : Fin d) {n l : N} (h : n ≠ l) :
    diagFreqMat d N k n l = 0 := by
  simp [diagFreqMat_def, Matrix.diagonal_apply_ne _ h]

/-- Generator approximation family `T(N, ℂ)` consisting of finite sums
`∑_{k=1}^d A_1^k ⋯ A_{R_k}^k D_k` where every `A_r^k` is multi-index Toeplitz. -/
def KoopmanGenSet (d : ℕ) (N : Finset (Fin d → ℤ)) : Set (Matrix N N ℂ) :=
  {L : Matrix N N ℂ | ∃ (A : Fin d → List (Matrix N N ℂ)),
    (∀ k, ∀ M ∈ A k, IsMultiToeplitz M) ∧
    L = ∑ k : Fin d, (A k).prod * diagFreqMat d N k}

lemma koopmanGenSet_def (d : ℕ) (N : Finset (Fin d → ℤ)) :
    KoopmanGenSet d N =
      {L : Matrix N N ℂ | ∃ (A : Fin d → List (Matrix N N ℂ)),
        (∀ k, ∀ M ∈ A k, IsMultiToeplitz M) ∧
        L = ∑ k : Fin d, (A k).prod * diagFreqMat d N k} := rfl

/-- The zero matrix always belongs to `KoopmanGenSet d N`. -/
@[simp]
lemma zero_mem_koopmanGenSet {d : ℕ} (N : Finset (Fin d → ℤ)) :
    (0 : Matrix N N ℂ) ∈ KoopmanGenSet d N :=
  ⟨fun _ ↦ [0], fun _ _ hM ↦ List.mem_singleton.mp hM ▸ isMultiToeplitz_zero, by simp⟩

/-- Equivalence between unrestricted factor lists (`R_k ≥ 0`) and nonempty factor lists
(`R_k ≥ 1`) in `KoopmanGenSet d N`, since `[]` has the same product `1` as `[1]`. -/
lemma mem_koopmanGenSet_iff_nonempty_factors {d : ℕ} (N : Finset (Fin d → ℤ))
    (L : Matrix N N ℂ) :
    L ∈ KoopmanGenSet d N ↔
      ∃ A : Fin d → List (Matrix N N ℂ),
        (∀ k, A k ≠ []) ∧
        (∀ k, ∀ M ∈ A k, IsMultiToeplitz M) ∧
        L = ∑ k : Fin d, (A k).prod * diagFreqMat d N k := by
  rw [koopmanGenSet_def]
  constructor
  · rintro ⟨A, hA, rfl⟩
    refine ⟨fun k ↦ if A k = [] then [1] else A k,
      fun k ↦ by dsimp only; split_ifs with hk <;> simp [hk],
      fun k M hM ↦ ?_, Finset.sum_congr rfl fun k _ ↦ ?_⟩
    · dsimp only at hM
      split_ifs at hM with hk
      · exact List.mem_singleton.mp hM ▸ isMultiToeplitz_one
      · exact hA k M hM
    · dsimp only
      split_ifs with hk <;> simp [hk]
  · rintro ⟨A, _, hA, hL⟩
    exact ⟨A, hA, hL⟩

/-- The coefficient vector of the deep Koopman-layered model in `EuclideanSpace ℂ N`:
`(exp L_1 * ⋯ * exp L_J) *ᵥ (Q_N^* v)`. -/
def deepKoopmanCoeffs {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) : EuclideanSpace ℂ N :=
  WithLp.toLp 2 ((L.map NormedSpace.exp).prod *ᵥ (analysisMap d N v).ofLp)

lemma deepKoopmanCoeffs_def {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) :
    deepKoopmanCoeffs N L v =
      WithLp.toLp 2 ((L.map NormedSpace.exp).prod *ᵥ (analysisMap d N v).ofLp) := rfl

@[simp]
lemma deepKoopmanCoeffs_nil {d : ℕ} (N : Finset (Fin d → ℤ)) (v : L2Torus d) :
    deepKoopmanCoeffs N [] v = analysisMap d N v := by
  ext n
  simp [deepKoopmanCoeffs]

@[simp]
lemma deepKoopmanCoeffs_cons {d : ℕ} (N : Finset (Fin d → ℤ)) (M : Matrix N N ℂ)
    (L : List (Matrix N N ℂ)) (v : L2Torus d) :
    deepKoopmanCoeffs N (M :: L) v =
      WithLp.toLp 2 (NormedSpace.exp M *ᵥ (deepKoopmanCoeffs N L v).ofLp) := by
  ext n
  simp [deepKoopmanCoeffs, Matrix.mulVec_mulVec]

lemma deepKoopmanCoeffs_append {d : ℕ} (N : Finset (Fin d → ℤ)) (L₁ L₂ : List (Matrix N N ℂ))
    (v : L2Torus d) :
    deepKoopmanCoeffs N (L₁ ++ L₂) v =
      WithLp.toLp 2 ((L₁.map NormedSpace.exp).prod *ᵥ
        (deepKoopmanCoeffs N L₂ v).ofLp) := by
  ext n
  simp [deepKoopmanCoeffs, Matrix.mulVec_mulVec]

/-- Deep Koopman-layered model `G = Q_N e^{L_1} ⋯ e^{L_J} Q_N^* v` as an element of
`L^2(𝕋^d)`. -/
def deepKoopmanModel {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) : L2Torus d :=
  synthesisMap d N (deepKoopmanCoeffs N L v)

lemma deepKoopmanModel_def {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) :
    deepKoopmanModel N L v = synthesisMap d N (deepKoopmanCoeffs N L v) := rfl

lemma deepKoopmanModel_mem_VN {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) : deepKoopmanModel N L v ∈ VN d N :=
  synthesisMap_mem_VN N _

lemma deepKoopmanModel_append {d : ℕ} (N : Finset (Fin d → ℤ)) (L₁ L₂ : List (Matrix N N ℂ))
    (v : L2Torus d) :
    deepKoopmanModel N (L₁ ++ L₂) v =
      deepKoopmanModel N L₁ (deepKoopmanModel N L₂ v) := by
  rw [deepKoopmanModel_def, deepKoopmanModel_def, deepKoopmanModel_def,
    deepKoopmanCoeffs_append]
  congr 1
  change WithLp.toLp 2 ((L₁.map NormedSpace.exp).prod *ᵥ (deepKoopmanCoeffs N L₂ v).ofLp) =
    WithLp.toLp 2 ((L₁.map NormedSpace.exp).prod *ᵥ
      (analysisMap d N (synthesisMap d N (deepKoopmanCoeffs N L₂ v))).ofLp)
  rw [analysisMap_comp_synthesisMap]

/-- Pointwise evaluation of the deep Koopman-layered model `∑_{n ∈ N} c_n q_n(x)` as a
continuous function on `𝕋^d`. -/
def deepKoopmanEval {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) : C(Torus d, ℂ) :=
  ∑ n : N, deepKoopmanCoeffs N L v n • fourierMode n.1

lemma deepKoopmanEval_apply {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) (x : Torus d) :
    deepKoopmanEval N L v x = ∑ n : N, deepKoopmanCoeffs N L v n * fourierMode n.1 x := by
  simp [deepKoopmanEval]

lemma deepKoopmanEval_toLp_eq {d : ℕ} (N : Finset (Fin d → ℤ)) (L : List (Matrix N N ℂ))
    (v : L2Torus d) :
    ContinuousMap.toLp 2 (torusMeasure d) ℂ (deepKoopmanEval N L v) =
      deepKoopmanModel N L v := by
  rw [deepKoopmanModel_def, synthesisMap_apply, deepKoopmanEval]
  simp only [map_sum, map_smul]
  rfl

section MatrixL2OpHelpers
open scoped Matrix.Norms.L2Operator

private lemma deepKoopman_conjugate_eq {d : ℕ} (N : Finset (Fin d → ℤ))
    (M : Matrix N N ℂ) (v : L2Torus d) :
    let Q := (synthesisMap d N).toContinuousLinearMap
    let Qstar := analysisMap d N
    let S : L2Torus d →L[ℂ] L2Torus d :=
      Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M).comp Qstar)
    NormedSpace.exp S v = v - projVN d N v + deepKoopmanModel N [M] v := by
  intro Q Qstar S
  let φ : Matrix N N ℂ →L[ℂ] (L2Torus d →L[ℂ] L2Torus d) :=
    { toFun := fun A ↦ Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A).comp Qstar)
      map_add' := fun A B ↦ by
        ext x
        simp [map_add]
      map_smul' := fun c A ↦ by
        ext x
        simp [map_smul]
      cont := by
        refine (LipschitzWith.of_dist_le_mul (K := 1) fun A B ↦ ?_).continuous
        have hdiff : Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A).comp Qstar) -
            Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) B).comp Qstar) =
            Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A - B)).comp Qstar) := by
          ext x
          simp [map_sub]
        rw [dist_eq_norm, dist_eq_norm, hdiff, NNReal.coe_one, one_mul]
        calc ‖Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A - B)).comp Qstar)‖
            ≤ ‖Q‖ * ‖(Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A - B)).comp Qstar‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ 1 * (‖Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A - B)‖ * ‖Qstar‖) :=
              mul_le_mul (opNorm_synthesisMap_le N)
                (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _) zero_le_one
          _ ≤ 1 * (‖A - B‖ * 1) := by
              rw [Matrix.l2_opNorm_toEuclideanCLM]
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left (opNorm_analysisMap_le N) (norm_nonneg _)) zero_le_one
          _ = ‖A - B‖ := by ring }
  have hQstarQ : Qstar.comp Q = ContinuousLinearMap.id ℂ (EuclideanSpace ℂ N) := by
    ext c i
    simp [Q, Qstar, analysisMap_comp_synthesisMap]
  have hpow_succ : ∀ (A : Matrix N N ℂ) (k : ℕ),
      (φ A) ^ (k + 1) = φ (A ^ (k + 1)) := by
    intro A k
    induction k with
    | zero => simp [φ]
    | succ k ih =>
      rw [pow_succ, ih]
      change (Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A ^ (k + 1))).comp Qstar)).comp
        (Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A).comp Qstar)) =
        Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A ^ (k + 1) * A)).comp Qstar)
      calc (Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A ^ (k + 1))).comp Qstar)).comp
            (Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A).comp Qstar))
          = Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A ^ (k + 1))).comp
              ((Qstar.comp Q).comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A).comp Qstar))) := by
            simp only [ContinuousLinearMap.comp_assoc]
        _ = Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A ^ (k + 1))).comp
              ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) A).comp Qstar)) := by
            rw [hQstarQ, ContinuousLinearMap.id_comp]
        _ = Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (A ^ (k + 1) * A)).comp Qstar) := by
            congr 1
            ext c
            simp [map_mul]
  have hsumS : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ • (S ^ k))) (NormedSpace.exp S) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) S
    simpa only [NormedSpace.expSeries_apply_eq, inv_natCast_smul_eq] using h
  have hsumM : HasSum (fun k : ℕ ↦ ((Nat.factorial k : ℂ)⁻¹ • (M ^ k))) (NormedSpace.exp M) := by
    have h := NormedSpace.expSeries_hasSum_exp (𝕂 := ℂ) M
    simpa only [NormedSpace.expSeries_apply_eq, inv_natCast_smul_eq] using h
  have hsum_phi :
      HasSum (fun k : ℕ ↦ φ ((Nat.factorial k : ℂ)⁻¹ • (M ^ k))) (φ (NormedSpace.exp M)) :=
    hsumM.map φ φ.continuous
  have heq_sum : NormedSpace.exp S =
      ContinuousLinearMap.id ℂ (L2Torus d) - φ 1 + φ (NormedSpace.exp M) := by
    let termS (k : ℕ) : L2Torus d →L[ℂ] L2Torus d := (Nat.factorial k : ℂ)⁻¹ • (S ^ k)
    let termP (k : ℕ) : L2Torus d →L[ℂ] L2Torus d := φ ((Nat.factorial k : ℂ)⁻¹ • (M ^ k))
    have htail : ∀ k : ℕ, 1 ≤ k → termS k = termP k := by
      intro k hk
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      simp only [termS, termP, map_smul]
      change (Nat.factorial (m + 1) : ℂ)⁻¹ • (φ M) ^ (m + 1) =
        (Nat.factorial (m + 1) : ℂ)⁻¹ • φ (M ^ (m + 1))
      rw [hpow_succ]
    have hdiff : HasSum (fun k : ℕ ↦ termS k - termP k)
        (ContinuousLinearMap.id ℂ (L2Torus d) - φ 1) := by
      have h0 : termS 0 - termP 0 = ContinuousLinearMap.id ℂ (L2Torus d) - φ 1 := by
        simp [termS, termP, ContinuousLinearMap.one_def]
      rw [← h0]
      refine hasSum_single 0 fun k hk ↦ ?_
      rw [htail k (Nat.one_le_iff_ne_zero.mpr hk), sub_self]
    have h1 := (hsumS.sub hsum_phi).unique hdiff
    exact sub_eq_iff_eq_add.mp h1
  rw [heq_sum]
  have hproj : (φ 1) v = projVN d N v := by
    change Q (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (1 : Matrix N N ℂ) (Qstar v)) = Q (Qstar v)
    simp
  have hdeep : (φ (NormedSpace.exp M)) v = deepKoopmanModel N [M] v := by
    change Q (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) (NormedSpace.exp M) (Qstar v)) =
      Q (deepKoopmanCoeffs N [M] v)
    congr 1
    ext n
    simp [deepKoopmanCoeffs, Qstar]
  simp [add_apply, sub_apply, hproj, hdeep]

end MatrixL2OpHelpers

/-- Conjugation identity `e^{Q_N M Q_N^*} v = v - Q_N Q_N^* v + Q_N e^M Q_N^* v` linking the
ambient lifted exponential in `L^2(𝕋^d)` to the finite-dimensional matrix exponential in the deep
Koopman-layered model. -/
lemma deepKoopmanModel_eq_exp_conjugate {d : ℕ} (N : Finset (Fin d → ℤ))
    (M : Matrix N N ℂ) (v : L2Torus d) :
    let Q := (synthesisMap d N).toContinuousLinearMap
    let Qstar := analysisMap d N
    let S : L2Torus d →L[ℂ] L2Torus d :=
      Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M).comp Qstar)
    NormedSpace.exp S v = v - projVN d N v + deepKoopmanModel N [M] v :=
  deepKoopman_conjugate_eq N M v

/-- Multi-layer conjugation identity (`eq:koopman_layered`): on `L^2(𝕋^d)`, the product of lifted
operator exponentials `e^{Q_N L_1 Q_N^*} ⋯ e^{Q_N L_J Q_N^*} v` equals
`(v - Q_N Q_N^* v) + Q_N e^{L_1} ⋯ e^{L_J} Q_N^* v`. -/
theorem deepKoopmanModel_eq_exp_conjugate_list {d : ℕ} (N : Finset (Fin d → ℤ))
    (L : List (Matrix N N ℂ)) (v : L2Torus d) :
    let Q := (synthesisMap d N).toContinuousLinearMap
    let Qstar := analysisMap d N
    let liftExp : Matrix N N ℂ → L2Torus d →L[ℂ] L2Torus d := fun M ↦
      NormedSpace.exp (Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M).comp Qstar))
    (L.map liftExp).prod v = v - projVN d N v + deepKoopmanModel N L v := by
  intro Q Qstar liftExp
  induction L with
  | nil =>
    simp [deepKoopmanModel_def, ContinuousLinearMap.one_def]
  | cons M Ms ih =>
    simp only [List.map_cons, List.prod_cons]
    change liftExp M ((Ms.map liftExp).prod v) = _
    rw [ih]
    let w := v - projVN d N v + deepKoopmanModel N Ms v
    have hstep : liftExp M w = w - projVN d N w + deepKoopmanModel N [M] w :=
      deepKoopmanModel_eq_exp_conjugate N M w
    have hproj_orth : projVN d N (v - projVN d N v) = 0 := by
      rw [map_sub, projVN_apply N (projVN d N v), projVN_apply N v,
        synthesisMap_analysisMap_eq_on_VN N (synthesisMap_mem_VN N _), sub_self]
    have hproj_model : projVN d N (deepKoopmanModel N Ms v) = deepKoopmanModel N Ms v :=
      synthesisMap_analysisMap_eq_on_VN N (deepKoopmanModel_mem_VN N Ms v)
    have hproj_w : projVN d N w = deepKoopmanModel N Ms v := by
      dsimp only [w]
      rw [map_add, hproj_orth, zero_add, hproj_model]
    have hana_orth : analysisMap d N (v - projVN d N v) = 0 := by
      rw [map_sub, projVN_apply, analysisMap_comp_synthesisMap, sub_self]
    have hana_w : analysisMap d N w = analysisMap d N (deepKoopmanModel N Ms v) := by
      dsimp only [w]
      rw [map_add, hana_orth, zero_add]
    have hmodel_w : deepKoopmanModel N [M] w = deepKoopmanModel N (M :: Ms) v := by
      have h1 : deepKoopmanModel N [M] w = deepKoopmanModel N [M] (deepKoopmanModel N Ms v) := by
        simp only [deepKoopmanModel_def, deepKoopmanCoeffs_def, hana_w]
      rw [h1, ← deepKoopmanModel_append]
      rfl
    change liftExp M w = v - projVN d N v + deepKoopmanModel N (M :: Ms) v
    rw [hstep, hproj_w, hmodel_w]
    dsimp only [w]
    abel

/-- Exact characterization of when the ambient operator-exponential product
`e^{Q_N L_1 Q_N^*} ⋯ e^{Q_N L_J Q_N^*} v` coincides with `deepKoopmanModel N L v`: equality holds
if and only if `v ∈ V_N` (so the orthogonal complement `v - Q_N Q_N^* v` vanishes). -/
theorem exp_conjugate_list_eq_deepKoopmanModel_iff {d : ℕ} (N : Finset (Fin d → ℤ))
    (L : List (Matrix N N ℂ)) (v : L2Torus d) :
    let Q := (synthesisMap d N).toContinuousLinearMap
    let Qstar := analysisMap d N
    let liftExp : Matrix N N ℂ → L2Torus d →L[ℂ] L2Torus d := fun M ↦
      NormedSpace.exp (Q.comp ((Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ) M).comp Qstar))
    (L.map liftExp).prod v = deepKoopmanModel N L v ↔ v ∈ VN d N := by
  intro Q Qstar liftExp
  rw [deepKoopmanModel_eq_exp_conjugate_list N L v]
  constructor
  · intro h
    have hsub : v - projVN d N v = 0 := by
      simpa using congrArg (· - deepKoopmanModel N L v) h
    rw [sub_eq_zero.mp hsub]
    exact synthesisMap_mem_VN N _
  · intro hv
    rw [projVN_apply, synthesisMap_analysisMap_eq_on_VN N hv, sub_self, zero_add]

end MultiToeplitzAndModel

end Papers.arxiv_2410_02199
