module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita Karagodin, Yury Polyanskiy, Philippe
   Rigollet, "Clustering in Causal Attention Masking", arXiv:2411.04990 (v1),
   https://arxiv.org/abs/2411.04990. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_04990.SingleTokenLinear

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Lp.Matrix
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Eigenspace.Charpoly
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Normed.Operator.Exponential

/-!
# Shared-Constant Counterexample for Single-Token Spectral Convergence

Explicit `3 × 3` Jordan-block value matrix `lemma1CounterexampleMatrix = diag(J₂(0), -1/100)`
witnessing that no single shared constant `c > 0` can simultaneously satisfy the exponential rate
`C e^{-ct}` to `L' ∩ S^{d-1}` and the inverse-linear rate `c t⁻¹` to `L ∩ S^{d-1}` for generic
initial conditions on `S²`.

## Main declarations

- `Papers.«arxiv-2411.04990».lemma1CounterexampleMatrix`,
  `Papers.«arxiv-2411.04990».lemma1CounterexampleMatrix_def`: explicit `3 × 3` Jordan-block
  counterexample matrix.
- `Papers.«arxiv-2411.04990».lemma1_shared_constant_counterexample`: full-measure proof that no
  common constant `c > 0` works simultaneously for both convergence rates.

## Source correspondence

Corresponds to `main_arxiv.tex` (`arXiv:2411.04990v1`),
Section 3 (`Lemma \ref{lemma1}` shared-constant discrepancy).
-/

public section

namespace Papers.arxiv_2411_04990

open Filter MeasureTheory Metric Real Set Topology TauCeti
open scoped BigOperators InnerProductSpace Matrix TensorProduct

section Counterexample

/-- Explicit `3 × 3` Jordan-block value matrix `diag(J₂(0), -1/100)` witnessing that a single
shared constant `c` in `C e^{-ct}` and `c t⁻¹` cannot hold. -/
noncomputable def lemma1CounterexampleMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, -(1 / 100 : ℝ)]]

/-- Definitional unfolding of `lemma1CounterexampleMatrix`. -/
theorem lemma1CounterexampleMatrix_def :
    lemma1CounterexampleMatrix =
      Matrix.of ![![0, 1, 0], ![0, 0, 0], ![0, 0, -(1 / 100 : ℝ)]] := by
  rfl

private lemma counterexample_charpoly :
    lemma1CounterexampleMatrix.charpoly =
      Polynomial.X ^ 2 * (Polynomial.X + Polynomial.C (1 / 100 : ℝ)) := by
  have h00 : lemma1CounterexampleMatrix 0 0 = 0 := rfl
  have h01 : lemma1CounterexampleMatrix 0 1 = 1 := rfl
  have h02 : lemma1CounterexampleMatrix 0 2 = 0 := rfl
  have h10 : lemma1CounterexampleMatrix 1 0 = 0 := rfl
  have h11 : lemma1CounterexampleMatrix 1 1 = 0 := rfl
  have h12 : lemma1CounterexampleMatrix 1 2 = 0 := rfl
  have h20 : lemma1CounterexampleMatrix 2 0 = 0 := rfl
  have h21 : lemma1CounterexampleMatrix 2 1 = 0 := rfl
  have h22 : lemma1CounterexampleMatrix 2 2 = -(1 / 100 : ℝ) := by
    simp [lemma1CounterexampleMatrix]
  rw [Matrix.charpoly, Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.isValue,
    h00, h01, h02, h10, h11, h12, h20, h21, h22]
  simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, map_zero, map_one, map_neg, sub_zero,
    zero_sub, sub_neg_eq_add]
  ring

private lemma counterexample_complexEigenvalues :
    complexEigenvalues lemma1CounterexampleMatrix = {0, -(1 / 100 : ℂ)} := by
  have hmap : lemma1CounterexampleMatrix.charpoly.map (algebraMap ℝ ℂ) =
      Polynomial.X ^ 2 * (Polynomial.X - Polynomial.C (-(1 / 100 : ℂ))) := by
    rw [counterexample_charpoly]
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_add,
      Polynomial.map_C, Complex.coe_algebraMap]
    ext k
    simp
  ext z
  rw [mem_complexEigenvalues_iff, Polynomial.IsRoot.def, hmap, Polynomial.eval_mul,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero]
  simp [Finset.mem_insert, Finset.mem_singleton]

private lemma counterexample_topEigenRealPart :
    topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix = 0 := by
  rw [topEigenRealPart_def]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun z hz ↦ ?_
    rw [counterexample_complexEigenvalues, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl <;> norm_num
  · have h0 : (0 : ℂ) ∈ complexEigenvalues lemma1CounterexampleMatrix := by
      rw [counterexample_complexEigenvalues]; simp
    exact Complex.zero_re ▸ Finset.le_sup' Complex.re h0

private lemma counterexample_apply (v : EuclideanSpace ℝ (Fin 3)) :
    matrixToCLM lemma1CounterexampleMatrix v =
      !₂[v 1, 0, -(1 / 100 : ℝ) * v 2] := by
  ext i
  fin_cases i <;>
    simp [matrixToCLM_apply, Matrix.toLpLin_apply, lemma1CounterexampleMatrix,
      dotProduct, Fin.sum_univ_three]

private lemma counterexample_exp_apply (v : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    NormedSpace.exp (t • matrixToCLM lemma1CounterexampleMatrix) v =
      !₂[v 0 + t * v 1, v 1, Real.exp (-(1 / 100 : ℝ) * t) * v 2] := by
  let A := matrixToCLM lemma1CounterexampleMatrix
  let f : ℝ → EuclideanSpace ℝ (Fin 3) :=
    fun s ↦ !₂[v 0 + s * v 1, v 1, Real.exp (-(1 / 100 : ℝ) * s) * v 2]
  have hf_deriv : ∀ s : ℝ, HasDerivAt f (A (f s)) s := by
    intro s
    have h0 : HasDerivAt (fun r : ℝ ↦ v 0 + r * v 1) (v 1) s := by
      simpa using ((hasDerivAt_id s).mul_const (v 1)).const_add (v 0)
    have h1 : HasDerivAt (fun _ : ℝ ↦ v 1) 0 s := hasDerivAt_const s (v 1)
    have h2 : HasDerivAt (fun r : ℝ ↦ Real.exp (-(1 / 100 : ℝ) * r) * v 2)
        (-(1 / 100 : ℝ) * (Real.exp (-(1 / 100 : ℝ) * s) * v 2)) s := by
      have hexp := ((hasDerivAt_id s).const_mul (-(1 / 100 : ℝ))).exp.mul_const (v 2)
      refine hexp.congr_deriv ?_
      simp [mul_comm, mul_assoc]
    have hpi : HasDerivAt (fun r : ℝ ↦ (EuclideanSpace.equiv (Fin 3) ℝ) (f r))
        (fun i : Fin 3 ↦ match i with
          | 0 => v 1
          | 1 => 0
          | 2 => -(1 / 100 : ℝ) * (Real.exp (-(1 / 100 : ℝ) * s) * v 2)) s := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa [f] using h0
      · simpa [f] using h1
      · simpa [f] using h2
    have hderiv_f :=
      (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt s hpi
    have hf_eq' : ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap ∘
        fun r : ℝ ↦ (EuclideanSpace.equiv (Fin 3) ℝ) (f r)) = f := by
      ext r i
      simp
    rw [hf_eq'] at hderiv_f
    refine hderiv_f.congr_deriv ?_
    ext i
    change _ = A (f s) i
    rw [show A (f s) = !₂[(f s) 1, 0, -(1 / 100 : ℝ) * (f s) 2] from counterexample_apply (f s)]
    fin_cases i <;> simp [f]
  have hlip : LipschitzWith ‖A‖₊ A := A.lipschitzWith
  have hexp_deriv : ∀ s : ℝ,
      HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • A) v) (A (NormedSpace.exp (s • A) v)) s :=
    fun s ↦ by
      simpa [mul_apply_eq_comp] using
        (hasDerivAt_exp_smul_const' (𝕂 := ℝ) A s).clm_apply (hasDerivAt_const s v)
  have hf_eq := TauCeti.eq_flowOfLipschitz hlip hf_deriv t
  have he_eq := TauCeti.eq_flowOfLipschitz hlip hexp_deriv t
  have h0 : f 0 = NormedSpace.exp ((0 : ℝ) • A) v := by
    ext i
    fin_cases i <;> simp [f]
  change NormedSpace.exp (t • A) v = f t
  rw [he_eq, ← h0, ← hf_eq]

private lemma counterexample_mem_topRealPartSubspace_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ topRealPartSubspace (by decide : 0 < 3) lemma1CounterexampleMatrix ↔ v 2 = 0 := by
  let A := matrixToCLM lemma1CounterexampleMatrix
  let T : Module.End ℂ (Complexification (EuclideanSpace ℝ (Fin 3))) := A.complexify.toLinearMap
  have hcoord : ∀ (n : ℕ) (z : Complexification (EuclideanSpace ℝ (Fin 3))),
      ((T ^ n) z).re 2 = (-(1 / 100 : ℝ)) ^ n * z.re 2 ∧
        ((T ^ n) z).im 2 = (-(1 / 100 : ℝ)) ^ n * z.im 2 := by
    intro n z
    induction n with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', mul_apply_eq_comp]
      change (A.complexify ((T ^ k) z)).re 2 = _ ∧ (A.complexify ((T ^ k) z)).im 2 = _
      rw [ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
        show A ((T ^ k) z).re = !₂[((T ^ k) z).re 1, 0, -(1 / 100 : ℝ) * ((T ^ k) z).re 2] from
          counterexample_apply _,
        show A ((T ^ k) z).im = !₂[((T ^ k) z).im 1, 0, -(1 / 100 : ℝ) * ((T ^ k) z).im 2] from
          counterexample_apply _]
      simp [ih.1, ih.2]
      constructor <;> ring
  have hgen0 : ∀ z : Complexification (EuclideanSpace ℝ (Fin 3)),
      z ∈ T.genEigenspace 0 ⊤ ↔ z.re 2 = 0 ∧ z.im 2 = 0 := by
    intro z
    rw [Module.End.mem_genEigenspace_top]
    constructor
    · rintro ⟨n, hn⟩
      rw [LinearMap.mem_ker, zero_smul, sub_zero] at hn
      have hcn := hcoord n z
      rw [hn] at hcn
      have hpow_ne : (-(1 / 100 : ℝ)) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      exact ⟨(mul_eq_zero.mp hcn.1.symm).resolve_left hpow_ne,
        (mul_eq_zero.mp hcn.2.symm).resolve_left hpow_ne⟩
    · rintro ⟨hre, him⟩
      refine ⟨2, ?_⟩
      rw [LinearMap.mem_ker, zero_smul, sub_zero, pow_two, mul_apply_eq_comp]
      change A.complexify (A.complexify z) = 0
      apply Complexification.ext <;> ext i <;>
        simp only [ContinuousLinearMap.complexify_apply_re,
          ContinuousLinearMap.complexify_apply_im, Complexification.zero_re,
          Complexification.zero_im, PiLp.zero_apply]
      · rw [show A z.re = !₂[z.re 1, 0, -(1 / 100 : ℝ) * z.re 2] from counterexample_apply _,
          hre, mul_zero,
          show A !₂[z.re 1, 0, 0] = !₂[0, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _]
        fin_cases i <;> simp
      · rw [show A z.im = !₂[z.im 1, 0, -(1 / 100 : ℝ) * z.im 2] from counterexample_apply _,
          him, mul_zero,
          show A !₂[z.im 1, 0, 0] = !₂[0, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _]
        fin_cases i <;> simp
  constructor
  · intro hv
    rw [mem_topRealPartSubspace_iff] at hv
    let e := tensorEquivComplexification (EuclideanSpace ℝ (Fin 3))
    have he_mem : e ((1 : ℂ) ⊗ₜ[ℝ] v) ∈
        ⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues lemma1CounterexampleMatrix ∧
            μ.re = topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix),
          T.genEigenspace μ ⊤ := by
      have hle :
          (⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues lemma1CounterexampleMatrix ∧
              μ.re = topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix),
            (complexEndo lemma1CounterexampleMatrix).genEigenspace μ ⊤) ≤
          Submodule.comap e.toLinearMap
            (⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues lemma1CounterexampleMatrix ∧
                μ.re = topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix),
              T.genEigenspace μ ⊤) := by
        refine iSup₂_le fun μ hμ u hu ↦ ?_
        rw [Submodule.mem_comap, LinearEquiv.coe_coe]
        exact Submodule.mem_iSup_of_mem μ (Submodule.mem_iSup_of_mem hμ
          ((mem_genEigenspace_complexify_iff lemma1CounterexampleMatrix μ ⊤ u).mpr hu))
      exact hle hv
    have hsup_eq :
        (⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues lemma1CounterexampleMatrix ∧
            μ.re = topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix),
          T.genEigenspace μ ⊤) = T.genEigenspace 0 ⊤ := by
      apply le_antisymm
      · refine iSup₂_le fun μ ⟨hμ, hμre⟩ ↦ ?_
        rw [counterexample_topEigenRealPart] at hμre
        rw [counterexample_complexEigenvalues, Finset.mem_insert, Finset.mem_singleton] at hμ
        rcases hμ with rfl | rfl
        · exact le_rfl
        · norm_num at hμre
      · have h0 : (0 : ℂ) ∈ complexEigenvalues lemma1CounterexampleMatrix ∧
            (0 : ℂ).re = topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix := by
          rw [counterexample_complexEigenvalues, counterexample_topEigenRealPart]
          simp
        exact le_iSup₂ (f := fun μ _ ↦ T.genEigenspace μ ⊤) 0 h0
    rw [hsup_eq, hgen0] at he_mem
    simpa [e] using he_mem.1
  · intro hv2
    refine mem_topRealPartSubspace_of_ofReal (by decide : 0 < 3) lemma1CounterexampleMatrix ?_
    have h0_mem : (0 : ℂ) ∈ (complexEigenvalues lemma1CounterexampleMatrix).filter
        (fun μ ↦ μ.re = topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix) := by
      rw [Finset.mem_filter, counterexample_complexEigenvalues, counterexample_topEigenRealPart]
      simp
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem h0_mem ?_)
    exact (hgen0 (Complexification.ofReal v)).mpr ⟨by simp [hv2], by simp⟩

private lemma counterexample_mem_topJordanBlockSubspace_iff (v : EuclideanSpace ℝ (Fin 3)) :
    v ∈ topJordanBlockSubspace (by decide : 0 < 3) lemma1CounterexampleMatrix ↔
      v 1 = 0 ∧ v 2 = 0 := by
  let A := matrixToCLM lemma1CounterexampleMatrix
  let T : Module.End ℂ (Complexification (EuclideanSpace ℝ (Fin 3))) := A.complexify.toLinearMap
  have hmax_size : maxTopJordanBlockSize (by decide : 0 < 3) lemma1CounterexampleMatrix = 2 := by
    have hfilter : ((complexEigenvalues lemma1CounterexampleMatrix).filter
        (fun μ ↦ μ.re =
          topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix)) = {0} := by
      ext μ
      rw [Finset.mem_filter, Finset.mem_singleton, counterexample_complexEigenvalues,
        counterexample_topEigenRealPart, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hre⟩
        · rfl
        · norm_num at hre
      · rintro rfl
        exact ⟨Or.inl rfl, rfl⟩
    rw [maxTopJordanBlockSize_def]
    simp_rw [hfilter, Finset.sup'_singleton]
    have hcoord : ∀ (n : ℕ) (z : Complexification (EuclideanSpace ℝ (Fin 3))),
        ((T ^ n) z).re 2 = (-(1 / 100 : ℝ)) ^ n * z.re 2 ∧
          ((T ^ n) z).im 2 = (-(1 / 100 : ℝ)) ^ n * z.im 2 := by
      intro n z
      induction n with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', mul_apply_eq_comp]
        change (A.complexify ((T ^ k) z)).re 2 = _ ∧ (A.complexify ((T ^ k) z)).im 2 = _
        rw [ContinuousLinearMap.complexify_apply_re, ContinuousLinearMap.complexify_apply_im,
          show A ((T ^ k) z).re = !₂[((T ^ k) z).re 1, 0, -(1 / 100 : ℝ) * ((T ^ k) z).re 2]
            from counterexample_apply _,
          show A ((T ^ k) z).im = !₂[((T ^ k) z).im 1, 0, -(1 / 100 : ℝ) * ((T ^ k) z).im 2]
            from counterexample_apply _]
        simp [ih.1, ih.2]
        constructor <;> ring
    have h2 : (complexEndo lemma1CounterexampleMatrix).genEigenspace 0 2 =
        (complexEndo lemma1CounterexampleMatrix).genEigenspace 0 ⊤ := by
      rw [← genEigenspace_complexify_eq_top_iff]
      apply le_antisymm ((T.genEigenspace 0).monotone le_top)
      intro z hz
      rw [Module.End.mem_genEigenspace_top] at hz
      obtain ⟨n, hn⟩ := hz
      rw [LinearMap.mem_ker, zero_smul, sub_zero] at hn
      have hcn := hcoord n z
      rw [hn] at hcn
      have hpow_ne : (-(1 / 100 : ℝ)) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hre2 := (mul_eq_zero.mp hcn.1.symm).resolve_left hpow_ne
      have him2 := (mul_eq_zero.mp hcn.2.symm).resolve_left hpow_ne
      change z ∈ T.genEigenspace 0 ((2 : ℕ) : ℕ∞)
      rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker, zero_smul, sub_zero, pow_two,
        mul_apply_eq_comp]
      change A.complexify (A.complexify z) = 0
      apply Complexification.ext <;> ext i <;>
        simp only [ContinuousLinearMap.complexify_apply_re,
          ContinuousLinearMap.complexify_apply_im, Complexification.zero_re,
          Complexification.zero_im, PiLp.zero_apply]
      · rw [show A z.re = !₂[z.re 1, 0, -(1 / 100 : ℝ) * z.re 2] from counterexample_apply _,
          hre2, mul_zero,
          show A !₂[z.re 1, 0, 0] = !₂[0, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _]
        fin_cases i <;> simp
      · rw [show A z.im = !₂[z.im 1, 0, -(1 / 100 : ℝ) * z.im 2] from counterexample_apply _,
          him2, mul_zero,
          show A !₂[z.im 1, 0, 0] = !₂[0, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _]
        fin_cases i <;> simp
    have h1_ne : (complexEndo lemma1CounterexampleMatrix).genEigenspace 0 1 ≠
        (complexEndo lemma1CounterexampleMatrix).genEigenspace 0 ⊤ := by
      intro heq
      rw [← genEigenspace_complexify_eq_top_iff] at heq
      let e1 : Complexification (EuclideanSpace ℝ (Fin 3)) :=
        Complexification.ofReal !₂[0, 1, 0]
      have he1_top : e1 ∈ T.genEigenspace 0 ⊤ := by
        rw [Module.End.mem_genEigenspace_top]
        refine ⟨2, ?_⟩
        rw [LinearMap.mem_ker, zero_smul, sub_zero, pow_two, mul_apply_eq_comp]
        change A.complexify (A.complexify e1) = 0
        apply Complexification.ext <;> ext i <;>
          simp only [ContinuousLinearMap.complexify_apply_re,
            ContinuousLinearMap.complexify_apply_im, Complexification.ofReal_re,
            Complexification.ofReal_im, Complexification.zero_re, Complexification.zero_im,
            PiLp.zero_apply, e1]
        · rw [show A !₂[0, 1, 0] = !₂[1, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _,
            mul_zero,
            show A !₂[1, 0, 0] = !₂[0, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _]
          fin_cases i <;> simp
        · rw [map_zero, map_zero]
          simp
      rw [← heq] at he1_top
      change e1 ∈ T.genEigenspace 0 ((1 : ℕ) : ℕ∞) at he1_top
      rw [Module.End.mem_genEigenspace_nat, pow_one, LinearMap.mem_ker, zero_smul,
        sub_zero] at he1_top
      have h0 := congrArg (fun z : Complexification (EuclideanSpace ℝ (Fin 3)) ↦ z.re 0) he1_top
      simp only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.complexify_apply_re,
        Complexification.ofReal_re, Complexification.zero_re, PiLp.zero_apply, e1] at h0
      rw [show A !₂[0, 1, 0] = !₂[1, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _] at h0
      simp at h0
    have h0_ne : (complexEndo lemma1CounterexampleMatrix).genEigenspace 0 0 ≠
        (complexEndo lemma1CounterexampleMatrix).genEigenspace 0 ⊤ := by
      intro heq
      have h1_lt : jordanHeight lemma1CounterexampleMatrix 0 ≥ 1 :=
        one_le_jordanHeight_of_mem (by rw [counterexample_complexEigenvalues]; simp)
      exact jordanHeight_min lemma1CounterexampleMatrix 0 (by omega) heq
    apply le_antisymm
    · exact jordanHeight_le_of_genEigenspace_eq_top h2
    · by_contra hlt
      have hlt' : jordanHeight lemma1CounterexampleMatrix 0 < 2 := Nat.lt_of_not_ge hlt
      have hj := jordanHeight_spec lemma1CounterexampleMatrix 0
      interval_cases (jordanHeight lemma1CounterexampleMatrix 0)
      · exact h0_ne hj
      · exact h1_ne hj
  constructor
  · intro hv
    have hv_real : v ∈ topRealPartSubspace (by decide : 0 < 3) lemma1CounterexampleMatrix :=
      topJordanBlockSubspace_le_topRealPartSubspace (by decide : 0 < 3)
        lemma1CounterexampleMatrix hv
    have hv2 : v 2 = 0 := (counterexample_mem_topRealPartSubspace_iff v).mp hv_real
    rw [mem_topJordanBlockSubspace_iff] at hv
    let e := tensorEquivComplexification (EuclideanSpace ℝ (Fin 3))
    have hle :
        (⨆ (μ : ℂ) (_ : μ ∈ complexEigenvalues lemma1CounterexampleMatrix ∧
            μ.re = topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix),
          (LinearMap.ker (complexEndo lemma1CounterexampleMatrix - μ • (1 : Module.End ℂ _)) ⊓
            LinearMap.range
              (((complexEndo lemma1CounterexampleMatrix - μ • (1 : Module.End ℂ _)) ^
                (maxTopJordanBlockSize (by decide : 0 < 3)
                  lemma1CounterexampleMatrix - 1)).domRestrict
                ((complexEndo lemma1CounterexampleMatrix).genEigenspace μ ⊤)))) ≤
        Submodule.comap e.toLinearMap (LinearMap.ker T) := by
      refine iSup₂_le fun μ ⟨hμ, hμre⟩ ↦ ?_
      rw [counterexample_topEigenRealPart] at hμre
      rw [counterexample_complexEigenvalues, Finset.mem_insert, Finset.mem_singleton] at hμ
      rcases hμ with rfl | rfl
      · intro u hu
        have hu_ker := (Submodule.mem_inf.mp hu).1
        rw [Submodule.mem_comap, LinearEquiv.coe_coe, LinearMap.mem_ker]
        rw [LinearMap.mem_ker] at hu_ker
        have h1 := tensorEquiv_sub_smul_pow lemma1CounterexampleMatrix 0 1 u
        rw [pow_one, pow_one, zero_smul, sub_zero, zero_smul, sub_zero] at h1
        rw [zero_smul, sub_zero] at hu_ker
        exact h1.symm.trans (by rw [hu_ker, map_zero])
      · norm_num at hμre
    have hker : e ((1 : ℂ) ⊗ₜ[ℝ] v) ∈ LinearMap.ker T := hle hv
    rw [LinearMap.mem_ker] at hker
    have h0 := congrArg (fun z : Complexification (EuclideanSpace ℝ (Fin 3)) ↦ z.re 0) hker
    have he_eq : e ((1 : ℂ) ⊗ₜ[ℝ] v) = Complexification.ofReal v := by simp [e]
    rw [he_eq] at h0
    simp only [T, ContinuousLinearMap.coe_coe, ContinuousLinearMap.complexify_apply_re,
      Complexification.ofReal_re, Complexification.zero_re, PiLp.zero_apply] at h0
    rw [show A v = !₂[v 1, 0, -(1 / 100 : ℝ) * v 2] from counterexample_apply v] at h0
    simp only [Matrix.cons_val_zero] at h0
    exact ⟨h0, hv2⟩
  · rintro ⟨hv1, hv2⟩
    refine mem_topJordanBlockSubspace_of_ofReal (by decide : 0 < 3) lemma1CounterexampleMatrix ?_
    have h0_mem : (0 : ℂ) ∈ (complexEigenvalues lemma1CounterexampleMatrix).filter
        (fun μ ↦ μ.re = topEigenRealPart (by decide : 0 < 3) lemma1CounterexampleMatrix) := by
      rw [Finset.mem_filter, counterexample_complexEigenvalues, counterexample_topEigenRealPart]
      simp
    refine Submodule.mem_iSup_of_mem 0 (Submodule.mem_iSup_of_mem h0_mem
      (Submodule.mem_inf.mpr ⟨?_, ?_⟩))
    · rw [LinearMap.mem_ker, zero_smul, sub_zero]
      change A.complexify (Complexification.ofReal v) = 0
      apply Complexification.ext <;> ext i <;>
        simp only [ContinuousLinearMap.complexify_apply_re,
          ContinuousLinearMap.complexify_apply_im, Complexification.ofReal_re,
          Complexification.ofReal_im, Complexification.zero_re, Complexification.zero_im,
          PiLp.zero_apply]
      · rw [show A v = !₂[v 1, 0, -(1 / 100 : ℝ) * v 2] from counterexample_apply v, hv1, hv2,
          mul_zero]
        fin_cases i <;> simp
      · rw [map_zero]; simp
    · let w : Complexification (EuclideanSpace ℝ (Fin 3)) :=
        Complexification.ofReal !₂[0, v 0, 0]
      have hw_gen : w ∈ T.genEigenspace 0 ⊤ := by
        rw [Module.End.mem_genEigenspace_top]
        refine ⟨2, ?_⟩
        rw [LinearMap.mem_ker, zero_smul, sub_zero, pow_two, mul_apply_eq_comp]
        change A.complexify (A.complexify w) = 0
        apply Complexification.ext <;> ext i <;>
          simp only [ContinuousLinearMap.complexify_apply_re,
            ContinuousLinearMap.complexify_apply_im, Complexification.ofReal_re,
            Complexification.ofReal_im, Complexification.zero_re, Complexification.zero_im,
            PiLp.zero_apply, w]
        · rw [show A !₂[0, v 0, 0] = !₂[v 0, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _,
            mul_zero,
            show A !₂[v 0, 0, 0] = !₂[0, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _]
          fin_cases i <;> simp
        · rw [map_zero, map_zero]; simp
      refine ⟨⟨w, hw_gen⟩, ?_⟩
      let ν_ce := maxTopJordanBlockSize (by decide : 0 < 3) lemma1CounterexampleMatrix - 1
      change (((T - 0 • (1 : Module.End ℂ (Complexification (EuclideanSpace ℝ (Fin 3))))) ^
        ν_ce : Module.End ℂ _) w) = Complexification.ofReal v
      have hν_eq : ν_ce = 1 := by simp [ν_ce, hmax_size]
      rw [hν_eq, pow_one, zero_smul, sub_zero]
      change A.complexify w = Complexification.ofReal v
      apply Complexification.ext <;> ext i <;>
        simp only [ContinuousLinearMap.complexify_apply_re,
          ContinuousLinearMap.complexify_apply_im, Complexification.ofReal_re,
          Complexification.ofReal_im, PiLp.zero_apply, w]
      · rw [show A !₂[0, v 0, 0] = !₂[v 0, 0, -(1 / 100 : ℝ) * 0] from counterexample_apply _,
          mul_zero]
        fin_cases i
        · simp
        · simp [hv1]
        · simp [hv2]
      · rw [map_zero]; simp

/-- Explicit full-measure counterexample to a single shared rate constant on `ℝ³`: for
`V = lemma1CounterexampleMatrix`, for uniform-spherical almost every initial point `x₀`, the unique
spherical solution `x` satisfies `x 0 = x₀` and the projected linear ODE, yet no common constant
`c > 0` can simultaneously satisfy `sphereSubspaceDist L' (x t) ≤ C e^{-ct}` for `t ≥ 0` and
`sphereSubspaceDist L (x t) ≤ c t⁻¹` for `t > 0`. -/
theorem lemma1_shared_constant_counterexample :
    ∀ᵐ (x₀ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)
      ∂TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)),
      ∃ x : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        x 0 = x₀ ∧
        (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (x s : EuclideanSpace ℝ (Fin 3)))
          (tangentProj (x t : EuclideanSpace ℝ (Fin 3))
            (matrixToCLM lemma1CounterexampleMatrix (x t : EuclideanSpace ℝ (Fin 3)))) t) ∧
        ¬ ∃ C > 0, ∃ c > 0,
          (∀ t ≥ 0, sphereSubspaceDist (topRealPartSubspace (by decide : 0 < 3)
            lemma1CounterexampleMatrix) (x t) ≤ C * Real.exp (-c * t)) ∧
          (∀ t > 0, sphereSubspaceDist (topJordanBlockSubspace (by decide : 0 < 3)
            lemma1CounterexampleMatrix) (x t) ≤ c * t⁻¹) := by
  let E := EuclideanSpace ℝ (Fin 3)
  let A := matrixToCLM lemma1CounterexampleMatrix
  let projLin : Fin 3 → E →ₗ[ℝ] ℝ := fun i ↦
    (LinearMap.proj i).comp (EuclideanSpace.equiv (Fin 3) ℝ).toLinearMap
  let W₁ : Submodule ℝ E := LinearMap.ker (projLin 1)
  let W₂ : Submodule ℝ E := LinearMap.ker (projLin 2)
  have hW₁_ne : W₁ ≠ ⊤ := by
    intro htop
    have hmem : !₂[(0 : ℝ), 1, 0] ∈ W₁ := htop ▸ Submodule.mem_top
    simp [W₁, projLin] at hmem
  have hW₂_ne : W₂ ≠ ⊤ := by
    intro htop
    have hmem : !₂[(0 : ℝ), 0, 1] ∈ W₂ := htop ▸ Submodule.mem_top
    simp [W₂, projLin] at hmem
  have hae₁ : ∀ᵐ (x₀ : Metric.sphere (0 : E) 1)
      ∂TauCeti.Probability.uniformSphereMeasure E, (x₀ : E) 1 ≠ 0 := by
    rw [ae_iff]
    simpa [W₁, projLin, not_not] using uniformSphereMeasure_properSubmodule_eq_zero W₁ hW₁_ne
  have hae₂ : ∀ᵐ (x₀ : Metric.sphere (0 : E) 1)
      ∂TauCeti.Probability.uniformSphereMeasure E, (x₀ : E) 2 ≠ 0 := by
    rw [ae_iff]
    simpa [W₂, projLin, not_not] using uniformSphereMeasure_properSubmodule_eq_zero W₂ hW₂_ne
  filter_upwards [hae₁, hae₂] with x₀ hx₀1 hx₀2
  let y : ℝ → E := fun t ↦ NormedSpace.exp (t • A) (x₀ : E)
  have hx₀_ne : (x₀ : E) ≠ 0 := ne_zero_of_mem_sphere one_ne_zero x₀
  have hy_ne : ∀ t : ℝ, y t ≠ 0 := fun t ↦ exp_smul_ne_zero A hx₀_ne t
  let x : ℝ → Metric.sphere (0 : E) 1 := fun t ↦
    ⟨‖y t‖⁻¹ • y t, by
      have hpos : 0 < ‖y t‖ := norm_pos_iff.mpr (hy_ne t)
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
        inv_mul_cancel₀ hpos.ne']⟩
  have hx0 : x 0 = x₀ := by
    ext i
    simp [x, y, norm_eq_of_mem_sphere x₀]
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ (x s : E))
      (tangentProj (x t : E) (A (x t : E))) t :=
    fun t ↦ hasDerivAt_norm_inv_smul_exp A hx₀_ne t
  refine ⟨x, hx0, hderiv, ?_⟩
  rintro ⟨C, hC_pos, c, hc_pos, hexp_bound, hlin_bound⟩
  have hy_coord : ∀ t : ℝ,
      y t = !₂[(x₀ : E) 0 + t * (x₀ : E) 1, (x₀ : E) 1,
        Real.exp (-(1 / 100 : ℝ) * t) * (x₀ : E) 2] :=
    fun t ↦ counterexample_exp_apply (x₀ : E) t
  have hy_norm_asympt :
      Tendsto (fun t : ℝ ↦ ‖y t‖ / t) atTop (𝓝 |(x₀ : E) 1|) := by
    have hnorm_sq : ∀ t : ℝ, t ≠ 0 →
        (‖y t‖ / t) ^ 2 =
          ((x₀ : E) 0 / t + (x₀ : E) 1) ^ 2 + ((x₀ : E) 1 / t) ^ 2 +
            (Real.exp (-(1 / 100 : ℝ) * t) * (x₀ : E) 2 / t) ^ 2 := by
      intro t ht
      have hsq : ‖y t‖ ^ 2 = ((x₀ : E) 0 + t * (x₀ : E) 1) ^ 2 + ((x₀ : E) 1) ^ 2 +
          (Real.exp (-(1 / 100 : ℝ) * t) * (x₀ : E) 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hy_coord t]
        simp [Real.norm_eq_abs, mul_pow, sq_abs]
      rw [div_pow, hsq]
      field_simp [ht]
    have h0_lim : Tendsto (fun t : ℝ ↦ (x₀ : E) 0 / t + (x₀ : E) 1) atTop (𝓝 ((x₀ : E) 1)) := by
      have hdiv : Tendsto (fun t : ℝ ↦ (x₀ : E) 0 / t) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      simpa using hdiv.add_const ((x₀ : E) 1)
    have h1_lim : Tendsto (fun t : ℝ ↦ (x₀ : E) 1 / t) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2_lim : Tendsto
        (fun t : ℝ ↦ Real.exp (-(1 / 100 : ℝ) * t) * (x₀ : E) 2 / t) atTop (𝓝 0) := by
      have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-(1 / 100 : ℝ) * t) * (x₀ : E) 2) atTop
          (𝓝 0) := by
        have h := (Real.tendsto_exp_neg_atTop_nhds_zero.comp
          (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 1 / 100))).mul_const ((x₀ : E) 2)
        simpa [neg_mul] using h
      exact hexp0.div_atTop tendsto_id
    have hsq_lim : Tendsto (fun t : ℝ ↦ (‖y t‖ / t) ^ 2) atTop (𝓝 ((|(x₀ : E) 1|) ^ 2)) := by
      have hsum := ((h0_lim.pow 2).add (h1_lim.pow 2)).add (h2_lim.pow 2)
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hsum
      rw [sq_abs]
      exact hsum.congr' (by
        filter_upwards [eventually_ne_atTop (0 : ℝ)] with t ht
        exact (hnorm_sq t ht).symm)
    have hsqrt := hsq_lim.sqrt
    rw [Real.sqrt_sq (abs_nonneg _)] at hsqrt
    exact hsqrt.congr' (by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.sqrt_sq (div_nonneg (norm_nonneg _) ht.le)])
  -- Lower bound on `sphereSubspaceDist (topRealPartSubspace) (x t)` gives `c ≤ 1/100`
  have hc_le : c ≤ 1 / 100 := by
    by_contra hlt
    have hgt : 0 < c - 1 / 100 := by linarith
    have hL'_ne : ∃ q : Metric.sphere (0 : E) 1,
        (q : E) ∈ topRealPartSubspace (by decide : 0 < 3) lemma1CounterexampleMatrix := by
      refine ⟨⟨!₂[1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]⟩, ?_⟩
      rw [counterexample_mem_topRealPartSubspace_iff]
      simp
    have hdist_ge : ∀ t : ℝ, |(x₀ : E) 2| * Real.exp (-(1 / 100 : ℝ) * t) / ‖y t‖ ≤
        sphereSubspaceDist (topRealPartSubspace (by decide : 0 < 3)
          lemma1CounterexampleMatrix) (x t) := by
      intro t
      refine le_sphereSubspaceDist_of_forall_norm_sub_le hL'_ne fun q hq ↦ ?_
      have hq2 : (q : E) 2 = 0 := (counterexample_mem_topRealPartSubspace_iff (q : E)).mp hq
      have hcomp : |((x t : E) 2) - (q : E) 2| ≤ ‖(x t : E) - (q : E)‖ := by
        have h := PiLp.norm_apply_le ((x t : E) - (q : E)) 2
        rwa [Real.norm_eq_abs, WithLp.ofLp_sub] at h
      have hx2 : |(x t : E) 2 - (q : E) 2| =
          |(x₀ : E) 2| * Real.exp (-(1 / 100 : ℝ) * t) / ‖y t‖ := by
        rw [hq2, sub_zero]
        have hy2 : (y t) 2 = Real.exp (-(1 / 100 : ℝ) * t) * (x₀ : E) 2 := by
          rw [hy_coord t]; simp
        change |(‖y t‖⁻¹ • y t).ofLp 2| = _
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hy2, abs_mul, abs_mul, abs_inv,
          abs_of_nonneg (norm_nonneg _), abs_of_pos (Real.exp_pos _)]
        ring
      exact hx2 ▸ hcomp
    have hbound_prod : ∀ᶠ t : ℝ in atTop,
        |(x₀ : E) 2| * Real.exp ((c - 1 / 100) * t) / t ≤ C * (‖y t‖ / t) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hbd := (hdist_ge t).trans (hexp_bound t ht.le)
      have hny : 0 < ‖y t‖ := norm_pos_iff.mpr (hy_ne t)
      have hexp_pos : 0 < Real.exp (c * t) := Real.exp_pos _
      have hexp_eq : Real.exp ((c - 1 / 100) * t) =
          Real.exp (c * t) * Real.exp (-(1 / 100 : ℝ) * t) := by
        rw [← Real.exp_add]; congr 1; ring
      have h1 : |(x₀ : E) 2| * Real.exp (-(1 / 100 : ℝ) * t) ≤
          C * Real.exp (-c * t) * ‖y t‖ := by
        rwa [div_le_iff₀ hny] at hbd
      have h2 : |(x₀ : E) 2| * Real.exp ((c - 1 / 100) * t) ≤ C * ‖y t‖ := by
        have hmul := mul_le_mul_of_nonneg_left h1 hexp_pos.le
        have hlhs : Real.exp (c * t) * (|(x₀ : E) 2| * Real.exp (-(1 / 100 : ℝ) * t)) =
            |(x₀ : E) 2| * Real.exp ((c - 1 / 100) * t) := by
          rw [hexp_eq]; ring
        have hrhs : Real.exp (c * t) * (C * Real.exp (-c * t) * ‖y t‖) = C * ‖y t‖ := by
          have h1' : Real.exp (c * t) * Real.exp (-c * t) = 1 := by
            rw [← Real.exp_add]; simp
          calc
            Real.exp (c * t) * (C * Real.exp (-c * t) * ‖y t‖)
                = C * (Real.exp (c * t) * Real.exp (-c * t)) * ‖y t‖ := by ring
            _ = C * 1 * ‖y t‖ := by rw [h1']
            _ = C * ‖y t‖ := by ring
        rwa [hlhs, hrhs] at hmul
      have h3 := div_le_div_of_nonneg_right h2 ht.le
      simpa [mul_div_assoc] using h3
    have hdiv_top : Tendsto (fun t : ℝ ↦ |(x₀ : E) 2| * Real.exp ((c - 1 / 100) * t) / t)
        atTop atTop := by
      have h1 : Tendsto (fun t : ℝ ↦ Real.exp ((c - 1 / 100) * t) / ((c - 1 / 100) * t) ^ 1)
          atTop atTop :=
        (Real.tendsto_exp_div_pow_atTop 1).comp (tendsto_id.const_mul_atTop hgt)
      have hpos_coeff : 0 < |(x₀ : E) 2| * (c - 1 / 100) :=
        mul_pos (abs_pos.mpr hx₀2) hgt
      have h2 := Filter.Tendsto.const_mul_atTop hpos_coeff h1
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [pow_one]
      have hne1 : c * 100 - 1 ≠ 0 := by linarith
      field_simp [hgt.ne', ht.ne', hne1]
    have hC_lim : Tendsto (fun t : ℝ ↦ C * (‖y t‖ / t)) atTop (𝓝 (C * |(x₀ : E) 1|)) :=
      hy_norm_asympt.const_mul C
    exact not_tendsto_atTop_of_tendsto_nhds hC_lim
      (tendsto_atTop_mono' atTop hbound_prod hdiv_top)
  -- Lower bound on `sphereSubspaceDist (topJordanBlockSubspace) (x t)` gives `1 ≤ c`
  have hc_ge : 1 ≤ c := by
    have hL_ne : ∃ q : Metric.sphere (0 : E) 1,
        (q : E) ∈ topJordanBlockSubspace (by decide : 0 < 3) lemma1CounterexampleMatrix := by
      refine ⟨⟨!₂[1, 0, 0], by
        rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
        simp [Fin.sum_univ_three]⟩, ?_⟩
      rw [counterexample_mem_topJordanBlockSubspace_iff]
      simp
    have hdist_ge : ∀ t : ℝ, |(x₀ : E) 1| / ‖y t‖ ≤
        sphereSubspaceDist (topJordanBlockSubspace (by decide : 0 < 3)
          lemma1CounterexampleMatrix) (x t) := by
      intro t
      refine le_sphereSubspaceDist_of_forall_norm_sub_le hL_ne fun q hq ↦ ?_
      have hq1 : (q : E) 1 = 0 :=
        (counterexample_mem_topJordanBlockSubspace_iff (q : E)).mp hq |>.1
      have hcomp : |((x t : E) 1) - (q : E) 1| ≤ ‖(x t : E) - (q : E)‖ := by
        have h := PiLp.norm_apply_le ((x t : E) - (q : E)) 1
        rwa [Real.norm_eq_abs, WithLp.ofLp_sub] at h
      have hx1 : |(x t : E) 1 - (q : E) 1| = |(x₀ : E) 1| / ‖y t‖ := by
        rw [hq1, sub_zero]
        have hy1 : (y t) 1 = (x₀ : E) 1 := by rw [hy_coord t]; simp
        change |(‖y t‖⁻¹ • y t).ofLp 1| = _
        rw [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, hy1, abs_mul, abs_inv,
          abs_of_nonneg (norm_nonneg _)]
        ring
      exact hx1 ▸ hcomp
    have hle_lim : ∀ᶠ t : ℝ in atTop, |(x₀ : E) 1| / (‖y t‖ / t) ≤ c := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      have hbd := (hdist_ge t).trans (hlin_bound t ht)
      have hny : 0 < ‖y t‖ := norm_pos_iff.mpr (hy_ne t)
      have hmul := mul_le_mul_of_nonneg_right hbd ht.le
      rw [mul_assoc, inv_mul_cancel₀ ht.ne', mul_one] at hmul
      rwa [show |(x₀ : E) 1| / (‖y t‖ / t) = (|(x₀ : E) 1| / ‖y t‖) * t by
        field_simp [ht.ne', hny.ne']]
    have hlim_one : Tendsto (fun t : ℝ ↦ |(x₀ : E) 1| / (‖y t‖ / t)) atTop (𝓝 1) := by
      have hdiv := (tendsto_const_nhds (x := |(x₀ : E) 1|)).div hy_norm_asympt
        (abs_ne_zero.mpr hx₀1)
      rwa [div_self (abs_ne_zero.mpr hx₀1)] at hdiv
    exact le_of_tendsto hlim_one hle_lim
  linarith

end Counterexample

end Papers.arxiv_2411_04990
