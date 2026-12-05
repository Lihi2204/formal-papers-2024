module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yu Zhang, Bing-Zhao Li, "The Graph
   Fractional Fourier Transform in Hilbert Space", arXiv:2403.10527 (v1),
   https://arxiv.org/abs/2403.10527. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Papers.arxiv_2403_10527.Defs
public import Papers.arxiv_2403_10527.Filtering
public import Papers.arxiv_2403_10527.Properties

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Diagonal.Basic

/-!
# Hilbert Space Graph Fractional Fourier Transform: Refutations of Section IV Claims

Standard-Lean-axioms-only refutations of the false unconditioned statements in Section IV of
Yu Zhang and Bing-Zhao Li, *"The Graph Fractional Fourier Transform in Hilbert Space"*
(`arXiv:2403.10527v1`, `bare_jrnl_new_sample4.tex`, lines 556–630), together with an unconditional
standing-hypothesis non-vacuity witness.

All refutations use a single infinite-dimensional separable intended-domain witness:
- `H = lp (fun _ : ℕ ↦ ℂ) 2` (`ℓ²(ℕ)`) with standard basis `e₀`, Hadamard-rotated eigenbasis `ψ₀`,
  and compact self-adjoint injective operator `B₀` with eigenvalues `λ_B(n) = (1 / 2) ^ (n + 1)`.
- The 6-cycle graph `C₆` on `Fin 6` with adjacency operator `A₀`, DFT eigenbasis `φ₀`, and real
  eigenvalues `λ_A(k) = 2 cos (2π k / 6)` (`2, 1, -1, -2, -1, 1`).

## Main declarations

- `exists_intended_domain_witness`: simultaneous witness for all standing hypotheses.
- `not_thm2_part1_shiftInvariant_of_signalBasis_eigenvectors`: refutes Theorem 2(1)
  (`bare_jrnl_new_sample4.tex`, line 560).
- `not_thm2_part2_selfAdjoint_weaklyShiftInvariant_iff_shiftInvariant`: refutes Theorem 2(2)
  (`bare_jrnl_new_sample4.tex`, line 561).
- `not_convOp_shiftInvariant`: refutes Section IV.2 convolution shift-invariance
  (`bare_jrnl_new_sample4.tex`, line 586).
- `not_bandpass_thm_shiftInvariant`, `not_bandpass_thm_convOp_iff_bounded`,
  `not_bandpass_thm_convOp_iff_bounded_one_one`, and
  `not_bandpass_thm_shiftInvariant_and_convOp_iff_bounded`: refute both clauses and the combined
  statement of the Section IV.3 Bandpass Filter Theorem (`bare_jrnl_new_sample4.tex`,
  lines 628–630).

See `Papers/arxiv_2403_10527/README.md` (`## Formalization Notes`) for details and sharp repairs.
-/

public section

noncomputable section

namespace Papers.arxiv_2403_10527

open Complex InnerProductSpace
open scoped InnerProductSpace Matrix TensorProduct

private abbrev H0 : Type := lp (fun _ : ℕ ↦ ℂ) 2

private def e0 : HilbertBasis ℕ ℂ H0 :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ H0)

private lemma separableSpace_H0 : TopologicalSpace.SeparableSpace H0 :=
  lp.separableSpace (by simp : (2 : ENNReal) ≠ ⊤)

private lemma not_finiteDimensional_H0 : ¬ FiniteDimensional ℂ H0 := by
  intro hfin
  let N := Module.finrank ℂ H0 + 1
  have hli : LinearIndependent ℂ (fun k : Fin N ↦ e0 k.val) :=
    e0.orthonormal.linearIndependent.comp (fun k : Fin N ↦ k.val) Fin.val_injective
  have hle : N ≤ Module.finrank ℂ H0 := by
    simpa [Fintype.card_fin] using hli.fintype_card_le_finrank
  omega

private def hadamard01 (x : H0) : H0 :=
  x + (((Real.sqrt 2 : ℂ)⁻¹ * (x 0 + x 1) - x 0) • lp.single 2 0 (1 : ℂ) +
    ((Real.sqrt 2 : ℂ)⁻¹ * (x 0 - x 1) - x 1) • lp.single 2 1 (1 : ℂ))

private lemma hadamard01_zero (x : H0) :
    hadamard01 x 0 = (Real.sqrt 2 : ℂ)⁻¹ * (x 0 + x 1) := by
  simp only [hadamard01, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lp.single_apply]; simp

private lemma hadamard01_one (x : H0) :
    hadamard01 x 1 = (Real.sqrt 2 : ℂ)⁻¹ * (x 0 - x 1) := by
  simp only [hadamard01, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lp.single_apply]; simp

private lemma hadamard01_succ_succ (x : H0) (n : ℕ) :
    hadamard01 x (n + 2) = x (n + 2) := by
  simp only [hadamard01, lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, lp.single_apply]; simp

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv]
  congr 1; rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

private lemma hadamard01_invol (x : H0) : hadamard01 (hadamard01 x) = x := by
  ext n
  rcases n with _ | _ | n
  · rw [hadamard01_zero, hadamard01_zero, hadamard01_one]
    calc ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * (x 0 + x 1) +
            ((Real.sqrt 2 : ℂ)⁻¹) * (x 0 - x 1))
        = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * (2 * x 0) := by ring
      _ = (2 : ℂ)⁻¹ * (2 * x 0) := by rw [inv_sqrt_two_mul_self]
      _ = x 0 := by ring
  · change hadamard01 (hadamard01 x) 1 = x 1
    rw [hadamard01_one, hadamard01_zero, hadamard01_one]
    calc ((Real.sqrt 2 : ℂ)⁻¹) * (((Real.sqrt 2 : ℂ)⁻¹) * (x 0 + x 1) -
            ((Real.sqrt 2 : ℂ)⁻¹) * (x 0 - x 1))
        = (((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹)) * (2 * x 1) := by ring
      _ = (2 : ℂ)⁻¹ * (2 * x 1) := by rw [inv_sqrt_two_mul_self]
      _ = x 1 := by ring
  · rw [hadamard01_succ_succ, hadamard01_succ_succ]

private lemma norm_sq_hadamard01_pair (a b : ℂ) :
    ‖(Real.sqrt 2 : ℂ)⁻¹ * (a + b)‖ ^ 2 + ‖(Real.sqrt 2 : ℂ)⁻¹ * (a - b)‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  have hinv : ‖(Real.sqrt 2 : ℂ)⁻¹‖ ^ 2 = (1 / 2 : ℝ) := by
    rw [norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) a b
  rw [norm_mul, norm_mul, mul_pow, mul_pow, hinv]; simp only [pow_two]; linarith

private lemma tsum_nat_split_two (f : ℕ → ℝ) (hf : Summable f) :
    (∑' n : ℕ, f n) = f 0 + f 1 + ∑' n : ℕ, f (n + 2) := by
  have h1 := hf.tsum_eq_zero_add
  have h2 := (hf.comp_injective Nat.succ_injective).tsum_eq_zero_add
  simp only [Function.comp_apply] at h2; linarith

private lemma norm_hadamard01 (x : H0) : ‖hadamard01 x‖ = ‖x‖ := by
  have hsq : ‖hadamard01 x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hsum_y : Summable (fun n : ℕ ↦ ‖hadamard01 x n‖ ^ 2) := by
      simpa [Real.rpow_two] using (lp.memℓp (hadamard01 x)).summable (by norm_num)
    have hsum_x : Summable (fun n : ℕ ↦ ‖x n‖ ^ 2) := by
      simpa [Real.rpow_two] using (lp.memℓp x).summable (by norm_num)
    have hny : ‖hadamard01 x‖ ^ 2 = ∑' n : ℕ, ‖hadamard01 x n‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) (hadamard01 x)
    have hnx : ‖x‖ ^ 2 = ∑' n : ℕ, ‖x n‖ ^ 2 := by
      simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ENNReal).toReal) x
    rw [hny, hnx, tsum_nat_split_two _ hsum_y, tsum_nat_split_two _ hsum_x]
    have htail : (∑' n : ℕ, ‖hadamard01 x (n + 2)‖ ^ 2) = ∑' n : ℕ, ‖x (n + 2)‖ ^ 2 :=
      tsum_congr fun n ↦ by rw [hadamard01_succ_succ]
    rw [htail, hadamard01_zero, hadamard01_one]
    linarith [norm_sq_hadamard01_pair (x 0) (x 1)]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private def hadamard01Equiv : H0 ≃ₗᵢ[ℂ] H0 where
  toFun := hadamard01
  invFun := hadamard01
  map_add' x y := by
    ext n; rcases n with _ | _ | n
    · simp only [lp.coeFn_add, Pi.add_apply, hadamard01_zero]; ring
    · change hadamard01 (x + y) 1 = hadamard01 x 1 + hadamard01 y 1
      simp only [hadamard01_one, lp.coeFn_add, Pi.add_apply]; ring
    · simp only [lp.coeFn_add, Pi.add_apply, hadamard01_succ_succ]
  map_smul' c x := by
    ext n; rcases n with _ | _ | n
    · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        hadamard01_zero]; ring
    · change hadamard01 (c • x) 1 = c * hadamard01 x 1
      simp only [hadamard01_one, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; ring
    · simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        hadamard01_succ_succ]
  left_inv := hadamard01_invol
  right_inv := hadamard01_invol
  norm_map' := norm_hadamard01

private def ψ0 : HilbertBasis ℕ ℂ H0 :=
  HilbertBasis.ofRepr hadamard01Equiv

private lemma e0_ne_psi0 : e0 ≠ ψ0 := by
  intro heq
  have h1 := congrArg (fun b : HilbertBasis ℕ ℂ H0 ↦ (b 0) 1) heq
  have he0_0 : (e0 0) 1 = 0 := by
    rw [← e0.repr_symm_single]
    change (lp.single 2 0 (1 : ℂ) : H0) 1 = 0
    simp [lp.single_apply]
  have hpsi0_0 : (ψ0 0) 1 = (Real.sqrt 2 : ℂ)⁻¹ := by
    rw [← ψ0.repr_symm_single]
    change (hadamard01 (lp.single 2 0 (1 : ℂ) : H0)) 1 = (Real.sqrt 2 : ℂ)⁻¹
    rw [hadamard01_one]
    simp [lp.single_apply]
  rw [he0_0, hpsi0_0] at h1
  have hne : ((Real.sqrt 2 : ℂ)⁻¹) ≠ 0 :=
    inv_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num)))
  exact hne h1.symm

private def lamB0 (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

private lemma lamB0_pos (n : ℕ) : 0 < lamB0 n := by unfold lamB0; positivity

private lemma lamB0_ne_zero (n : ℕ) : lamB0 n ≠ 0 := (lamB0_pos n).ne'

private lemma lamB0_inv (n : ℕ) : (lamB0 n)⁻¹ = (2 : ℝ) ^ (n + 1) := by
  simp [lamB0, one_div, inv_pow]

private lemma tendsto_norm_lamB0 :
    Filter.Tendsto (fun n : ℕ ↦ ‖(lamB0 n : ℂ)‖) Filter.cofinite (nhds 0) := by
  rw [Nat.cofinite_eq_atTop]
  have h0 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have h1 : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ n) Filter.atTop (nhds 0) := by
    simpa using h0.const_mul (1 / 2 : ℝ)
  refine h1.congr fun n ↦ ?_
  rw [Complex.norm_real, Real.norm_of_nonneg (lamB0_pos n).le, lamB0, pow_succ']

private lemma finite_lamB0_ge (c : ℝ) (hc : 0 < c) : { n : ℕ | c ≤ |lamB0 n| }.Finite := by
  have ht := Metric.tendsto_nhds.mp tendsto_norm_lamB0 c hc
  rw [Filter.Eventually, Filter.mem_cofinite] at ht
  refine ht.subset fun n hn hlt ↦ ?_
  have h1 : dist ‖(lamB0 n : ℂ)‖ 0 < c := hlt
  rw [dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    Complex.norm_real, Real.norm_eq_abs] at h1
  have h2 : c ≤ |lamB0 n| := hn
  linarith

private def lamB0Symbol : lp (fun _ : ℕ ↦ ℂ) ⊤ :=
  ⟨fun n ↦ (lamB0 n : ℂ),
    memℓp_infty_iff.mpr ⟨1, by
      rintro _ ⟨n, rfl⟩; dsimp only
      rw [Complex.norm_real, Real.norm_of_nonneg (lamB0_pos n).le, lamB0]
      exact pow_le_one₀ (by norm_num) (by norm_num)⟩⟩

private def B0 : H0 →L[ℂ] H0 :=
  (ψ0.repr.symm : H0 →L[ℂ] H0) ∘L lp.diagonalCLM (p := 2) lamB0Symbol ∘L (ψ0.repr : H0 →L[ℂ] H0)

private lemma repr_B0_apply (x : H0) (n : ℕ) :
    ψ0.repr (B0 x) n = (lamB0 n : ℂ) * ψ0.repr x n := by
  change ψ0.repr (ψ0.repr.symm (lp.diagonalCLM (p := 2) lamB0Symbol (ψ0.repr x))) n = _
  rw [LinearIsometryEquiv.apply_symm_apply, lp.diagonalCLM_apply]; rfl

private lemma isCompactOperator_B0 : IsCompactOperator B0 := by
  have h1 : IsCompactOperator (lp.diagonalCLM (p := 2) lamB0Symbol ∘L (ψ0.repr : H0 →L[ℂ] H0)) :=
    (lp.isCompactOperator_diagonalCLM lamB0Symbol tendsto_norm_lamB0).comp_clm _
  change IsCompactOperator
    (⇑(ψ0.repr.symm : H0 →L[ℂ] H0) ∘
      ⇑(lp.diagonalCLM (p := 2) lamB0Symbol ∘L (ψ0.repr : H0 →L[ℂ] H0)))
  exact h1.clm_comp _

private lemma isSelfAdjoint_B0 : IsSelfAdjoint B0 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y; change ⟪B0 x, y⟫_ℂ = ⟪x, B0 y⟫_ℂ
  rw [← ψ0.repr.inner_map_map (B0 x) y, ← ψ0.repr.inner_map_map x (B0 y),
    lp.inner_eq_tsum, lp.inner_eq_tsum]
  refine tsum_congr fun n ↦ ?_
  rw [repr_B0_apply, repr_B0_apply, RCLike.inner_apply, RCLike.inner_apply,
    map_mul, Complex.conj_ofReal]; ring

private lemma injective_B0 : Function.Injective B0 := by
  intro x y hxy; apply ψ0.repr.injective; ext n
  have h1 := congrArg (fun z : H0 ↦ ψ0.repr z n) hxy
  rw [repr_B0_apply, repr_B0_apply] at h1
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (lamB0_ne_zero n)) h1

private lemma B0_apply_psi0 (n : ℕ) : B0 (ψ0 n) = (lamB0 n : ℂ) • ψ0 n := by
  apply ψ0.repr.injective; ext k
  rw [repr_B0_apply, map_smul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    HilbertBasis.repr_self, lp.single_apply]
  by_cases hkn : k = n
  · subst hkn; simp
  · simp [hkn]

private def G0 : SimpleGraph (Fin 6) where
  Adj i j := i = j + 1 ∨ j = i + 1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun i h ↦ by fin_cases i <;> simp at h⟩

private local instance instDecRelG0 : DecidableRel G0.Adj :=
  fun i j ↦ inferInstanceAs (Decidable (i = j + 1 ∨ j = i + 1))

private lemma G0AdjMat_eq_cyclic_add_conjTranspose :
    G0.adjMatrix ℂ = cyclicShiftMatrix 6 + (cyclicShiftMatrix 6)ᴴ := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply, Matrix.add_apply, Matrix.conjTranspose_apply,
    cyclicShiftMatrix_apply, cyclicShiftMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [G0]

private def A0 : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ (Fin 6) :=
  Matrix.toEuclideanCLM (𝕜 := ℂ) (G0.adjMatrix ℂ)

private def φ0 : OrthonormalBasis (Fin 6) ℂ (EuclideanSpace ℂ (Fin 6)) :=
  dftOrthonormalBasis 6

private def lamA0 (k : Fin 6) : ℝ :=
  2 * Real.cos (2 * Real.pi * (k.val : ℝ) / 6)

private lemma lamA0_eval :
    lamA0 0 = 2 ∧ lamA0 1 = 1 ∧ lamA0 2 = -1 ∧
      lamA0 3 = -2 ∧ lamA0 4 = -1 ∧ lamA0 5 = 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [lamA0]
  · have h : 2 * Real.pi * ((1 : Fin 6).val : ℝ) / 6 = Real.pi / 3 := by norm_num; ring
    rw [lamA0, h, Real.cos_pi_div_three]; norm_num
  · have h : 2 * Real.pi * ((2 : Fin 6).val : ℝ) / 6 = Real.pi - Real.pi / 3 := by
      norm_num; ring
    rw [lamA0, h, Real.cos_pi_sub, Real.cos_pi_div_three]; norm_num
  · have h : 2 * Real.pi * ((3 : Fin 6).val : ℝ) / 6 = Real.pi := by norm_num; ring
    rw [lamA0, h, Real.cos_pi]; norm_num
  · have h : 2 * Real.pi * ((4 : Fin 6).val : ℝ) / 6 = Real.pi / 3 + Real.pi := by
      norm_num; ring
    rw [lamA0, h, Real.cos_add_pi, Real.cos_pi_div_three]; norm_num
  · have h : 2 * Real.pi * ((5 : Fin 6).val : ℝ) / 6 = 2 * Real.pi - Real.pi / 3 := by
      norm_num; ring
    rw [lamA0, h, Real.cos_two_pi_sub, Real.cos_pi_div_three]; norm_num

private lemma isSelfAdjoint_A0 : IsSelfAdjoint A0 := by
  have hH : IsSelfAdjoint (G0.adjMatrix ℂ) := by
    rw [IsSelfAdjoint, Matrix.star_eq_conjTranspose]
    exact G0.isHermitian_adjMatrix (R := ℂ)
  rw [IsSelfAdjoint, A0, ← map_star, hH]

private lemma A0_apply_phi0 (k : Fin 6) : A0 (φ0 k) = (lamA0 k : ℂ) • φ0 k := by
  set S : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ (Fin 6) :=
    Matrix.toEuclideanCLM (𝕜 := ℂ) (cyclicShiftMatrix 6)
  set θ : ℝ := 2 * Real.pi * (k.val : ℝ) / 6
  have hS : S (φ0 k) = Complex.exp (-(θ : ℂ) * Complex.I) • φ0 k := by
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (k.val : ℂ) / (6 : ℂ) = -(θ : ℂ) * Complex.I := by
      simp only [θ]; push_cast; ring
    rw [← harg]; exact cyclicShiftMatrix_mulVec_dftVector 6 k
  have hS_unitary : star S * S = 1 := by
    have hmap := congrArg (Matrix.toEuclideanCLM (𝕜 := ℂ))
      (Matrix.mem_unitaryGroup_iff'.mp (cyclicShiftMatrix_mem_unitary 6))
    simpa [S, map_mul, map_star, map_one] using hmap
  have hS_star : (star S) (φ0 k) = Complex.exp ((θ : ℂ) * Complex.I) • φ0 k := by
    have h1 : (star S) (S (φ0 k)) = φ0 k := by
      simpa using congrArg (fun T : EuclideanSpace ℂ (Fin 6) →L[ℂ] EuclideanSpace ℂ (Fin 6) ↦
        T (φ0 k)) hS_unitary
    rw [hS, map_smul] at h1
    have h2 := congrArg (fun z : EuclideanSpace ℂ (Fin 6) ↦
      Complex.exp ((θ : ℂ) * Complex.I) • z) h1
    rw [smul_smul, ← Complex.exp_add] at h2
    have hzero : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rwa [hzero, Complex.exp_zero, one_smul] at h2
  have hA0 : A0 = S + star S := by
    rw [A0, G0AdjMat_eq_cyclic_add_conjTranspose, map_add, ← Matrix.star_eq_conjTranspose, map_star]
  rw [hA0, add_apply, hS, hS_star, ← add_smul]
  congr 1
  rw [lamA0, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
  have hneg : -(θ : ℂ) * Complex.I = -((θ : ℂ) * Complex.I) := by ring
  rw [hneg]; ring

private def K0 : Set (ℝ × ℝ) := {(2, 2)} ∪ { p : ℝ × ℝ | p.2 = 100 }

private lemma not_isBounded_K0 : ¬ Bornology.IsBounded K0 := by
  intro hbdd
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall (0 : ℝ × ℝ)
  have hdist : dist (max R 0 + 1, (100 : ℝ)) (0, 0) ≤ R := hR (Or.inr rfl)
  rw [Prod.dist_eq, max_le_iff, dist_zero_right, Real.norm_eq_abs,
    abs_of_nonneg (by linarith [le_max_right R 0])] at hdist
  linarith [le_max_left R 0, hdist.1]

private lemma mem_K0_freq_iff (i : ℕ) (j : Fin 6) :
    ((lamB0 i)⁻¹, lamA0 j) ∈ K0 ↔ i = 0 ∧ j = 0 := by
  rcases lamA0_eval with ⟨h0, h1, h2, h3, h4, h5⟩
  constructor
  · rintro (heq | h100)
    · rw [Set.mem_singleton_iff, Prod.mk.injEq, lamB0_inv] at heq
      rcases heq with ⟨hi, hj⟩
      have hi0 : i = 0 := by
        rcases i with _ | m
        · rfl
        · exfalso
          have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ m := one_le_pow₀ (by norm_num)
          have hmul : (2 : ℝ) ^ (m + 1 + 1) = 4 * (2 : ℝ) ^ m := by
            rw [pow_succ, pow_succ]; ring
          linarith
      have hj0 : j = 0 := by
        fin_cases j
        · rfl
        · exfalso; change lamA0 1 = 2 at hj; linarith
        · exfalso; change lamA0 2 = 2 at hj; linarith
        · exfalso; change lamA0 3 = 2 at hj; linarith
        · exfalso; change lamA0 4 = 2 at hj; linarith
        · exfalso; change lamA0 5 = 2 at hj; linarith
      exact ⟨hi0, hj0⟩
    · exfalso
      have h100' : lamA0 j = 100 := h100
      have hle2 : lamA0 j ≤ 2 := by
        rw [lamA0]; linarith [Real.cos_le_one (2 * Real.pi * (j.val : ℝ) / 6)]
      linarith
  · rintro ⟨rfl, rfl⟩; left; simp [lamB0_inv, h0]

private lemma bandpassOp_K0_eq_convOp (α β : ℝ) :
    bandpassOp e0 ψ0 φ0 α β lamB0 lamA0 K0 =
      convOp e0 ψ0 φ0 α β (signalBasis e0 ψ0 φ0 α β (0, 0)) := by
  classical
  apply ContinuousLinearMap.ext; intro f
  apply (signalBasis e0 ψ0 φ0 α β).repr.injective; ext kl
  have hrepr : ∀ h : SignalSpace H0 (Fin 6),
      (signalBasis e0 ψ0 φ0 α β).repr h kl = hgfrftCoeff e0 ψ0 φ0 α β h kl := fun h ↦ by
    rw [HilbertBasis.repr_apply_apply, signalBasis_apply,
      LinearIsometryEquiv.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
      tenBasis_apply, hgfrftCoeff_def]
  rw [hrepr, hrepr, hgfrftCoeff_bandpassOp, hgfrftCoeff_convOp]
  have hcoeff0 : hgfrftCoeff e0 ψ0 φ0 α β (signalBasis e0 ψ0 φ0 α β (0, 0)) kl =
      if kl = (0, 0) then 1 else 0 := by
    rw [hgfrftCoeff_def, ← tenBasis_apply, signalBasis_apply,
      LinearIsometryEquiv.apply_symm_apply,
      orthonormal_iff_ite.mp (tenBasis e0 ψ0 φ0 α β).orthonormal kl (0, 0)]
  rw [hcoeff0]
  have hiff : ((lamB0 kl.1)⁻¹, lamA0 kl.2) ∈ K0 ↔ kl = (0, 0) := by
    rw [mem_K0_freq_iff, Prod.ext_iff]
  by_cases hkl : kl = (0, 0)
  · have hmem : ((lamB0 kl.1)⁻¹, lamA0 kl.2) ∈ K0 := hiff.mpr hkl
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, ite_eq_left_iff.mpr fun h ↦ absurd hkl h,
      one_mul]
  · have hnot : ((lamB0 kl.1)⁻¹, lamA0 kl.2) ∉ K0 := fun hm ↦ hkl (hiff.mp hm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, ite_eq_right_iff.mpr fun h ↦ absurd h hkl,
      zero_mul]

private lemma bandpassOp_K0_ne_zero (α β : ℝ) :
    bandpassOp e0 ψ0 φ0 α β lamB0 lamA0 K0 ≠ 0 := by
  classical
  intro hzero
  have h1 := congrArg (fun T : SignalSpace H0 (Fin 6) →L[ℂ] SignalSpace H0 (Fin 6) ↦
    T (signalBasis e0 ψ0 φ0 α β (0, 0))) hzero
  rw [bandpassOp_apply_signalBasis, zero_apply] at h1
  have hmem : ((lamB0 0)⁻¹, lamA0 0) ∈ K0 := (mem_K0_freq_iff 0 0).mpr ⟨rfl, rfl⟩
  rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h] at h1
  have hnorm := (signalBasis e0 ψ0 φ0 α β).orthonormal.1 (0, 0)
  rw [h1, norm_zero] at hnorm; norm_num at hnorm

private def L1 : SignalSpace H0 (Fin 6) →L[ℂ] SignalSpace H0 (Fin 6) :=
  convOp e0 ψ0 φ0 0 0 (signalBasis e0 ψ0 φ0 0 0 (0, 0))

private lemma L1_eq_bandpassOp_K0 : L1 = bandpassOp e0 ψ0 φ0 0 0 lamB0 lamA0 K0 :=
  (bandpassOp_K0_eq_convOp 0 0).symm

private lemma isSelfAdjoint_L1 : IsSelfAdjoint L1 := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, L1_eq_bandpassOp_K0]
  exact adjoint_bandpassOp e0 ψ0 φ0 0 0 lamB0 lamA0 K0

private lemma not_isSignalShiftInvariant_L1 : ¬ IsSignalShiftInvariant B0 A0 L1 := by
  classical
  intro hinv
  rw [isSignalShiftInvariant_iff, isShiftInvariant_iff] at hinv
  have hinner := congrArg (fun T : SignalTen H0 (Fin 6) →L[ℂ] SignalTen H0 (Fin 6) ↦
    ⟪tenBasis e0 ψ0 φ0 0 0 (0, 1), T (tenBasis e0 ψ0 φ0 0 0 (0, 0))⟫_ℂ) hinv.1
  simp only [ContinuousLinearMap.comp_apply] at hinner
  have hL1_00 : signalToTensorOp L1 (tenBasis e0 ψ0 φ0 0 0 (0, 0)) =
      tenBasis e0 ψ0 φ0 0 0 (0, 0) := by
    rw [signalToTensorOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change signalToTensorEquiv H0 (Fin 6)
        (L1 ((signalToTensorEquiv H0 (Fin 6)).symm (tenBasis e0 ψ0 φ0 0 0 (0, 0)))) = _
    rw [← signalBasis_apply, L1_eq_bandpassOp_K0, bandpassOp_apply_signalBasis]
    have hmem : ((lamB0 0)⁻¹, lamA0 0) ∈ K0 := (mem_K0_freq_iff 0 0).mpr ⟨rfl, rfl⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h, signalBasis_apply,
      LinearIsometryEquiv.apply_symm_apply]
  have hL1_01 : signalToTensorOp L1 (tenBasis e0 ψ0 φ0 0 0 (0, 1)) = 0 := by
    rw [signalToTensorOp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change signalToTensorEquiv H0 (Fin 6)
        (L1 ((signalToTensorEquiv H0 (Fin 6)).symm (tenBasis e0 ψ0 φ0 0 0 (0, 1)))) = _
    rw [← signalBasis_apply, L1_eq_bandpassOp_K0, bandpassOp_apply_signalBasis]
    have hnot : ((lamB0 0)⁻¹, lamA0 1) ∉ K0 := by
      rw [mem_K0_freq_iff]; rintro ⟨_, h10⟩; exact absurd h10 (by decide)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, map_zero]
  have hL1_adj : (signalToTensorOp L1).adjoint = signalToTensorOp L1 := by
    apply ContinuousLinearMap.ext; intro x; apply ext_inner_left ℂ; intro y
    rw [ContinuousLinearMap.adjoint_inner_right, signalToTensorOp_def,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    change ⟪signalToTensorEquiv H0 (Fin 6) (L1 ((signalToTensorEquiv H0 (Fin 6)).symm y)), x⟫_ℂ =
      ⟪y, signalToTensorEquiv H0 (Fin 6) (L1 ((signalToTensorEquiv H0 (Fin 6)).symm x))⟫_ℂ
    rw [← (signalToTensorEquiv H0 (Fin 6)).symm.inner_map_map,
      LinearIsometryEquiv.symm_apply_apply]
    conv_rhs =>
      rw [← (signalToTensorEquiv H0 (Fin 6)).symm.inner_map_map,
        LinearIsometryEquiv.symm_apply_apply]
    have hsa : L1.adjoint = L1 := by
      simpa only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] using isSelfAdjoint_L1
    rw [← ContinuousLinearMap.adjoint_inner_right, hsa]
  have hRhs : ⟪tenBasis e0 ψ0 φ0 0 0 (0, 1),
      signalToTensorOp L1 (shiftG A0 (tenBasis e0 ψ0 φ0 0 0 (0, 0)))⟫_ℂ = 0 := by
    rw [← ContinuousLinearMap.adjoint_inner_left, hL1_adj, hL1_01, inner_zero_left]
  have hLhs : ⟪tenBasis e0 ψ0 φ0 0 0 (0, 1),
      shiftG A0 (signalToTensorOp L1 (tenBasis e0 ψ0 φ0 0 0 (0, 0)))⟫_ℂ = 1 := by
    rw [hL1_00, tenBasis_apply, tenBasis_apply, psiRot_zero_apply, phiRot_zero_apply,
      phiRot_zero_apply, shiftG_def, HilbertTensorProduct.map_tmulH,
      ContinuousLinearMap.id_apply, inner_tmulH]
    have he : ⟪e0 0, e0 0⟫_ℂ = 1 := by simpa using orthonormal_iff_ite.mp e0.orthonormal 0 0
    have hA : ⟪EuclideanSpace.basisFun (Fin 6) ℂ 1,
        A0 (EuclideanSpace.basisFun (Fin 6) ℂ 0)⟫_ℂ = 1 := by
      rw [EuclideanSpace.basisFun_inner, A0, Matrix.toEuclideanCLM_apply_apply]
      have hsum : (∑ j : Fin 6, G0.adjMatrix ℂ 1 j * EuclideanSpace.basisFun (Fin 6) ℂ 0 j) =
          G0.adjMatrix ℂ 1 0 := by simp [EuclideanSpace.basisFun_apply]
      rw [hsum, SimpleGraph.adjMatrix_apply]
      have hadj : G0.Adj 1 0 := Or.inl (by decide)
      simp [hadj]
    rw [he, hA, mul_one]
  rw [hLhs, hRhs] at hinner
  exact one_ne_zero hinner

private def w2 : SignalTen H0 (Fin 6) :=
  tmulH ℂ (ψ0 0) (φ0 1) + tmulH ℂ (ψ0 1) (φ0 0)

private def L2Ten : SignalTen H0 (Fin 6) →L[ℂ] SignalTen H0 (Fin 6) :=
  ContinuousLinearMap.smulRight (innerSL ℂ w2) w2

private def L2 : SignalSpace H0 (Fin 6) →L[ℂ] SignalSpace H0 (Fin 6) :=
  ((signalToTensorEquiv H0 (Fin 6)).symm : SignalTen H0 (Fin 6) →L[ℂ] SignalSpace H0 (Fin 6)) ∘L
    L2Ten ∘L
    (signalToTensorEquiv H0 (Fin 6) : SignalSpace H0 (Fin 6) →L[ℂ] SignalTen H0 (Fin 6))

private lemma signalToTensorOp_L2 : signalToTensorOp L2 = L2Ten := by
  apply ContinuousLinearMap.ext; intro z
  rw [signalToTensorOp_def, L2]; simp only [ContinuousLinearMap.comp_apply]
  change signalToTensorEquiv H0 (Fin 6) ((signalToTensorEquiv H0 (Fin 6)).symm
    (L2Ten (signalToTensorEquiv H0 (Fin 6) ((signalToTensorEquiv H0 (Fin 6)).symm z)))) = L2Ten z
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply]

private lemma isSelfAdjoint_L2 : IsSelfAdjoint L2 := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro f g; change ⟪L2 f, g⟫_ℂ = ⟪f, L2 g⟫_ℂ
  rw [← (signalToTensorEquiv H0 (Fin 6)).inner_map_map,
    ← (signalToTensorEquiv H0 (Fin 6)).inner_map_map]
  have hmap : ∀ h : SignalSpace H0 (Fin 6),
      signalToTensorEquiv H0 (Fin 6) (L2 h) = L2Ten (signalToTensorEquiv H0 (Fin 6) h) := fun h ↦ by
    change signalToTensorEquiv H0 (Fin 6) ((signalToTensorEquiv H0 (Fin 6)).symm
      (L2Ten (signalToTensorEquiv H0 (Fin 6) h))) = _
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hmap f, hmap g]
  simp only [L2Ten, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    inner_smul_left, inner_smul_right, inner_conj_symm]; ring

private lemma isSignalWeaklyShiftInvariant_L2 : IsSignalWeaklyShiftInvariant B0 A0 L2 := by
  rw [isSignalWeaklyShiftInvariant_iff, signalToTensorOp_L2, isWeaklyShiftInvariant_iff]
  rcases lamA0_eval with ⟨hA0, hA1, _, _, _, _⟩
  have hjoint_w : jointShift B0 A0 w2 = ((1 / 2 : ℝ) : ℂ) • w2 := by
    rw [w2, map_add, jointShift_def, HilbertTensorProduct.map_tmulH,
      HilbertTensorProduct.map_tmulH, B0_apply_psi0, B0_apply_psi0, A0_apply_phi0,
      A0_apply_phi0, hA0, hA1, tmulH_smul_left, tmulH_smul_right, tmulH_smul_left,
      tmulH_smul_right, smul_smul, smul_smul, smul_add]
    congr 1 <;> (congr 1; simp only [lamB0]; push_cast; ring)
  have hjoint_adj : (jointShift B0 A0).adjoint = jointShift B0 A0 := by
    rw [jointShift_def, HilbertTensorProduct.adjoint_map]
    have hBa : B0.adjoint = B0 := by
      simpa only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] using isSelfAdjoint_B0
    have hAa : A0.adjoint = A0 := by
      simpa only [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint] using isSelfAdjoint_A0
    rw [hBa, hAa]
  apply ContinuousLinearMap.ext; intro z
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  simp only [L2Ten, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, map_smul, hjoint_w]
  rw [← ContinuousLinearMap.adjoint_inner_left, hjoint_adj, hjoint_w, inner_smul_left,
    Complex.conj_ofReal, smul_smul, mul_comm]

private lemma not_isSignalShiftInvariant_L2 : ¬ IsSignalShiftInvariant B0 A0 L2 := by
  intro hinv
  rw [isSignalShiftInvariant_iff, signalToTensorOp_L2, isShiftInvariant_iff] at hinv
  rcases lamA0_eval with ⟨hA0, hA1, _, _, _, _⟩
  let v : SignalTen H0 (Fin 6) := tmulH ℂ (ψ0 0) (φ0 1)
  let u : SignalTen H0 (Fin 6) := tmulH ℂ (ψ0 1) (φ0 0)
  have hinner := congrArg (fun T : SignalTen H0 (Fin 6) →L[ℂ] SignalTen H0 (Fin 6) ↦
    ⟪u, T v⟫_ℂ) hinv.1
  simp only [ContinuousLinearMap.comp_apply] at hinner
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    change ⟪tmulH ℂ (ψ0 0) (φ0 1), tmulH ℂ (ψ0 0) (φ0 1)⟫_ℂ = 1
    rw [inner_tmulH, orthonormal_iff_ite.mp ψ0.orthonormal,
      orthonormal_iff_ite.mp φ0.orthonormal]; simp
  have huu : ⟪u, u⟫_ℂ = 1 := by
    change ⟪tmulH ℂ (ψ0 1) (φ0 0), tmulH ℂ (ψ0 1) (φ0 0)⟫_ℂ = 1
    rw [inner_tmulH, orthonormal_iff_ite.mp ψ0.orthonormal,
      orthonormal_iff_ite.mp φ0.orthonormal]; simp
  have huv : ⟪u, v⟫_ℂ = 0 := by
    change ⟪tmulH ℂ (ψ0 1) (φ0 0), tmulH ℂ (ψ0 0) (φ0 1)⟫_ℂ = 0
    rw [inner_tmulH, orthonormal_iff_ite.mp ψ0.orthonormal]; simp
  have hShift_v : shiftG A0 v = v := by
    simp [v, shiftG_def, HilbertTensorProduct.map_tmulH, A0_apply_phi0, hA1]
  have hShift_u : shiftG A0 u = (2 : ℂ) • u := by
    simp [u, shiftG_def, HilbertTensorProduct.map_tmulH, A0_apply_phi0, hA0, tmulH_smul_right]
  have hwv : ⟪w2, v⟫_ℂ = 1 := by change ⟪v + u, v⟫_ℂ = 1; rw [inner_add_left, hvv, huv, add_zero]
  have huw : ⟪u, w2⟫_ℂ = 1 := by change ⟪u, v + u⟫_ℂ = 1; rw [inner_add_right, huv, huu, zero_add]
  have hL2v : L2Ten v = w2 := by
    simp [L2Ten, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hwv]
  have hLhs : ⟪u, shiftG A0 (L2Ten v)⟫_ℂ = 2 := by
    rw [hL2v]; change ⟪u, shiftG A0 (v + u)⟫_ℂ = 2
    rw [map_add, hShift_v, hShift_u, inner_add_right, inner_smul_right, huv, huu]; ring
  have hRhs : ⟪u, L2Ten (shiftG A0 v)⟫_ℂ = 1 := by rw [hShift_v, hL2v, huw]
  rw [hLhs, hRhs] at hinner; norm_num at hinner

/-- Unconditional standing-hypothesis non-vacuity witness: there exists an infinite-dimensional
separable complex Hilbert space `H`, a nonempty finite simple graph `G`, distinct reference and
eigenbases `e, ψ` of `H`, eigenbasis `φ` of `ℂ^V`, a compact self-adjoint injective operator `B`
with real eigenvalues `lamB`, and the self-adjoint adjacency operator `A` of `G` with eigenbasis
`φ` and real eigenvalues `lamA`. -/
theorem exists_intended_domain_witness :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : TopologicalSpace.SeparableSpace H) (ιH V : Type) (_ : Fintype V) (_ : DecidableEq V)
      (_ : Nonempty V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (e ψ : HilbertBasis ιH ℂ H)
      (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (B : H →L[ℂ] H) (lamB : ιH → ℝ)
      (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ),
      ¬ FiniteDimensional ℂ H ∧ e ≠ ψ ∧ IsCompactOperator B ∧ IsSelfAdjoint B ∧
      Function.Injective B ∧ (∀ i, B (ψ i) = (lamB i : ℂ) • ψ i) ∧
      (∀ c : ℝ, 0 < c → { i : ιH | c ≤ |lamB i| }.Finite) ∧ (∀ i, lamB i ≠ 0) ∧
      A = Matrix.toEuclideanCLM (𝕜 := ℂ) (G.adjMatrix ℂ) ∧ IsSelfAdjoint A ∧
      (∀ j, A (φ j) = (lamA j : ℂ) • φ j) :=
  ⟨H0, inferInstance, inferInstance, inferInstance, separableSpace_H0,
    ℕ, Fin 6, inferInstance, inferInstance, inferInstance,
    G0, instDecRelG0, e0, ψ0, φ0, B0, lamB0, A0, lamA0,
    not_finiteDimensional_H0, e0_ne_psi0, isCompactOperator_B0, isSelfAdjoint_B0, injective_B0,
    B0_apply_psi0, finite_lamB0_ge, lamB0_ne_zero, rfl, isSelfAdjoint_A0, A0_apply_phi0⟩

/-- Refutation of Theorem 2 Part 1 (`bare_jrnl_new_sample4.tex`, line 560): under all standing
hypotheses (even when `L` is self-adjoint), having every rotated basis vector
`signalBasis e ψ φ α β ij` as an eigenvector of `L` does not imply shift-invariance with respect to
`(B, A)`. See `Papers/arxiv_2403_10527/README.md` (`## Formalization Notes`). -/
theorem not_thm2_part1_shiftInvariant_of_signalBasis_eigenvectors :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (ιH V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (e ψ : HilbertBasis ιH ℂ H)
        (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (B : H →L[ℂ] H) (lamB : ιH → ℝ)
        (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ),
        ¬ FiniteDimensional ℂ H → IsCompactOperator B → IsSelfAdjoint B → Function.Injective B →
        (∀ i, B (ψ i) = (lamB i : ℂ) • ψ i) →
        A = Matrix.toEuclideanCLM (𝕜 := ℂ) (G.adjMatrix ℂ) →
        IsSelfAdjoint A → (∀ j, A (φ j) = (lamA j : ℂ) • φ j) →
        ∀ (α β : ℝ) (L : SignalSpace H V →L[ℂ] SignalSpace H V), IsSelfAdjoint L →
          (∀ ij : ιH × V, ∃ μ : ℂ,
            L (signalBasis e ψ φ α β ij) = μ • signalBasis e ψ φ α β ij) →
          IsSignalShiftInvariant B A L) := by
  intro hthm
  have : TopologicalSpace.SeparableSpace H0 := separableSpace_H0
  exact not_isSignalShiftInvariant_L1 <|
    hthm H0 ℕ (Fin 6) G0 e0 ψ0 φ0 B0 lamB0 A0 lamA0
      not_finiteDimensional_H0 isCompactOperator_B0 isSelfAdjoint_B0 injective_B0
      B0_apply_psi0 rfl isSelfAdjoint_A0 A0_apply_phi0 0 0 L1 isSelfAdjoint_L1
      fun ij ↦ ⟨hgfrftCoeff e0 ψ0 φ0 0 0 (signalBasis e0 ψ0 φ0 0 0 (0, 0)) ij,
        convOp_apply_signalBasis e0 ψ0 φ0 0 0 (signalBasis e0 ψ0 φ0 0 0 (0, 0)) ij⟩

/-- Refutation of Theorem 2 Part 2 (`bare_jrnl_new_sample4.tex`, line 561): under all standing
hypotheses, a self-adjoint weakly shift-invariant filter need not be shift-invariant when the joint
spectrum `λ_B(i) λ_A(j)` has collisions. See `Papers/arxiv_2403_10527/README.md`
(`## Formalization Notes`). -/
theorem not_thm2_part2_selfAdjoint_weaklyShiftInvariant_iff_shiftInvariant :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (ιH V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (ψ : HilbertBasis ιH ℂ H)
        (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (B : H →L[ℂ] H) (lamB : ιH → ℝ)
        (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ),
        ¬ FiniteDimensional ℂ H → IsCompactOperator B → IsSelfAdjoint B → Function.Injective B →
        (∀ i, B (ψ i) = (lamB i : ℂ) • ψ i) →
        A = Matrix.toEuclideanCLM (𝕜 := ℂ) (G.adjMatrix ℂ) →
        IsSelfAdjoint A → (∀ j, A (φ j) = (lamA j : ℂ) • φ j) →
        ∀ (L : SignalSpace H V →L[ℂ] SignalSpace H V), IsSelfAdjoint L →
          (IsSignalWeaklyShiftInvariant B A L ↔ IsSignalShiftInvariant B A L)) := by
  intro hthm
  have : TopologicalSpace.SeparableSpace H0 := separableSpace_H0
  have hiff := hthm H0 ℕ (Fin 6) G0 ψ0 φ0 B0 lamB0 A0 lamA0
    not_finiteDimensional_H0 isCompactOperator_B0 isSelfAdjoint_B0 injective_B0
    B0_apply_psi0 rfl isSelfAdjoint_A0 A0_apply_phi0 L2 isSelfAdjoint_L2
  exact not_isSignalShiftInvariant_L2 (hiff.mp isSignalWeaklyShiftInvariant_L2)

/-- Refutation of the Section IV.2 convolution shift-invariance claim
(`bare_jrnl_new_sample4.tex`, line 586): under all standing hypotheses, fractional-order
convolution filters `convOp e ψ φ α β g` are not in general shift-invariant with respect to
`(B, A)`. See `Papers/arxiv_2403_10527/README.md` (`## Formalization Notes`). -/
theorem not_convOp_shiftInvariant :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (ιH V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (e ψ : HilbertBasis ιH ℂ H)
        (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (B : H →L[ℂ] H) (lamB : ιH → ℝ)
        (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ),
        ¬ FiniteDimensional ℂ H → IsCompactOperator B → IsSelfAdjoint B → Function.Injective B →
        (∀ i, B (ψ i) = (lamB i : ℂ) • ψ i) →
        A = Matrix.toEuclideanCLM (𝕜 := ℂ) (G.adjMatrix ℂ) →
        IsSelfAdjoint A → (∀ j, A (φ j) = (lamA j : ℂ) • φ j) →
        ∀ (α β : ℝ) (g : SignalSpace H V),
          IsSignalShiftInvariant B A (convOp e ψ φ α β g)) := by
  intro hthm
  have : TopologicalSpace.SeparableSpace H0 := separableSpace_H0
  exact not_isSignalShiftInvariant_L1 <|
    hthm H0 ℕ (Fin 6) G0 e0 ψ0 φ0 B0 lamB0 A0 lamA0
      not_finiteDimensional_H0 isCompactOperator_B0 isSelfAdjoint_B0 injective_B0
      B0_apply_psi0 rfl isSelfAdjoint_A0 A0_apply_phi0 0 0
      (signalBasis e0 ψ0 φ0 0 0 (0, 0))

/-- Refutation of the first clause of the Section IV.3 Bandpass Filter Theorem
(`bare_jrnl_new_sample4.tex`, lines 628–630): under all standing hypotheses, the fractional
bandpass filter `bandpassOp e ψ φ α β lamB lamA K` is not in general shift-invariant with respect
to `(B, A)`. See `Papers/arxiv_2403_10527/README.md` (`## Formalization Notes`). -/
theorem not_bandpass_thm_shiftInvariant :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (ιH V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (e ψ : HilbertBasis ιH ℂ H)
        (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (B : H →L[ℂ] H) (lamB : ιH → ℝ)
        (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ),
        ¬ FiniteDimensional ℂ H → IsCompactOperator B → IsSelfAdjoint B → Function.Injective B →
        (∀ i, B (ψ i) = (lamB i : ℂ) • ψ i) →
        A = Matrix.toEuclideanCLM (𝕜 := ℂ) (G.adjMatrix ℂ) →
        IsSelfAdjoint A → (∀ j, A (φ j) = (lamA j : ℂ) • φ j) →
        ∀ (α β : ℝ) (K : Set (ℝ × ℝ)),
          IsSignalShiftInvariant B A (bandpassOp e ψ φ α β lamB lamA K)) := by
  intro hthm
  have : TopologicalSpace.SeparableSpace H0 := separableSpace_H0
  have hinv := hthm H0 ℕ (Fin 6) G0 e0 ψ0 φ0 B0 lamB0 A0 lamA0
    not_finiteDimensional_H0 isCompactOperator_B0 isSelfAdjoint_B0 injective_B0
    B0_apply_psi0 rfl isSelfAdjoint_A0 A0_apply_phi0 0 0 K0
  rw [← L1_eq_bandpassOp_K0] at hinv
  exact not_isSignalShiftInvariant_L1 hinv

/-- Refutation of the second clause of the Section IV.3 Bandpass Filter Theorem even at
`(α, β) = (1, 1)` and for nonzero bandpass filters (`bare_jrnl_new_sample4.tex`, lines 628–630):
an unbounded subset `K ⊆ ℝ × ℝ` can intersect the discrete joint spectrum in a finite nonempty set,
so `bandpassOp` can be a nonzero convolution filter without `K` being bounded. See
`Papers/arxiv_2403_10527/README.md` (`## Formalization Notes`). -/
theorem not_bandpass_thm_convOp_iff_bounded_one_one :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (ιH V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (e ψ : HilbertBasis ιH ℂ H)
        (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (B : H →L[ℂ] H) (lamB : ιH → ℝ)
        (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ),
        ¬ FiniteDimensional ℂ H → IsCompactOperator B → IsSelfAdjoint B → Function.Injective B →
        (∀ i, B (ψ i) = (lamB i : ℂ) • ψ i) →
        A = Matrix.toEuclideanCLM (𝕜 := ℂ) (G.adjMatrix ℂ) →
        IsSelfAdjoint A → (∀ j, A (φ j) = (lamA j : ℂ) • φ j) →
        ∀ (K : Set (ℝ × ℝ)), bandpassOp e ψ φ 1 1 lamB lamA K ≠ 0 →
          ((∃ g : SignalSpace H V,
              bandpassOp e ψ φ 1 1 lamB lamA K = convOp e ψ φ 1 1 g) ↔
            Bornology.IsBounded K)) := by
  intro hthm
  have : TopologicalSpace.SeparableSpace H0 := separableSpace_H0
  have hiff := hthm H0 ℕ (Fin 6) G0 e0 ψ0 φ0 B0 lamB0 A0 lamA0
    not_finiteDimensional_H0 isCompactOperator_B0 isSelfAdjoint_B0 injective_B0
    B0_apply_psi0 rfl isSelfAdjoint_A0 A0_apply_phi0 K0 (bandpassOp_K0_ne_zero 1 1)
  exact not_isBounded_K0 <|
    hiff.mp ⟨signalBasis e0 ψ0 φ0 1 1 (0, 0), bandpassOp_K0_eq_convOp 1 1⟩

/-- Refutation of the second clause of the Section IV.3 Bandpass Filter Theorem
(`bare_jrnl_new_sample4.tex`, lines 628–630): under all standing hypotheses, being a convolution
filter is not equivalent to boundedness of `K`. See `Papers/arxiv_2403_10527/README.md`
(`## Formalization Notes`). -/
theorem not_bandpass_thm_convOp_iff_bounded :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (ιH V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (e ψ : HilbertBasis ιH ℂ H)
        (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (B : H →L[ℂ] H) (lamB : ιH → ℝ)
        (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ),
        ¬ FiniteDimensional ℂ H → IsCompactOperator B → IsSelfAdjoint B → Function.Injective B →
        (∀ i, B (ψ i) = (lamB i : ℂ) • ψ i) →
        A = Matrix.toEuclideanCLM (𝕜 := ℂ) (G.adjMatrix ℂ) →
        IsSelfAdjoint A → (∀ j, A (φ j) = (lamA j : ℂ) • φ j) →
        ∀ (α β : ℝ) (K : Set (ℝ × ℝ)),
          (∃ g : SignalSpace H V,
            bandpassOp e ψ φ α β lamB lamA K = convOp e ψ φ α β g) ↔
          Bornology.IsBounded K) := by
  intro hthm
  exact not_bandpass_thm_convOp_iff_bounded_one_one fun H _ _ _ _ ιH V _ _ _ G _ e ψ φ B lamB A lamA
    hinf hBc hBs hBi hBeig hAadj hAs hAeig K _ ↦
    hthm H ιH V G e ψ φ B lamB A lamA hinf hBc hBs hBi hBeig hAadj hAs hAeig 1 1 K

/-- Refutation of the combined Section IV.3 Bandpass Filter Theorem
(`bare_jrnl_new_sample4.tex`, lines 628–630): under all standing hypotheses, the conjunction of
shift-invariance and the convolution-versus-boundedness equivalence for `bandpassOp` fails.
See `Papers/arxiv_2403_10527/README.md` (`## Formalization Notes`). -/
theorem not_bandpass_thm_shiftInvariant_and_convOp_iff_bounded :
    ¬ (∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [TopologicalSpace.SeparableSpace H] (ιH V : Type) [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj] (e ψ : HilbertBasis ιH ℂ H)
        (φ : OrthonormalBasis V ℂ (EuclideanSpace ℂ V)) (B : H →L[ℂ] H) (lamB : ιH → ℝ)
        (A : EuclideanSpace ℂ V →L[ℂ] EuclideanSpace ℂ V) (lamA : V → ℝ),
        ¬ FiniteDimensional ℂ H → IsCompactOperator B → IsSelfAdjoint B → Function.Injective B →
        (∀ i, B (ψ i) = (lamB i : ℂ) • ψ i) →
        A = Matrix.toEuclideanCLM (𝕜 := ℂ) (G.adjMatrix ℂ) →
        IsSelfAdjoint A → (∀ j, A (φ j) = (lamA j : ℂ) • φ j) →
        ∀ (α β : ℝ) (K : Set (ℝ × ℝ)),
          IsSignalShiftInvariant B A (bandpassOp e ψ φ α β lamB lamA K) ∧
          ((∃ g : SignalSpace H V,
              bandpassOp e ψ φ α β lamB lamA K = convOp e ψ φ α β g) ↔
            Bornology.IsBounded K)) := by
  intro hthm
  exact not_bandpass_thm_shiftInvariant fun H _ _ _ _ ιH V _ _ _ G _ e ψ φ B lamB A lamA
    hinf hBc hBs hBi hBeig hAadj hAs hAeig α β K ↦
    (hthm H ιH V G e ψ φ B lamB A lamA hinf hBc hBs hBi hBeig hAadj hAs hAeig α β K).1

end Papers.arxiv_2403_10527
