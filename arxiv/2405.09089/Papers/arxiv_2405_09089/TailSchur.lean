module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: ['Hideto Nakashima'], "An example of
   homogeneous cones whose basic relative invariant has maximal degree", arXiv:2405.09089 (v1),
   https://arxiv.org/abs/2405.09089. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_09089.ConeProperties
public import Papers.arxiv_2405_09089.PolyDefs
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Geometric and Polynomial Schur Complements for Ishi Systems

This module constructs the geometric Schur-complement map `IshiSystem.tailSchurMap` and polynomial
Schur-complement homomorphism `IshiSystem.tailSchurAlgHom` along block `0` of `S : IshiSystem (r+1)`
(Nakashima, arXiv:2405.09089v1, Section 2), using standard Lean axioms only:

- Continuity and open-set identity principle for `evalPoly`.
- Block-Cholesky positivity characterization `mem_cone_iff_tailSchurMap` and `lowerGroup`
  equivariance `tailSchurMap_conj_isLowerMat`.
- Polynomial Schur-complement homomorphism `tailSchurAlgHom`, companion endomorphisms
  `splitSchurPhi`, `splitSchurPsi`, `splitSchurTheta`, homogeneity doubling, and injectivity.
-/

public section

namespace Papers.arxiv_2405_09089

open Matrix
open scoped BigOperators Matrix

section WeightedHomogeneous
private lemma isHomogeneous_aeval_weighted {σ τ : Type*} {P : MvPolynomial σ ℝ} {d k : ℕ}
    (f : σ → MvPolynomial τ ℝ) (hf : ∀ i, (f i).IsHomogeneous k) (hP : P.IsHomogeneous d) :
    (MvPolynomial.aeval f P).IsHomogeneous (k * d) := by
  classical
  rw [P.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm => ?_
  have hdeg : ∑ i ∈ m.support, m i = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, map_finsuppProd, MvPolynomial.aeval_C,
    MvPolynomial.algebraMap_eq]
  simp only [map_pow, MvPolynomial.aeval_X]
  have hprod : (m.prod fun i e => (f i) ^ e).IsHomogeneous (k * ∑ i ∈ m.support, m i) := by
    change (∏ i ∈ m.support, (f i) ^ m i).IsHomogeneous (k * ∑ i ∈ m.support, m i)
    induction m.support using Finset.induction_on with
    | empty => simpa using MvPolynomial.isHomogeneous_one τ ℝ
    | insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, mul_add]
      have hpow : ((f i) ^ m i).IsHomogeneous (k * m i) := by
        simpa [mul_comm] using (hf i).pow (m i)
      exact hpow.mul ih
  rw [hdeg] at hprod
  exact hprod.C_mul _

end WeightedHomogeneous

/-! ### Section 2: Geometric and Polynomial Schur Complement along Block `0` -/

namespace IshiSystem

section AnalyticalHelpers

variable {r : ℕ} (S : IshiSystem r)

/-- Evaluation of any multivariate coordinate polynomial `P` is continuous on `S.ambientSpace`. -/
theorem continuous_evalPoly (P : MvPolynomial S.CoordIdx ℝ) : Continuous (S.evalPoly P) := by
  have hfun : S.evalPoly P = fun x => MvPolynomial.eval (S.coordBasis.equivFun x) P := by
    ext x; rw [S.evalPoly_def]; rfl
  rw [hfun]
  clear hfun
  have hlin : Continuous S.coordBasis.equivFun.toLinearMap :=
    S.coordBasis.equivFun.toLinearMap.continuous_of_finiteDimensional
  have hcont_eval : Continuous (fun f : S.CoordIdx → ℝ => MvPolynomial.eval f P) := by
    induction P using MvPolynomial.induction_on with
    | C a =>
      have : (fun f : S.CoordIdx → ℝ => MvPolynomial.eval f (MvPolynomial.C a)) = fun _ => a := by
        ext f; simp
      rw [this]; exact continuous_const
    | add p q hp hq =>
      have : (fun f : S.CoordIdx → ℝ => MvPolynomial.eval f (p + q)) =
          fun f => MvPolynomial.eval f p + MvPolynomial.eval f q := by
        ext f; simp
      rw [this]; exact hp.add hq
    | mul_X p i hp =>
      have : (fun f : S.CoordIdx → ℝ => MvPolynomial.eval f (p * MvPolynomial.X i)) =
          fun f => MvPolynomial.eval f p * f i := by
        ext f; simp
      rw [this]; exact hp.mul (continuous_apply i)
  exact hcont_eval.comp hlin

private lemma infinite_Ioo_of_pos (a δ : ℝ) (hδ : 0 < δ) :
    (Set.Ioo (a - δ) (a + δ)).Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => a + (δ / 2) / ((n : ℝ) + 1)) ?_ ?_
  · intro m n hmn
    have hm : 0 < (m : ℝ) + 1 := by positivity
    have hn : 0 < (n : ℝ) + 1 := by positivity
    have h1 : (δ / 2) / ((m : ℝ) + 1) = (δ / 2) / ((n : ℝ) + 1) := by linarith
    have h2 : (m : ℝ) + 1 = (n : ℝ) + 1 := by
      field_simp [hδ.ne'] at h1
      linarith
    have h3 : (m : ℝ) = (n : ℝ) := by linarith
    exact Nat.cast_injective h3
  · intro n
    rw [Set.mem_Ioo]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by
      have : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    have hpos : 0 < (δ / 2) / ((n : ℝ) + 1) := div_pos (half_pos hδ) (by linarith)
    have hle : (δ / 2) / ((n : ℝ) + 1) ≤ δ / 2 := div_le_self (half_pos hδ).le hn1
    constructor <;> linarith

/-- Identity principle: a coordinate polynomial vanishing on a nonempty open subset of
`S.ambientSpace` is identically zero. -/
theorem eq_zero_of_evalPoly_eq_zero_on_open {P : MvPolynomial S.CoordIdx ℝ}
    {U : Set S.ambientSpace} (hU : IsOpen U) (hne : U.Nonempty)
    (h0 : ∀ x ∈ U, S.evalPoly P x = 0) : P = 0 := by
  obtain ⟨x₀, hx₀⟩ := hne
  let e := S.coordBasis.equivFun
  have hcont : Continuous e.symm.toLinearMap :=
    e.symm.toLinearMap.continuous_of_finiteDimensional
  have hopen : IsOpen (e.symm ⁻¹' U) := hU.preimage hcont
  let f₀ : S.CoordIdx → ℝ := e x₀
  have hf₀ : f₀ ∈ e.symm ⁻¹' U := by
    change e.symm (e x₀) ∈ U
    simpa using hx₀
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen f₀ hf₀
  let s : S.CoordIdx → Set ℝ := fun c => Set.Ioo (f₀ c - ε / 2) (f₀ c + ε / 2)
  have hs : ∀ c, (s c).Infinite := fun c => infinite_Ioo_of_pos (f₀ c) (ε / 2) (half_pos hε)
  refine MvPolynomial.funext_set s hs fun f hf => ?_
  rw [map_zero]
  have hmem_ball : f ∈ Metric.ball f₀ ε := by
    rw [Metric.mem_ball, dist_pi_lt_iff hε]
    intro c
    have hfc : f c ∈ Set.Ioo (f₀ c - ε / 2) (f₀ c + ε / 2) := hf c (Set.mem_univ c)
    rw [Real.dist_eq, abs_lt]
    rw [Set.mem_Ioo] at hfc
    constructor <;> linarith
  have hx : e.symm f ∈ U := hball hmem_ball
  have heval := h0 (e.symm f) hx
  rw [S.evalPoly_def] at heval
  have hrepr : (S.coordBasis.repr (e.symm f) : S.CoordIdx → ℝ) = f := by
    change e (e.symm f) = f
    exact e.apply_symm_apply f
  rwa [hrepr] at heval

end AnalyticalHelpers

section TailSchur

variable {r : ℕ} (S : IshiSystem (r + 1))

/-- Linear equivalence (definitional identity) between `S.space k.succ j.succ _` and
`S.tail.space k j hjk`. -/
@[expose] def tailSpaceEquiv {k j : Fin r} (hjk : j < k) :
    S.space k.succ j.succ (Fin.succ_lt_succ_iff.mpr hjk) ≃ₗ[ℝ] S.tail.space k j hjk :=
  LinearEquiv.refl ℝ _

/-- Geometric Schur-complement map `S.ambientSpace → S.tail.ambientSpace` multiplying the
Schur complement of block `0` by `x_0 = S.diagVal x 0`. -/
noncomputable def tailSchurMap (x : S.ambientSpace) : S.tail.ambientSpace :=
  S.tail.mkAmbient
    (fun k => S.diagVal x 0 * S.diagVal x k.succ -
      S.blockInner (Fin.succ_pos k) (S.offBlock x (Fin.succ_pos k))
        (S.offBlock x (Fin.succ_pos k)))
    (fun {k j} hjk =>
      let hjk' : j.succ < k.succ := Fin.succ_lt_succ_iff.mpr hjk
      S.tailSpaceEquiv hjk
        (S.diagVal x 0 • S.offBlock x hjk' -
          ⟨(S.offBlock x (Fin.succ_pos k)).1 * (S.offBlock x (Fin.succ_pos j)).1ᵀ,
            S.v2 (Fin.succ_pos j) hjk' (S.offBlock x (Fin.succ_pos k)).2
              (S.offBlock x (Fin.succ_pos j)).2⟩))

@[simp]
theorem diagVal_tailSchurMap (x : S.ambientSpace) (k : Fin r) :
    S.tail.diagVal (S.tailSchurMap x) k =
      S.diagVal x 0 * S.diagVal x k.succ -
        S.blockInner (Fin.succ_pos k) (S.offBlock x (Fin.succ_pos k))
          (S.offBlock x (Fin.succ_pos k)) := by
  dsimp only [tailSchurMap]
  exact S.tail.diagVal_mkAmbient _ _ k

@[simp]
theorem offBlock_tailSchurMap (x : S.ambientSpace) {k j : Fin r} (hjk : j < k) :
    S.tail.offBlock (S.tailSchurMap x) hjk =
      S.tailSpaceEquiv hjk
        (S.diagVal x 0 • S.offBlock x (Fin.succ_lt_succ_iff.mpr hjk) -
          ⟨(S.offBlock x (Fin.succ_pos k)).1 * (S.offBlock x (Fin.succ_pos j)).1ᵀ,
            S.v2 (Fin.succ_pos j) (Fin.succ_lt_succ_iff.mpr hjk)
              (S.offBlock x (Fin.succ_pos k)).2 (S.offBlock x (Fin.succ_pos j)).2⟩) := by
  dsimp only [tailSchurMap]
  exact S.tail.offBlock_mkAmbient _ _ hjk

/-- Action of `tailSchurMap` on diagonal elements `S.diagElem d`. -/
theorem tailSchurMap_diagElem (d : Fin (r + 1) → ℝ) :
    S.tailSchurMap (S.diagElem d) = S.tail.diagElem (fun m => d 0 * d m.succ) := by
  apply S.tail.ambientSpace_ext
  · intro m
    rw [S.diagVal_tailSchurMap, S.tail.diagVal_diagElem, S.diagVal_diagElem, S.diagVal_diagElem,
      S.offBlock_diagElem, S.blockInner_zero_left, sub_zero]
  · intro k j hjk
    rw [S.offBlock_tailSchurMap, S.tail.offBlock_diagElem, S.offBlock_diagElem, S.offBlock_diagElem,
      S.offBlock_diagElem, smul_zero]
    apply (S.tailSpaceEquiv hjk).symm.injective
    rw [LinearEquiv.symm_apply_apply, map_zero]
    apply Subtype.ext
    simp

theorem blockMat_tailSchurMap (x : S.ambientSpace) (k j : Fin r) :
    blockMat (S.tailSchurMap x).1 k j =
      S.diagVal x 0 • blockMat x.1 k.succ j.succ -
        blockMat x.1 k.succ 0 * (blockMat x.1 j.succ 0)ᵀ := by
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [← S.tail.coe_offBlock _ hjk, S.offBlock_tailSchurMap]
    ext a b
    change (S.diagVal x 0 • S.offBlock x (Fin.succ_lt_succ_iff.mpr hjk) -
        ⟨(S.offBlock x (Fin.succ_pos k)).1 * (S.offBlock x (Fin.succ_pos j)).1ᵀ,
          S.v2 (Fin.succ_pos j) (Fin.succ_lt_succ_iff.mpr hjk)
            (S.offBlock x (Fin.succ_pos k)).2 (S.offBlock x (Fin.succ_pos j)).2⟩).1 a b = _
    simp only [Submodule.coe_sub, SetLike.val_smul, S.coe_offBlock]
  · rw [S.tail.blockMat_diag_eq, S.diagVal_tailSchurMap, S.blockMat_diag_eq x j.succ,
      ← S.coe_offBlock x (Fin.succ_pos j), S.mul_transpose_self_eq (Fin.succ_pos j),
      smul_smul, sub_smul]
    rfl
  · rw [S.tail.blockMat_upper_eq _ hkj, S.offBlock_tailSchurMap,
      S.blockMat_upper_eq x (Fin.succ_lt_succ_iff.mpr hkj)]
    ext a b
    change ((S.diagVal x 0 • S.offBlock x (Fin.succ_lt_succ_iff.mpr hkj) -
        ⟨(S.offBlock x (Fin.succ_pos j)).1 * (S.offBlock x (Fin.succ_pos k)).1ᵀ,
          S.v2 (Fin.succ_pos k) (Fin.succ_lt_succ_iff.mpr hkj)
            (S.offBlock x (Fin.succ_pos j)).2 (S.offBlock x (Fin.succ_pos k)).2⟩).1)ᵀ a b = _
    simp only [Submodule.coe_sub, SetLike.val_smul, S.coe_offBlock, Matrix.transpose_sub,
      Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- Unipotent lower-triangular matrix with column `0` entries `v`. -/
private def colZeroUnipotent (v : ∀ k : Fin r, S.space k.succ 0 (Fin.succ_pos k)) :
    Matrix S.BlockIdx S.BlockIdx ℝ :=
  S.mkLower (fun _ => 1) fun {k j} hjk =>
    Fin.cases (motive := fun k => ∀ h : j < k, S.space k j h)
      (fun h => (Fin.not_lt_zero j h).elim)
      (fun k' h' => if hj : j = 0 then hj ▸ v k' else 0)
      k hjk

private lemma isLowerMat_colZeroUnipotent (v : ∀ k : Fin r, S.space k.succ 0 (Fin.succ_pos k)) :
    S.IsLowerMat (S.colZeroUnipotent v) :=
  (S.isLowerMat_mkLower_iff _ _).mpr fun _ => one_ne_zero

private lemma colZeroUnipotent_mul (v w : ∀ k : Fin r, S.space k.succ 0 (Fin.succ_pos k)) :
    S.colZeroUnipotent v * S.colZeroUnipotent w = S.colZeroUnipotent (fun k => v k + w k) := by
  apply matrix_ext_blockMat
  intro k j
  rw [blockMat_mul]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · have hterm : ∀ i : Fin (r + 1), i ≠ j → i ≠ k →
        blockMat (S.colZeroUnipotent v) k i * blockMat (S.colZeroUnipotent w) i j = 0 := by
      intro i hij hik
      dsimp only [colZeroUnipotent]
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [S.blockMat_mkLower_upper _ _ hlt, Matrix.mul_zero]
      · rcases lt_or_gt_of_ne hik with hlt' | hgt'
        · have hi0 : i ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le j) hgt)
          rw [S.blockMat_mkLower_lower _ _ hlt']
          cases k using Fin.cases with
          | zero => exact (Fin.not_lt_zero i hlt').elim
          | succ k' => simp [hi0]
        · rw [S.blockMat_mkLower_upper _ _ hgt', Matrix.zero_mul]
    rw [Finset.sum_eq_add j k (ne_of_lt hjk)
      (fun i _ hne => hterm i hne.1 hne.2)
      (fun h => (h (Finset.mem_univ j)).elim)
      (fun h => (h (Finset.mem_univ k)).elim)]
    dsimp only [colZeroUnipotent]
    rw [S.blockMat_mkLower_lower _ _ hjk, S.blockMat_mkLower_diag,
      S.blockMat_mkLower_diag, S.blockMat_mkLower_lower _ _ hjk, S.blockMat_mkLower_lower _ _ hjk]
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hjk).elim
    | succ k' =>
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
  · dsimp only [colZeroUnipotent]
    rw [S.blockMat_mkLower_diag, Finset.sum_eq_single j]
    · rw [S.blockMat_mkLower_diag, S.blockMat_mkLower_diag]; simp
    · intro i _ hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · rw [S.blockMat_mkLower_upper _ _ hlt, Matrix.mul_zero]
      · rw [S.blockMat_mkLower_upper _ _ hgt, Matrix.zero_mul]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · dsimp only [colZeroUnipotent]
    rw [S.blockMat_mkLower_upper _ _ hkj]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hki : k < i
    · rw [S.blockMat_mkLower_upper _ _ hki, Matrix.zero_mul]
    · rw [S.blockMat_mkLower_upper _ _ (lt_of_le_of_lt (not_lt.mp hki) hkj), Matrix.mul_zero]

private lemma colZeroUnipotent_zero :
    S.colZeroUnipotent (fun _ => 0) = 1 := by
  apply matrix_ext_blockMat
  intro k j
  dsimp only [colZeroUnipotent]
  rcases lt_trichotomy j k with hjk | rfl | hkj
  · rw [blockMat_one_of_ne (ne_of_gt hjk), S.blockMat_mkLower_lower _ _ hjk]
    cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hjk).elim
    | succ k' =>
      by_cases hj : j = 0
      · subst hj; simp
      · simp [hj]
  · rw [blockMat_one_diag, S.blockMat_mkLower_diag, one_smul]
  · rw [blockMat_one_of_ne (ne_of_lt hkj), S.blockMat_mkLower_upper _ _ hkj]

private lemma blockMat_conj_colZeroUnipotent (v : ∀ k : Fin r, S.space k.succ 0 (Fin.succ_pos k))
    (x : S.ambientSpace) :
    let u := S.colZeroUnipotent v
    (blockMat (u * x.1 * uᵀ) 0 0 = S.diagVal x 0 • 1) ∧
    (∀ k : Fin r, blockMat (u * x.1 * uᵀ) k.succ 0 =
      blockMat x.1 k.succ 0 + S.diagVal x 0 • (v k).1) ∧
    (∀ k j : Fin r, blockMat (u * x.1 * uᵀ) k.succ j.succ =
      blockMat x.1 k.succ j.succ + (v k).1 * (blockMat x.1 j.succ 0)ᵀ +
        blockMat x.1 k.succ 0 * (v j).1ᵀ + S.diagVal x 0 • ((v k).1 * (v j).1ᵀ)) := by
  intro u
  have hu00 : blockMat u 0 0 = 1 := by
    dsimp only [u, colZeroUnipotent]; rw [S.blockMat_mkLower_diag, one_smul]
  have hu0s : ∀ m : Fin r, blockMat u 0 m.succ = 0 := fun m => by
    dsimp only [u, colZeroUnipotent]; exact S.blockMat_mkLower_upper _ _ (Fin.succ_pos m)
  have hus0 : ∀ k : Fin r, blockMat u k.succ 0 = (v k).1 := fun k => by
    dsimp only [u, colZeroUnipotent]
    rw [S.blockMat_mkLower_lower _ _ (Fin.succ_pos k)]
    simp
  have huss_diag : ∀ k : Fin r, blockMat u k.succ k.succ = 1 := fun k => by
    dsimp only [u, colZeroUnipotent]
    rw [S.blockMat_mkLower_diag, one_smul]
  have huss_ne : ∀ k m : Fin r, k ≠ m → blockMat u k.succ m.succ = 0 := fun k m hne => by
    dsimp only [u, colZeroUnipotent]
    rcases lt_or_gt_of_ne hne with hkm | hmk
    · exact S.blockMat_mkLower_upper _ _ (Fin.succ_lt_succ_iff.mpr hkm)
    · rw [S.blockMat_mkLower_lower _ _ (Fin.succ_lt_succ_iff.mpr hmk)]
      simp
  have hux00 : blockMat (u * x.1) 0 0 = S.diagVal x 0 • 1 := by
    rw [blockMat_mul, Fin.sum_univ_succ, hu00, Matrix.one_mul, S.blockMat_diag_eq x 0,
      Finset.sum_eq_zero (fun m _ => by rw [hu0s m, Matrix.zero_mul]), add_zero]
  have huxs0 : ∀ k : Fin r, blockMat (u * x.1) k.succ 0 =
      S.diagVal x 0 • (v k).1 + blockMat x.1 k.succ 0 := fun k => by
    rw [blockMat_mul, Fin.sum_univ_succ, hus0 k, S.blockMat_diag_eq x 0, Matrix.mul_smul,
      Matrix.mul_one, Finset.sum_eq_single k]
    · rw [huss_diag k, Matrix.one_mul]
    · intro m _ hmk; rw [huss_ne k m (Ne.symm hmk), Matrix.zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  have huxss : ∀ k m : Fin r, blockMat (u * x.1) k.succ m.succ =
      (v k).1 * (blockMat x.1 m.succ 0)ᵀ + blockMat x.1 k.succ m.succ := fun k m => by
    rw [blockMat_mul, Fin.sum_univ_succ, hus0 k]
    have hx0m : blockMat x.1 0 m.succ = (blockMat x.1 m.succ 0)ᵀ := by
      conv_lhs => rw [← (S.mem_ambientSpace_iff.mp x.2).1]
      exact blockMat_transpose x.1 0 m.succ
    rw [hx0m, Finset.sum_eq_single k]
    · rw [huss_diag k, Matrix.one_mul]
    · intro i _ hik; rw [huss_ne k i (Ne.symm hik), Matrix.zero_mul]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  refine ⟨?_, fun k => ?_, fun k j => ?_⟩
  · rw [blockMat_mul, Fin.sum_univ_succ, hux00, blockMat_transpose, hu00, Matrix.transpose_one,
      Matrix.mul_one, Finset.sum_eq_zero (fun m _ => by
        rw [blockMat_transpose, hu0s m, Matrix.transpose_zero, Matrix.mul_zero]), add_zero]
  · rw [blockMat_mul, Fin.sum_univ_succ, huxs0 k, blockMat_transpose, hu00, Matrix.transpose_one,
      Matrix.mul_one, Finset.sum_eq_zero (fun m _ => by
        rw [blockMat_transpose, hu0s m, Matrix.transpose_zero, Matrix.mul_zero]), add_zero]
    abel
  · rw [blockMat_mul, Fin.sum_univ_succ, huxs0 k, blockMat_transpose, hus0 j,
      Finset.sum_eq_single j]
    · rw [huxss k j, blockMat_transpose, huss_diag j, Matrix.transpose_one, Matrix.mul_one,
        Matrix.add_mul, Matrix.smul_mul]
      abel
    · intro m _ hmj
      rw [blockMat_transpose, huss_ne j m (Ne.symm hmj), Matrix.transpose_zero, Matrix.mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Exact invariance of `tailSchurMap` under column-`0` unipotent congruence. -/
private theorem tailSchurMap_conj_colZeroUnipotent
    (v : ∀ k : Fin r, S.space k.succ 0 (Fin.succ_pos k)) (x : S.ambientSpace) :
    S.tailSchurMap ⟨S.colZeroUnipotent v * x.1 * (S.colZeroUnipotent v)ᵀ,
      S.mul_ambient_mul_transpose_mem (S.isLowerMat_colZeroUnipotent v) x.2⟩ =
      S.tailSchurMap x := by
  let u := S.colZeroUnipotent v
  let x' : S.ambientSpace :=
    ⟨u * x.1 * uᵀ, S.mul_ambient_mul_transpose_mem (S.isLowerMat_colZeroUnipotent v) x.2⟩
  obtain ⟨hb00, hbs0, hbss⟩ := S.blockMat_conj_colZeroUnipotent v x
  have hd0 : S.diagVal x' 0 = S.diagVal x 0 := by
    rw [S.diagVal_def, hb00]
    simp
  apply Subtype.ext
  apply matrix_ext_blockMat
  intro k j
  rw [S.blockMat_tailSchurMap x' k j, S.blockMat_tailSchurMap x k j, hd0, hbss k j,
    hbs0 k, hbs0 j]
  ext a b
  simp only [smul_add, smul_smul, Matrix.transpose_add, Matrix.transpose_smul,
    Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Positivity characterization of `S.cone` in terms of `S.diagVal x 0` and `S.tailSchurMap x`. -/
theorem mem_cone_iff_tailSchurMap (x : S.ambientSpace) :
    x ∈ S.cone ↔ 0 < S.diagVal x 0 ∧ S.tailSchurMap x ∈ S.tail.cone := by
  let x0 := S.diagVal x 0
  constructor
  · intro hx
    have hpd : x.1.PosDef := S.mem_cone_iff.mp hx
    have hx0 : 0 < x0 := by
      let e0 : S.BlockIdx → ℝ := Pi.single ⟨0, ⟨0, S.hn 0⟩⟩ 1
      have he0 : e0 ≠ 0 := fun h => by simpa [e0] using congrFun h ⟨0, ⟨0, S.hn 0⟩⟩
      have hpos := hpd.dotProduct_mulVec_pos he0
      simpa [e0, x0, S.diagVal_def, blockMat_apply, dotProduct, Matrix.mulVec,
        Pi.single_apply] using hpos
    have hx0' : x0 ≠ 0 := ne_of_gt hx0
    refine ⟨hx0, ?_⟩
    let vInv : ∀ k : Fin r, S.space k.succ 0 (Fin.succ_pos k) :=
      fun k => (-x0⁻¹) • S.offBlock x (Fin.succ_pos k)
    let uInv := S.colZeroUnipotent vInv
    have huInv : S.IsLowerMat uInv := S.isLowerMat_colZeroUnipotent vInv
    let y : S.ambientSpace := ⟨uInv * x.1 * uInvᵀ, S.mul_ambient_mul_transpose_mem huInv x.2⟩
    have hy_cone : y ∈ S.cone := by
      obtain ⟨uUnit, huEq⟩ := S.isUnit_of_isLowerMat huInv
      have huMem : uUnit ∈ S.lowerGroup := S.mem_lowerGroup_iff.mpr (huEq.symm ▸ huInv)
      have hyEq : y = S.rho ⟨uUnit, huMem⟩ x := by
        apply Subtype.ext
        rw [S.coe_rho_apply, huEq]
      rw [hyEq]
      exact (S.rho_mem_cone_iff ⟨uUnit, huMem⟩ x).mpr hx
    have hy_pd : y.1.PosDef := S.mem_cone_iff.mp hy_cone
    obtain ⟨_, hbs0, hbss⟩ := S.blockMat_conj_colZeroUnipotent vInv x
    have hy_blk : ∀ k j : Fin r, blockMat y.1 k.succ j.succ =
        x0⁻¹ • blockMat (S.tailSchurMap x).1 k j := by
      intro k j
      rw [hbss k j, S.blockMat_tailSchurMap]
      ext a b
      simp only [vInv, SetLike.val_smul, S.coe_offBlock, Matrix.smul_mul, Matrix.transpose_smul,
        Matrix.mul_smul, smul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      change _ + _ + _ + (x0 * (-x0⁻¹ * -x0⁻¹)) * _ = x0⁻¹ * (x0 * _ - _)
      field_simp [hx0']
      ring
    rw [S.tail.mem_cone_iff, Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w hw => ?_⟩
    · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
      exact (S.tail.mem_ambientSpace_iff.mp (S.tailSchurMap x).2).1
    · let wFull : S.BlockIdx → ℝ := fun ⟨i, a⟩ =>
        Fin.cases (motive := fun i => Fin (S.n i) → ℝ) (fun _ => 0) (fun i' a' => w ⟨i', a'⟩) i a
      have hwFull : wFull ≠ 0 := fun h0 => hw <| by
        ext ⟨i', a'⟩; simpa [wFull] using congrFun h0 ⟨i'.succ, a'⟩
      have hquad : wFull ⬝ᵥ y.1 *ᵥ wFull = x0⁻¹ * (w ⬝ᵥ (S.tailSchurMap x).1 *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        rw [Fintype.sum_sigma, Fin.sum_univ_succ]
        have h0 : ∑ a : Fin (S.n 0),
            ∑ idx : S.BlockIdx, wFull ⟨0, a⟩ * (y.1 ⟨0, a⟩ idx * wFull idx) = 0 := by
          simp [wFull]
        rw [h0, zero_add, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
        rw [Fintype.sum_sigma, Fin.sum_univ_succ]
        have h0' : ∑ b : Fin (S.n 0),
            wFull ⟨k.succ, a⟩ * (y.1 ⟨k.succ, a⟩ ⟨0, b⟩ * wFull ⟨0, b⟩) = 0 := by
          simp [wFull]
        rw [h0', zero_add, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => ?_
        have hbij : y.1 ⟨k.succ, a⟩ ⟨j.succ, b⟩ = x0⁻¹ * (S.tailSchurMap x).1 ⟨k, a⟩ ⟨j, b⟩ := by
          let a' : Fin (S.tail.n k) := a
          let b' : Fin (S.tail.n j) := b
          have h1 : y.1 ⟨k.succ, a⟩ ⟨j.succ, b⟩ = blockMat y.1 k.succ j.succ a b :=
            (blockMat_apply y.1 k.succ j.succ a b).symm
          have h2 : (x0⁻¹ • blockMat (S.tailSchurMap x).1 k j) a' b' =
              x0⁻¹ * (S.tailSchurMap x).1 ⟨k, a'⟩ ⟨j, b'⟩ := by
            rw [Matrix.smul_apply, blockMat_apply, smul_eq_mul]
          exact h1.trans ((congrFun (congrFun (hy_blk k j) a) b).trans h2)
        simp only [wFull, Fin.cases_succ, hbij]
        ring
      have hpos := hy_pd.dotProduct_mulVec_pos hwFull
      rw [star_trivial, hquad] at hpos
      rw [star_trivial]
      exact (mul_pos_iff_of_pos_left (inv_pos.mpr hx0)).mp hpos
  · rintro ⟨hx0, htail⟩
    have hx0' : x0 ≠ 0 := ne_of_gt hx0
    let v : ∀ k : Fin r, S.space k.succ 0 (Fin.succ_pos k) :=
      fun k => x0⁻¹ • S.offBlock x (Fin.succ_pos k)
    let vInv : ∀ k : Fin r, S.space k.succ 0 (Fin.succ_pos k) :=
      fun k => (-x0⁻¹) • S.offBlock x (Fin.succ_pos k)
    let u := S.colZeroUnipotent v
    let uInv := S.colZeroUnipotent vInv
    have hu : S.IsLowerMat u := S.isLowerMat_colZeroUnipotent v
    have huInv : S.IsLowerMat uInv := S.isLowerMat_colZeroUnipotent vInv
    have humul : u * uInv = 1 := by
      dsimp only [u, uInv]
      rw [S.colZeroUnipotent_mul]
      have hsum : (fun k => v k + vInv k) = fun _ => 0 := by
        ext k a b; simp [v, vInv, neg_smul]
      rw [hsum, S.colZeroUnipotent_zero]
    let y : S.ambientSpace := ⟨uInv * x.1 * uInvᵀ, S.mul_ambient_mul_transpose_mem huInv x.2⟩
    obtain ⟨hb00, hbs0, hbss⟩ := S.blockMat_conj_colZeroUnipotent vInv x
    have hy_s0 : ∀ k : Fin r, blockMat y.1 k.succ 0 = 0 := fun k => by
      rw [hbs0 k]
      simp only [vInv, SetLike.val_smul, S.coe_offBlock, smul_smul]
      have hc : S.diagVal x 0 * -x0⁻¹ = -1 := by
        change x0 * -x0⁻¹ = -1
        rw [mul_neg, mul_inv_cancel₀ hx0']
      rw [hc, neg_one_smul, add_neg_cancel]
    have hy_0s : ∀ j : Fin r, blockMat y.1 0 j.succ = 0 := fun j => by
      rw [← (S.mem_ambientSpace_iff.mp y.2).1, blockMat_transpose, hy_s0 j, Matrix.transpose_zero]
    have hy_blk : ∀ k j : Fin r, blockMat y.1 k.succ j.succ =
        x0⁻¹ • blockMat (S.tailSchurMap x).1 k j := by
      intro k j
      rw [hbss k j, S.blockMat_tailSchurMap]
      ext a b
      simp only [vInv, SetLike.val_smul, S.coe_offBlock, Matrix.smul_mul, Matrix.transpose_smul,
        Matrix.mul_smul, smul_smul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      change _ + _ + _ + (x0 * (-x0⁻¹ * -x0⁻¹)) * _ = x0⁻¹ * (x0 * _ - _)
      field_simp [hx0']
      ring
    have hy_cone : y ∈ S.cone := by
      rw [S.mem_cone_iff, Matrix.posDef_iff_dotProduct_mulVec]
      refine ⟨?_, fun w hw => ?_⟩
      · rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
        exact (S.mem_ambientSpace_iff.mp y.2).1
      · let w0 : Fin (S.n 0) → ℝ := fun a => w ⟨0, a⟩
        let w' : S.tail.BlockIdx → ℝ := fun ⟨k, a⟩ => w ⟨k.succ, a⟩
        have hquad : w ⬝ᵥ y.1 *ᵥ w =
            x0 * (w0 ⬝ᵥ w0) + x0⁻¹ * (w' ⬝ᵥ (S.tailSchurMap x).1 *ᵥ w') := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
          rw [Fintype.sum_sigma, Fin.sum_univ_succ]
          have hrow0 : ∑ a : Fin (S.n 0), ∑ idx : S.BlockIdx, w ⟨0, a⟩ * (y.1 ⟨0, a⟩ idx * w idx) =
              x0 * ∑ a : Fin (S.n 0), w0 a * w0 a := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Fintype.sum_sigma, Fin.sum_univ_succ]
            have h0s : ∑ j : Fin r, ∑ b : Fin (S.n j.succ),
                w ⟨0, a⟩ * (y.1 ⟨0, a⟩ ⟨j.succ, b⟩ * w ⟨j.succ, b⟩) = 0 := by
              refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun b _ => ?_
              have hz := congrFun (congrFun (hy_0s j) a) b
              rw [blockMat_apply, Matrix.zero_apply] at hz
              simp [hz]
            rw [h0s, add_zero]
            have h00 : ∑ b : Fin (S.n 0), w ⟨0, a⟩ * (y.1 ⟨0, a⟩ ⟨0, b⟩ * w ⟨0, b⟩) =
                w0 a * (x0 * w0 a) := by
              rw [Finset.sum_eq_single a]
              · have hd : y.1 ⟨0, a⟩ ⟨0, a⟩ = x0 := by
                  simpa [blockMat_apply] using congrFun (congrFun hb00 a) a
                rw [hd]
              · intro b _ hba
                have hd : y.1 ⟨0, a⟩ ⟨0, b⟩ = 0 := by
                  simpa [blockMat_apply, Ne.symm hba] using congrFun (congrFun hb00 a) b
                simp [hd]
              · intro ha; exact absurd (Finset.mem_univ a) ha
            rw [h00]; ring
          have hrows : ∑ k : Fin r, ∑ a : Fin (S.n k.succ),
              ∑ idx : S.BlockIdx, w ⟨k.succ, a⟩ * (y.1 ⟨k.succ, a⟩ idx * w idx) =
              x0⁻¹ * ∑ idx₁ : S.tail.BlockIdx, w' idx₁ *
                ∑ idx₂ : S.tail.BlockIdx, (S.tailSchurMap x).1 idx₁ idx₂ * w' idx₂ := by
            rw [Fintype.sum_sigma, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Fintype.sum_sigma, Fin.sum_univ_succ]
            have hs0 : ∑ b : Fin (S.n 0),
                w ⟨k.succ, a⟩ * (y.1 ⟨k.succ, a⟩ ⟨0, b⟩ * w ⟨0, b⟩) = 0 := by
              refine Finset.sum_eq_zero fun b _ => ?_
              have hz := congrFun (congrFun (hy_s0 k) a) b
              rw [blockMat_apply, Matrix.zero_apply] at hz
              simp [hz]
            rw [hs0, zero_add, Fintype.sum_sigma, Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.mul_sum, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have hbij : y.1 ⟨k.succ, a⟩ ⟨j.succ, b⟩ =
                x0⁻¹ * (S.tailSchurMap x).1 ⟨k, a⟩ ⟨j, b⟩ := by
              let a' : Fin (S.tail.n k) := a
              let b' : Fin (S.tail.n j) := b
              have h1 : y.1 ⟨k.succ, a⟩ ⟨j.succ, b⟩ = blockMat y.1 k.succ j.succ a b :=
                (blockMat_apply y.1 k.succ j.succ a b).symm
              have h2 : (x0⁻¹ • blockMat (S.tailSchurMap x).1 k j) a' b' =
                  x0⁻¹ * (S.tailSchurMap x).1 ⟨k, a'⟩ ⟨j, b'⟩ := by
                rw [Matrix.smul_apply, blockMat_apply, smul_eq_mul]
              exact h1.trans ((congrFun (congrFun (hy_blk k j) a) b).trans h2)
            rw [hbij]; dsimp only [w']; ring
          rw [hrow0, hrows]
          simp only [Finset.mul_sum]
        rw [star_trivial, hquad]
        have hpd_tail := S.tail.mem_cone_iff.mp htail
        by_cases hw' : w' = 0
        · have hw0 : w0 ≠ 0 := fun h0 => hw <| by
            ext ⟨i, a⟩
            cases i using Fin.cases with
            | zero => exact congrFun h0 a
            | succ k => exact congrFun hw' ⟨k, a⟩
          have hw0_pos : 0 < w0 ⬝ᵥ w0 := by
            obtain ⟨a, ha⟩ := Function.ne_iff.mp hw0
            have hsq : 0 < w0 a * w0 a := mul_self_pos.mpr ha
            exact lt_of_lt_of_le hsq (Finset.single_le_sum (fun b _ => mul_self_nonneg (w0 b))
              (Finset.mem_univ a))
          have h2 : w' ⬝ᵥ (S.tailSchurMap x).1 *ᵥ w' = 0 := by simp [hw']
          rw [h2, mul_zero, add_zero]
          exact mul_pos hx0 hw0_pos
        · have hpos' := hpd_tail.dotProduct_mulVec_pos hw'
          rw [star_trivial] at hpos'
          have h1 : 0 ≤ x0 * (w0 ⬝ᵥ w0) :=
            mul_nonneg hx0.le (Finset.sum_nonneg fun b _ => mul_self_nonneg (w0 b))
          exact add_pos_of_nonneg_of_pos h1 (mul_pos (inv_pos.mpr hx0) hpos')
    obtain ⟨uUnit, huEq⟩ := S.isUnit_of_isLowerMat hu
    have huMem : uUnit ∈ S.lowerGroup := S.mem_lowerGroup_iff.mpr (huEq.symm ▸ hu)
    have hx_eq : S.rho ⟨uUnit, huMem⟩ y = x := by
      apply Subtype.ext
      rw [S.coe_rho_apply, huEq]
      have humulT : uInvᵀ * uᵀ = 1 := by
        rw [← Matrix.transpose_mul, humul, Matrix.transpose_one]
      calc u * (uInv * x.1 * uInvᵀ) * uᵀ = (u * uInv) * x.1 * (uInvᵀ * uᵀ) := by
            simp [Matrix.mul_assoc]
        _ = x.1 := by rw [humul, humulT, Matrix.one_mul, Matrix.mul_one]
    rw [← hx_eq]
    exact (S.rho_mem_cone_iff ⟨uUnit, huMem⟩ y).mpr hy_cone

/-- Trailing lower-triangular matrix extracted from `h` satisfying `S.IsLowerMat h`. -/
def tailLowerOf (h : Matrix S.BlockIdx S.BlockIdx ℝ) :
    Matrix S.tail.BlockIdx S.tail.BlockIdx ℝ :=
  fun ⟨k, a⟩ ⟨j, b⟩ => h ⟨k.succ, a⟩ ⟨j.succ, b⟩

theorem isLowerMat_tailLowerOf {h : Matrix S.BlockIdx S.BlockIdx ℝ} (hh : S.IsLowerMat h) :
    S.tail.IsLowerMat (S.tailLowerOf h) := by
  have hh' := S.isLowerMat_iff.mp hh
  rw [S.tail.isLowerMat_iff]
  refine ⟨fun i => ?_, fun k j hkj => ?_, fun k j hjk => ?_⟩
  · obtain ⟨t, ht, hblk⟩ := hh'.1 i.succ
    refine ⟨t, ht, ?_⟩
    ext a b
    let a' : Fin (S.n i.succ) := a
    let b' : Fin (S.n i.succ) := b
    have hab := congrFun (congrFun hblk a') b'
    rw [blockMat_apply] at hab
    simpa [blockMat_apply, tailLowerOf, Matrix.one_apply, Fin.ext_iff] using hab
  · ext a b
    let a' : Fin (S.n k.succ) := a
    let b' : Fin (S.n j.succ) := b
    have hab := congrFun (congrFun (hh'.2.1 k.succ j.succ (Fin.succ_lt_succ_iff.mpr hkj)) a') b'
    rw [blockMat_apply, Matrix.zero_apply] at hab
    simpa [blockMat_apply, tailLowerOf] using hab
  · let M : Matrix (Fin (S.n k.succ)) (Fin (S.n j.succ)) ℝ := blockMat (S.tailLowerOf h) k j
    have heq : M = blockMat h k.succ j.succ := by
      ext a b
      let a' : Fin (S.tail.n k) := a
      let b' : Fin (S.tail.n j) := b
      have h1 : M a b = (S.tailLowerOf h) ⟨k, a'⟩ ⟨j, b'⟩ :=
        blockMat_apply (S.tailLowerOf h) k j a' b'
      exact h1.trans (blockMat_apply h k.succ j.succ a b).symm
    change M ∈ S.space k.succ j.succ (Fin.succ_lt_succ_iff.mpr hjk)
    rw [heq]
    exact hh'.2.2 k.succ j.succ (Fin.succ_lt_succ_iff.mpr hjk)

theorem diagCoeff_tailLowerOf (h : Matrix S.BlockIdx S.BlockIdx ℝ) (k : Fin r) :
    S.tail.diagCoeff (S.tailLowerOf h) k = S.diagCoeff h k.succ := by
  rw [S.tail.diagCoeff_def, S.diagCoeff_def, blockMat_apply, blockMat_apply]
  rfl

/-- Block-diagonal lift `diag(t0 • 1, h')` to `Matrix S.BlockIdx S.BlockIdx ℝ`. -/
private def blockLiftLower (t0 : ℝ) (h' : Matrix S.tail.BlockIdx S.tail.BlockIdx ℝ) :
    Matrix S.BlockIdx S.BlockIdx ℝ :=
  fun ⟨k, a⟩ ⟨j, b⟩ =>
    Fin.cases (motive := fun k => Fin (S.n k) → ℝ)
      (fun a0 =>
        Fin.cases (motive := fun j => Fin (S.n j) → ℝ)
          (fun b0 => if (a0 : ℕ) = (b0 : ℕ) then t0 else 0)
          (fun _ _ => 0) j b)
      (fun k' ak =>
        Fin.cases (motive := fun j => Fin (S.n j) → ℝ)
          (fun _ => 0)
          (fun j' bj => h' ⟨k', ak⟩ ⟨j', bj⟩) j b)
      k a

private lemma isLowerMat_blockLiftLower {t0 : ℝ} (ht0 : t0 ≠ 0)
    {h' : Matrix S.tail.BlockIdx S.tail.BlockIdx ℝ} (hh' : S.tail.IsLowerMat h') :
    S.IsLowerMat (S.blockLiftLower t0 h') := by
  have hh'' := S.tail.isLowerMat_iff.mp hh'
  rw [S.isLowerMat_iff]
  refine ⟨fun i => ?_, fun k j hkj => ?_, fun k j hjk => ?_⟩
  · cases i using Fin.cases with
    | zero =>
      refine ⟨t0, ht0, ?_⟩
      ext a b; simp [blockMat_apply, blockLiftLower, Matrix.one_apply, Fin.ext_iff]
    | succ i' =>
      obtain ⟨t, ht, hblk⟩ := hh''.1 i'
      refine ⟨t, ht, ?_⟩
      ext a b
      let a' : Fin (S.tail.n i') := a
      let b' : Fin (S.tail.n i') := b
      have hab := congrFun (congrFun hblk a') b'
      rw [blockMat_apply] at hab
      simpa [blockMat_apply, blockLiftLower, Matrix.one_apply, Fin.ext_iff] using hab
  · cases k using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (lt_irrefl 0 hkj).elim
      | succ j' => ext a b; simp [blockMat_apply, blockLiftLower]
    | succ k' =>
      cases j using Fin.cases with
      | zero => exact (Fin.not_lt_zero k'.succ hkj).elim
      | succ j' =>
        ext a b
        let a' : Fin (S.tail.n k') := a
        let b' : Fin (S.tail.n j') := b
        have hab := congrFun (congrFun (hh''.2.1 k' j' (Fin.succ_lt_succ_iff.mp hkj)) a') b'
        rw [blockMat_apply, Matrix.zero_apply] at hab
        simpa [blockMat_apply, blockLiftLower] using hab
  · cases k using Fin.cases with
    | zero => exact (Fin.not_lt_zero j hjk).elim
    | succ k' =>
      cases j using Fin.cases with
      | zero =>
        have hzero : blockMat (S.blockLiftLower t0 h') k'.succ 0 = 0 := by
          ext a b; simp [blockMat_apply, blockLiftLower]
        rw [hzero]; exact (S.space k'.succ 0 hjk).zero_mem
      | succ j' =>
        let M : Matrix (Fin (S.n k'.succ)) (Fin (S.n j'.succ)) ℝ := blockMat h' k' j'
        have hmem : M ∈ S.space k'.succ j'.succ hjk :=
          hh''.2.2 k' j' (Fin.succ_lt_succ_iff.mp hjk)
        have heq : blockMat (S.blockLiftLower t0 h') k'.succ j'.succ = M := by
          ext a b
          let a' : Fin (S.tail.n k') := a
          let b' : Fin (S.tail.n j') := b
          have h1 : blockMat (S.blockLiftLower t0 h') k'.succ j'.succ a b = h' ⟨k', a'⟩ ⟨j', b'⟩ :=
            by simp [blockMat_apply, blockLiftLower]; rfl
          exact h1.trans (blockMat_apply h' k' j' a' b').symm
        rwa [heq]

/-- Equivariance of `tailSchurMap` under general lower-triangular congruence `h ∈ H`. -/
theorem tailSchurMap_conj_isLowerMat {h : Matrix S.BlockIdx S.BlockIdx ℝ} (hh : S.IsLowerMat h)
    (x : S.ambientSpace) :
    (S.tailSchurMap ⟨h * x.1 * hᵀ, S.mul_ambient_mul_transpose_mem hh x.2⟩).1 =
      (S.diagCoeff h 0) ^ 2 •
        (S.tailLowerOf h * (S.tailSchurMap x).1 * (S.tailLowerOf h)ᵀ) := by
  let t0 := S.diagCoeff h 0
  have ht0 : t0 ≠ 0 := S.diagCoeff_ne_zero_of_isLowerMat hh 0
  have hh' := S.isLowerMat_iff.mp hh
  let h' := S.tailLowerOf h
  have hh'_low : S.tail.IsLowerMat h' := S.isLowerMat_tailLowerOf hh
  let v : ∀ k : Fin r, S.space k.succ 0 (Fin.succ_pos k) :=
    fun k => t0⁻¹ • ⟨blockMat h k.succ 0, hh'.2.2 k.succ 0 (Fin.succ_pos k)⟩
  let u := S.colZeroUnipotent v
  let d := S.blockLiftLower t0 h'
  have hd_low : S.IsLowerMat d := S.isLowerMat_blockLiftLower ht0 hh'_low
  have hd_ss : ∀ m p : Fin r, blockMat d m.succ p.succ = blockMat h m.succ p.succ := fun m p => by
    ext a b; simp [d, h', tailLowerOf, blockMat_apply, blockLiftLower]
  have hfact : h = u * d := by
    apply matrix_ext_blockMat
    intro k j
    rw [blockMat_mul, Fin.sum_univ_succ]
    cases k using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero =>
        have hu00 : blockMat u 0 0 = 1 := by
          dsimp only [u, colZeroUnipotent]; rw [S.blockMat_mkLower_diag, one_smul]
        have hd00 : blockMat d 0 0 = t0 • 1 := by
          ext a b; simp [d, blockMat_apply, blockLiftLower, Matrix.one_apply, Fin.ext_iff]
        rw [S.blockMat_diag_eq_of_isLowerMat hh 0, hu00, hd00, Matrix.one_mul,
          Finset.sum_eq_zero (fun m _ => by
            dsimp only [u, colZeroUnipotent]
            rw [S.blockMat_mkLower_upper _ _ (Fin.succ_pos m), Matrix.zero_mul]), add_zero]
      | succ j' =>
        rw [hh'.2.1 0 j'.succ (Fin.succ_pos j')]
        have hd0j : blockMat d 0 j'.succ = 0 := by
          ext a b; simp [d, blockMat_apply, blockLiftLower]
        rw [hd0j, Matrix.mul_zero, zero_add]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        dsimp only [u, colZeroUnipotent]
        rw [S.blockMat_mkLower_upper _ _ (Fin.succ_pos m), Matrix.zero_mul]
    | succ k' =>
      cases j using Fin.cases with
      | zero =>
        have hus0 : blockMat u k'.succ 0 = (v k').1 := by
          dsimp only [u, colZeroUnipotent]
          rw [S.blockMat_mkLower_lower _ _ (Fin.succ_pos k')]; simp
        have hd00 : blockMat d 0 0 = t0 • 1 := by
          ext a b; simp [d, blockMat_apply, blockLiftLower, Matrix.one_apply, Fin.ext_iff]
        have hds0 : ∀ m : Fin r, blockMat d m.succ 0 = 0 := fun m => by
          ext a b; simp [d, blockMat_apply, blockLiftLower]
        rw [hus0, hd00, Finset.sum_eq_zero (fun m _ => by rw [hds0 m, Matrix.mul_zero]), add_zero,
          Matrix.mul_smul, Matrix.mul_one]
        dsimp only [v]
        rw [SetLike.val_smul, smul_smul, mul_inv_cancel₀ ht0, one_smul]
      | succ j' =>
        have hd0j : blockMat d 0 j'.succ = 0 := by
          ext a b; simp [d, blockMat_apply, blockLiftLower]
        rw [hd0j, Matrix.mul_zero, zero_add, Finset.sum_eq_single k']
        · have huk : blockMat u k'.succ k'.succ = 1 := by
            dsimp only [u, colZeroUnipotent]; rw [S.blockMat_mkLower_diag, one_smul]
          rw [huk, Matrix.one_mul, hd_ss]
        · intro m _ hmk
          have hum : blockMat u k'.succ m.succ = 0 := by
            dsimp only [u, colZeroUnipotent]
            rcases lt_or_gt_of_ne hmk with hlt | hgt
            · rw [S.blockMat_mkLower_lower _ _ (Fin.succ_lt_succ_iff.mpr hlt)]; simp
            · exact S.blockMat_mkLower_upper _ _ (Fin.succ_lt_succ_iff.mpr hgt)
          rw [hum, Matrix.zero_mul]
        · intro hk; exact absurd (Finset.mem_univ k') hk
  let xd : S.ambientSpace := ⟨d * x.1 * dᵀ, S.mul_ambient_mul_transpose_mem hd_low x.2⟩
  have heq_conj : (⟨h * x.1 * hᵀ, S.mul_ambient_mul_transpose_mem hh x.2⟩ : S.ambientSpace) =
      ⟨u * xd.1 * uᵀ, S.mul_ambient_mul_transpose_mem (S.isLowerMat_colZeroUnipotent v) xd.2⟩ := by
    apply Subtype.ext
    change h * x.1 * hᵀ = u * (d * x.1 * dᵀ) * uᵀ
    rw [hfact, Matrix.transpose_mul]
    simp [Matrix.mul_assoc]
  rw [heq_conj, S.tailSchurMap_conj_colZeroUnipotent v xd]
  apply matrix_ext_blockMat
  intro k j
  rw [S.blockMat_tailSchurMap xd k j, blockMat_smul]
  have hd0 : S.diagVal xd 0 = t0 ^ 2 * S.diagVal x 0 := by
    have hblk : blockMat (d * x.1 * dᵀ) 0 0 = (t0 ^ 2 * S.diagVal x 0) • 1 := by
      rw [blockMat_mul, Fin.sum_univ_succ, Finset.sum_eq_zero (fun m _ => by
        rw [blockMat_transpose]
        have : blockMat d 0 m.succ = 0 := by ext a b; simp [d, blockMat_apply, blockLiftLower]
        rw [this, Matrix.transpose_zero, Matrix.mul_zero]), add_zero]
      rw [blockMat_mul, Fin.sum_univ_succ, Finset.sum_eq_zero (fun m _ => by
        have : blockMat d 0 m.succ = 0 := by ext a b; simp [d, blockMat_apply, blockLiftLower]
        rw [this, Matrix.zero_mul]), add_zero]
      have hd00 : blockMat d 0 0 = t0 • 1 := by
        ext a b; simp [d, blockMat_apply, blockLiftLower, Matrix.one_apply, Fin.ext_iff]
      rw [hd00, S.blockMat_diag_eq x 0, blockMat_transpose, hd00, Matrix.transpose_smul,
        Matrix.transpose_one, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one,
        smul_smul]
      ext a b
      simp only [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [S.diagVal_def]; change blockMat (d * x.1 * dᵀ) 0 0 ⟨0, S.hn 0⟩ ⟨0, S.hn 0⟩ = _
    rw [hblk]; simp
  have hds0 : ∀ m : Fin r, blockMat xd.1 m.succ 0 =
      t0 • ∑ p : Fin r, blockMat h m.succ p.succ * blockMat x.1 p.succ 0 := fun m => by
    change blockMat (d * x.1 * dᵀ) m.succ 0 = _
    rw [blockMat_mul, Fin.sum_univ_succ, Finset.sum_eq_zero (fun q _ => by
      rw [blockMat_transpose]
      have : blockMat d 0 q.succ = 0 := by ext a b; simp [d, blockMat_apply, blockLiftLower]
      rw [this, Matrix.transpose_zero, Matrix.mul_zero]), add_zero]
    have hd00 : blockMat d 0 0 = t0 • 1 := by
      ext a b; simp [d, blockMat_apply, blockLiftLower, Matrix.one_apply, Fin.ext_iff]
    rw [blockMat_transpose, hd00, Matrix.transpose_smul, Matrix.transpose_one, Matrix.mul_smul,
      Matrix.mul_one, blockMat_mul, Fin.sum_univ_succ]
    have hdm0 : blockMat d m.succ 0 = 0 := by ext a b; simp [d, blockMat_apply, blockLiftLower]
    rw [hdm0, Matrix.zero_mul, zero_add]
    congr 1
    exact Finset.sum_congr rfl fun p _ => by rw [hd_ss m p]
  have hdss : ∀ m q : Fin r, blockMat xd.1 m.succ q.succ =
      ∑ p₁ : Fin r, ∑ p₂ : Fin r,
        blockMat h m.succ p₁.succ * blockMat x.1 p₁.succ p₂.succ *
          (blockMat h q.succ p₂.succ)ᵀ := fun m q => by
    change blockMat (d * x.1 * dᵀ) m.succ q.succ = _
    rw [blockMat_mul, Fin.sum_univ_succ]
    have hdq0 : blockMat d q.succ 0 = 0 := by ext a b; simp [d, blockMat_apply, blockLiftLower]
    rw [blockMat_transpose, hdq0, Matrix.transpose_zero, Matrix.mul_zero, zero_add]
    calc ∑ p₂ : Fin r, blockMat (d * x.1) m.succ p₂.succ * blockMat dᵀ p₂.succ q.succ
        = ∑ p₂ : Fin r, ∑ p₁ : Fin r,
            blockMat h m.succ p₁.succ * blockMat x.1 p₁.succ p₂.succ *
              (blockMat h q.succ p₂.succ)ᵀ := by
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          rw [blockMat_mul, Fin.sum_univ_succ]
          have hdm0 : blockMat d m.succ 0 = 0 := by
            ext a b; simp [d, blockMat_apply, blockLiftLower]
          rw [hdm0, Matrix.zero_mul, zero_add, blockMat_transpose, Matrix.sum_mul, hd_ss q p₂]
          exact Finset.sum_congr rfl fun p₁ _ => by rw [hd_ss m p₁]
      _ = _ := Finset.sum_comm
  rw [hd0, hdss k j, hds0 k, hds0 j]
  have hLHS :
      ((t0 ^ 2 * S.diagVal x 0) •
        (∑ p₁ : Fin r, ∑ p₂ : Fin r,
          blockMat h k.succ p₁.succ * blockMat x.1 p₁.succ p₂.succ *
            (blockMat h j.succ p₂.succ)ᵀ) -
        (t0 • ∑ p₁ : Fin r, blockMat h k.succ p₁.succ * blockMat x.1 p₁.succ 0) *
          (t0 • ∑ p₂ : Fin r, blockMat h j.succ p₂.succ * blockMat x.1 p₂.succ 0)ᵀ :
        Matrix (Fin (S.n k.succ)) (Fin (S.n j.succ)) ℝ) =
      t0 ^ 2 •
        (S.diagVal x 0 •
          (∑ p₁ : Fin r, ∑ p₂ : Fin r,
            blockMat h k.succ p₁.succ * blockMat x.1 p₁.succ p₂.succ *
              (blockMat h j.succ p₂.succ)ᵀ) -
          (∑ p₁ : Fin r, blockMat h k.succ p₁.succ * blockMat x.1 p₁.succ 0) *
            (∑ p₂ : Fin r, blockMat h j.succ p₂.succ * blockMat x.1 p₂.succ 0)ᵀ) := by
    rw [smul_sub, smul_smul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, ← sq]
  have hstep1 : blockMat (h' * (S.tailSchurMap x).1 * h'ᵀ) k j =
      ∑ p₁ : Fin r, ∑ p₂ : Fin r,
        blockMat h' k p₁ * blockMat (S.tailSchurMap x).1 p₁ p₂ * (blockMat h' j p₂)ᵀ := by
    rw [blockMat_mul]
    calc ∑ p₂ : Fin r, blockMat (h' * (S.tailSchurMap x).1) k p₂ * blockMat h'ᵀ p₂ j
        = ∑ p₂ : Fin r, ∑ p₁ : Fin r,
            blockMat h' k p₁ * blockMat (S.tailSchurMap x).1 p₁ p₂ * (blockMat h' j p₂)ᵀ := by
          refine Finset.sum_congr rfl fun p₂ _ => ?_
          rw [blockMat_mul, blockMat_transpose, Matrix.sum_mul]
      _ = _ := Finset.sum_comm
  have hBridge :
      blockMat (h' * (S.tailSchurMap x).1 * h'ᵀ) k j =
      (∑ p₁ : Fin r, ∑ p₂ : Fin r,
        blockMat h k.succ p₁.succ *
          (S.diagVal x 0 • blockMat x.1 p₁.succ p₂.succ -
            blockMat x.1 p₁.succ 0 * (blockMat x.1 p₂.succ 0)ᵀ) *
          (blockMat h j.succ p₂.succ)ᵀ :
        Matrix (Fin (S.n k.succ)) (Fin (S.n j.succ)) ℝ) := by
    refine hstep1.trans (Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_)
    have hh1 : blockMat h' k p₁ =
        (blockMat h k.succ p₁.succ : Matrix (Fin (S.tail.n k)) (Fin (S.tail.n p₁)) ℝ) := by
      ext a b
      exact (blockMat_apply h' k p₁ a b).trans (blockMat_apply h k.succ p₁.succ a b).symm
    have hh2 : blockMat h' j p₂ =
        (blockMat h j.succ p₂.succ : Matrix (Fin (S.tail.n j)) (Fin (S.tail.n p₂)) ℝ) := by
      ext a b
      exact (blockMat_apply h' j p₂ a b).trans (blockMat_apply h j.succ p₂.succ a b).symm
    exact congrArg₂ (· * ·) (congrArg₂ (· * ·) hh1 (S.blockMat_tailSchurMap x p₁ p₂))
      (congrArg Matrix.transpose hh2)
  have hAlgebra :
      ∑ p₁ : Fin r, ∑ p₂ : Fin r,
        blockMat h k.succ p₁.succ *
          (S.diagVal x 0 • blockMat x.1 p₁.succ p₂.succ -
            blockMat x.1 p₁.succ 0 * (blockMat x.1 p₂.succ 0)ᵀ) *
          (blockMat h j.succ p₂.succ)ᵀ =
      S.diagVal x 0 •
        (∑ p₁ : Fin r, ∑ p₂ : Fin r,
          blockMat h k.succ p₁.succ * blockMat x.1 p₁.succ p₂.succ *
            (blockMat h j.succ p₂.succ)ᵀ) -
        (∑ p₁ : Fin r, blockMat h k.succ p₁.succ * blockMat x.1 p₁.succ 0) *
          (∑ p₂ : Fin r, blockMat h j.succ p₂.succ * blockMat x.1 p₂.succ 0)ᵀ := by
    have hterm : ∀ p₁ p₂ : Fin r,
        blockMat h k.succ p₁.succ *
          (S.diagVal x 0 • blockMat x.1 p₁.succ p₂.succ -
            blockMat x.1 p₁.succ 0 * (blockMat x.1 p₂.succ 0)ᵀ) *
          (blockMat h j.succ p₂.succ)ᵀ =
        S.diagVal x 0 • (blockMat h k.succ p₁.succ * blockMat x.1 p₁.succ p₂.succ *
            (blockMat h j.succ p₂.succ)ᵀ) -
          (blockMat h k.succ p₁.succ * blockMat x.1 p₁.succ 0) *
            (blockMat h j.succ p₂.succ * blockMat x.1 p₂.succ 0)ᵀ := fun p₁ p₂ => by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.transpose_mul]
      simp only [Matrix.mul_assoc]
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1
    rw [Matrix.transpose_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    rw [Matrix.mul_sum]
  exact hLHS.trans (congrArg (t0 ^ 2 • ·) (hBridge.trans hAlgebra).symm)

/-- Coordinate index type for column-`0` off-diagonal blocks of `S`. -/
abbrev ColZeroIdx : Type :=
  Σ k : Fin r, Fin (S.dim k.succ 0 (Fin.succ_pos k))

/-- Coordinate index type for trailing blocks of `S` using `S.offBasis`. -/
abbrev TailCoordIdx : Type :=
  Fin r ⊕ (Σ p : OffDiagIdx r, Fin (S.dim p.1.1.succ p.1.2.succ (Fin.succ_lt_succ_iff.mpr p.2)))

/-- Coordinate index type for all variables of `S` except `X_0 = Sum.inl 0`. -/
abbrev RestIdx : Type :=
  S.ColZeroIdx ⊕ S.TailCoordIdx

/-- Basis of `S.tail.ambientSpace` induced directly by `S.offBasis` on trailing blocks. -/
noncomputable def inheritedTailBasis : Module.Basis S.TailCoordIdx ℝ S.tail.ambientSpace :=
  let eFun : S.tail.ambientSpace ≃ₗ[ℝ] (S.TailCoordIdx → ℝ) :=
    { toFun := fun y c => match c with
        | Sum.inl k => S.tail.diagVal y k
        | Sum.inr ⟨p, ν⟩ =>
          (S.offBasis (Fin.succ_lt_succ_iff.mpr p.2)).repr
            ((S.tailSpaceEquiv p.2).symm (S.tail.offBlock y p.2)) ν
      invFun := fun f => S.tail.mkAmbient (fun k => f (Sum.inl k)) (fun {k j} hjk =>
        S.tailSpaceEquiv hjk
          ((S.offBasis (Fin.succ_lt_succ_iff.mpr hjk)).repr.symm
            (Finsupp.equivFunOnFinite.symm (fun ν => f (Sum.inr ⟨⟨(k, j), hjk⟩, ν⟩)))))
      left_inv := fun y => by
        apply S.tail.ambientSpace_ext
        · intro k
          exact S.tail.diagVal_mkAmbient _ _ k
        · intro k j hjk
          rw [S.tail.offBlock_mkAmbient]
          apply (S.tailSpaceEquiv hjk).symm.injective
          rw [LinearEquiv.symm_apply_apply]
          apply (S.offBasis (Fin.succ_lt_succ_iff.mpr hjk)).repr.injective
          ext ν
          simp
      right_inv := fun f => by
        ext c
        rcases c with k | ⟨⟨⟨k, j⟩, hjk⟩, ν⟩
        · exact S.tail.diagVal_mkAmbient _ _ k
        · simp [S.tail.offBlock_mkAmbient]
      map_add' := fun y₁ y₂ => by
        ext c
        rcases c with k | ⟨p, ν⟩
        · exact S.tail.diagVal_add y₁ y₂ k
        · simp
      map_smul' := fun a y => by
        ext c
        rcases c with k | ⟨p, ν⟩
        · exact S.tail.diagVal_smul a y k
        · simp }
  Module.Basis.ofRepr (eFun.trans (Finsupp.linearEquivFunOnFinite ℝ ℝ S.TailCoordIdx).symm)

@[simp]
theorem inheritedTailBasis_repr_inl (y : S.tail.ambientSpace) (k : Fin r) :
    S.inheritedTailBasis.repr y (Sum.inl k) = S.tail.diagVal y k := by
  rfl

@[simp]
theorem inheritedTailBasis_repr_inr (y : S.tail.ambientSpace) (p : OffDiagIdx r)
    (ν : Fin (S.dim p.1.1.succ p.1.2.succ (Fin.succ_lt_succ_iff.mpr p.2))) :
    S.inheritedTailBasis.repr y (Sum.inr ⟨p, ν⟩) =
      (S.offBasis (Fin.succ_lt_succ_iff.mpr p.2)).repr
        ((S.tailSpaceEquiv p.2).symm (S.tail.offBlock y p.2)) ν := by
  rfl

/-- Canonical variable splitting `S.CoordIdx ≃ Option S.RestIdx` isolating `Sum.inl 0` as `none`. -/
def coordSplitEquiv : S.CoordIdx ≃ Option S.RestIdx where
  toFun
    | Sum.inl i =>
      Fin.cases none (fun k => some (Sum.inr (Sum.inl k))) i
    | Sum.inr ⟨⟨(k, j), hjk⟩, ν⟩ =>
      Fin.cases (motive := fun k => ∀ (h : j < k), Fin (S.dim k j h) → Option S.RestIdx)
        (fun h _ => (Fin.not_lt_zero j h).elim)
        (fun k' h' ν' =>
          Fin.cases (motive := fun j => ∀ (h : j < k'.succ),
              Fin (S.dim k'.succ j h) → Option S.RestIdx)
            (fun _ ν0 => some (Sum.inl ⟨k', ν0⟩))
            (fun j' h'' νs =>
              some (Sum.inr (Sum.inr ⟨⟨(k', j'), Fin.succ_lt_succ_iff.mp h''⟩, νs⟩)))
            j h' ν')
        k hjk ν
  invFun
    | none => Sum.inl 0
    | some (Sum.inl ⟨k, ν⟩) => Sum.inr ⟨⟨(k.succ, 0), Fin.succ_pos k⟩, ν⟩
    | some (Sum.inr (Sum.inl k)) => Sum.inl k.succ
    | some (Sum.inr (Sum.inr ⟨⟨(k, j), hjk⟩, ν⟩)) =>
      Sum.inr ⟨⟨(k.succ, j.succ), Fin.succ_lt_succ_iff.mpr hjk⟩, ν⟩
  left_inv c := by
    rcases c with i | ⟨⟨⟨k, j⟩, hjk⟩, ν⟩
    · cases i using Fin.cases <;> rfl
    · cases k using Fin.cases with
      | zero => exact (Fin.not_lt_zero j hjk).elim
      | succ k' =>
        cases j using Fin.cases with
        | zero => rfl
        | succ j' => rfl
  right_inv o := by
    rcases o with _ | (⟨k, ν⟩ | (k | ⟨⟨⟨k, j⟩, hjk⟩, ν⟩)) <;> rfl

@[simp]
theorem coordSplitEquiv_inl_zero : S.coordSplitEquiv (Sum.inl 0) = none := by rfl

@[simp]
theorem coordSplitEquiv_symm_none : S.coordSplitEquiv.symm none = Sum.inl 0 := by rfl

/-- Homogeneous degree-2 polynomial in column-`0` variables representing the quadratic part of
`tailSchurMap` at tail coordinate `w : S.TailCoordIdx`. -/
noncomputable def colZeroQuadPoly (w : S.TailCoordIdx) : MvPolynomial S.ColZeroIdx ℝ :=
  match w with
  | Sum.inl k =>
    ∑ ν : Fin (S.dim k.succ 0 (Fin.succ_pos k)), (MvPolynomial.X ⟨k, ν⟩) ^ 2
  | Sum.inr ⟨⟨(k, j), hjk⟩, ν⟩ =>
    let bk := S.offBasis (Fin.succ_pos k)
    let bj := S.offBasis (Fin.succ_pos j)
    let bkj := S.offBasis (Fin.succ_lt_succ_iff.mpr hjk)
    ∑ α : Fin (S.dim k.succ 0 (Fin.succ_pos k)),
      ∑ β : Fin (S.dim j.succ 0 (Fin.succ_pos j)),
        MvPolynomial.C
          (bkj.repr ⟨(bk α).1 * (bj β).1ᵀ,
            S.v2 (Fin.succ_pos j) (Fin.succ_lt_succ_iff.mpr hjk) (bk α).2 (bj β).2⟩ ν) *
        MvPolynomial.X ⟨k, α⟩ * MvPolynomial.X ⟨j, β⟩

private lemma isHomogeneous_colZeroQuadPoly (w : S.TailCoordIdx) :
    (S.colZeroQuadPoly w).IsHomogeneous 2 := by
  rcases w with k | ⟨⟨⟨k, j⟩, hjk⟩, ν⟩
  · dsimp only [colZeroQuadPoly]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun ν _ => ?_
    simpa using (MvPolynomial.isHomogeneous_X ℝ (⟨k, ν⟩ : S.ColZeroIdx)).pow 2
  · dsimp only [colZeroQuadPoly]
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun α _ => ?_
    refine MvPolynomial.IsHomogeneous.sum _ _ _ fun β _ => ?_
    have h1 := MvPolynomial.isHomogeneous_X ℝ (⟨k, α⟩ : S.ColZeroIdx)
    have h2 := MvPolynomial.isHomogeneous_X ℝ (⟨j, β⟩ : S.ColZeroIdx)
    rw [mul_assoc]
    exact (h1.mul h2).C_mul _

private lemma eval_colZeroQuadPoly (w : S.TailCoordIdx) (x : S.ambientSpace) :
    MvPolynomial.eval
      (fun z : S.ColZeroIdx => S.coordBasis.repr x (S.coordSplitEquiv.symm (some (Sum.inl z))))
      (S.colZeroQuadPoly w) =
    S.diagVal x 0 *
      S.coordBasis.repr x (S.coordSplitEquiv.symm (some (Sum.inr w))) -
      S.inheritedTailBasis.repr (S.tailSchurMap x) w := by
  rcases w with k | ⟨⟨⟨k, j⟩, hjk⟩, ν⟩
  · dsimp only [colZeroQuadPoly]
    rw [map_sum]
    simp only [map_pow, MvPolynomial.eval_X, coordSplitEquiv, Equiv.coe_fn_symm_mk,
      S.coordBasis_repr_inl, S.inheritedTailBasis_repr_inl, S.diagVal_tailSchurMap]
    have hsq : ∑ ν : Fin (S.dim k.succ 0 (Fin.succ_pos k)),
        (S.coordBasis.repr x (Sum.inr ⟨⟨(k.succ, 0), Fin.succ_pos k⟩, ν⟩)) ^ 2 =
        S.blockInner (Fin.succ_pos k) (S.offBlock x (Fin.succ_pos k))
          (S.offBlock x (Fin.succ_pos k)) :=
      S.sum_coordBasis_repr_inr_sq x ⟨(k.succ, 0), Fin.succ_pos k⟩
    rw [hsq]
    ring
  · dsimp only [colZeroQuadPoly]
    let hjk' : j.succ < k.succ := Fin.succ_lt_succ_iff.mpr hjk
    let bk := S.offBasis (Fin.succ_pos k)
    let bj := S.offBasis (Fin.succ_pos j)
    let bkj := S.offBasis hjk'
    let Xk := S.offBlock x (Fin.succ_pos k)
    let Xj := S.offBlock x (Fin.succ_pos j)
    rw [S.inheritedTailBasis_repr_inr, S.offBlock_tailSchurMap, LinearEquiv.symm_apply_apply,
      map_sub, map_smul, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul]
    have hcoord : S.coordBasis.repr x (S.coordSplitEquiv.symm (some (Sum.inr (Sum.inr
        ⟨⟨(k, j), hjk⟩, ν⟩)))) = bkj.repr (S.offBlock x hjk') ν := by
      change S.coordBasis.repr x (Sum.inr ⟨⟨(k.succ, j.succ), hjk'⟩, ν⟩) = _
      exact S.coordBasis_repr_inr x ⟨(k.succ, j.succ), hjk'⟩ ν
    rw [hcoord, sub_sub_cancel]
    have hprod : (⟨Xk.1 * Xj.1ᵀ, S.v2 (Fin.succ_pos j) hjk' Xk.2 Xj.2⟩ :
        S.space k.succ j.succ hjk') =
        ∑ α : Fin (S.dim k.succ 0 (Fin.succ_pos k)),
          ∑ β : Fin (S.dim j.succ 0 (Fin.succ_pos j)),
            (bk.repr Xk α * bj.repr Xj β) •
              ⟨(bk α).1 * (bj β).1ᵀ, S.v2 (Fin.succ_pos j) hjk' (bk α).2 (bj β).2⟩ := by
      apply Subtype.ext
      have hXk := congrArg Subtype.val (bk.sum_repr Xk).symm
      have hXj := congrArg Subtype.val (bj.sum_repr Xj).symm
      simp only [Submodule.coe_sum, SetLike.val_smul] at hXk hXj ⊢
      conv_lhs => rw [hXk, hXj]
      rw [Matrix.transpose_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [Matrix.mul_sum]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      rw [mul_comm]
    have hfs : ∀ {α ι : Type} (s : Finset α) (g : α → (ι →₀ ℝ)) (i : ι),
        (∑ a ∈ s, g a) i = ∑ a ∈ s, g a i := fun s g i => by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [Finset.sum_insert ha, Finsupp.add_apply, Finset.sum_insert ha, ih]
    let ν' : Fin (S.dim k.succ j.succ hjk') := ν
    have hRHS_expand :
        (bkj.repr ⟨Xk.1 * Xj.1ᵀ, S.v2 (Fin.succ_pos j) hjk' Xk.2 Xj.2⟩) ν' =
          ∑ α : Fin (S.dim k.succ 0 (Fin.succ_pos k)),
            ∑ β : Fin (S.dim j.succ 0 (Fin.succ_pos j)),
              (bk.repr Xk α * bj.repr Xj β) *
                bkj.repr ⟨(bk α).1 * (bj β).1ᵀ,
                  S.v2 (Fin.succ_pos j) hjk' (bk α).2 (bj β).2⟩ ν' := by
      rw [hprod, map_sum, hfs]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum, hfs]
      refine Finset.sum_congr rfl fun β _ => ?_
      simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    change _ = (bkj.repr ⟨Xk.1 * Xj.1ᵀ, S.v2 (Fin.succ_pos j) hjk' Xk.2 Xj.2⟩) ν'
    rw [hRHS_expand, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    change bkj.repr _ ν' * S.coordBasis.repr x (Sum.inr ⟨⟨(k.succ, 0), Fin.succ_pos k⟩, α⟩) *
        S.coordBasis.repr x (Sum.inr ⟨⟨(j.succ, 0), Fin.succ_pos j⟩, β⟩) =
      (bk.repr Xk α * bj.repr Xj β) * _
    rw [S.coordBasis_repr_inr, S.coordBasis_repr_inr]
    dsimp only [bk, bj, Xk, Xj]
    ring

/-- Endomorphism `Φ` on `MvPolynomial (Option S.RestIdx) ℝ` sending `w : S.TailCoordIdx` to
`X_0 * X_w - q_w(Z)` and fixing `X_0` and `Z`. -/
noncomputable def splitSchurPhi :
    MvPolynomial (Option S.RestIdx) ℝ →ₐ[ℝ] MvPolynomial (Option S.RestIdx) ℝ :=
  MvPolynomial.aeval fun o => match o with
    | none => MvPolynomial.X none
    | some (Sum.inl z) => MvPolynomial.X (some (Sum.inl z))
    | some (Sum.inr w) =>
      MvPolynomial.X none * MvPolynomial.X (some (Sum.inr w)) -
        MvPolynomial.rename (some ∘ Sum.inl) (S.colZeroQuadPoly w)

/-- Companion endomorphism `Ψ` on `MvPolynomial (Option S.RestIdx) ℝ` satisfying
`Ψ ∘ Φ = Θ = Φ ∘ Ψ` where `Θ` is diagonal monomial scaling by powers of `X_0`. -/
noncomputable def splitSchurPsi :
    MvPolynomial (Option S.RestIdx) ℝ →ₐ[ℝ] MvPolynomial (Option S.RestIdx) ℝ :=
  MvPolynomial.aeval fun o => match o with
    | none => MvPolynomial.X none
    | some (Sum.inl z) => MvPolynomial.X none * MvPolynomial.X (some (Sum.inl z))
    | some (Sum.inr w) =>
      MvPolynomial.X none * MvPolynomial.X (some (Sum.inr w)) +
        MvPolynomial.X none * MvPolynomial.rename (some ∘ Sum.inl) (S.colZeroQuadPoly w)

/-- Diagonal monomial scaling endomorphism `Θ` (`X_0 ↦ X_0`, `z ↦ X_0 z`, `w ↦ X_0^2 w`). -/
noncomputable def splitSchurTheta :
    MvPolynomial (Option S.RestIdx) ℝ →ₐ[ℝ] MvPolynomial (Option S.RestIdx) ℝ :=
  MvPolynomial.aeval fun o => match o with
    | none => MvPolynomial.X none
    | some (Sum.inl z) => MvPolynomial.X none * MvPolynomial.X (some (Sum.inl z))
    | some (Sum.inr w) => (MvPolynomial.X none) ^ 2 * MvPolynomial.X (some (Sum.inr w))

private lemma psi_rename_colZero_homog {P : MvPolynomial S.ColZeroIdx ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    S.splitSchurPsi (MvPolynomial.rename (some ∘ Sum.inl) P) =
      (MvPolynomial.X none) ^ d * MvPolynomial.rename (some ∘ Sum.inl) P := by
  classical
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ z ∈ m.support, m z = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq, map_finsuppProd, map_finsuppProd]
  simp only [map_pow, MvPolynomial.rename_X, Function.comp_apply, splitSchurPsi,
    MvPolynomial.aeval_X, mul_pow]
  have hprod : (m.prod fun z e =>
      (MvPolynomial.X none : MvPolynomial (Option S.RestIdx) ℝ) ^ e *
        (MvPolynomial.X (some (Sum.inl z))) ^ e) =
      (MvPolynomial.X none) ^ (∑ z ∈ m.support, m z) *
        (m.prod fun z e => (MvPolynomial.X (some (Sum.inl z))) ^ e) := by
    change (∏ z ∈ m.support, (MvPolynomial.X none) ^ m z *
        (MvPolynomial.X (some (Sum.inl z))) ^ m z) =
      (MvPolynomial.X none) ^ (∑ z ∈ m.support, m z) *
        ∏ z ∈ m.support, (MvPolynomial.X (some (Sum.inl z))) ^ m z
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, hdeg]
  ring

private lemma phi_rename_colZero (P : MvPolynomial S.ColZeroIdx ℝ) :
    S.splitSchurPhi (MvPolynomial.rename (some ∘ Sum.inl) P) =
      MvPolynomial.rename (some ∘ Sum.inl) P := by
  have hcomp : S.splitSchurPhi.comp (MvPolynomial.rename (some ∘ Sum.inl)) =
      MvPolynomial.rename (some ∘ Sum.inl) := by
    apply MvPolynomial.algHom_ext
    intro z
    simp [splitSchurPhi]
  exact AlgHom.congr_fun hcomp P

theorem splitSchurPsi_comp_Phi :
    S.splitSchurPsi.comp S.splitSchurPhi = S.splitSchurTheta := by
  apply MvPolynomial.algHom_ext
  intro o
  rcases o with _ | (z | w)
  · simp [splitSchurPhi, splitSchurPsi, splitSchurTheta]
  · simp [splitSchurPhi, splitSchurPsi, splitSchurTheta]
  · simp only [AlgHom.comp_apply, splitSchurPhi, MvPolynomial.aeval_X, map_sub, map_mul,
      S.psi_rename_colZero_homog (S.isHomogeneous_colZeroQuadPoly w)]
    simp only [splitSchurPsi, splitSchurTheta, MvPolynomial.aeval_X]
    ring

theorem splitSchurPhi_comp_Psi :
    S.splitSchurPhi.comp S.splitSchurPsi = S.splitSchurTheta := by
  apply MvPolynomial.algHom_ext
  intro o
  rcases o with _ | (z | w)
  · simp [splitSchurPhi, splitSchurPsi, splitSchurTheta]
  · simp [splitSchurPhi, splitSchurPsi, splitSchurTheta]
  · simp only [AlgHom.comp_apply, splitSchurPsi, MvPolynomial.aeval_X, map_add, map_mul,
      S.phi_rename_colZero]
    simp only [splitSchurPhi, splitSchurTheta, MvPolynomial.aeval_X]
    ring

private def thetaWt (o : Option S.RestIdx) (e : ℕ) : ℕ :=
  match o with
  | none => 0
  | some (Sum.inl _) => e
  | some (Sum.inr _) => 2 * e

private noncomputable def thetaExpMap (m : Option S.RestIdx →₀ ℕ) : Option S.RestIdx →₀ ℕ :=
  m + Finsupp.single none (m.sum S.thetaWt)

private lemma thetaExpMap_injective : Function.Injective S.thetaExpMap := by
  intro m₁ m₂ h
  have hsome : ∀ x : S.RestIdx, m₁ (some x) = m₂ (some x) := fun x => by
    have hx := congrArg (fun f : Option S.RestIdx →₀ ℕ => f (some x)) h
    simpa [thetaExpMap] using hx
  have hsum : m₁.sum S.thetaWt = m₂.sum S.thetaWt := by
    classical
    let U : Finset (Option S.RestIdx) := m₁.support ∪ m₂.support
    rw [Finsupp.sum_of_support_subset m₁ (Finset.subset_union_left : m₁.support ⊆ U),
      Finsupp.sum_of_support_subset m₂ (Finset.subset_union_right : m₂.support ⊆ U)]
    · refine Finset.sum_congr rfl fun o _ => ?_
      rcases o with _ | (z | w)
      · rfl
      · exact hsome (Sum.inl z)
      · dsimp only [thetaWt]; rw [hsome (Sum.inr w)]
    · intro o _; rcases o with _ | (z | w) <;> rfl
    · intro o _; rcases o with _ | (z | w) <;> rfl
  ext o
  rcases o with _ | x
  · have hnone := congrArg (fun f : Option S.RestIdx →₀ ℕ => f none) h
    simp only [thetaExpMap, Finsupp.add_apply, Finsupp.single_eq_same, hsum] at hnone
    exact Nat.add_right_cancel hnone
  · exact hsome x

private lemma splitSchurTheta_monomial (m : Option S.RestIdx →₀ ℕ) (c : ℝ) :
    S.splitSchurTheta (MvPolynomial.monomial m c) =
      MvPolynomial.monomial (S.thetaExpMap m) c := by
  classical
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    map_finsuppProd]
  simp only [map_pow]
  have hfac : ∀ o : Option S.RestIdx,
      (S.splitSchurTheta (MvPolynomial.X o)) ^ (m o) =
        (MvPolynomial.X none) ^ (S.thetaWt o (m o)) * (MvPolynomial.X o) ^ (m o) := by
    intro o
    rcases o with _ | (z | w)
    · simp [splitSchurTheta, thetaWt]
    · simp [splitSchurTheta, thetaWt, mul_pow]
    · simp [splitSchurTheta, thetaWt, mul_pow, ← pow_mul]
  have hprod : (m.prod fun o e => (S.splitSchurTheta (MvPolynomial.X o)) ^ e) =
      (MvPolynomial.X none) ^ (m.sum S.thetaWt) * (m.prod fun o e => (MvPolynomial.X o) ^ e) := by
    change (∏ o ∈ m.support, (S.splitSchurTheta (MvPolynomial.X o)) ^ (m o)) =
      (MvPolynomial.X none) ^ (∑ o ∈ m.support, S.thetaWt o (m o)) *
        ∏ o ∈ m.support, (MvPolynomial.X o) ^ (m o)
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
  rw [hprod, ← mul_assoc, mul_comm (MvPolynomial.C c), mul_assoc, ← MvPolynomial.monomial_eq,
    MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul, add_comm]
  rfl

theorem splitSchurTheta_injective : Function.Injective S.splitSchurTheta := by
  classical
  rw [injective_iff_map_eq_zero]
  intro P hP
  ext m
  have hcoeff := congrArg (MvPolynomial.coeffAddMonoidHom (S.thetaExpMap m)) hP
  rw [map_zero, P.as_sum, map_sum, map_sum] at hcoeff
  simp only [MvPolynomial.coeffAddMonoidHom_apply, S.splitSchurTheta_monomial,
    MvPolynomial.coeff_monomial] at hcoeff
  by_cases hm : m ∈ P.support
  · rw [Finset.sum_eq_single m] at hcoeff
    · simpa using hcoeff
    · intro m' _ hne
      have hne' : S.thetaExpMap m' ≠ S.thetaExpMap m :=
        fun h => hne (S.thetaExpMap_injective h)
      simp [hne']
    · intro habs; exact absurd hm habs
  · rw [MvPolynomial.notMem_support_iff.mp hm]
    simp

private lemma splitSchurPhi_injective : Function.Injective S.splitSchurPhi := by
  intro P Q hPQ
  apply S.splitSchurTheta_injective
  have h := congrArg S.splitSchurPsi hPQ
  simpa [← AlgHom.comp_apply, S.splitSchurPsi_comp_Phi] using h

theorem splitSchurTheta_rename_tail_homog {P : MvPolynomial S.TailCoordIdx ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    S.splitSchurTheta (MvPolynomial.rename (some ∘ Sum.inr) P) =
      (MvPolynomial.X none) ^ (2 * d) * MvPolynomial.rename (some ∘ Sum.inr) P := by
  classical
  rw [P.as_sum, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hdeg : ∑ w ∈ m.support, m w = d := by
    simpa [Finsupp.weight_apply, Finsupp.sum] using hP (MvPolynomial.mem_support_iff.mp hm)
  rw [MvPolynomial.monomial_eq, map_mul, map_mul, MvPolynomial.rename_C, MvPolynomial.algHom_C,
    MvPolynomial.algebraMap_eq, map_finsuppProd, map_finsuppProd]
  simp only [map_pow, MvPolynomial.rename_X, Function.comp_apply, splitSchurTheta,
    MvPolynomial.aeval_X, mul_pow, ← pow_mul]
  have hprod : (m.prod fun w e =>
      (MvPolynomial.X none : MvPolynomial (Option S.RestIdx) ℝ) ^ (2 * e) *
        (MvPolynomial.X (some (Sum.inr w))) ^ e) =
      (MvPolynomial.X none) ^ (2 * ∑ w ∈ m.support, m w) *
        (m.prod fun w e => (MvPolynomial.X (some (Sum.inr w))) ^ e) := by
    change (∏ w ∈ m.support, (MvPolynomial.X none) ^ (2 * m w) *
        (MvPolynomial.X (some (Sum.inr w))) ^ m w) =
      (MvPolynomial.X none) ^ (2 * ∑ w ∈ m.support, m w) *
        ∏ w ∈ m.support, (MvPolynomial.X (some (Sum.inr w))) ^ m w
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.mul_sum]
  rw [hprod, hdeg]
  ring

/-- Polynomial Schur-complement algebra homomorphism
`MvPolynomial S.tail.CoordIdx ℝ →ₐ[ℝ] MvPolynomial S.CoordIdx ℝ`. -/
noncomputable def tailSchurAlgHom :
    MvPolynomial S.tail.CoordIdx ℝ →ₐ[ℝ] MvPolynomial S.CoordIdx ℝ :=
  (((MvPolynomial.rename S.coordSplitEquiv.symm).comp S.splitSchurPhi).comp
    (MvPolynomial.rename (some ∘ Sum.inr))).comp
    (basisChangeAlgEquiv S.tail.coordBasis S.inheritedTailBasis).toAlgHom

/-- Intertwining identity between `S.tailSchurAlgHom` and `S.tailSchurMap` under `evalPoly`. -/
theorem evalPoly_tailSchurAlgHom (P : MvPolynomial S.tail.CoordIdx ℝ) (x : S.ambientSpace) :
    S.evalPoly (S.tailSchurAlgHom P) x = S.tail.evalPoly P (S.tailSchurMap x) := by
  rw [S.evalPoly_def, S.tail.evalPoly_def,
    ← eval_basisChangeAlgEquiv S.tail.coordBasis S.inheritedTailBasis P (S.tailSchurMap x)]
  let P' := basisChangeAlgEquiv S.tail.coordBasis S.inheritedTailBasis P
  change (MvPolynomial.aeval (S.coordBasis.repr x))
    (MvPolynomial.rename S.coordSplitEquiv.symm
      (S.splitSchurPhi (MvPolynomial.rename (some ∘ Sum.inr) P'))) =
    (MvPolynomial.aeval (S.inheritedTailBasis.repr (S.tailSchurMap x))) P'
  let f₁ : MvPolynomial S.TailCoordIdx ℝ →ₐ[ℝ] ℝ :=
    ((MvPolynomial.aeval (S.coordBasis.repr x)).comp
      (MvPolynomial.rename S.coordSplitEquiv.symm)).comp
      (S.splitSchurPhi.comp (MvPolynomial.rename (some ∘ Sum.inr)))
  let f₂ : MvPolynomial S.TailCoordIdx ℝ →ₐ[ℝ] ℝ :=
    MvPolynomial.aeval (S.inheritedTailBasis.repr (S.tailSchurMap x))
  have hf : f₁ = f₂ := by
    apply MvPolynomial.algHom_ext
    intro w
    simp only [f₁, f₂, AlgHom.comp_apply, MvPolynomial.rename_X, Function.comp_apply,
      splitSchurPhi, MvPolynomial.aeval_X, map_sub, map_mul, MvPolynomial.rename_rename]
    have hnone : S.coordBasis.repr x (S.coordSplitEquiv.symm none) = S.diagVal x 0 := by
      simp
    have hZ : (MvPolynomial.aeval (S.coordBasis.repr x))
        (MvPolynomial.rename (S.coordSplitEquiv.symm ∘ some ∘ Sum.inl) (S.colZeroQuadPoly w)) =
        MvPolynomial.eval
          (fun z => S.coordBasis.repr x (S.coordSplitEquiv.symm (some (Sum.inl z))))
          (S.colZeroQuadPoly w) := by
      rw [MvPolynomial.aeval_rename]
      rfl
    rw [hnone, hZ, S.eval_colZeroQuadPoly w x]
    ring
  exact AlgHom.congr_fun hf P'

/-- `S.tailSchurAlgHom` maps homogeneous polynomials of degree `d` to homogeneous polynomials of
degree `2 * d`. -/
theorem isHomogeneous_tailSchurAlgHom {P : MvPolynomial S.tail.CoordIdx ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) :
    (S.tailSchurAlgHom P).IsHomogeneous (2 * d) := by
  have hP' : (basisChangeAlgEquiv S.tail.coordBasis S.inheritedTailBasis P).IsHomogeneous d :=
    (isHomogeneous_basisChangeAlgEquiv_iff S.tail.coordBasis S.inheritedTailBasis P d).mpr hP
  let g : S.TailCoordIdx → MvPolynomial S.CoordIdx ℝ := fun w =>
    MvPolynomial.rename S.coordSplitEquiv.symm
      (S.splitSchurPhi (MvPolynomial.X (some (Sum.inr w))))
  have hhom : S.tailSchurAlgHom P =
      MvPolynomial.aeval g (basisChangeAlgEquiv S.tail.coordBasis S.inheritedTailBasis P) := by
    let h₁ : MvPolynomial S.TailCoordIdx ℝ →ₐ[ℝ] MvPolynomial S.CoordIdx ℝ :=
      ((MvPolynomial.rename S.coordSplitEquiv.symm).comp S.splitSchurPhi).comp
        (MvPolynomial.rename (some ∘ Sum.inr))
    have heq : h₁ = MvPolynomial.aeval g := by
      apply MvPolynomial.algHom_ext
      intro w
      simp [h₁, g]
    exact AlgHom.congr_fun heq _
  rw [hhom]
  refine isHomogeneous_aeval_weighted g (fun w => ?_) hP'
  dsimp only [g, splitSchurPhi]
  simp only [MvPolynomial.aeval_X, map_sub, map_mul, MvPolynomial.rename_X,
    MvPolynomial.rename_rename]
  have h1 : (MvPolynomial.X (S.coordSplitEquiv.symm none) *
      MvPolynomial.X (S.coordSplitEquiv.symm (some (Sum.inr w))) :
      MvPolynomial S.CoordIdx ℝ).IsHomogeneous 2 :=
    (MvPolynomial.isHomogeneous_X ℝ _).mul (MvPolynomial.isHomogeneous_X ℝ _)
  have h2 : (MvPolynomial.rename (S.coordSplitEquiv.symm ∘ some ∘ Sum.inl)
      (S.colZeroQuadPoly w)).IsHomogeneous 2 := by
    rw [MvPolynomial.rename_eq_aeval]
    exact isHomogeneous_aeval_weighted _
      (fun z => MvPolynomial.isHomogeneous_X ℝ _)
      (S.isHomogeneous_colZeroQuadPoly w)
  exact h1.sub h2

/-- Injectivity of `S.tailSchurAlgHom`. -/
theorem tailSchurAlgHom_injective : Function.Injective S.tailSchurAlgHom := by
  intro P Q hPQ
  apply (basisChangeAlgEquiv S.tail.coordBasis S.inheritedTailBasis).injective
  apply MvPolynomial.rename_injective (some ∘ Sum.inr)
    (Option.some_injective _ |>.comp Sum.inr_injective)
  apply S.splitSchurPhi_injective
  exact MvPolynomial.rename_injective S.coordSplitEquiv.symm S.coordSplitEquiv.symm.injective hPQ


@[simp]
theorem splitSchurPhi_X_none :
    S.splitSchurPhi (MvPolynomial.X none) = MvPolynomial.X none := by
  simp [splitSchurPhi]

@[simp]
theorem splitSchurPsi_X_none :
    S.splitSchurPsi (MvPolynomial.X none) = MvPolynomial.X none := by
  simp [splitSchurPsi]

@[simp]
theorem splitSchurTheta_X_none :
    S.splitSchurTheta (MvPolynomial.X none) = MvPolynomial.X none := by
  simp [splitSchurTheta]

theorem tailSchurAlgHom_apply (P : MvPolynomial S.tail.CoordIdx ℝ) :
    S.tailSchurAlgHom P =
      MvPolynomial.rename S.coordSplitEquiv.symm
        (S.splitSchurPhi
          (MvPolynomial.rename (some ∘ Sum.inr)
            (basisChangeAlgEquiv S.tail.coordBasis S.inheritedTailBasis P))) := by
  rfl

end TailSchur

end IshiSystem

end Papers.arxiv_2405_09089
