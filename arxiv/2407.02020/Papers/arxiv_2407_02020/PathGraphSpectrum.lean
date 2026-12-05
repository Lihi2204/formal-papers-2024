module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Demyan Yarmoshik, Alexander Rogozin,
   Nikita Kiselev, Daniil Dorin, Alexander Gasnikov, Dmitry Kovalev,
   "Decentralized Optimization with Coupled Constraints", arXiv:2407.02020,
   https://arxiv.org/abs/2407.02020. Original paper copyright (c) 2024-2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.InnerProductSpace.SmallestSingularValue
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Matrix.Eigenvalues.Basic

/-!
# Spectral Constructions for Path and Three-Vertex Gossip Matrices

Spectral analysis of unweighted and edge-weighted path-graph Laplacians from Appendix C.2 of
Yarmoshik et al. (`arXiv:2407.02020`), together with the three-vertex weighted complete-graph
gossip family covering spectral condition ratios in `[1, 3)`.

## Main declarations

* `pathCosineEigenvector`, `pathCosineEigenvector_ne_zero`,
  `lapMatrix_pathGraph_mulVec_pathCosineEigenvector`, `norm_lapMatrix_pathGraph_toEuclideanLin`,
  `smallestNonzeroSingularValue_lapMatrix_pathGraph_toEuclideanLin`.
* `pathCondRatio`, `pathCondRatio_three`, `strictMonoOn_pathCondRatio`,
  `tendsto_pathCondRatio_atTop`, `norm_div_smallestNonzeroSingularValue_lapMatrix_pathGraph`,
  `sq_div_four_le_one_sub_cos`, `pathCondRatio_add_three_le_seventy_two_sq_div_pi_sq`,
  `seventy_two_add_three_sq_div_pi_sq_le`, `two_hundred_eighty_eight_mul_sq_div_pi_sq_le`,
  `pathCondRatio_add_three_le_thirty_two_mul_sq`,
  `sqrt_le_four_mul_sqrt_two_mul_of_le_pathCondRatio_add_three`.
* `edgeZeroOneLap`, `weightedPathLapMatrix`, `weightedPathLapMatrix_zero`,
  `posSemidef_weightedPathLapMatrix`, `weightedPathLapMatrix_apply_ne_zero_iff`,
  `weightedPathLapMatrix_toEuclideanLin_eq_zero_iff`, `exists_weightedPathLapMatrix_condRatio_eq`,
  `smallestNonzeroSingularValue_weightedPathLapMatrix_pos`.
* `weightedCompleteThreeLapMatrix`, `posSemidef_weightedCompleteThreeLapMatrix`,
  `weightedCompleteThreeLapMatrix_apply_ne_zero_iff`, `weightedCompleteThreeLapMatrix_mulVec_ones`,
  `weightedCompleteThreeLapMatrix_toEuclideanLin_eq_zero_iff`,
  `weightedCompleteThreeLapMatrix_mulVec_one_zero_neg_one`,
  `weightedCompleteThreeLapMatrix_mulVec_one_neg_two_one`,
  `norm_weightedCompleteThreeLapMatrix_toEuclideanLin`,
  `smallestNonzeroSingularValue_weightedCompleteThreeLapMatrix_toEuclideanLin`,
  `norm_div_smallestNonzeroSingularValue_weightedCompleteThreeLapMatrix`,
  `exists_weightedCompleteThreeLapMatrix_condRatio_eq`.

## Source correspondence

* Appendix C.2 ("Example graph"): `norm_lapMatrix_pathGraph_toEuclideanLin`, `pathCondRatio`,
  `smallestNonzeroSingularValue_lapMatrix_pathGraph_toEuclideanLin`, `weightedPathLapMatrix`,
  `exists_weightedPathLapMatrix_condRatio_eq`, `weightedCompleteThreeLapMatrix`,
  `exists_weightedCompleteThreeLapMatrix_condRatio_eq`.
* Equation `\label{eq:n_chi_relation}`: `sq_div_four_le_one_sub_cos`,
  `pathCondRatio_add_three_le_seventy_two_sq_div_pi_sq`, `seventy_two_add_three_sq_div_pi_sq_le`,
  `two_hundred_eighty_eight_mul_sq_div_pi_sq_le`, `pathCondRatio_add_three_le_thirty_two_mul_sq`,
  `sqrt_le_four_mul_sqrt_two_mul_of_le_pathCondRatio_add_three`.

## Formalization Notes

* In `\label{thm:lower_bounds}`, `\kappa_{\mathbf{W}} = \lambda_{\max}(\mathbf{W}) /
  \lambda_{\min}^+(\mathbf{W}) \ge 1`, while the Appendix C.2 path-graph family on `n = 3m \ge 3`
  vertices starts at `\beta_3 = 3`; for `1 \le \kappa_{\mathbf{W}} < 3`, a weighted complete graph
  on `n = 3` vertices realizes `\kappa_{\mathbf{W}}`.
-/

@[expose] public section
open Matrix SimpleGraph
open scoped InnerProductSpace
namespace Papers.arxiv_2407_02020
/-! ### Shared positive-semidefinite spectral helpers -/
private theorem toEuclideanLin_eq_zero_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (y : EuclideanSpace ℝ (Fin n)) : A.toEuclideanLin y = 0 ↔ A *ᵥ y.ofLp = 0 :=
  ⟨fun h ↦ funext fun i ↦ congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v i) h,
    fun h ↦ by ext i; exact congrFun h i⟩
private theorem eigenvalues₀_eq_of_orthonormal_mulVec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hHerm : A.IsHermitian) {u : Fin n → EuclideanSpace ℝ (Fin n)} (hon : Orthonormal ℝ u)
    {μ : Fin n → ℝ} (hμ : Antitone μ) (heig : ∀ i : Fin n, A *ᵥ (u i).ofLp = μ i • (u i).ofLp)
    (k : Fin (Fintype.card (Fin n))) :
    hHerm.eigenvalues₀ k = μ (finCongr (Fintype.card_fin n) k) := by
  have : Nonempty (Fin (Fintype.card (Fin n))) := ⟨k⟩
  let eqv : Fin (Fintype.card (Fin n)) ≃ Fin n := finCongr (Fintype.card_fin n)
  let T := A.toEuclideanLin; have hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  have hcard := finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n)
  have hon' : Orthonormal ℝ (u ∘ eqv) := hon.comp eqv eqv.injective
  have hμ' : Antitone (μ ∘ eqv) := hμ.comp_monotone fun _ _ h ↦ h
  let b : OrthonormalBasis (Fin (Fintype.card (Fin n))) ℝ (EuclideanSpace ℝ (Fin n)) :=
    (basisOfOrthonormalOfCardEqFinrank hon' ((Fintype.card_fin _).trans hcard.symm)
      ).toOrthonormalBasis (by simpa using hon')
  have hb_eig : ∀ i, T (b i) = ((μ ∘ eqv) i : ℝ) • b i := fun i ↦ by
    rw [show b i = u (eqv i) by simp [b, Module.Basis.coe_toOrthonormalBasis]]
    ext j; exact congrFun (heig (eqv i)) j
  exact congrFun (hSymm.eigenvalues_eq_of_eigenbasis hcard b hμ' hb_eig) k
private theorem singularValues_toEuclideanLin_eq_eigenvalues₀ {n : ℕ}
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) (k : Fin (Fintype.card (Fin n))) :
    A.toEuclideanLin.singularValues k = hA.isHermitian.eigenvalues₀ k := by
  let T := A.toEuclideanLin; have hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hcard := finrank_euclideanSpace (𝕜 := ℝ) (ι := Fin n); let e := hSymm.eigenvectorBasis hcard
  have hμ : Antitone (fun i ↦ (hA.isHermitian.eigenvalues₀ i) ^ 2) := fun i j hij ↦
    pow_le_pow_left₀ (hA.eigenvalues₀_nonneg j) (hA.isHermitian.eigenvalues₀_antitone hij) 2
  have he : ∀ i, (LinearMap.adjoint T ∘ₗ T) (e i) =
      ((hA.isHermitian.eigenvalues₀ i) ^ 2 : ℝ) • e i := fun i ↦ by
    have hei : T (e i) = (hA.isHermitian.eigenvalues₀ i) • e i :=
      hSymm.apply_eigenvectorBasis hcard i
    rw [LinearMap.comp_apply, hSymm.adjoint_eq, hei, map_smul, hei, smul_smul, ← sq]
  exact (sq_eq_sq₀ (T.singularValues_nonneg k) (hA.eigenvalues₀_nonneg k)).mp
    (T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ he k)
private theorem norm_toEuclideanLin_eq_eigenvalues₀_zero {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef) :
    ‖A.toEuclideanLin.toContinuousLinearMap‖ = hA.isHermitian.eigenvalues₀ ⟨0, by simp [hn]⟩ := by
  let T := A.toEuclideanLin; let L := T.toContinuousLinearMap
  have h0 : ‖L‖ = T.singularValues 0 := le_antisymm
    (ContinuousLinearMap.opNorm_le_bound L (T.singularValues_nonneg 0) fun x ↦
      T.norm_apply_le_singularValues_mul_norm (by simp))
    (by
      let idx0 : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨0, by simp [hn]⟩
      have h1 := L.le_opNorm (T.rightSingularBasis idx0)
      rw [T.rightSingularBasis.norm_eq_one, mul_one] at h1
      exact (T.norm_apply_rightSingularBasis idx0).symm.trans_le h1)
  exact h0.trans (singularValues_toEuclideanLin_eq_eigenvalues₀ hA ⟨0, by simp [hn]⟩)
private theorem smallestNonzeroSingularValue_toEuclideanLin_eq_eigenvalues₀ {n : ℕ} (hn : 2 ≤ n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosSemidef)
    (hker : ∀ y, A.toEuclideanLin y = 0 ↔ ∀ i j : Fin n, y i = y j) :
    ContinuousLinearMap.smallestNonzeroSingularValue A.toEuclideanLin.toContinuousLinearMap =
      hA.isHermitian.eigenvalues₀ ⟨n - 2, by simp; omega⟩ := by
  let T := A.toEuclideanLin; let oneVec : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun _ ↦ (1 : ℝ)
  have hone_ne : oneVec ≠ 0 := fun h0 ↦ by
    have := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) h0
    norm_num [oneVec] at this
  have hker_span : LinearMap.ker T = ℝ ∙ oneVec := by
    ext y; rw [LinearMap.mem_ker, hker, Submodule.mem_span_singleton]
    exact ⟨fun hy ↦ ⟨y ⟨0, by omega⟩, by ext i; simpa [oneVec] using (hy i ⟨0, by omega⟩).symm⟩,
      by rintro ⟨c, rfl⟩ i j; simp [oneVec]⟩
  have hsum := LinearMap.finrank_range_add_finrank_ker T
  rw [hker_span, finrank_span_singleton hone_ne, finrank_euclideanSpace, Fintype.card_fin] at hsum
  have hrange : Module.finrank ℝ (LinearMap.range T) = n - 1 := by omega
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_def]
  change (if Module.finrank ℝ (LinearMap.range T) = 0 then 0
    else T.singularValues (Module.finrank ℝ (LinearMap.range T) - 1)) = _
  rw [hrange, ite_eq_right_iff.mpr fun h ↦ by omega, show n - 1 - 1 = n - 2 by omega]
  exact singularValues_toEuclideanLin_eq_eigenvalues₀ hA ⟨n - 2, by simp; omega⟩
/-! ### 1. Unweighted path-graph Laplacian spectrum -/
/-- The `k`-th DCT-II eigenvector `v_k(j) = cos (π * k * (2 * j + 1) / (2 * n))`. -/
noncomputable def pathCosineEigenvector (n : ℕ) (k : Fin n) : Fin n → ℝ :=
  fun j ↦ Real.cos (Real.pi * (k : ℝ) * (2 * (j : ℝ) + 1) / (2 * (n : ℝ)))
/-- Unfolding identity for `pathCosineEigenvector`. -/
theorem pathCosineEigenvector_def (n : ℕ) (k : Fin n) : pathCosineEigenvector n k =
    fun j : Fin n ↦ Real.cos (Real.pi * (k : ℝ) * (2 * (j : ℝ) + 1) / (2 * (n : ℝ))) := rfl
@[simp, grind =] theorem pathCosineEigenvector_apply (n : ℕ) (k j : Fin n) :
    pathCosineEigenvector n k j =
      Real.cos (Real.pi * (k : ℝ) * (2 * (j : ℝ) + 1) / (2 * (n : ℝ))) := rfl
/-- Every DCT-II vector `pathCosineEigenvector n k` is nonzero. -/
theorem pathCosineEigenvector_ne_zero {n : ℕ} (k : Fin n) : pathCosineEigenvector n k ≠ 0 := by
  intro h0; have hval := congrFun h0 ⟨0, k.pos⟩
  simp only [pathCosineEigenvector_apply, Nat.cast_zero, mul_zero, zero_add, mul_one,
    Pi.zero_apply] at hval
  refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne' hval
  · have : 0 ≤ Real.pi * (k : ℝ) / (2 * (n : ℝ)) := by positivity
    linarith [Real.pi_pos]
  · have hk_lt : (k : ℝ) < (n : ℝ) := Nat.cast_lt.mpr k.isLt
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr k.pos
    rw [div_lt_div_iff₀ (by positivity) zero_lt_two]; nlinarith [Real.pi_pos]
private theorem neighborFinset_pathGraph_zero {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨0, by omega⟩ = {⟨1, by omega⟩} := by
  ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Fin.ext_iff,
    Finset.mem_singleton]; omega
private theorem neighborFinset_pathGraph_last {n : ℕ} (hn : 2 ≤ n) :
    (SimpleGraph.pathGraph n).neighborFinset ⟨n - 1, by omega⟩ = {⟨n - 2, by omega⟩} := by
  ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Fin.ext_iff,
    Finset.mem_singleton]; have := u.isLt; omega
private theorem neighborFinset_pathGraph_interior {n : ℕ} (j : Fin n) (hj0 : 0 < j.val)
    (hjn : j.val + 1 < n) :
    (SimpleGraph.pathGraph n).neighborFinset j = {⟨j.val - 1, by omega⟩, ⟨j.val + 1, hjn⟩} := by
  ext u; simp only [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj, Finset.mem_insert,
    Finset.mem_singleton, Fin.ext_iff]; omega
/-- For `2 ≤ n`, `pathCosineEigenvector n k` is an eigenvector of
`(SimpleGraph.pathGraph n).lapMatrix ℝ` with eigenvalue `2 * (1 - cos (π * k / n))`. -/
theorem lapMatrix_pathGraph_mulVec_pathCosineEigenvector {n : ℕ} (hn : 2 ≤ n) (k : Fin n) :
    ((SimpleGraph.pathGraph n).lapMatrix ℝ) *ᵥ pathCosineEigenvector n k =
      (2 * (1 - Real.cos (Real.pi * (k : ℝ) / (n : ℝ)))) • pathCosineEigenvector n k := by
  ext j; rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set θ : ℝ := Real.pi * (k : ℝ) / (2 * (n : ℝ))
  have h2θ : Real.pi * (k : ℝ) / (n : ℝ) = 2 * θ := by simp only [θ]; ring
  have hv_eq : ∀ m : Fin n, pathCosineEigenvector n k m = Real.cos (θ * (2 * (m : ℝ) + 1)) := by
    intro m; simp only [pathCosineEigenvector_apply, θ]; congr 1; ring
  by_cases hj0 : j.val = 0
  · have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
    rw [hj_eq, neighborFinset_pathGraph_zero hn, Finset.sum_singleton, hv_eq, hv_eq, h2θ,
      show θ * (2 * ((⟨0, by omega⟩ : Fin n) : ℝ) + 1) = θ by simp,
      show θ * (2 * ((⟨1, by omega⟩ : Fin n) : ℝ) + 1) = 2 * θ + θ by
        simp only [Nat.cast_one]; ring]
    have hadd := Real.cos_add (2 * θ) θ; have hsub := Real.cos_sub (2 * θ) θ
    rw [show 2 * θ - θ = θ by ring] at hsub; linarith
  · by_cases hjn : j.val + 1 < n
    · have hj_pos : 0 < j.val := Nat.pos_of_ne_zero hj0
      have hpair : (⟨j.val - 1, by omega⟩ : Fin n) ≠ ⟨j.val + 1, hjn⟩ := by
        simp only [ne_eq, Fin.ext_iff]; omega
      rw [neighborFinset_pathGraph_interior j hj_pos hjn, Finset.sum_pair hpair,
        hv_eq, hv_eq, hv_eq, h2θ]; set α : ℝ := θ * (2 * (j : ℝ) + 1)
      rw [show θ * (2 * ((⟨j.val - 1, by omega⟩ : Fin n) : ℝ) + 1) = α - 2 * θ by
          simp only [α, Nat.cast_sub hj_pos, Nat.cast_one]; ring,
        show θ * (2 * ((⟨j.val + 1, hjn⟩ : Fin n) : ℝ) + 1) = α + 2 * θ by
          simp only [α, Nat.cast_add, Nat.cast_one]; ring, Real.cos_sub, Real.cos_add]; ring
    · have hj_eq : j = ⟨n - 1, by omega⟩ := Fin.ext (show j.val = n - 1 by have := j.isLt; omega)
      rw [hj_eq, neighborFinset_pathGraph_last hn, Finset.sum_singleton, hv_eq, hv_eq, h2θ,
        show θ * (2 * ((⟨n - 1, by omega⟩ : Fin n) : ℝ) + 1) = (k : ℝ) * Real.pi - θ by
          simp only [θ, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_ne]; ring,
        show θ * (2 * ((⟨n - 2, by omega⟩ : Fin n) : ℝ) + 1) = ((k : ℝ) * Real.pi - θ) - 2 * θ by
          simp only [θ, Nat.cast_sub hn, Nat.cast_ofNat]; field_simp [hn_ne]; ring]
      have hneumann : Real.cos (((k : ℝ) * Real.pi - θ) + 2 * θ) =
          Real.cos ((k : ℝ) * Real.pi - θ) := by
        rw [show ((k : ℝ) * Real.pi - θ) + 2 * θ = (k : ℝ) * Real.pi + θ by ring,
          Real.cos_add, Real.cos_sub, Real.sin_nat_mul_pi k, zero_mul, sub_zero, add_zero]
      have hadd := Real.cos_add ((k : ℝ) * Real.pi - θ) (2 * θ)
      have hsub := Real.cos_sub ((k : ℝ) * Real.pi - θ) (2 * θ); rw [hneumann] at hadd; linarith
private theorem strictMono_pathEigenval {n : ℕ} (hn : 2 ≤ n) :
    StrictMono fun k : Fin n ↦ 2 * (1 - Real.cos (Real.pi * (k : ℝ) / (n : ℝ))) := by
  intro k l hkl; have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmem : ∀ i : Fin n, Real.pi * (i : ℝ) / (n : ℝ) ∈ Set.Icc 0 Real.pi := fun i ↦ by
    refine ⟨by positivity, (div_le_iff₀ hn_pos).mpr ?_⟩
    have hi : (i : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr i.isLt.le; nlinarith [Real.pi_pos]
  have hlt :=
    div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (Nat.cast_lt.mpr hkl) Real.pi_pos) hn_pos
  linarith [Real.strictAntiOn_cos (hmem k) (hmem l) hlt]
private theorem eigenvalues₀_lapMatrix_pathGraph {n : ℕ} (hn : 2 ≤ n)
    (k : Fin (Fintype.card (Fin n))) :
    (SimpleGraph.isHermitian_lapMatrix ℝ (SimpleGraph.pathGraph n)).eigenvalues₀ k =
      2 * (1 - Real.cos (Real.pi * ((n - 1 - k.val : ℕ) : ℝ) / (n : ℝ))) := by
  let L := (SimpleGraph.pathGraph n).lapMatrix ℝ; let T := L.toEuclideanLin
  have hHerm := SimpleGraph.isHermitian_lapMatrix ℝ (SimpleGraph.pathGraph n)
  have hSymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm
  let lam : Fin n → ℝ := fun i ↦ 2 * (1 - Real.cos (Real.pi * (i : ℝ) / (n : ℝ)))
  let μ : Fin n → ℝ := fun i ↦ lam i.rev
  let w : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ WithLp.toLp 2 (pathCosineEigenvector n i.rev)
  have hw_ne : ∀ i : Fin n, ‖w i‖ ≠ 0 := fun i ↦
    norm_ne_zero_iff.mpr fun h0 ↦ pathCosineEigenvector_ne_zero i.rev (congrArg WithLp.ofLp h0)
  let u : Fin n → EuclideanSpace ℝ (Fin n) := fun i ↦ (‖w i‖⁻¹ : ℝ) • w i
  have hLu : ∀ i : Fin n, L *ᵥ (u i).ofLp = μ i • (u i).ofLp := fun i ↦ by
    change L *ᵥ ((‖w i‖⁻¹ : ℝ) • pathCosineEigenvector n i.rev) =
      μ i • ((‖w i‖⁻¹ : ℝ) • pathCosineEigenvector n i.rev)
    rw [Matrix.mulVec_smul, lapMatrix_pathGraph_mulVec_pathCosineEigenvector hn i.rev, smul_comm]
  have hTu : ∀ i : Fin n, T (u i) = μ i • u i := fun i ↦ by ext j; exact congrFun (hLu i) j
  have hμ_strict : StrictAnti μ := fun _ _ hij ↦ strictMono_pathEigenval hn (Fin.rev_lt_rev.mpr hij)
  have hon : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; intro i j; by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, real_inner_self_eq_norm_sq]
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ (hw_ne i), one_pow]
    · simp only [hij, ↓reduceIte]; have hsym : ⟪T (u i), u j⟫_ℝ = ⟪u i, T (u j)⟫_ℝ := hSymm _ _
      have h1 : ⟪T (u i), u j⟫_ℝ = μ i * ⟪u i, u j⟫_ℝ := by
        rw [hTu i]; exact real_inner_smul_left (u i) (u j) (μ i)
      have h2 : ⟪u i, T (u j)⟫_ℝ = μ j * ⟪u i, u j⟫_ℝ := by
        rw [hTu j]; exact real_inner_smul_right (u i) (u j) (μ j)
      exact (mul_eq_zero.mp (show (μ i - μ j) * ⟪u i, u j⟫_ℝ = 0 by linarith)).resolve_left
        (sub_ne_zero.mpr (hμ_strict.injective.ne hij))
  rw [eigenvalues₀_eq_of_orthonormal_mulVec hHerm hon hμ_strict.antitone hLu k]
  have hval : ((finCongr (Fintype.card_fin n) k).rev : ℕ) = n - 1 - k.val := by
    have hk_lt : k.val < n := by simpa only [Fintype.card_fin] using k.isLt
    simp only [Fin.val_rev, finCongr_apply, Fin.val_cast]; omega
  simp only [μ, lam, hval]
/-- For `2 ≤ n`, the operator norm of the path-graph Laplacian is `2 * (1 + cos (π / n))`. -/
theorem norm_lapMatrix_pathGraph_toEuclideanLin {n : ℕ} (hn : 2 ≤ n) :
    ‖((SimpleGraph.pathGraph n).lapMatrix ℝ).toEuclideanLin.toContinuousLinearMap‖ =
      2 * (1 + Real.cos (Real.pi / (n : ℝ))) := by
  have hPSD := SimpleGraph.posSemidef_lapMatrix ℝ (SimpleGraph.pathGraph n)
  rw [norm_toEuclideanLin_eq_eigenvalues₀_zero (by omega) hPSD]
  change (SimpleGraph.isHermitian_lapMatrix ℝ (SimpleGraph.pathGraph n)).eigenvalues₀
    ⟨0, by simp; omega⟩ = _
  rw [eigenvalues₀_lapMatrix_pathGraph hn]; simp only [tsub_zero]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show Real.pi * ((n - 1 : ℕ) : ℝ) / (n : ℝ) = Real.pi - Real.pi / (n : ℝ) by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; field_simp [hn_ne], Real.cos_pi_sub]; ring
/-- For `2 ≤ n`, the smallest nonzero singular value of the path-graph Laplacian is
`2 * (1 - cos (π / n))`. -/
theorem smallestNonzeroSingularValue_lapMatrix_pathGraph_toEuclideanLin {n : ℕ} (hn : 2 ≤ n) :
    ContinuousLinearMap.smallestNonzeroSingularValue
      ((SimpleGraph.pathGraph n).lapMatrix ℝ).toEuclideanLin.toContinuousLinearMap =
      2 * (1 - Real.cos (Real.pi / (n : ℝ))) := by
  have hPSD := SimpleGraph.posSemidef_lapMatrix ℝ (SimpleGraph.pathGraph n)
  have hconn := SimpleGraph.connected_pathGraph.mpr (by omega : n ≠ 0)
  have hker : ∀ y : EuclideanSpace ℝ (Fin n),
      ((SimpleGraph.pathGraph n).lapMatrix ℝ).toEuclideanLin y = 0 ↔ ∀ i j : Fin n, y i = y j := by
    intro y
    rw [toEuclideanLin_eq_zero_iff, SimpleGraph.lapMatrix_mulVec_eq_zero_iff_forall_reachable]
    exact ⟨fun h i j ↦ h i j (hconn.preconnected i j), fun h i j _ ↦ h i j⟩
  rw [smallestNonzeroSingularValue_toEuclideanLin_eq_eigenvalues₀ hn hPSD hker]
  change (SimpleGraph.isHermitian_lapMatrix ℝ (SimpleGraph.pathGraph n)).eigenvalues₀
    ⟨n - 2, by simp; omega⟩ = _
  rw [eigenvalues₀_lapMatrix_pathGraph hn, show n - 1 - (n - 2) = 1 by omega]; simp

/-! ### 2. Condition ratio `\beta_n` and quadratic upper bounds -/

/-- Spectral condition ratio `\beta_n = (1 + cos (π / n)) / (1 - cos (π / n))` of `pathGraph n`. -/
noncomputable def pathCondRatio (n : ℕ) : ℝ :=
  (1 + Real.cos (Real.pi / (n : ℝ))) / (1 - Real.cos (Real.pi / (n : ℝ)))
/-- Unfolding identity for `pathCondRatio`. -/
theorem pathCondRatio_def (n : ℕ) : pathCondRatio n =
    (1 + Real.cos (Real.pi / (n : ℝ))) / (1 - Real.cos (Real.pi / (n : ℝ))) := rfl
/-- For `2 ≤ n`, `pathCondRatio n` equals the spectral condition ratio of `pathGraph n`. -/
theorem norm_div_smallestNonzeroSingularValue_lapMatrix_pathGraph {n : ℕ} (hn : 2 ≤ n) :
    ‖((SimpleGraph.pathGraph n).lapMatrix ℝ).toEuclideanLin.toContinuousLinearMap‖ /
      ContinuousLinearMap.smallestNonzeroSingularValue
        ((SimpleGraph.pathGraph n).lapMatrix ℝ).toEuclideanLin.toContinuousLinearMap =
      pathCondRatio n := by
  rw [norm_lapMatrix_pathGraph_toEuclideanLin hn,
    smallestNonzeroSingularValue_lapMatrix_pathGraph_toEuclideanLin hn, pathCondRatio_def,
    mul_div_mul_left _ _ two_ne_zero]
/-- On `n = 3` vertices, `pathCondRatio 3 = 3`. -/
@[simp] theorem pathCondRatio_three : pathCondRatio 3 = 3 := by
  rw [pathCondRatio_def]; norm_num [Real.cos_pi_div_three]
/-- `pathCondRatio` is strictly increasing for `2 ≤ n`. -/
theorem strictMonoOn_pathCondRatio : StrictMonoOn pathCondRatio (Set.Ici 2) := by
  intro m hm n hn hmn; rw [Set.mem_Ici] at hm hn; rw [pathCondRatio_def, pathCondRatio_def]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_div := div_lt_div_of_pos_left Real.pi_pos hm_pos (Nat.cast_lt.mpr hmn)
  have hn_mem : Real.pi / (n : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ n))⟩
  have hm_mem : Real.pi / (m : ℝ) ∈ Set.Icc 0 Real.pi :=
    ⟨by positivity, div_le_self Real.pi_pos.le (by exact_mod_cast (by omega : 1 ≤ m))⟩
  have hcos_lt := Real.strictAntiOn_cos hn_mem hm_mem hlt_div
  have hcos_n_lt_one : Real.cos (Real.pi / (n : ℝ)) < 1 :=
    Real.cos_zero ▸ Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ hn_mem (by positivity)
  rw [div_lt_div_iff₀ (by linarith) (sub_pos.mpr hcos_n_lt_one)]; nlinarith
/-- As `n → ∞`, `pathCondRatio n → +∞`. -/
theorem tendsto_pathCondRatio_atTop : Filter.Tendsto pathCondRatio Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_mono' Filter.atTop (f₁ := fun n : ℕ ↦ (1 / 8 : ℝ) * (n : ℝ)) ?_
    (Filter.Tendsto.const_mul_atTop (by positivity) tendsto_natCast_atTop_atTop)
  filter_upwards [Filter.eventually_ge_atTop 3] with n hn; rw [pathCondRatio_def]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := Real.pi / (n : ℝ); have hx_pos : 0 < x := by positivity
  have hx_le := div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (Nat.cast_le.mpr hn)
  have hcos_lt_one : Real.cos x < 1 := Real.cos_zero ▸
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨hx_pos.le, by linarith [Real.pi_pos]⟩ hx_pos
  have hcos_nonneg : 0 ≤ Real.cos x :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  rw [le_div_iff₀ (sub_pos.mpr hcos_lt_one)]
  have h1 : (1 / 8 : ℝ) * (n : ℝ) * (1 - Real.cos x) ≤ (1 / 8 : ℝ) * (n : ℝ) * (x ^ 2 / 2) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.one_sub_sq_div_two_le_cos (x := x)])
      (by positivity)
  have h2 : (1 / 8 : ℝ) * (n : ℝ) * (x ^ 2 / 2) ≤ 1 := by
    simp only [x]; have hpi : Real.pi ^ 2 ≤ 16 := by nlinarith [Real.pi_lt_four, Real.pi_pos]
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    rw [show (1 / 8 : ℝ) * (n : ℝ) * ((Real.pi / (n : ℝ)) ^ 2 / 2) =
        ((n : ℝ) * Real.pi ^ 2) / (16 * (n : ℝ) ^ 2) by ring, div_le_one (by positivity)]; nlinarith
  linarith
/-- Quadratic lower bound `x ^ 2 / 4 ≤ 1 - cos x` for every `x ∈ [0, π / 3]`. -/
theorem sq_div_four_le_one_sub_cos {x : ℝ} (hx : x ∈ Set.Icc 0 (Real.pi / 3)) :
    x ^ 2 / 4 ≤ 1 - Real.cos x := by
  rcases hx with ⟨hx0, hx1⟩; have ht_le : x / 2 ≤ 2 / 3 := by linarith [Real.pi_lt_four]
  have hcube := Real.sin_ge_sub_cube (show 0 ≤ x / 2 by positivity)
  have ht_sq : (x / 2) ^ 2 ≤ 4 / 9 := by nlinarith
  have hlin : (3 / 8 : ℝ) * x ≤ Real.sin (x / 2) := by
    have : (x / 2) ^ 3 = (x / 2) * (x / 2) ^ 2 := by ring
    nlinarith
  have hsq := pow_le_pow_left₀ (by positivity) hlin 2; have hhalf := Real.sin_sq_eq_half_sub (x / 2)
  rw [show 2 * (x / 2) = x by ring] at hhalf; nlinarith
/-- Upper bound `pathCondRatio (n + 3) ≤ 72 * (n + 3) ^ 2 / π ^ 2`. -/
theorem pathCondRatio_add_three_le_seventy_two_sq_div_pi_sq (n : ℕ) :
    pathCondRatio (n + 3) ≤ 72 * ((n + 3 : ℝ) ^ 2) / Real.pi ^ 2 := by
  rw [pathCondRatio_def, Nat.cast_add, Nat.cast_ofNat]; set m : ℝ := (n : ℝ) + 3
  have hm_ge : (3 : ℝ) ≤ m := by simp [m]
  have hm_pos : 0 < m := by positivity
  have hcos_lb := sq_div_four_le_one_sub_cos
    ⟨by positivity, div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hm_ge⟩
  have hq_pos : 0 < (Real.pi / m) ^ 2 / 4 := by
    have : 0 < Real.pi / m := div_pos Real.pi_pos hm_pos; positivity
  calc (1 + Real.cos (Real.pi / m)) / (1 - Real.cos (Real.pi / m))
      ≤ 2 / ((Real.pi / m) ^ 2 / 4) := by
        rw [div_le_div_iff₀ (lt_of_lt_of_le hq_pos hcos_lb) hq_pos]
        nlinarith [Real.cos_le_one (Real.pi / m), Real.neg_one_le_cos (Real.pi / m)]
    _ = 8 * m ^ 2 / Real.pi ^ 2 := by field_simp [hm_pos.ne', Real.pi_ne_zero]; ring
    _ ≤ 72 * m ^ 2 / Real.pi ^ 2 :=
        div_le_div_of_nonneg_right (by nlinarith [sq_nonneg m]) (sq_nonneg _)
/-- Monotonicity bound `72 * (n + 3) ^ 2 / π ^ 2 ≤ 288 * n ^ 2 / π ^ 2` for `3 ≤ n`. -/
theorem seventy_two_add_three_sq_div_pi_sq_le {n : ℕ} (hn : 3 ≤ n) :
    72 * ((n + 3 : ℝ) ^ 2) / Real.pi ^ 2 ≤ 288 * (n : ℝ) ^ 2 / Real.pi ^ 2 := by
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  have hn_real : (3 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hsq := pow_le_pow_left₀ (a := (n : ℝ) + 3) (b := 2 * (n : ℝ)) (by positivity) (by linarith) 2
  nlinarith
/-- Pi-square lower bound `288 * n ^ 2 / π ^ 2 ≤ 32 * n ^ 2`. -/
theorem two_hundred_eighty_eight_mul_sq_div_pi_sq_le (n : ℕ) :
    288 * (n : ℝ) ^ 2 / Real.pi ^ 2 ≤ 32 * (n : ℝ) ^ 2 := by
  rw [div_le_iff₀ (sq_pos_of_pos Real.pi_pos)]
  have hpi_sq : (9 : ℝ) ≤ Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  nlinarith [sq_nonneg (n : ℝ)]
/-- Combined quadratic bound `pathCondRatio (n + 3) ≤ 32 * n ^ 2` for `3 ≤ n`. -/
theorem pathCondRatio_add_three_le_thirty_two_mul_sq {n : ℕ} (hn : 3 ≤ n) :
    pathCondRatio (n + 3) ≤ 32 * (n : ℝ) ^ 2 :=
  (pathCondRatio_add_three_le_seventy_two_sq_div_pi_sq n).trans <|
    (seventy_two_add_three_sq_div_pi_sq_le hn).trans <|
      two_hundred_eighty_eight_mul_sq_div_pi_sq_le n
/-- Square-root bound `√κ_W ≤ 4 * √2 * n` whenever `0 ≤ κ_W ≤ pathCondRatio (n + 3)` and
`3 ≤ n`. -/
theorem sqrt_le_four_mul_sqrt_two_mul_of_le_pathCondRatio_add_three {n : ℕ} {κ_W : ℝ}
    (hn : 3 ≤ n) (hκ₀ : 0 ≤ κ_W) (hκ : κ_W ≤ pathCondRatio (n + 3)) :
    Real.sqrt κ_W ≤ 4 * Real.sqrt 2 * (n : ℝ) := by
  refine le_of_sq_le_sq ?_ (by positivity); rw [Real.sq_sqrt hκ₀]
  calc κ_W ≤ pathCondRatio (n + 3) := hκ
    _ ≤ 32 * (n : ℝ) ^ 2 := pathCondRatio_add_three_le_thirty_two_mul_sq hn
    _ = (4 * Real.sqrt 2 * (n : ℝ)) ^ 2 := by rw [mul_pow, mul_pow, Real.sq_sqrt zero_le_two]; ring

/-! ### 3. Edge-weighted path Laplacian and Intermediate Value Theorem -/

/-- Rank-one edge Laplacian `(e_0 - e_1)(e_0 - e_1)ᵀ` supported on vertices `{0, 1}` of `Fin n`. -/
def edgeZeroOneLap (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.vecMulVec (fun i : Fin n ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0)
    (fun i : Fin n ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0)
/-- Unfolding identity for `edgeZeroOneLap`. -/
theorem edgeZeroOneLap_def (n : ℕ) : edgeZeroOneLap n =
    Matrix.vecMulVec (fun i : Fin n ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0)
      (fun i : Fin n ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0) := rfl
@[simp, grind =] theorem edgeZeroOneLap_apply (n : ℕ) (i j : Fin n) :
    edgeZeroOneLap n i j = (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 0) *
      (if j.val = 0 then 1 else if j.val = 1 then -1 else 0) := by
  simp [edgeZeroOneLap_def, Matrix.vecMulVec_apply]
/-- Edge-weighted path-graph Laplacian `W_a = L_{P_n} - a (e_0 - e_1)(e_0 - e_1)ᵀ`. -/
noncomputable def weightedPathLapMatrix (n : ℕ) (a : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  (SimpleGraph.pathGraph n).lapMatrix ℝ - a • edgeZeroOneLap n
/-- Unfolding identity for `weightedPathLapMatrix`. -/
theorem weightedPathLapMatrix_def (n : ℕ) (a : ℝ) :
    weightedPathLapMatrix n a = (SimpleGraph.pathGraph n).lapMatrix ℝ - a • edgeZeroOneLap n := rfl
@[simp, grind =]
theorem weightedPathLapMatrix_apply (n : ℕ) (a : ℝ) (i j : Fin n) : weightedPathLapMatrix n a i j =
    (SimpleGraph.pathGraph n).lapMatrix ℝ i j - a * edgeZeroOneLap n i j := by
  simp [weightedPathLapMatrix_def]
/-- At `a = 0`, `weightedPathLapMatrix n 0` equals `(SimpleGraph.pathGraph n).lapMatrix ℝ`. -/
@[simp] theorem weightedPathLapMatrix_zero (n : ℕ) :
    weightedPathLapMatrix n 0 = (SimpleGraph.pathGraph n).lapMatrix ℝ := by
  simp [weightedPathLapMatrix_def]
private def edgeZeroOneVec (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val = 0 then 1 else if i.val = 1 then -1 else 0
private theorem sum_of_support_zero_one {n : ℕ} (hn : 2 ≤ n) {f : Fin n → ℝ}
    (hf : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → f i = 0) :
    ∑ i : Fin n, f i = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  let s01 : Finset (Fin n) := {⟨0, by omega⟩, ⟨1, by omega⟩}
  rw [← Finset.sum_subset (Finset.subset_univ s01), Finset.sum_pair (by simp [Fin.ext_iff])]
  exact fun j _ hj ↦ hf j (fun h ↦ hj (by simp [s01, Fin.ext_iff, h]))
    (fun h ↦ hj (by simp [s01, Fin.ext_iff, h]))
private theorem edgeZeroOneLap_mulVec {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    edgeZeroOneLap n *ᵥ x = (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) • edgeZeroOneVec n := by
  ext i; simp only [Matrix.mulVec, dotProduct, edgeZeroOneLap_apply, Pi.smul_apply, smul_eq_mul,
    edgeZeroOneVec]; rw [sum_of_support_zero_one hn fun j hj0 hj1 ↦ by simp [hj0, hj1]]
  by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;> simp [hi0, hi1] <;> ring
private theorem dotProduct_edgeZeroOneLap_mulVec {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    x ⬝ᵥ (edgeZeroOneLap n *ᵥ x) = (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 := by
  rw [edgeZeroOneLap_mulVec hn, dotProduct_smul, smul_eq_mul]
  have hdot : x ⬝ᵥ edgeZeroOneVec n = x ⟨0, by omega⟩ - x ⟨1, by omega⟩ := by
    simp only [dotProduct, edgeZeroOneVec]
    rw [sum_of_support_zero_one hn fun j hj0 hj1 ↦ by simp [hj0, hj1]]; simp; ring
  rw [hdot, sq]
private theorem isHermitian_weightedPathLapMatrix (n : ℕ) (a : ℝ) :
    (weightedPathLapMatrix n a).IsHermitian := by
  have haE : (a • edgeZeroOneLap n).IsHermitian := by ext i j; simp [edgeZeroOneLap_apply, mul_comm]
  rw [weightedPathLapMatrix_def]
  exact (SimpleGraph.isHermitian_lapMatrix ℝ (SimpleGraph.pathGraph n)).sub haE
private theorem dotProduct_edgeZeroOneLap_le_lapMatrix {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 ≤
      x ⬝ᵥ ((SimpleGraph.pathGraph n).lapMatrix ℝ *ᵥ x) := by
  have hlap := SimpleGraph.lapMatrix_toLinearMap₂' ℝ (SimpleGraph.pathGraph n) x
  rw [Matrix.toLinearMap₂'_apply'] at hlap; rw [hlap]
  let f : Fin n × Fin n → ℝ := fun p ↦
    if (SimpleGraph.pathGraph n).Adj p.1 p.2 then (x p.1 - x p.2) ^ 2 else 0
  rw [show (∑ i : Fin n, ∑ j : Fin n,
      if (SimpleGraph.pathGraph n).Adj i j then (x i - x j) ^ 2 else 0) =
      ∑ p : Fin n × Fin n, f p from (Fintype.sum_prod_type f).symm]
  let s01 : Finset (Fin n × Fin n) :=
    {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩)}
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s01) (f := f) fun p _ _ ↦ by
    dsimp only [f]; split_ifs <;> positivity
  have hs01 : ∑ p ∈ s01, f p = 2 * (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2 := by
    rw [Finset.sum_pair (by simp [Fin.ext_iff])]; simp only [f, SimpleGraph.pathGraph_adj]
    norm_num; ring
  linarith
private theorem dotProduct_weightedPathLapMatrix_split {n : ℕ} (hn : 2 ≤ n) (a : ℝ)
    (x : Fin n → ℝ) : x ⬝ᵥ (weightedPathLapMatrix n a *ᵥ x) =
      (1 - a) * (x ⬝ᵥ ((SimpleGraph.pathGraph n).lapMatrix ℝ *ᵥ x)) +
        a * (x ⬝ᵥ ((SimpleGraph.pathGraph n).lapMatrix ℝ *ᵥ x) -
          (x ⟨0, by omega⟩ - x ⟨1, by omega⟩) ^ 2) := by
  rw [weightedPathLapMatrix_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    dotProduct_smul, smul_eq_mul, dotProduct_edgeZeroOneLap_mulVec hn x]; ring
/-- For `2 ≤ n` and `a ∈ [0, 1)`, `weightedPathLapMatrix n a` is positive semidefinite. -/
theorem posSemidef_weightedPathLapMatrix {n : ℕ} {a : ℝ} (hn : 2 ≤ n)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) : (weightedPathLapMatrix n a).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_weightedPathLapMatrix n a)
    fun x ↦ ?_
  rw [star_trivial, dotProduct_weightedPathLapMatrix_split hn a x]
  have h1 := (sq_nonneg _).trans (dotProduct_edgeZeroOneLap_le_lapMatrix hn x)
  have h2 := sub_nonneg.mpr (dotProduct_edgeZeroOneLap_le_lapMatrix hn x)
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr ha.2.le) h1) (mul_nonneg ha.1 h2)
/-- Nonzero entry characterization of `weightedPathLapMatrix n a` for `2 ≤ n` and `a ∈ [0, 1)`. -/
theorem weightedPathLapMatrix_apply_ne_zero_iff {n : ℕ} {a : ℝ} (hn : 2 ≤ n)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (i j : Fin n) :
    weightedPathLapMatrix n a i j ≠ 0 ↔ (SimpleGraph.pathGraph n).Adj i j ∨ i = j := by
  have ha_lt : a < 1 := ha.2
  rw [weightedPathLapMatrix_apply, SimpleGraph.lapMatrix, Matrix.sub_apply, SimpleGraph.degMatrix,
    Matrix.diagonal_apply, SimpleGraph.adjMatrix_apply, edgeZeroOneLap_apply]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, SimpleGraph.irrefl, sub_zero, or_true, iff_true]
    have hdeg_pos : 1 ≤ (SimpleGraph.pathGraph n).degree i :=
      Finset.card_pos.mpr ⟨if i.val = 0 then ⟨1, by omega⟩ else ⟨i.val - 1, by omega⟩, by
        split_ifs <;> simp [SimpleGraph.pathGraph_adj] <;> omega⟩
    have hdeg_real : (1 : ℝ) ≤ ((SimpleGraph.pathGraph n).degree i : ℝ) :=
      Nat.one_le_cast.mpr hdeg_pos
    by_cases hi0 : i.val = 0
    · simp only [hi0]; norm_num; linarith
    · by_cases hi1 : i.val = 1
      · simp only [hi1]; norm_num; linarith
      · simp only [hi0, hi1, ↓reduceIte, mul_zero, sub_zero]; linarith
  · simp only [hij, ↓reduceIte, zero_sub, or_false]
    have hij_val : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
    have he01 : (if i.val = 0 then (1 : ℝ) else if i.val = 1 then -1 else 0) *
        (if j.val = 0 then 1 else if j.val = 1 then -1 else 0) =
        if (i.val = 0 ∧ j.val = 1) ∨ (i.val = 1 ∧ j.val = 0) then -1 else 0 := by
      by_cases hi0 : i.val = 0 <;> by_cases hi1 : i.val = 1 <;>
        by_cases hj0 : j.val = 0 <;> by_cases hj1 : j.val = 1 <;>
        first | omega | simp [hi0, hi1, hj0, hj1]
    rw [he01]; by_cases hadj : (SimpleGraph.pathGraph n).Adj i j
    · simp only [hadj, ↓reduceIte, iff_true]; split_ifs <;> linarith
    · simp only [hadj, ↓reduceIte, neg_zero, zero_sub, neg_ne_zero, iff_false, not_not]
      rw [SimpleGraph.pathGraph_adj] at hadj
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (by omega), mul_zero]
/-- For `2 ≤ n` and `a ∈ [0, 1)`, `ker (weightedPathLapMatrix n a).toEuclideanLin` is the
consensus subspace `{y | ∀ i j, y i = y j}`. -/
theorem weightedPathLapMatrix_toEuclideanLin_eq_zero_iff {n : ℕ} {a : ℝ} (hn : 2 ≤ n)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin n)) :
    (weightedPathLapMatrix n a).toEuclideanLin y = 0 ↔ ∀ i j : Fin n, y i = y j := by
  have hPSD := posSemidef_weightedPathLapMatrix hn ha
  rw [toEuclideanLin_eq_zero_iff, ← hPSD.toLinearMap₂'_zero_iff, Matrix.toLinearMap₂'_apply',
    star_trivial, dotProduct_weightedPathLapMatrix_split hn a y.ofLp]
  have h1a : 0 < 1 - a := sub_pos.mpr ha.2
  have hlap_nn := (sq_nonneg _).trans (dotProduct_edgeZeroOneLap_le_lapMatrix hn y.ofLp)
  have hrem_nn :=
    mul_nonneg ha.1 (sub_nonneg.mpr (dotProduct_edgeZeroOneLap_le_lapMatrix hn y.ofLp))
  have hconn := SimpleGraph.connected_pathGraph.mpr (by omega : n ≠ 0)
  have hlap_iff : y.ofLp ⬝ᵥ ((SimpleGraph.pathGraph n).lapMatrix ℝ *ᵥ y.ofLp) = 0 ↔
      ∀ i j : Fin n, y i = y j := by
    rw [← Matrix.toLinearMap₂'_apply',
      SimpleGraph.lapMatrix_toLinearMap₂'_apply'_eq_zero_iff_forall_reachable]
    exact ⟨fun h i j ↦ h i j (hconn.preconnected i j), fun h i j _ ↦ h i j⟩
  rw [← hlap_iff]; refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have hprod0 : (1 - a) * (y.ofLp ⬝ᵥ ((SimpleGraph.pathGraph n).lapMatrix ℝ *ᵥ y.ofLp)) = 0 :=
      le_antisymm (by linarith) (mul_nonneg h1a.le hlap_nn)
    exact (mul_eq_zero.mp hprod0).resolve_left h1a.ne'
  · rw [h0, sub_eq_zero.mpr (hlap_iff.mp h0 _ _)]; ring
/-- Positivity of `smallestNonzeroSingularValue` for `weightedPathLapMatrix n a` (`a ∈ [0, 1)`). -/
theorem smallestNonzeroSingularValue_weightedPathLapMatrix_pos {n : ℕ} {a : ℝ} (hn : 2 ≤ n)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) : 0 < ContinuousLinearMap.smallestNonzeroSingularValue
      (weightedPathLapMatrix n a).toEuclideanLin.toContinuousLinearMap := by
  rw [ContinuousLinearMap.smallestNonzeroSingularValue_pos_iff]; intro hzero
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single ⟨0, by omega⟩ (1 : ℝ)
  have he0_ker :=
    congrArg (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) ↦ L e0) hzero
  have hconst := (weightedPathLapMatrix_toEuclideanLin_eq_zero_iff hn ha e0).mp he0_ker
    ⟨0, by omega⟩ ⟨1, by omega⟩
  simp [e0, Fin.ext_iff] at hconst
private theorem two_le_norm_weightedPathLapMatrix {n : ℕ} {a : ℝ} (hn : 3 ≤ n)
    (ha : a ∈ Set.Ico (0 : ℝ) 1) :
    2 ≤ ‖(weightedPathLapMatrix n a).toEuclideanLin.toContinuousLinearMap‖ := by
  set L := (weightedPathLapMatrix n a).toEuclideanLin.toContinuousLinearMap
  let z : EuclideanSpace ℝ (Fin n) :=
    EuclideanSpace.single ⟨1, by omega⟩ (1 : ℝ) - EuclideanSpace.single ⟨2, by omega⟩ 1
  have hz_norm_sq : ‖z‖ ^ 2 = 2 := by
    rw [norm_sub_sq_real, PiLp.norm_single, PiLp.norm_single, EuclideanSpace.inner_single_right]
    simp [Fin.ext_iff]; norm_num
  have hquad : 4 ≤ ⟪L z, z⟫_ℝ := by
    have hinner : ⟪L z, z⟫_ℝ = z.ofLp ⬝ᵥ (weightedPathLapMatrix n a *ᵥ z.ofLp) := by
      rw [real_inner_comm]; exact Matrix.inner_toEuclideanCLM (weightedPathLapMatrix n a) z z
    rw [hinner, weightedPathLapMatrix_def, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
      dotProduct_smul, smul_eq_mul, dotProduct_edgeZeroOneLap_mulVec (by omega) z.ofLp]
    have hlap := SimpleGraph.lapMatrix_toLinearMap₂' ℝ (SimpleGraph.pathGraph n) z.ofLp
    rw [Matrix.toLinearMap₂'_apply'] at hlap; rw [hlap]
    let f : Fin n × Fin n → ℝ := fun p ↦
      if (SimpleGraph.pathGraph n).Adj p.1 p.2 then (z.ofLp p.1 - z.ofLp p.2) ^ 2 else 0
    rw [show (∑ i : Fin n, ∑ j : Fin n,
        if (SimpleGraph.pathGraph n).Adj i j then (z.ofLp i - z.ofLp j) ^ 2 else 0) =
        ∑ p : Fin n × Fin n, f p from (Fintype.sum_prod_type f).symm]
    let s : Finset (Fin n × Fin n) :=
      {(⟨0, by omega⟩, ⟨1, by omega⟩), (⟨1, by omega⟩, ⟨0, by omega⟩),
        (⟨1, by omega⟩, ⟨2, by omega⟩), (⟨2, by omega⟩, ⟨1, by omega⟩)}
    have hs_val : ∑ p ∈ s, f p = 10 := by
      rw [Finset.sum_insert (by simp [Fin.ext_iff]), Finset.sum_insert (by simp [Fin.ext_iff]),
        Finset.sum_pair (by simp [Fin.ext_iff])]
      simp [f, z, SimpleGraph.pathGraph_adj, Fin.ext_iff]; norm_num
    have hs_le : (10 : ℝ) ≤ ∑ p : Fin n × Fin n, f p := hs_val ▸
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s) fun p _ _ ↦ by
        dsimp only [f]; split_ifs <;> positivity
    rw [show (z.ofLp ⟨0, by omega⟩ - z.ofLp ⟨1, by omega⟩) ^ 2 = 1 by simp [z, Fin.ext_iff]]
    linarith [ha.2]
  have hcs : ⟪L z, z⟫_ℝ ≤ ‖L‖ * 2 := by
    calc ⟪L z, z⟫_ℝ ≤ ‖L z‖ * ‖z‖ := real_inner_le_norm (L z) z
      _ ≤ (‖L‖ * ‖z‖) * ‖z‖ := mul_le_mul_of_nonneg_right (L.le_opNorm z) (norm_nonneg z)
      _ = ‖L‖ * ‖z‖ ^ 2 := by ring
      _ = ‖L‖ * 2 := by rw [hz_norm_sq]
  linarith
private theorem sum_ite_val_eq_zero {n : ℕ} (hn : 1 ≤ n) (c₀ c : ℝ) :
    (∑ i : Fin n, if i.val = 0 then c₀ else c) = c₀ + ((n - 1 : ℕ) : ℝ) * c := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
  have herase : ∑ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
      (if i.val = 0 then c₀ else c) = ∑ _i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), c :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp [show i.val ≠ 0 from fun h ↦ (Finset.ne_of_mem_erase hi) (Fin.ext h)]
  rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; simp
private theorem smallestNonzeroSingularValue_weightedPathLapMatrix_le {n : ℕ} {a : ℝ}
    (hn : 2 ≤ n) (ha : a ∈ Set.Ico (0 : ℝ) 1) : ContinuousLinearMap.smallestNonzeroSingularValue
      (weightedPathLapMatrix n a).toEuclideanLin.toContinuousLinearMap ≤ 2 * (1 - a) := by
  set L := (weightedPathLapMatrix n a).toEuclideanLin.toContinuousLinearMap
  let u : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦ if i.val = 0 then ((n : ℝ) - 1) else -1
  have hu_orth : u ∈ (LinearMap.ker L.toLinearMap)ᗮ := by
    rw [Submodule.mem_orthogonal]; intro y hy
    have hconst := (weightedPathLapMatrix_toEuclideanLin_eq_zero_iff hn ha y).mp hy
    rw [PiLp.inner_apply]
    have hy_eq : ∑ i : Fin n, u.ofLp i * y.ofLp i =
        (∑ i : Fin n, u.ofLp i) * y.ofLp ⟨0, by omega⟩ := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ by rw [hconst i ⟨0, by omega⟩]
    have hsum_u : ∑ i : Fin n, u.ofLp i = 0 := by
      change (∑ i : Fin n, if i.val = 0 then ((n : ℝ) - 1) else -1) = 0
      rw [sum_ite_val_eq_zero (by omega), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
    simp only [RCLike.inner_apply, RCLike.conj_to_real]; rw [hy_eq, hsum_u, zero_mul]
  have hWu : weightedPathLapMatrix n a *ᵥ u.ofLp = ((1 - a) * (n : ℝ)) • edgeZeroOneVec n := by
    have hlap_u : (SimpleGraph.pathGraph n).lapMatrix ℝ *ᵥ u.ofLp = (n : ℝ) • edgeZeroOneVec n := by
      ext i; rw [SimpleGraph.lapMatrix_mulVec_apply', Pi.smul_apply, smul_eq_mul]
      by_cases hi0 : i.val = 0
      · have hi_eq : i = ⟨0, by omega⟩ := Fin.ext hi0
        rw [hi_eq, neighborFinset_pathGraph_zero hn, Finset.sum_singleton]; simp [u, edgeZeroOneVec]
      · by_cases hi1 : i.val = 1
        · rw [Finset.sum_eq_single ⟨0, by omega⟩]
          · simp [u, edgeZeroOneVec, hi1]; ring
          · intro j _ hj; simp [u, hi0, show j.val ≠ 0 from fun h ↦ hj (Fin.ext h)]
          · intro h0; simp [SimpleGraph.pathGraph_adj, hi1] at h0
        · rw [Finset.sum_eq_zero fun j hj ↦ ?_]; · simp [edgeZeroOneVec, hi0, hi1]
          rw [SimpleGraph.mem_neighborFinset, SimpleGraph.pathGraph_adj] at hj
          simp [u, hi0, show j.val ≠ 0 by omega]
    rw [weightedPathLapMatrix_def, Matrix.sub_mulVec, Matrix.smul_mulVec, hlap_u,
      edgeZeroOneLap_mulVec hn, show u.ofLp ⟨0, by omega⟩ - u.ofLp ⟨1, by omega⟩ = (n : ℝ) by
        simp [u], smul_smul, ← sub_smul]; congr 1; ring
  have hLu_norm_sq : ‖L u‖ ^ 2 = 2 * (n : ℝ) ^ 2 * (1 - a) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [show ∀ i : Fin n, L u i = ((1 - a) * (n : ℝ)) * edgeZeroOneVec n i from
      fun i ↦ congrFun hWu i]
    rw [sum_of_support_zero_one hn fun i hi0 hi1 ↦ by simp [edgeZeroOneVec, hi0, hi1]]
    simp only [edgeZeroOneVec, Real.norm_eq_abs, sq_abs]; norm_num; ring
  have hu_norm_sq : ‖u‖ ^ 2 = (n : ℝ) * ((n : ℝ) - 1) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsq_u : ∀ i : Fin n, ‖u i‖ ^ 2 = if i.val = 0 then ((n : ℝ) - 1) ^ 2 else 1 := fun i ↦ by
      by_cases hi0 : i.val = 0 <;> simp [u, hi0, Real.norm_eq_abs, sq_abs]
    simp_rw [hsq_u]
    rw [sum_ite_val_eq_zero (by omega), Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]; ring
  have hn_real : (2 : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr fun hu0 ↦ by
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin n) ↦ v ⟨0, by omega⟩) hu0
    simp only [u, ↓reduceIte, PiLp.zero_apply] at h0; linarith
  have hLu_le : ‖L u‖ ≤ 2 * (1 - a) * ‖u‖ := by
    have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha.2.le
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [hLu_norm_sq, mul_pow, hu_norm_sq]; have := sq_nonneg (1 - a); nlinarith
  exact le_of_mul_le_mul_right
    ((ContinuousLinearMap.smallestNonzeroSingularValue_mul_norm_le_of_mem_ker_orthogonal
      hu_orth).trans hLu_le) hu_pos
open scoped Matrix.Norms.L2Operator in
private theorem continuous_eigenvalues₀_weightedPathLapMatrix (n : ℕ)
    (k : Fin (Fintype.card (Fin n))) :
    Continuous fun a : ℝ ↦ (isHermitian_weightedPathLapMatrix n a).eigenvalues₀ k := by
  rw [Metric.continuous_iff]; intro a ε hε
  let M : ℝ := ‖edgeZeroOneLap n‖ + 1; have hM_pos : 0 < M := by positivity
  refine ⟨ε / M, div_pos hε hM_pos, fun b hab ↦ ?_⟩; rw [Real.dist_eq] at hab ⊢
  have hdiff : weightedPathLapMatrix n b - weightedPathLapMatrix n a =
      (-(b - a)) • edgeZeroOneLap n := by
    ext i j; simp only [Matrix.sub_apply, weightedPathLapMatrix_apply, Matrix.smul_apply,
      smul_eq_mul]; ring
  have hweyl := (isHermitian_weightedPathLapMatrix n b).abs_eigenvalues₀_sub_le_norm
    (isHermitian_weightedPathLapMatrix n a) k
  rw [hdiff, norm_smul, Real.norm_eq_abs, abs_neg] at hweyl
  calc |(isHermitian_weightedPathLapMatrix n b).eigenvalues₀ k -
        (isHermitian_weightedPathLapMatrix n a).eigenvalues₀ k|
      ≤ |b - a| * ‖edgeZeroOneLap n‖ := hweyl
    _ ≤ |b - a| * M := mul_le_mul_of_nonneg_left (by simp [M]) (abs_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hab hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'
/-- For every `κ_W ≥ 3`, there exist `m ≥ 1` and `a ∈ [0, 1)` on `n = 3 * m` vertices such that
`weightedPathLapMatrix n a` has spectral condition ratio `κ_W` and `√κ_W ≤ 4 * √2 * n`. -/
theorem exists_weightedPathLapMatrix_condRatio_eq {κ_W : ℝ} (hκ : 3 ≤ κ_W) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ a ∈ Set.Ico (0 : ℝ) 1, let n := 3 * m
      ‖(weightedPathLapMatrix n a).toEuclideanLin.toContinuousLinearMap‖ /
        ContinuousLinearMap.smallestNonzeroSingularValue
          (weightedPathLapMatrix n a).toEuclideanLin.toContinuousLinearMap = κ_W ∧
        Real.sqrt κ_W ≤ 4 * Real.sqrt 2 * (n : ℝ) := by
  classical
  have htend_mul : Filter.Tendsto (fun k : ℕ ↦ 3 * (k + 1)) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun k hk ↦ by omega⟩
  have hex : ∃ k : ℕ, κ_W < pathCondRatio (3 * (k + 1)) := by
    obtain ⟨k, hk⟩ :=
      (Filter.tendsto_atTop.mp (tendsto_pathCondRatio_atTop.comp htend_mul) (κ_W + 1)).exists
    exact ⟨k, by dsimp at hk; linarith⟩
  let m : ℕ := Nat.find hex
  have hm_ge_one : 1 ≤ m := by
    by_contra hm0; have hspec := Nat.find_spec hex
    rw [show Nat.find hex = m from rfl, show m = 0 by omega] at hspec
    simp only [zero_add, mul_one, pathCondRatio_three] at hspec; linarith
  have hm_lb : pathCondRatio (3 * m) ≤ κ_W := by
    have hmin := Nat.find_min hex (show m - 1 < m by omega)
    rw [show m - 1 + 1 = m by omega] at hmin; exact not_lt.mp hmin
  have hm_ub : κ_W < pathCondRatio (3 * m + 3) := by simpa [m, mul_add] using Nat.find_spec hex
  let n : ℕ := 3 * m; have hn3 : 3 ≤ n := by omega
  have hn2 : 2 ≤ n := le_trans (by decide) hn3; let a₁ : ℝ := 1 - 1 / κ_W
  have hsqrt := sqrt_le_four_mul_sqrt_two_mul_of_le_pathCondRatio_add_three hn3 (by linarith)
    hm_ub.le
  have ha₁_nonneg : 0 ≤ a₁ := sub_nonneg.mpr (div_le_one_of_le₀ (by linarith) (by linarith))
  have ha₁_lt_one : a₁ < 1 := by
    have : 0 < 1 / κ_W := by positivity
    linarith [show a₁ = 1 - 1 / κ_W from rfl]
  let condFun (a : ℝ) : ℝ := ‖(weightedPathLapMatrix n a).toEuclideanLin.toContinuousLinearMap‖ /
    ContinuousLinearMap.smallestNonzeroSingularValue
      (weightedPathLapMatrix n a).toEuclideanLin.toContinuousLinearMap
  have hsub_Ico : Set.Icc 0 a₁ ⊆ Set.Ico (0 : ℝ) 1 := fun a ha ↦ ⟨ha.1, ha.2.trans_lt ha₁_lt_one⟩
  have hcont : ContinuousOn condFun (Set.Icc 0 a₁) := by
    let numFun (a : ℝ) := (isHermitian_weightedPathLapMatrix n a).eigenvalues₀ ⟨0, by simp; omega⟩
    let denFun (a : ℝ) :=
      (isHermitian_weightedPathLapMatrix n a).eigenvalues₀ ⟨n - 2, by simp; omega⟩
    have heq_on : Set.EqOn (fun a ↦ numFun a / denFun a) condFun (Set.Icc 0 a₁) := fun a ha ↦ by
      have ha' := hsub_Ico ha; have hPSD := posSemidef_weightedPathLapMatrix hn2 ha'
      simp only [condFun, norm_toEuclideanLin_eq_eigenvalues₀_zero (by omega) hPSD,
        smallestNonzeroSingularValue_toEuclideanLin_eq_eigenvalues₀ hn2 hPSD
          (weightedPathLapMatrix_toEuclideanLin_eq_zero_iff hn2 ha')]; rfl
    refine ContinuousOn.congr (ContinuousOn.div
      (continuous_eigenvalues₀_weightedPathLapMatrix n _).continuousOn
      (continuous_eigenvalues₀_weightedPathLapMatrix n _).continuousOn fun a ha ↦ ?_) heq_on.symm
    have ha' := hsub_Ico ha; have hPSD := posSemidef_weightedPathLapMatrix hn2 ha'
    exact fun h0 ↦ (smallestNonzeroSingularValue_weightedPathLapMatrix_pos hn2 ha').ne' (by
      rw [smallestNonzeroSingularValue_toEuclideanLin_eq_eigenvalues₀ hn2 hPSD
        (weightedPathLapMatrix_toEuclideanLin_eq_zero_iff hn2 ha')]; exact h0)
  have hf0 : condFun 0 ≤ κ_W := by simpa [condFun, weightedPathLapMatrix_zero,
    norm_div_smallestNonzeroSingularValue_lapMatrix_pathGraph hn2] using hm_lb
  have hfa₁ : κ_W ≤ condFun a₁ := by
    have ha₁_mem : a₁ ∈ Set.Ico (0 : ℝ) 1 := ⟨ha₁_nonneg, ha₁_lt_one⟩
    have hpos_sv := smallestNonzeroSingularValue_weightedPathLapMatrix_pos hn2 ha₁_mem
    have hle_sv := smallestNonzeroSingularValue_weightedPathLapMatrix_le hn2 ha₁_mem
    have hge_norm := two_le_norm_weightedPathLapMatrix hn3 ha₁_mem
    rw [show 2 * (1 - a₁) = 2 / κ_W by simp [a₁]; ring] at hle_sv
    change κ_W ≤ ‖(weightedPathLapMatrix n a₁).toEuclideanLin.toContinuousLinearMap‖ /
      ContinuousLinearMap.smallestNonzeroSingularValue
        (weightedPathLapMatrix n a₁).toEuclideanLin.toContinuousLinearMap
    rw [le_div_iff₀ hpos_sv]; have hmul := mul_le_mul_of_nonneg_left hle_sv (by linarith : 0 ≤ κ_W)
    rw [mul_div_cancel₀ 2 (by linarith)] at hmul; linarith
  obtain ⟨a, ha_mem, ha_eq⟩ := intermediate_value_Icc ha₁_nonneg hcont ⟨hf0, hfa₁⟩
  exact ⟨m, hm_ge_one, a, hsub_Ico ha_mem, ha_eq, hsqrt⟩

/-! ### 4. Weighted `K_3` gossip matrix for `1 ≤ κ_W < 3` -/

/-- Three-vertex weighted complete-graph Laplacian with edge weights `1, 1, w`. -/
def weightedCompleteThreeLapMatrix (w : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of ![![1 + w, -1, -w], ![-1, 2, -1], ![-w, -1, 1 + w]]
/-- Unfolding identity for `weightedCompleteThreeLapMatrix`. -/
theorem weightedCompleteThreeLapMatrix_def (w : ℝ) : weightedCompleteThreeLapMatrix w =
    Matrix.of ![![1 + w, -1, -w], ![-1, 2, -1], ![-w, -1, 1 + w]] := rfl
@[simp, grind =] theorem weightedCompleteThreeLapMatrix_apply (w : ℝ) (i j : Fin 3) :
    weightedCompleteThreeLapMatrix w i j =
      ![![1 + w, -1, -w], ![-1, 2, -1], ![-w, -1, 1 + w]] i j := rfl
private theorem isHermitian_weightedCompleteThreeLapMatrix (w : ℝ) :
    (weightedCompleteThreeLapMatrix w).IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [weightedCompleteThreeLapMatrix_apply]
private theorem dotProduct_weightedCompleteThreeLapMatrix_mulVec (w : ℝ) (x : Fin 3 → ℝ) :
    x ⬝ᵥ (weightedCompleteThreeLapMatrix w *ᵥ x) =
      (x 0 - x 1) ^ 2 + (x 1 - x 2) ^ 2 + w * (x 0 - x 2) ^ 2 := by
  simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, weightedCompleteThreeLapMatrix_apply]; ring
/-- For `w ∈ (0, 1]`, `weightedCompleteThreeLapMatrix w` is positive semidefinite. -/
theorem posSemidef_weightedCompleteThreeLapMatrix {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    (weightedCompleteThreeLapMatrix w).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_weightedCompleteThreeLapMatrix w) fun x ↦ ?_
  rw [star_trivial, dotProduct_weightedCompleteThreeLapMatrix_mulVec]
  have hw0 : 0 ≤ w := hw.1.le; positivity
/-- Nonzero entry characterization of `weightedCompleteThreeLapMatrix w` for `w ∈ (0, 1]`. -/
theorem weightedCompleteThreeLapMatrix_apply_ne_zero_iff {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1)
    (i j : Fin 3) :
    weightedCompleteThreeLapMatrix w i j ≠ 0 ↔ (⊤ : SimpleGraph (Fin 3)).Adj i j ∨ i = j := by
  have hw_pos : 0 < w := hw.1
  fin_cases i <;> fin_cases j <;> simp [weightedCompleteThreeLapMatrix_apply] <;> linarith
/-- Consensus kernel characterization of `(weightedCompleteThreeLapMatrix w).toEuclideanLin`. -/
theorem weightedCompleteThreeLapMatrix_toEuclideanLin_eq_zero_iff {w : ℝ}
    (hw : w ∈ Set.Ioc (0 : ℝ) 1) (y : EuclideanSpace ℝ (Fin 3)) :
    (weightedCompleteThreeLapMatrix w).toEuclideanLin y = 0 ↔ ∀ i j : Fin 3, y i = y j := by
  have hPSD := posSemidef_weightedCompleteThreeLapMatrix hw
  rw [toEuclideanLin_eq_zero_iff, ← hPSD.toLinearMap₂'_zero_iff, Matrix.toLinearMap₂'_apply',
    star_trivial, dotProduct_weightedCompleteThreeLapMatrix_mulVec]
  have hw_pos : 0 < w := hw.1; refine ⟨fun hzero ↦ ?_, fun hconst ↦ ?_⟩
  · have h01 : (y.ofLp 0 - y.ofLp 1) ^ 2 = 0 := le_antisymm
      (by nlinarith [sq_nonneg (y.ofLp 1 - y.ofLp 2), sq_nonneg (y.ofLp 0 - y.ofLp 2)])
      (sq_nonneg _)
    have h12 : (y.ofLp 1 - y.ofLp 2) ^ 2 = 0 := le_antisymm
      (by nlinarith [sq_nonneg (y.ofLp 0 - y.ofLp 1), sq_nonneg (y.ofLp 0 - y.ofLp 2)])
      (sq_nonneg _)
    have hy01 : y 0 = y 1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h01)
    have hy12 : y 1 = y 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h12)
    intro i j; fin_cases i <;> fin_cases j <;> dsimp only <;> grind
  · change (y 0 - y 1) ^ 2 + (y 1 - y 2) ^ 2 + w * (y 0 - y 2) ^ 2 = 0
    rw [hconst 0 2, hconst 1 2]; ring
private theorem weightedCompleteThreeLapMatrix_mulVec_vec3 (w a b c : ℝ) :
    weightedCompleteThreeLapMatrix w *ᵥ ![a, b, c] =
      ![(1 + w) * a - b - w * c, -a + 2 * b - c, -w * a - b + (1 + w) * c] := by
  rw [funext_iff]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
    Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  refine ⟨?_, ?_, ?_⟩ <;> (simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three,
    weightedCompleteThreeLapMatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]; ring)
/-- `![1, 1, 1]` is in the kernel of `weightedCompleteThreeLapMatrix w`. -/
theorem weightedCompleteThreeLapMatrix_mulVec_ones (w : ℝ) :
    weightedCompleteThreeLapMatrix w *ᵥ ![1, 1, 1] = 0 := by
  rw [weightedCompleteThreeLapMatrix_mulVec_vec3]; ext i; fin_cases i <;> simp <;> ring
/-- `![1, 0, -1]` is an eigenvector of `weightedCompleteThreeLapMatrix w` for `1 + 2 * w`. -/
theorem weightedCompleteThreeLapMatrix_mulVec_one_zero_neg_one (w : ℝ) :
    weightedCompleteThreeLapMatrix w *ᵥ ![1, 0, -1] = (1 + 2 * w) • ![1, 0, -1] := by
  rw [weightedCompleteThreeLapMatrix_mulVec_vec3]; ext i; fin_cases i <;> simp <;> ring
/-- `![1, -2, 1]` is an eigenvector of `weightedCompleteThreeLapMatrix w` for `3`. -/
theorem weightedCompleteThreeLapMatrix_mulVec_one_neg_two_one (w : ℝ) :
    weightedCompleteThreeLapMatrix w *ᵥ ![1, -2, 1] = (3 : ℝ) • ![1, -2, 1] := by
  rw [weightedCompleteThreeLapMatrix_mulVec_vec3]; ext i; fin_cases i <;> simp <;> ring
private theorem eigenvalues₀_weightedCompleteThreeLapMatrix {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1)
    (k : Fin (Fintype.card (Fin 3))) :
    (isHermitian_weightedCompleteThreeLapMatrix w).eigenvalues₀ k =
      ![3, 1 + 2 * w, 0] (finCongr (Fintype.card_fin 3) k) := by
  let u : Fin 3 → EuclideanSpace ℝ (Fin 3) := ![(Real.sqrt 6)⁻¹ • WithLp.toLp 2 ![1, -2, 1],
    (Real.sqrt 2)⁻¹ • WithLp.toLp 2 ![1, 0, -1], (Real.sqrt 3)⁻¹ • WithLp.toLp 2 ![1, 1, 1]]
  let μ : Fin 3 → ℝ := ![3, 1 + 2 * w, 0]
  have hon : Orthonormal ℝ u := by
    rw [orthonormal_iff_ite]; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true,
      Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
      (simp only [u, PiLp.inner_apply, Fin.sum_univ_three, RCLike.inner_apply,
        RCLike.conj_to_real, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq,
        ↓reduceIte, Fin.isValue]; ring_nf) <;>
      (rw [inv_pow, Real.sq_sqrt (by norm_num), inv_mul_cancel₀ (by norm_num)])
  have hμ : Antitone μ := by
    change ∀ i j : Fin 3, i ≤ j → μ j ≤ μ i; simp only [Fin.forall_fin_succ, IsEmpty.forall_iff,
      and_true, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;> simp [μ] <;> linarith [hw.1, hw.2]
  have heig : ∀ i : Fin 3, weightedCompleteThreeLapMatrix w *ᵥ (u i).ofLp = μ i • (u i).ofLp := by
    simp only [Fin.forall_fin_succ, IsEmpty.forall_iff, and_true, Fin.succ_zero_eq_one,
      Fin.succ_one_eq_two]; refine ⟨?_, ?_, ?_⟩
    · change weightedCompleteThreeLapMatrix w *ᵥ ((Real.sqrt 6)⁻¹ • ![1, -2, 1]) =
        (3 : ℝ) • ((Real.sqrt 6)⁻¹ • ![1, -2, 1])
      rw [Matrix.mulVec_smul, weightedCompleteThreeLapMatrix_mulVec_one_neg_two_one, smul_comm]
    · change weightedCompleteThreeLapMatrix w *ᵥ ((Real.sqrt 2)⁻¹ • ![1, 0, -1]) =
        (1 + 2 * w) • ((Real.sqrt 2)⁻¹ • ![1, 0, -1])
      rw [Matrix.mulVec_smul, weightedCompleteThreeLapMatrix_mulVec_one_zero_neg_one, smul_comm]
    · change weightedCompleteThreeLapMatrix w *ᵥ ((Real.sqrt 3)⁻¹ • ![1, 1, 1]) =
        (0 : ℝ) • ((Real.sqrt 3)⁻¹ • ![1, 1, 1])
      rw [Matrix.mulVec_smul, weightedCompleteThreeLapMatrix_mulVec_ones, smul_zero, zero_smul]
  exact eigenvalues₀_eq_of_orthonormal_mulVec (isHermitian_weightedCompleteThreeLapMatrix w)
    hon hμ heig k
/-- For `w ∈ (0, 1]`, the operator norm of `weightedCompleteThreeLapMatrix w` is `3`. -/
theorem norm_weightedCompleteThreeLapMatrix_toEuclideanLin {w : ℝ} (hw : w ∈ Set.Ioc (0 : ℝ) 1) :
    ‖(weightedCompleteThreeLapMatrix w).toEuclideanLin.toContinuousLinearMap‖ = 3 := by
  have hPSD := posSemidef_weightedCompleteThreeLapMatrix hw
  rw [norm_toEuclideanLin_eq_eigenvalues₀_zero (by decide) hPSD]
  change (isHermitian_weightedCompleteThreeLapMatrix w).eigenvalues₀ ⟨0, by simp⟩ = 3
  rw [eigenvalues₀_weightedCompleteThreeLapMatrix hw]; rfl
/-- For `w ∈ (0, 1]`, the smallest nonzero singular value of `weightedCompleteThreeLapMatrix w` is
`1 + 2 * w`. -/
theorem smallestNonzeroSingularValue_weightedCompleteThreeLapMatrix_toEuclideanLin {w : ℝ}
    (hw : w ∈ Set.Ioc (0 : ℝ) 1) : ContinuousLinearMap.smallestNonzeroSingularValue
      (weightedCompleteThreeLapMatrix w).toEuclideanLin.toContinuousLinearMap = 1 + 2 * w := by
  have hPSD := posSemidef_weightedCompleteThreeLapMatrix hw
  rw [smallestNonzeroSingularValue_toEuclideanLin_eq_eigenvalues₀ (by decide) hPSD
    (weightedCompleteThreeLapMatrix_toEuclideanLin_eq_zero_iff hw)]
  change (isHermitian_weightedCompleteThreeLapMatrix w).eigenvalues₀ ⟨1, by simp⟩ = 1 + 2 * w
  rw [eigenvalues₀_weightedCompleteThreeLapMatrix hw]; rfl
/-- Choice `w = (3 / κ_W - 1) / 2 ∈ (0, 1]` achieving spectral condition ratio `κ_W ∈ [1, 3)`. -/
theorem norm_div_smallestNonzeroSingularValue_weightedCompleteThreeLapMatrix {κ_W : ℝ}
    (hκ : κ_W ∈ Set.Ico (1 : ℝ) 3) : let w := (3 / κ_W - 1) / 2
    w ∈ Set.Ioc (0 : ℝ) 1 ∧
      ‖(weightedCompleteThreeLapMatrix w).toEuclideanLin.toContinuousLinearMap‖ /
        ContinuousLinearMap.smallestNonzeroSingularValue
          (weightedCompleteThreeLapMatrix w).toEuclideanLin.toContinuousLinearMap = κ_W := by
  rcases hκ with ⟨hκ1, hκ3⟩; have hκ_pos : 0 < κ_W := by linarith
  set w : ℝ := (3 / κ_W - 1) / 2
  have hw_mem : w ∈ Set.Ioc (0 : ℝ) 1 :=
    ⟨by have := (one_lt_div hκ_pos).mpr hκ3; linarith [show w = (3 / κ_W - 1) / 2 from rfl],
      by have := div_le_self (by norm_num : (0 : ℝ) ≤ 3) hκ1
         linarith [show w = (3 / κ_W - 1) / 2 from rfl]⟩
  refine ⟨hw_mem, ?_⟩; rw [norm_weightedCompleteThreeLapMatrix_toEuclideanLin hw_mem,
    smallestNonzeroSingularValue_weightedCompleteThreeLapMatrix_toEuclideanLin hw_mem,
    show 1 + 2 * w = 3 / κ_W by simp only [w]; ring]; field_simp [hκ_pos.ne']
/-- Existence of `w ∈ (0, 1]` achieving exact condition ratio `κ_W` for every `κ_W ∈ [1, 3)`. -/
theorem exists_weightedCompleteThreeLapMatrix_condRatio_eq {κ_W : ℝ}
    (hκ : κ_W ∈ Set.Ico (1 : ℝ) 3) : ∃ w ∈ Set.Ioc (0 : ℝ) 1,
      ‖(weightedCompleteThreeLapMatrix w).toEuclideanLin.toContinuousLinearMap‖ /
        ContinuousLinearMap.smallestNonzeroSingularValue
          (weightedCompleteThreeLapMatrix w).toEuclideanLin.toContinuousLinearMap = κ_W := by
  let h := norm_div_smallestNonzeroSingularValue_weightedCompleteThreeLapMatrix hκ
  exact ⟨(3 / κ_W - 1) / 2, h.1, h.2⟩
end Papers.arxiv_2407_02020
