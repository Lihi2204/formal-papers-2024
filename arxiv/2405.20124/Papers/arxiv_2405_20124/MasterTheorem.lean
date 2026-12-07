module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Man-Chung Yue, Yves Rychener, Daniel Kuhn,
   Viet Anh Nguyen, "A Geometric Unification of Distributionally Robust Covariance Estimators:
   Shrinking the Spectrum by Inflating the Ambiguity Set", arXiv:2405.20124 (v3),
   https://arxiv.org/abs/2405.20124. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20124.Core

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Master Theorem for Distributionally Robust Covariance Shrinkage Estimators

Reduction of minimum-Frobenius-norm covariance estimation over a spectral-divergence ambiguity set
to a univariate dual root-finding equation and nonlinear eigenvalue shrinkage map under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2405_20124.prop_vec_equivalence`,
  `Papers.arxiv_2405_20124.lem_opt_vector_sol_upper_bound`,
  `Papers.arxiv_2405_20124.isVecOpt_iff_isVecBoxOpt`: matrix/vector and box reductions.
- `Papers.arxiv_2405_20124.lem_negative_subgradient`,
  `Papers.arxiv_2405_20124.eigenvalueMap`, `Papers.arxiv_2405_20124.lem_a`,
  `Papers.arxiv_2405_20124.hasDerivAt_eigenvalueMap_left`: generator and eigenvalue map $s$.
- `Papers.arxiv_2405_20124.gammaDualEq`, `Papers.arxiv_2405_20124.gammaResidual`,
  `Papers.arxiv_2405_20124.lem_F_root`, `Papers.arxiv_2405_20124.optGamma`,
  `Papers.arxiv_2405_20124.optVec`, `Papers.arxiv_2405_20124.optMat`,
  `Papers.arxiv_2405_20124.prop_opt_vec_solution`,
  `Papers.arxiv_2405_20124.prop_gamma_reconstruction`,
  `Papers.arxiv_2405_20124.prop_opt_sol_existence`,
  `Papers.arxiv_2405_20124.thm_general_CSE`,
  `Papers.arxiv_2405_20124.existsUnique_general_CSE`: dual root and master shrinkage theorem.

## Source correspondence

- `main.tex`: `\eqref{eq:s}`, Theorem 1 `\label{thm:general_CSE}`,
  Proposition 2 `\label{prop:vec-equivalence}`, Proposition 3 `\label{prop:gamma-reconstruction}`,
  Lemma 5 `\label{lem:opt_vector_sol_upper_bound}`, Proposition 9 `\label{prop:opt_sol_existence}`,
  Proposition 10 `\label{prop:opt_vec_solution}`, Lemma 6 `\label{lem:negative_subgradient}`,
  Lemma 7 `\label{lem:a}` & `\eqref{eq:a'}`, Lemma 8 `\label{lem:F_root}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_20124

open Matrix Finset Filter Topology

section VecEquivalence

private lemma conj_diagonal_posSemidef {p : ℕ} (V : Matrix (Fin p) (Fin p) ℝ) {x : Fin p → ℝ}
    (hx : ∀ i, 0 ≤ x i) : (V * Matrix.diagonal x * Vᵀ).PosSemidef := by
  simpa using (Matrix.PosSemidef.diagonal hx).conjTranspose_mul_mul_same Vᵀ
private lemma orth_transpose_mul {p : ℕ} {U V : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    Uᵀ * V ∈ Matrix.orthogonalGroup (Fin p) ℝ :=
  mul_mem ((Matrix.mem_orthogonalGroup_iff (Fin p) ℝ).mpr hU.1) hV
private lemma conj_orth_transpose_mul {p : ℕ} {U V A : Matrix (Fin p) (Fin p) ℝ}
    (hU : U ∈ Matrix.orthogonalGroup (Fin p) ℝ) :
    U * ((Uᵀ * V) * A * (Uᵀ * V)ᵀ) * Uᵀ = V * A * Vᵀ := by
  have hUUt : U * Uᵀ = 1 := hU.2
  calc U * ((Uᵀ * V) * A * (Uᵀ * V)ᵀ) * Uᵀ = (U * Uᵀ) * V * A * Vᵀ * (U * Uᵀ) := by
        simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
    _ = V * A * Vᵀ := by rw [hUUt, Matrix.one_mul, Matrix.mul_one]

variable {p : ℕ} {D : MatrixDiv p} {d : GenDiv} {Shat Vhat S SStar : Matrix (Fin p) (Fin p) ℝ}
  {xhat x xStar : Fin p → ℝ} {ε : ℝ}

private lemma eigAsc_mem_vecFeasible (hSpec : SpectralDivergence D d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ)
    (hS : S ∈ UncertaintySet D Shat ε) : eigAsc hS.1.1 ∈ VecFeasible d xhat ε := by
  have hx_nn : ∀ i, 0 ≤ eigAsc hS.1.1 i := eigAsc_posSemidef_nonneg hS.1
  obtain ⟨VS, hVS, hS_eq⟩ := exists_orthogonal_spectral_asc hS.1.1
  have hW : Vhatᵀ * VS ∈ Matrix.orthogonalGroup (Fin p) ℝ := orth_transpose_mul hVhat hVS
  refine ⟨hx_nn, (hSpec.spectral _ _ hx_nn hxhat_nn).symm.trans_le
    ((hSpec.rearrange_le _ _ (monotone_eigAsc hS.1.1) hxhat_mono hx_nn hxhat_nn _ hW).trans ?_)⟩
  rw [← hSpec.orth_equiv _ _ Vhat (conj_diagonal_posSemidef (Vhatᵀ * VS) hx_nn)
    (Matrix.PosSemidef.diagonal hxhat_nn) hVhat, conj_orth_transpose_mul hVhat, ← hS_eq, ← hShat_eq]
  exact hS.2
private lemma conj_diagonal_mem_uncertaintySet (hSpec : SpectralDivergence D d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ) (hx : x ∈ VecFeasible d xhat ε) :
    Vhat * Matrix.diagonal x * Vhatᵀ ∈ UncertaintySet D Shat ε :=
  ⟨conj_diagonal_posSemidef Vhat hx.1, hShat_eq ▸ D_conj_diagonal hSpec hVhat hx.1 hxhat_nn ▸ hx.2⟩

theorem prop_vec_equivalence_i (hSpec : SpectralDivergence D d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ) :
    (UncertaintySet D Shat ε).Nonempty ↔ (VecFeasible d xhat ε).Nonempty :=
  ⟨fun ⟨_, hS⟩ ↦ ⟨_, eigAsc_mem_vecFeasible hSpec hVhat hxhat_mono hxhat_nn hShat_eq hS⟩,
   fun ⟨_, hx⟩ ↦ ⟨_, conj_diagonal_mem_uncertaintySet hSpec hVhat hxhat_nn hShat_eq hx⟩⟩
theorem prop_vec_equivalence_ii (hSpec : SpectralDivergence D d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ)
    (hxStar : IsVecOpt d xhat ε xStar) :
    IsMatOpt D Shat ε (Vhat * Matrix.diagonal xStar * Vhatᵀ) := by
  refine ⟨conj_diagonal_mem_uncertaintySet hSpec hVhat hxhat_nn hShat_eq hxStar.1, fun S hS ↦ ?_⟩
  change frobNormSq (Vhat * Matrix.diagonal xStar * Vhatᵀ) ≤ frobNormSq S
  rw [frobNormSq_conj_orthogonal hVhat, frobNormSq_diagonal, frobNormSq_eq_sum_sq_eigAsc hS.1.1]
  exact hxStar.2 (eigAsc_mem_vecFeasible hSpec hVhat hxhat_mono hxhat_nn hShat_eq hS)
theorem prop_vec_equivalence_iii (hSpec : SpectralDivergence D d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ)
    (hMat : IsMatOpt D Shat ε SStar) : IsVecOpt d xhat ε (eigAsc hMat.1.1.1) := by
  refine ⟨eigAsc_mem_vecFeasible hSpec hVhat hxhat_mono hxhat_nn hShat_eq hMat.1, fun x hx ↦ ?_⟩
  change euclidNormSq (eigAsc hMat.1.1.1) ≤ euclidNormSq x
  calc euclidNormSq (eigAsc hMat.1.1.1) = frobNormSq SStar :=
        (frobNormSq_eq_sum_sq_eigAsc hMat.1.1.1).symm
    _ ≤ frobNormSq (Vhat * Matrix.diagonal x * Vhatᵀ) :=
        hMat.2 (conj_diagonal_mem_uncertaintySet hSpec hVhat hxhat_nn hShat_eq hx)
    _ = euclidNormSq x := by rw [frobNormSq_conj_orthogonal hVhat, frobNormSq_diagonal]
theorem prop_vec_equivalence_iv (hSpec : SpectralDivergence D d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ) :
    sInf (frobNormSq '' UncertaintySet D Shat ε) =
      sInf (euclidNormSq '' VecFeasible d xhat ε) := by
  by_cases hne : (UncertaintySet D Shat ε).Nonempty
  · have hne_v := (prop_vec_equivalence_i hSpec hVhat hxhat_mono hxhat_nn hShat_eq).mp hne
    have hbm : BddBelow (frobNormSq '' UncertaintySet D Shat ε) :=
      ⟨0, fun _ ⟨S, _, hE⟩ ↦ hE ▸ frobNormSq_nonneg S⟩
    have hbv : BddBelow (euclidNormSq '' VecFeasible d xhat ε) :=
      ⟨0, fun _ ⟨x, _, hE⟩ ↦ hE ▸ euclidNormSq_nonneg x⟩
    refine le_antisymm (le_csInf (hne_v.image _) ?_) (le_csInf (hne.image _) ?_)
    · rintro _ ⟨x, hx, rfl⟩; rw [← frobNormSq_diagonal x, ← frobNormSq_conj_orthogonal hVhat]
      exact csInf_le hbm ⟨_, conj_diagonal_mem_uncertaintySet hSpec hVhat hxhat_nn hShat_eq hx, rfl⟩
    · rintro _ ⟨S, hS, rfl⟩; rw [frobNormSq_eq_sum_sq_eigAsc hS.1.1]
      exact csInf_le hbv
        ⟨_, eigAsc_mem_vecFeasible hSpec hVhat hxhat_mono hxhat_nn hShat_eq hS, rfl⟩
  · have hne_v : ¬ (VecFeasible d xhat ε).Nonempty := fun hv ↦
      hne ((prop_vec_equivalence_i hSpec hVhat hxhat_mono hxhat_nn hShat_eq).mpr hv)
    rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.not_nonempty_iff_eq_empty.mp hne_v,
      Set.image_empty, Set.image_empty]

/-- Full equivalence between the matrix and spectral vector minimization problems. -/
theorem prop_vec_equivalence (hSpec : SpectralDivergence D d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ) :
    ((UncertaintySet D Shat ε).Nonempty ↔ (VecFeasible d xhat ε).Nonempty) ∧
    (∀ xStar, IsVecOpt d xhat ε xStar → IsMatOpt D Shat ε (Vhat * Matrix.diagonal xStar * Vhatᵀ)) ∧
    (∀ SStar (hMat : IsMatOpt D Shat ε SStar), IsVecOpt d xhat ε (eigAsc hMat.1.1.1)) ∧
    sInf (frobNormSq '' UncertaintySet D Shat ε) = sInf (euclidNormSq '' VecFeasible d xhat ε) :=
  ⟨prop_vec_equivalence_i hSpec hVhat hxhat_mono hxhat_nn hShat_eq,
   fun _ hx ↦ prop_vec_equivalence_ii hSpec hVhat hxhat_mono hxhat_nn hShat_eq hx,
   fun _ hM ↦ prop_vec_equivalence_iii hSpec hVhat hxhat_mono hxhat_nn hShat_eq hM,
   prop_vec_equivalence_iv hSpec hVhat hxhat_mono hxhat_nn hShat_eq⟩

private lemma trunc_mem_vecBoxFeasible (hSpec : SpectralDivergence D d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hdom : ∀ i, d (xhat i) (xhat i) ≠ ⊤)
    (hx : x ∈ VecFeasible d xhat ε) : (fun i ↦ min (x i) (xhat i)) ∈ VecBoxFeasible d xhat ε := by
  refine ⟨fun i ↦ ⟨le_min (hx.1 i) (hxhat_nn i), min_le_right _ _⟩,
    le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hx.2⟩
  by_cases hle : x i ≤ xhat i
  · simp [min_eq_left hle]
  · push Not at hle
    have hd0 := (hSpec.d_eq_zero_iff i.pos (hxhat_nn i) (hxhat_nn i) (hdom i)).mpr rfl
    simpa [min_eq_right hle.le, hd0] using hSpec.d_nonneg i.pos (hx.1 i) (hxhat_nn i)

/-- Componentwise eigenvalue shrinkage for any optimal solution of the spectral vector problem. -/
theorem lem_opt_vector_sol_upper_bound (hSpec : SpectralDivergence D d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hdom : ∀ i, d (xhat i) (xhat i) ≠ ⊤)
    (hxStar : IsVecOpt d xhat ε xStar) (i : Fin p) :
    d (xStar i) (xhat i) ≠ ⊤ ∧ xStar i ≤ xhat i ∧ (xhat i = 0 → xStar i = 0) := by
  have hfin : d (xStar i) (xhat i) ≠ ⊤ := fun htop ↦ by
    have hsum := hxStar.1.2; rw [WithTop.sum_eq_top.mpr ⟨i, mem_univ i, htop⟩] at hsum
    exact not_le_of_gt (WithTop.coe_lt_top ε) hsum
  have hle : xStar i ≤ xhat i := by
    by_contra! hgt; have hT := trunc_mem_vecBoxFeasible hSpec hxhat_nn hdom hxStar.1
    have hlt : euclidNormSq (fun k ↦ min (xStar k) (xhat k)) < euclidNormSq xStar :=
      Finset.sum_lt_sum (fun k _ ↦ sq_le_sq'
        (by linarith [le_min (hxStar.1.1 k) (hxhat_nn k), min_le_left (xStar k) (xhat k)])
        (min_le_left _ _)) ⟨i, mem_univ i, by
          dsimp only; rw [min_eq_right hgt.le]; exact sq_lt_sq' (by linarith [hxhat_nn i]) hgt⟩
    exact not_lt_of_ge (hxStar.2 ⟨fun k ↦ (hT.1 k).1, hT.2⟩) hlt
  exact ⟨hfin, hle, fun h0 ↦ le_antisymm (h0 ▸ hle) (hxStar.1.1 i)⟩
theorem isVecOpt_iff_isVecBoxOpt (hSpec : SpectralDivergence D d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hdom : ∀ i, d (xhat i) (xhat i) ≠ ⊤) :
    IsVecOpt d xhat ε xStar ↔ IsVecBoxOpt d xhat ε xStar :=
  ⟨fun hxS ↦ ⟨⟨fun i ↦ ⟨hxS.1.1 i,
      (lem_opt_vector_sol_upper_bound hSpec hxhat_nn hdom hxS i).2.1⟩, hxS.1.2⟩,
    fun _ hx ↦ hxS.2 ⟨fun i ↦ (hx.1 i).1, hx.2⟩⟩,
   fun hxB ↦ ⟨⟨fun i ↦ (hxB.1.1 i).1, hxB.1.2⟩, fun x hx ↦
    le_trans (hxB.2 (trunc_mem_vecBoxFeasible hSpec hxhat_nn hdom hx)) (Finset.sum_le_sum fun i _ ↦
      sq_le_sq' (by linarith [le_min (hx.1 i) (hxhat_nn i), min_le_left (x i) (xhat i)])
        (min_le_left _ _))⟩⟩

end VecEquivalence

section GeneratorAndEigenvalueMap

/-- Eigenvalue shrinkage map $s(\gamma, b)$ sending $(\gamma, b)$ to the unique root $a \in (0, b)$
of $2a + \gamma\,\partial_a d(a, b) = 0$ when $\gamma > 0$ and $b > 0$, and to $0$ otherwise. -/
noncomputable def eigenvalueMap (d : GenDiv) (γ b : ℝ) : ℝ :=
  @dite ℝ (0 < γ ∧ 0 < b ∧
      ∃! a : ℝ, a ∈ Set.Ioo 0 b ∧ 2 * a + γ * deriv (fun x ↦ dReal d x b) a = 0)
    (Classical.dec _) (fun h ↦ h.2.2.choose) (fun _ ↦ 0)
theorem eigenvalueMap_def (d : GenDiv) (γ b : ℝ) :
    eigenvalueMap d γ b = @dite ℝ (0 < γ ∧ 0 < b ∧
        ∃! a : ℝ, a ∈ Set.Ioo 0 b ∧ 2 * a + γ * deriv (fun x ↦ dReal d x b) a = 0)
      (Classical.dec _) (fun h ↦ h.2.2.choose) (fun _ ↦ 0) := by rfl
theorem eigenvalueMap_of_nonpos_left (d : GenDiv) {γ : ℝ} (hγ : γ ≤ 0) (b : ℝ) :
    eigenvalueMap d γ b = 0 := by rw [eigenvalueMap_def]; split_ifs with h <;> [linarith [h.1]; rfl]
theorem eigenvalueMap_of_nonpos_right (d : GenDiv) (γ : ℝ) {b : ℝ} (hb : b ≤ 0) :
    eigenvalueMap d γ b = 0 := by
  rw [eigenvalueMap_def]; split_ifs with h <;> [linarith [h.2.1]; rfl]
@[simp] theorem eigenvalueMap_zero_left (d : GenDiv) (b : ℝ) : eigenvalueMap d 0 b = 0 :=
  eigenvalueMap_of_nonpos_left d le_rfl b
@[simp] theorem eigenvalueMap_zero_right (d : GenDiv) (γ : ℝ) : eigenvalueMap d γ 0 = 0 :=
  eigenvalueMap_of_nonpos_right d γ le_rfl
theorem eigenvalueMap_nonneg (d : GenDiv) (γ b : ℝ) : 0 ≤ eigenvalueMap d γ b := by
  rw [eigenvalueMap_def]; split_ifs with h <;> [exact h.2.2.choose_spec.1.1.1.le; exact le_rfl]
theorem eigenvalueMap_le (d : GenDiv) (γ : ℝ) {b : ℝ} (hb : 0 ≤ b) : eigenvalueMap d γ b ≤ b := by
  rw [eigenvalueMap_def]; split_ifs with h <;> [exact h.2.2.choose_spec.1.1.2.le; exact hb]

theorem differentiableAt_dReal {d : GenDiv} (hConv : GeneratorConvexSmooth d) {a b : ℝ}
    (hb : 0 < b) (ha : 0 < a) : DifferentiableAt ℝ (fun x ↦ dReal d x b) a :=
  ((hConv.contDiffOn_Ioi b hb).contDiffAt (Ioi_mem_nhds ha)).differentiableAt (by decide)
private lemma contDiffOn_deriv_dReal {d : GenDiv} (hConv : GeneratorConvexSmooth d) {b : ℝ}
    (hb : 0 < b) : ContDiffOn ℝ 1 (deriv (fun x ↦ dReal d x b)) (Set.Ioi 0) :=
  (hConv.contDiffOn_Ioi b hb).deriv_of_isOpen isOpen_Ioi (by decide)
theorem differentiableAt_deriv_dReal {d : GenDiv} (hConv : GeneratorConvexSmooth d) {a b : ℝ}
    (hb : 0 < b) (ha : 0 < a) : DifferentiableAt ℝ (deriv (fun x ↦ dReal d x b)) a :=
  ((contDiffOn_deriv_dReal hConv hb).contDiffAt (Ioi_mem_nhds ha)).differentiableAt one_ne_zero
theorem deriv2_dReal_nonneg {d : GenDiv} (hConv : GeneratorConvexSmooth d) {a b : ℝ}
    (hb : 0 < b) (ha : a ∈ Set.Ioo 0 b) : 0 ≤ deriv (deriv (fun x ↦ dReal d x b)) a := by
  have hm := (hConv.convexOn_Ioc b hb).monotoneOn_deriv
    fun _ hx ↦ differentiableAt_dReal hConv hb hx.1
  rw [← derivWithin_of_mem_nhds (mem_of_superset (Ioo_mem_nhds ha.1 ha.2) Set.Ioo_subset_Ioc_self)]
  exact hm.derivWithin_nonneg
private lemma strictMonoOn_foc_lhs {d : GenDiv} (hConv : GeneratorConvexSmooth d) {γ b : ℝ}
    (hγ : 0 < γ) (hb : 0 < b) :
    StrictMonoOn (fun a ↦ 2 * a + γ * deriv (fun x ↦ dReal d x b) a) (Set.Ioc 0 b) :=
  fun _ ha₁ _ ha₂ hlt ↦ by
    have hm := (hConv.convexOn_Ioc b hb).monotoneOn_deriv
      (fun _ hx ↦ differentiableAt_dReal hConv hb hx.1) ha₁ ha₂ hlt.le
    linarith [mul_le_mul_of_nonneg_left hm hγ.le]
private lemma tendsto_untopD_of_ne_top {α : Type*} {l : Filter α} {f : α → WithTop ℝ} {r : ℝ}
    (htend : Tendsto f l (𝓝 (r : WithTop ℝ))) (hfin : ∀ᶠ x in l, f x ≠ ⊤) :
    Tendsto (fun x ↦ (f x).untopD 0) l (𝓝 r) := by
  rw [Metric.tendsto_nhds]; intro δ hδ
  have hmem : Set.Ioo ((r - δ : ℝ) : WithTop ℝ) ((r + δ : ℝ) : WithTop ℝ) ∈ 𝓝 (r : WithTop ℝ) :=
    Ioo_mem_nhds (WithTop.coe_lt_coe.mpr (by linarith)) (WithTop.coe_lt_coe.mpr (by linarith))
  filter_upwards [htend.eventually hmem, hfin] with x hx hne
  rcases WithTop.ne_top_iff_exists.mp hne with ⟨y, hy⟩; rw [← hy] at hx ⊢
  rw [WithTop.untopD_coe, Real.dist_eq, abs_lt]
  exact ⟨by linarith [WithTop.coe_lt_coe.mp hx.1], by linarith [WithTop.coe_lt_coe.mp hx.2]⟩

variable {p : ℕ} {D : MatrixDiv p} {d : GenDiv}

theorem dReal_nonneg (hSpec : SpectralDivergence D d) (hp : 0 < p) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ dReal d a b := by
  have hnn := hSpec.d_nonneg hp ha hb; rw [dReal_def]
  cases hd : d a b with
  | top => simp
  | coe r => rw [hd, ← WithTop.coe_zero, WithTop.coe_le_coe] at hnn; simpa using hnn
private lemma dReal_self_eq_zero (hSpec : SpectralDivergence D d) (hp : 0 < p) {b : ℝ}
    (hb : 0 ≤ b) (hfin : d b b ≠ ⊤) : dReal d b b = 0 := by
  rw [dReal_def, (hSpec.d_eq_zero_iff hp hb hb hfin).mpr rfl]; rfl
theorem dReal_self_eq_zero_of_pos (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b : ℝ} (hb : 0 < b) : dReal d b b = 0 :=
  dReal_self_eq_zero hSpec hp hb.le (hConv.finite_on_Ioc b hb b ⟨hb, le_rfl⟩)
private lemma dReal_pos_of_mem_Ioo (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {a b : ℝ} (hb : 0 < b) (ha : a ∈ Set.Ioo 0 b) :
    0 < dReal d a b := by
  have hfin := hConv.finite_on_Ioc b hb a ⟨ha.1, ha.2.le⟩
  refine lt_of_le_of_ne (dReal_nonneg hSpec hp ha.1.le hb.le) fun hzero ↦ ha.2.ne ?_
  exact (hSpec.d_eq_zero_iff hp ha.1.le hb.le hfin).mp
    (by rw [← coe_dReal hfin, ← hzero, WithTop.coe_zero])
theorem deriv_dReal_self_eq_zero (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b : ℝ} (hb : 0 < b) :
    deriv (fun x ↦ dReal d x b) b = 0 := by
  refine IsLocalMin.deriv_eq_zero ?_; filter_upwards [Ioi_mem_nhds hb] with x hx
  rw [dReal_self_eq_zero_of_pos hSpec hp hConv hb]; exact dReal_nonneg hSpec hp hx.le hb.le

/-- Strict negative subgradient inequalities on $(0, b)$:
$\partial_a d(a, b) \le -d(a, b)/(b - a) < -d(a, b)/b < 0$. -/
theorem lem_negative_subgradient (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {a b : ℝ} (hb : 0 < b) (ha : a ∈ Set.Ioo 0 b) :
    deriv (fun x ↦ dReal d x b) a ≤ -dReal d a b / (b - a) ∧
      -dReal d a b / (b - a) < -dReal d a b / b ∧ -dReal d a b / b < 0 := by
  have hd_pos : 0 < dReal d a b := dReal_pos_of_mem_Ioo hSpec hp hConv hb ha
  have hslope := (hConv.convexOn_Ioc b hb).deriv_le_slope ⟨ha.1, ha.2.le⟩ ⟨hb, le_rfl⟩ ha.2
    (differentiableAt_dReal hConv hb ha.1)
  rw [slope_def_field, dReal_self_eq_zero_of_pos hSpec hp hConv hb, zero_sub] at hslope
  have hdiv := div_lt_div_of_pos_left hd_pos (sub_pos.mpr ha.2) (sub_lt_self b ha.1)
  exact ⟨hslope, by rw [neg_div, neg_div]; exact neg_lt_neg hdiv,
    by rw [neg_div]; exact neg_lt_zero.mpr (div_pos hd_pos hb)⟩
theorem deriv_dReal_neg (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {a b : ℝ} (hb : 0 < b) (ha : a ∈ Set.Ioo 0 b) :
    deriv (fun x ↦ dReal d x b) a < 0 := by
  obtain ⟨h1, h2, h3⟩ := lem_negative_subgradient hSpec hp hConv hb ha; linarith
theorem strictAntiOn_dReal_Ioc (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun a ↦ dReal d a b) (Set.Ioc 0 b) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioc 0 b)
    ((hConv.contDiffOn_Ioi b hb).continuousOn.mono Set.Ioc_subset_Ioi_self) ?_
  rw [interior_Ioc]; exact fun _ hx ↦ deriv_dReal_neg hSpec hp hConv hb hx
theorem strictAntiOn_dReal_Icc (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b : ℝ} (hb : 0 < b) (h0 : d 0 b ≠ ⊤) :
    StrictAntiOn (fun a ↦ dReal d a b) (Set.Icc 0 b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 b) (fun a ha ↦ ?_)
    (by rw [interior_Icc]; exact fun _ hx ↦ deriv_dReal_neg hSpec hp hConv hb hx)
  have hfin : ∀ x ∈ Set.Icc 0 b, d x b ≠ ⊤ := fun x hx ↦
    (eq_or_lt_of_le hx.1).elim (fun hE ↦ hE ▸ h0)
      (fun hpos ↦ hConv.finite_on_Ioc b hb x ⟨hpos, hx.2⟩)
  rcases WithTop.ne_top_iff_exists.mp (hfin a ha) with ⟨r, hr⟩
  have hcont := (hSpec.continuousOn_first b hb).mono
    (show Set.Icc 0 b ⊆ Set.Ici 0 from fun _ hx ↦ hx.1) a ha
  rw [ContinuousWithinAt, ← hr] at hcont
  have hr_eq : dReal d a b = r := by rw [dReal_def, ← hr]; rfl
  rw [ContinuousWithinAt, hr_eq]
  exact tendsto_untopD_of_ne_top hcont (eventually_nhdsWithin_of_forall hfin)
theorem strictAntiOn_d_Icc (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b : ℝ} (hb : 0 < b) :
    StrictAntiOn (fun a ↦ d a b) (Set.Icc 0 b) := by
  intro a₁ ha₁ a₂ ha₂ hlt; dsimp only; have ha₂_pos : 0 < a₂ := lt_of_le_of_lt ha₁.1 hlt
  have hfin₂ : d a₂ b ≠ ⊤ := hConv.finite_on_Ioc b hb a₂ ⟨ha₂_pos, ha₂.2⟩
  rcases eq_or_lt_of_le ha₁.1 with rfl | ha₁_pos
  · by_cases h0 : d 0 b = ⊤
    · rw [h0, ← coe_dReal hfin₂]; exact WithTop.coe_lt_top _
    · rw [← coe_dReal h0, ← coe_dReal hfin₂, WithTop.coe_lt_coe]
      exact strictAntiOn_dReal_Icc hSpec hp hConv hb h0 ha₁ ha₂ hlt
  · rw [← coe_dReal (hConv.finite_on_Ioc b hb a₁ ⟨ha₁_pos, ha₁.2⟩), ← coe_dReal hfin₂,
      WithTop.coe_lt_coe]
    exact strictAntiOn_dReal_Ioc hSpec hp hConv hb ⟨ha₁_pos, ha₁.2⟩ ⟨ha₂_pos, ha₂.2⟩ hlt

theorem existsUnique_eigenvalue_root (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    ∃! a : ℝ, a ∈ Set.Ioo 0 b ∧ 2 * a + γ * deriv (fun x ↦ dReal d x b) a = 0 := by
  let H : ℝ → ℝ := fun a ↦ 2 * a + γ * deriv (fun x ↦ dReal d x b) a
  have hH_b : H b = 2 * b := by simp [H, deriv_dReal_self_eq_zero hSpec hp hConv hb]
  have hb2 : b / 2 ∈ Set.Ioo 0 b := ⟨by linarith, by linarith⟩
  set δ : ℝ := dReal d (b / 2) b; have hδ_pos : 0 < δ := dReal_pos_of_mem_Ioo hSpec hp hConv hb hb2
  set a₀ : ℝ := min (b / 4) (γ * δ / (4 * b))
  have ha₀_pos : 0 < a₀ := lt_min (by positivity) (by positivity)
  have ha₀_b2 : a₀ < b / 2 := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have ha₀_b : a₀ < b := by linarith
  have hH_a₀ : H a₀ < 0 := by
    have hd_gt := strictAntiOn_dReal_Ioc hSpec hp hConv hb ⟨ha₀_pos, ha₀_b.le⟩
      ⟨hb2.1, hb2.2.le⟩ ha₀_b2
    obtain ⟨h1, h2, _⟩ := lem_negative_subgradient hSpec hp hConv hb ⟨ha₀_pos, ha₀_b⟩
    have hdiv : -dReal d a₀ b / b < -δ / b := by
      rw [neg_div, neg_div]; exact neg_lt_neg (div_lt_div_of_pos_right hd_gt hb)
    have hmul : γ * deriv (fun x ↦ dReal d x b) a₀ < -(γ * δ / b) :=
      (mul_lt_mul_of_pos_left (by linarith) hγ).trans_eq (by ring)
    have ha₀_le : 2 * a₀ ≤ (γ * δ / b) / 2 :=
      (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans_eq (by ring)
    change 2 * a₀ + γ * deriv (fun x ↦ dReal d x b) a₀ < 0
    linarith [show 0 < γ * δ / b by positivity]
  have hH_cont : ContinuousOn H (Set.Icc a₀ b) :=
    ((continuous_const.mul continuous_id).continuousOn.add
      (continuousOn_const.mul (contDiffOn_deriv_dReal hConv hb).continuousOn)).mono
      fun _ hx ↦ lt_of_lt_of_le ha₀_pos hx.1
  obtain ⟨aS, haS_Icc, hH_S⟩ := intermediate_value_Icc ha₀_b.le hH_cont ⟨hH_a₀.le, by linarith⟩
  have haS_Ioo : aS ∈ Set.Ioo 0 b :=
    ⟨lt_trans ha₀_pos (lt_of_le_of_ne haS_Icc.1 fun hE ↦ by rw [← hE] at hH_S; linarith),
     lt_of_le_of_ne haS_Icc.2 fun hE ↦ by rw [hE] at hH_S; linarith⟩
  exact ⟨aS, ⟨haS_Ioo, hH_S⟩, fun _ ⟨hy, hHy⟩ ↦ (strictMonoOn_foc_lhs hConv hγ hb).injOn
    ⟨hy.1, hy.2.le⟩ ⟨haS_Ioo.1, haS_Ioo.2.le⟩ (hHy.trans hH_S.symm)⟩
private lemma eigenvalueMap_spec (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    eigenvalueMap d γ b ∈ Set.Ioo 0 b ∧
      2 * eigenvalueMap d γ b + γ * deriv (fun x ↦ dReal d x b) (eigenvalueMap d γ b) = 0 := by
  have hc : 0 < γ ∧ 0 < b ∧
      ∃! a : ℝ, a ∈ Set.Ioo 0 b ∧ 2 * a + γ * deriv (fun x ↦ dReal d x b) a = 0 :=
    ⟨hγ, hb, existsUnique_eigenvalue_root hSpec hp hConv hγ hb⟩
  rw [eigenvalueMap_def]; split_ifs; exact hc.2.2.choose_spec.1
theorem eigenvalueMap_mem_Ioo (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    eigenvalueMap d γ b ∈ Set.Ioo 0 b := (eigenvalueMap_spec hSpec hp hConv hγ hb).1
theorem eigenvalueMap_foc (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    2 * eigenvalueMap d γ b + γ * deriv (fun x ↦ dReal d x b) (eigenvalueMap d γ b) = 0 :=
  (eigenvalueMap_spec hSpec hp hConv hγ hb).2
theorem eigenvalueMap_eq_iff (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {γ b a : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    (a ∈ Set.Ioo 0 b ∧ 2 * a + γ * deriv (fun x ↦ dReal d x b) a = 0) ↔
      a = eigenvalueMap d γ b :=
  ⟨fun ha ↦ (existsUnique_eigenvalue_root hSpec hp hConv hγ hb).unique ha
    (eigenvalueMap_spec hSpec hp hConv hγ hb),
   fun hEq ↦ hEq ▸ eigenvalueMap_spec hSpec hp hConv hγ hb⟩
theorem lem_a_i (hSpec : SpectralDivergence D d) (hp : 0 < p) (hConv : GeneratorConvexSmooth d)
    {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    (∃! a : ℝ, a ∈ Set.Ioo 0 b ∧ 2 * a + γ * deriv (fun x ↦ dReal d x b) a = 0) ∧
      eigenvalueMap d γ b ∈ Set.Ioo 0 b ∧
      2 * eigenvalueMap d γ b + γ * deriv (fun x ↦ dReal d x b) (eigenvalueMap d γ b) = 0 :=
  ⟨existsUnique_eigenvalue_root hSpec hp hConv hγ hb, eigenvalueMap_spec hSpec hp hConv hγ hb⟩

private noncomputable def invEigMap (d : GenDiv) (b a : ℝ) : ℝ :=
  -2 * a / deriv (fun x ↦ dReal d x b) a
private lemma invEigMap_pos (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b a : ℝ} (hb : 0 < b) (ha : a ∈ Set.Ioo 0 b) :
    0 < invEigMap d b a :=
  div_pos_of_neg_of_neg (by linarith [ha.1]) (deriv_dReal_neg hSpec hp hConv hb ha)
private lemma eigenvalueMap_invEigMap (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b a : ℝ} (hb : 0 < b) (ha : a ∈ Set.Ioo 0 b) :
    eigenvalueMap d (invEigMap d b a) b = a := by
  have hne := (deriv_dReal_neg hSpec hp hConv hb ha).ne
  symm; rw [← eigenvalueMap_eq_iff hSpec hp hConv (invEigMap_pos hSpec hp hConv hb ha) hb]
  refine ⟨ha, ?_⟩; simp only [invEigMap]; field_simp [hne]; ring
private lemma invEigMap_eigenvalueMap (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    invEigMap d b (eigenvalueMap d γ b) = γ := by
  have ha := eigenvalueMap_mem_Ioo hSpec hp hConv hγ hb
  have hfoc := eigenvalueMap_foc hSpec hp hConv hγ hb
  simp only [invEigMap]; rw [div_eq_iff (deriv_dReal_neg hSpec hp hConv hb ha).ne]; linarith

theorem strictMonoOn_eigenvalueMap_Ici (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b : ℝ} (hb : 0 < b) :
    StrictMonoOn (fun γ ↦ eigenvalueMap d γ b) (Set.Ici 0) := by
  intro γ₁ hγ₁ γ₂ hγ₂ hlt; have hγ₂_pos : 0 < γ₂ := lt_of_le_of_lt hγ₁ hlt
  rcases eq_or_lt_of_le hγ₁ with rfl | hγ₁_pos
  · simpa using (eigenvalueMap_mem_Ioo hSpec hp hConv hγ₂_pos hb).1
  · have ha₁ := eigenvalueMap_mem_Ioo hSpec hp hConv hγ₁_pos hb
    have ha₂ := eigenvalueMap_mem_Ioo hSpec hp hConv hγ₂_pos hb
    have hf₁ := eigenvalueMap_foc hSpec hp hConv hγ₁_pos hb
    have hf₂ := eigenvalueMap_foc hSpec hp hConv hγ₂_pos hb
    have hmul := mul_lt_mul_of_neg_right hlt (deriv_dReal_neg hSpec hp hConv hb ha₁)
    by_contra! hge
    linarith [(strictMonoOn_foc_lhs hConv hγ₂_pos hb).monotoneOn
      ⟨ha₂.1, ha₂.2.le⟩ ⟨ha₁.1, ha₁.2.le⟩ hge]
theorem tendsto_eigenvalueMap_nhdsWithin_zero (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun γ ↦ eigenvalueMap d γ b) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro ε hε; set a_e : ℝ := min (ε / 2) (b / 2)
  have ha_e : a_e ∈ Set.Ioo 0 b :=
    ⟨lt_min (by positivity) (by positivity), lt_of_le_of_lt (min_le_right _ _) (by linarith)⟩
  filter_upwards [Ioo_mem_nhdsGT (invEigMap_pos hSpec hp hConv hb ha_e)] with γ hγ
  have hlt := (strictMonoOn_eigenvalueMap_Ici hSpec hp hConv hb hγ.1.le
    (invEigMap_pos hSpec hp hConv hb ha_e).le hγ.2).trans_eq
    (eigenvalueMap_invEigMap hSpec hp hConv hb ha_e)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (eigenvalueMap_nonneg d γ b)]
  linarith [min_le_left (ε / 2) (b / 2)]
private lemma continuousAt_eigenvalueMap_left (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    ContinuousAt (fun y ↦ eigenvalueMap d y b) γ := by
  have hm := eigenvalueMap_mem_Ioo hSpec hp hConv hγ hb
  exact ((strictMonoOn_eigenvalueMap_Ici hSpec hp hConv hb).mono
    Set.Ioi_subset_Ici_self).continuousAt_of_image_mem_nhds (Ioi_mem_nhds hγ)
    (mem_of_superset (Ioo_mem_nhds hm.1 hm.2) fun a ha ↦
      ⟨invEigMap d b a, invEigMap_pos hSpec hp hConv hb ha,
        eigenvalueMap_invEigMap hSpec hp hConv hb ha⟩)
theorem continuousOn_eigenvalueMap_Ici (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b : ℝ} (hb : 0 < b) :
    ContinuousOn (fun γ ↦ eigenvalueMap d γ b) (Set.Ici 0) := by
  intro γ hγ; rcases eq_or_lt_of_le hγ with rfl | hγ_pos
  · rw [Metric.continuousWithinAt_iff]; intro ε hε
    obtain ⟨δ, hδ, hb_δ⟩ := Metric.tendsto_nhdsWithin_nhds.mp
      (tendsto_eigenvalueMap_nhdsWithin_zero hSpec hp hConv hb) ε hε
    refine ⟨δ, hδ, fun x hx hdist ↦ ?_⟩; rcases eq_or_lt_of_le hx with rfl | hx_pos <;>
      [simpa using hε; simpa [eigenvalueMap_zero_left] using hb_δ hx_pos hdist]
  · exact (continuousAt_eigenvalueMap_left hSpec hp hConv hγ_pos hb).continuousWithinAt

/-- Explicit derivative formula $\partial_\gamma s(\gamma, b) = -\partial_a d(s(\gamma, b), b) /
(2 + \gamma\,\partial_a^2 d(s(\gamma, b), b))$ for $\gamma > 0$ and $b > 0$. -/
theorem hasDerivAt_eigenvalueMap_left (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {γ b : ℝ} (hγ : 0 < γ) (hb : 0 < b) :
    HasDerivAt (fun y ↦ eigenvalueMap d y b)
      (-deriv (fun x ↦ dReal d x b) (eigenvalueMap d γ b) /
        (2 + γ * deriv (deriv (fun x ↦ dReal d x b)) (eigenvalueMap d γ b))) γ := by
  set a := eigenvalueMap d γ b
  have ha := eigenvalueMap_mem_Ioo hSpec hp hConv hγ hb
  have hfoc := eigenvalueMap_foc hSpec hp hConv hγ hb
  set d1 := deriv (fun x ↦ dReal d x b) a; set d2 := deriv (deriv (fun x ↦ dReal d x b)) a
  have hd1_neg : d1 < 0 := deriv_dReal_neg hSpec hp hConv hb ha
  have hden_pos : 0 < 2 + γ * d2 := by linarith [mul_nonneg hγ.le (deriv2_dReal_nonneg hConv hb ha)]
  have hdiv : HasDerivAt (invEigMap d b) ((-2 * d1 - -2 * a * d2) / d1 ^ 2) a :=
    (by simpa using (hasDerivAt_id a).const_mul (-2) : HasDerivAt (fun x ↦ -2 * x) (-2) a).fun_div
      (differentiableAt_deriv_dReal hConv hb ha.1).hasDerivAt hd1_neg.ne
  have hval : (-2 * d1 - -2 * a * d2) / d1 ^ 2 = -(2 + γ * d2) / d1 := by
    rw [div_eq_div_iff (pow_ne_zero 2 hd1_neg.ne) hd1_neg.ne]; linear_combination d1 * d2 * hfoc
  have hleft : ∀ᶠ y in 𝓝 γ, invEigMap d b (eigenvalueMap d y b) = y := by
    filter_upwards [Ioi_mem_nhds hγ] with y hy; exact invEigMap_eigenvalueMap hSpec hp hConv hy hb
  have hval_inv : (-(2 + γ * d2) / d1)⁻¹ = -d1 / (2 + γ * d2) := by
    field_simp [hd1_neg.ne, hden_pos.ne']
  exact hval_inv ▸ HasDerivAt.of_local_left_inverse
    (continuousAt_eigenvalueMap_left hSpec hp hConv hγ hb) (hval ▸ hdiv)
    (div_ne_zero (neg_ne_zero.mpr hden_pos.ne') hd1_neg.ne) hleft
theorem lem_a_ii (hSpec : SpectralDivergence D d) (hp : 0 < p) (hConv : GeneratorConvexSmooth d)
    {b : ℝ} (hb : 0 < b) :
    ContinuousOn (fun γ ↦ eigenvalueMap d γ b) (Set.Ici 0) ∧
      StrictMonoOn (fun γ ↦ eigenvalueMap d γ b) (Set.Ici 0) ∧
      DifferentiableOn ℝ (fun γ ↦ eigenvalueMap d γ b) (Set.Ioi 0) :=
  ⟨continuousOn_eigenvalueMap_Ici hSpec hp hConv hb,
   strictMonoOn_eigenvalueMap_Ici hSpec hp hConv hb, fun _ hγ ↦
     (hasDerivAt_eigenvalueMap_left hSpec hp hConv hγ hb).differentiableAt.differentiableWithinAt⟩
theorem tendsto_eigenvalueMap_atTop (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {b : ℝ} (hb : 0 < b) :
    Tendsto (fun γ ↦ eigenvalueMap d γ b) atTop (𝓝 b) := by
  rw [tendsto_order]; refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
  · set a : ℝ := max (b / 2) ((x + b) / 2)
    have ha : a ∈ Set.Ioo 0 b :=
      ⟨lt_of_lt_of_le (by positivity) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    have hγ₀ : 0 < invEigMap d b a := invEigMap_pos hSpec hp hConv hb ha
    filter_upwards [eventually_ge_atTop (invEigMap d b a)] with γ hγ
    exact lt_of_lt_of_le (lt_of_lt_of_le (by linarith) (le_max_right _ _))
      ((eigenvalueMap_invEigMap hSpec hp hConv hb ha).symm.trans_le
        ((strictMonoOn_eigenvalueMap_Ici hSpec hp hConv hb).monotoneOn hγ₀.le
          (le_trans hγ₀.le hγ) hγ))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with γ hγ
    exact lt_trans (eigenvalueMap_mem_Ioo hSpec hp hConv hγ hb).2 hy
theorem lem_a_iii (hSpec : SpectralDivergence D d) (hp : 0 < p) (hConv : GeneratorConvexSmooth d)
    {b : ℝ} (hb : 0 < b) :
    Tendsto (fun γ ↦ eigenvalueMap d γ b) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun γ ↦ eigenvalueMap d γ b) atTop (𝓝 b) :=
  ⟨tendsto_eigenvalueMap_nhdsWithin_zero hSpec hp hConv hb,
   tendsto_eigenvalueMap_atTop hSpec hp hConv hb⟩

/-- Analytical properties of the nonlinear eigenvalue shrinkage map $s(\gamma, b)$. -/
theorem lem_a (hSpec : SpectralDivergence D d) (hp : 0 < p) (hConv : GeneratorConvexSmooth d) :
    (∀ γ > 0, ∀ b > 0,
      (∃! a : ℝ, a ∈ Set.Ioo 0 b ∧ 2 * a + γ * deriv (fun x ↦ dReal d x b) a = 0) ∧
      eigenvalueMap d γ b ∈ Set.Ioo 0 b ∧
      2 * eigenvalueMap d γ b + γ * deriv (fun x ↦ dReal d x b) (eigenvalueMap d γ b) = 0) ∧
    (∀ b > 0, ContinuousOn (fun γ ↦ eigenvalueMap d γ b) (Set.Ici 0) ∧
      StrictMonoOn (fun γ ↦ eigenvalueMap d γ b) (Set.Ici 0) ∧
      DifferentiableOn ℝ (fun γ ↦ eigenvalueMap d γ b) (Set.Ioi 0)) ∧
    (∀ b > 0, Tendsto (fun γ ↦ eigenvalueMap d γ b) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun γ ↦ eigenvalueMap d γ b) atTop (𝓝 b)) :=
  ⟨fun _ hγ _ hb ↦ lem_a_i hSpec hp hConv hγ hb,
   fun _ hb ↦ lem_a_ii hSpec hp hConv hb, fun _ hb ↦ lem_a_iii hSpec hp hConv hb⟩

end GeneratorAndEigenvalueMap

section DualRootAndMaster

theorem InputRegularity.pos_p {p : ℕ} {d : GenDiv} {xhat : Fin p → ℝ} {ε : ℝ}
    (hReg : InputRegularity d xhat ε) : 0 < p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have hb := hReg.eps_lt_bar
    simp only [univ_eq_empty, sum_empty, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hb
    linarith [hReg.eps_pos]
  · exact hp
theorem InputRegularity.exists_pos {p : ℕ} {D : MatrixDiv p} {d : GenDiv}
    (hSpec : SpectralDivergence D d) {xhat : Fin p → ℝ} {ε : ℝ}
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε) : ∃ i : Fin p, 0 < xhat i := by
  by_contra! hle
  have hd0 : ∀ i, d 0 (xhat i) = 0 := fun i ↦ by
    have h0 : xhat i = 0 := le_antisymm (hle i) (hxhat_nn i)
    have hdom := hReg.diag_dom i; rw [h0] at hdom ⊢
    exact (hSpec.d_eq_zero_iff hReg.pos_p le_rfl le_rfl hdom).mpr rfl
  have hb := hReg.eps_lt_bar
  rw [Finset.sum_eq_zero fun i _ ↦ hd0 i, ← WithTop.coe_zero, WithTop.coe_lt_coe] at hb
  linarith [hReg.eps_pos]

/-- Extended-real dual divergence sum $\sum_{i=1}^p d(s(\gamma, \widehat{x}_i), \widehat{x}_i)$. -/
noncomputable def gammaDualEq (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (γ : ℝ) : WithTop ℝ :=
  ∑ i, d (eigenvalueMap d γ (xhat i)) (xhat i)
@[simp] theorem gammaDualEq_apply (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (γ : ℝ) :
    gammaDualEq d xhat γ = ∑ i, d (eigenvalueMap d γ (xhat i)) (xhat i) := by rfl
/-- Real-valued dual residual $F(\gamma) = \sum_{i=1}^p d_{\mathbb{R}}(s(\gamma, \widehat{x}_i),
\widehat{x}_i) - \varepsilon$. -/
noncomputable def gammaResidual (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (ε γ : ℝ) : ℝ :=
  (∑ i, dReal d (eigenvalueMap d γ (xhat i)) (xhat i)) - ε
@[simp] theorem gammaResidual_apply (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (ε γ : ℝ) :
    gammaResidual d xhat ε γ = (∑ i, dReal d (eigenvalueMap d γ (xhat i)) (xhat i)) - ε := by rfl
/-- Optimal positive Lagrange multiplier $\gamma^\star$, defined as the unique positive root of the
dual residual $F(\gamma) = 0$ when it exists, and $0$ otherwise. -/
noncomputable def optGamma (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) : ℝ :=
  @dite ℝ (∃! γ : ℝ, 0 < γ ∧ gammaResidual d xhat ε γ = 0)
    (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0)
theorem optGamma_def (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) :
    optGamma d xhat ε = @dite ℝ (∃! γ : ℝ, 0 < γ ∧ gammaResidual d xhat ε γ = 0)
      (Classical.dec _) (fun h ↦ h.choose) (fun _ ↦ 0) := by rfl
/-- Candidate optimal shrunk eigenvalue vector $x^\star_i = s(\gamma^\star, \widehat{x}_i)$. -/
noncomputable def optVec (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) (i : Fin p) : ℝ :=
  eigenvalueMap d (optGamma d xhat ε) (xhat i)
@[simp] theorem optVec_apply (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) (i : Fin p) :
    optVec d xhat ε i = eigenvalueMap d (optGamma d xhat ε) (xhat i) := by rfl
/-- Candidate optimal shrunk covariance estimator
$X^\star = \widehat{V}\,\mathrm{Diag}(x^\star)\,\widehat{V}^\top$. -/
noncomputable def optMat (d : GenDiv) {p : ℕ} (Vhat : Matrix (Fin p) (Fin p) ℝ)
    (xhat : Fin p → ℝ) (ε : ℝ) : Matrix (Fin p) (Fin p) ℝ :=
  Vhat * Matrix.diagonal (optVec d xhat ε) * Vhatᵀ
theorem optMat_def (d : GenDiv) {p : ℕ} (Vhat : Matrix (Fin p) (Fin p) ℝ)
    (xhat : Fin p → ℝ) (ε : ℝ) :
    optMat d Vhat xhat ε = Vhat * Matrix.diagonal (optVec d xhat ε) * Vhatᵀ := by rfl
theorem optVec_nonneg (d : GenDiv) {p : ℕ} (xhat : Fin p → ℝ) (ε : ℝ) (i : Fin p) :
    0 ≤ optVec d xhat ε i := eigenvalueMap_nonneg d _ _
theorem optVec_le (d : GenDiv) {p : ℕ} {xhat : Fin p → ℝ} (ε : ℝ)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (i : Fin p) : optVec d xhat ε i ≤ xhat i :=
  eigenvalueMap_le d _ (hxhat_nn i)
theorem optVec_eq_zero_of_eq_zero (d : GenDiv) {p : ℕ} {xhat : Fin p → ℝ} (ε : ℝ)
    {i : Fin p} (hi : xhat i = 0) : optVec d xhat ε i = 0 := by simp [optVec_apply, hi]
theorem optMat_posSemidef (d : GenDiv) {p : ℕ} (Vhat : Matrix (Fin p) (Fin p) ℝ)
    (xhat : Fin p → ℝ) (ε : ℝ) : (optMat d Vhat xhat ε).PosSemidef := by
  rw [optMat_def]; exact conj_diagonal_posSemidef Vhat (optVec_nonneg d xhat ε)
theorem isShrinkageEstimator_optMat (d : GenDiv) {p : ℕ} {Shat Vhat : Matrix (Fin p) (Fin p) ℝ}
    {xhat : Fin p → ℝ} (ε : ℝ) (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ) :
    IsShrinkageEstimator (optMat d Vhat xhat ε) Shat :=
  ⟨Vhat, hVhat, optVec d xhat ε, xhat,
    fun i ↦ ⟨optVec_nonneg d xhat ε i, optVec_le d ε hxhat_nn i⟩, optMat_def d Vhat xhat ε,
    hShat_eq⟩

private lemma tendsto_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | insert i s hi ih => simpa only [Finset.sum_insert hi] using
      (hf i (mem_insert_self i s)).add (ih fun j hj ↦ hf j (mem_insert_of_mem hj))
private lemma eq_of_adj_eq {p : ℕ} (f : Fin p → ℝ) (i : Fin p) :
    ∀ (m : ℕ) (hm : m < p), i.1 ≤ m →
      (∀ b b' : Fin p, b'.1 = b.1 + 1 → i.1 ≤ b.1 → b.1 < m → f b = f b') → f i = f ⟨m, hm⟩
  | 0, hm, hi, _ => congrArg f (Fin.ext (Nat.eq_zero_of_le_zero hi))
  | m + 1, hm, hi, hadj => by
    rcases Nat.eq_or_lt_of_le hi with hEq | hlt
    · exact congrArg f (Fin.ext hEq)
    · have hm_lt : m < p := Nat.lt_of_succ_lt hm
      exact (eq_of_adj_eq f i m hm_lt (Nat.le_of_lt_succ hlt) fun b b' hb hib hbm ↦
        hadj b b' hb hib (Nat.lt_succ_of_lt hbm)).trans
        (hadj ⟨m, hm_lt⟩ ⟨m + 1, hm⟩ rfl (Nat.le_of_lt_succ hlt) (Nat.lt_succ_self m))
private lemma conj_diagonal_eq_of_rearrangementAligned {p : ℕ} {x y : Fin p → ℝ}
    {W : Matrix (Fin p) (Fin p) ℝ} (hW : W ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hdep : ∀ a a' : Fin p, y a = y a' → x a = x a') (hAlign : IsRearrangementAligned x y W) :
    W * Matrix.diagonal x * Wᵀ = Matrix.diagonal x := by
  have hentry : ∀ i j : Fin p, W i j ≠ 0 → x i = x j := fun i j hWij ↦
    (le_total i.1 j.1).elim
      (fun hij ↦ eq_of_adj_eq x i j.1 j.2 hij fun b b' hb hib hbj ↦
        (hAlign i j hWij b b' b b' hb hb (Or.inl ⟨hib, le_rfl, hbj⟩)).elim (hdep b b') id)
      (fun hji ↦ (eq_of_adj_eq x j i.1 i.2 hji fun b b' hb hjb hbi ↦
        (hAlign i j hWij b b' b b' hb hb (Or.inr ⟨hjb, le_rfl, hbi⟩)).elim (hdep b b') id).symm)
  have hWD : W * Matrix.diagonal x = Matrix.of fun i j ↦ x i * W i j := by
    ext i j; rw [Matrix.mul_diagonal, Matrix.of_apply]
    by_cases hWij : W i j = 0 <;> [simp [hWij]; rw [hentry i j hWij, mul_comm]]
  have hWWt : W * Wᵀ = 1 := hW.2; ext i k
  have hmul : (W * Matrix.diagonal x * Wᵀ) i k = x i * (W * Wᵀ) i k := by
    rw [hWD]; simp only [Matrix.mul_apply, Matrix.of_apply, transpose_apply, mul_assoc, ← mul_sum]
  rw [hmul, hWWt]; rcases eq_or_ne i k with rfl | hik <;> [simp; simp [hik]]
private lemma convexOn_subgrad_le {s : Set ℝ} {f : ℝ → ℝ} (hconv : ConvexOn ℝ s f)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) (hd : DifferentiableAt ℝ f x) :
    f x + deriv f x * (y - x) ≤ f y := by
  rcases lt_trichotomy y x with hlt | rfl | hgt
  · have hs := hconv.slope_le_deriv hy hx hlt hd; rw [slope_def_field] at hs
    have hm := mul_le_mul_of_nonneg_right hs (sub_pos.mpr hlt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hlt).ne'] at hm; linarith
  · linarith
  · have hs := hconv.deriv_le_slope hx hy hgt hd; rw [slope_def_field] at hs
    have hm := mul_le_mul_of_nonneg_right hs (sub_pos.mpr hgt).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hgt).ne'] at hm; linarith

variable {p : ℕ} {D : MatrixDiv p} {d : GenDiv} {Shat Vhat S : Matrix (Fin p) (Fin p) ℝ}
  {xhat x : Fin p → ℝ} {ε γ : ℝ}

theorem d_eigenvalueMap_ne_top (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hdom : ∀ i, d (xhat i) (xhat i) ≠ ⊤)
    (hγ : 0 < γ) (i : Fin p) : d (eigenvalueMap d γ (xhat i)) (xhat i) ≠ ⊤ := by
  rcases eq_or_lt_of_le (hxhat_nn i) with hx0 | hx_pos
  · have hdi := hdom i; rw [← hx0] at hdi ⊢; simpa using hdi
  · have hm := eigenvalueMap_mem_Ioo hSpec i.pos hConv hγ hx_pos
    exact hConv.finite_on_Ioc (xhat i) hx_pos _ ⟨hm.1, hm.2.le⟩
theorem gammaResidual_eq_zero_iff (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hdom : ∀ i, d (xhat i) (xhat i) ≠ ⊤) (hγ : 0 < γ) :
    gammaResidual d xhat ε γ = 0 ↔ gammaDualEq d xhat γ = (ε : WithTop ℝ) := by
  have hcoe : ((gammaResidual d xhat ε γ + ε : ℝ) : WithTop ℝ) = gammaDualEq d xhat γ := by
    rw [gammaResidual_apply, sub_add_cancel, WithTop.coe_sum, gammaDualEq_apply]
    exact sum_congr rfl fun i _ ↦ coe_dReal (d_eigenvalueMap_ne_top hSpec hConv hxhat_nn hdom hγ i)
  rw [← hcoe, WithTop.coe_eq_coe]; exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
theorem strictAntiOn_gammaResidual_Ioi (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hReg : InputRegularity d xhat ε) : StrictAntiOn (gammaResidual d xhat ε) (Set.Ioi 0) := by
  obtain ⟨i₀, hi₀⟩ := hReg.exists_pos hSpec hxhat_nn
  intro γ₁ hγ₁ γ₂ hγ₂ hlt; rw [gammaResidual_apply, gammaResidual_apply, sub_lt_sub_iff_right]
  have hterm : ∀ j : Fin p, 0 < xhat j → dReal d (eigenvalueMap d γ₂ (xhat j)) (xhat j) <
      dReal d (eigenvalueMap d γ₁ (xhat j)) (xhat j) := fun j hj ↦ by
    have hm₁ := eigenvalueMap_mem_Ioo hSpec hReg.pos_p hConv hγ₁ hj
    have hm₂ := eigenvalueMap_mem_Ioo hSpec hReg.pos_p hConv hγ₂ hj
    exact strictAntiOn_dReal_Ioc hSpec hReg.pos_p hConv hj ⟨hm₁.1, hm₁.2.le⟩ ⟨hm₂.1, hm₂.2.le⟩
      (strictMonoOn_eigenvalueMap_Ici hSpec hReg.pos_p hConv hj hγ₁.le hγ₂.le hlt)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨i₀, mem_univ i₀, hterm i₀ hi₀⟩
  rcases eq_or_lt_of_le (hxhat_nn i) with hx0 | hx_pos <;> [simp [← hx0]; exact (hterm i hx_pos).le]
theorem differentiableOn_gammaResidual_Ioi (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (ε : ℝ) (hxhat_nn : ∀ i, 0 ≤ xhat i) :
    DifferentiableOn ℝ (gammaResidual d xhat ε) (Set.Ioi 0) := by
  intro γ hγ; rw [funext (gammaResidual_apply d xhat ε)]
  refine ((DifferentiableAt.fun_sum fun i _ ↦ ?_).sub (differentiableAt_const ε))
    |>.differentiableWithinAt
  rcases eq_or_lt_of_le (hxhat_nn i) with hx0 | hx_pos
  · have hc : (fun y ↦ dReal d (eigenvalueMap d y (xhat i)) (xhat i)) = fun _ ↦ dReal d 0 0 := by
      ext y; rw [← hx0, eigenvalueMap_zero_right]
    rw [hc]; exact differentiableAt_const _
  · exact ((differentiableAt_dReal hConv hx_pos
      (eigenvalueMap_mem_Ioo hSpec i.pos hConv hγ hx_pos).1).hasDerivAt.comp γ
      (hasDerivAt_eigenvalueMap_left hSpec i.pos hConv hγ hx_pos)).differentiableAt
theorem tendsto_gammaResidual_atTop (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (ε : ℝ) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hdom : ∀ i, d (xhat i) (xhat i) ≠ ⊤) :
    Tendsto (gammaResidual d xhat ε) atTop (𝓝 (-ε)) := by
  have hsum : Tendsto (fun γ ↦ ∑ i, dReal d (eigenvalueMap d γ (xhat i)) (xhat i))
      atTop (𝓝 (∑ _i : Fin p, (0 : ℝ))) := by
    refine tendsto_sum_real Finset.univ fun i _ ↦ ?_
    rcases eq_or_lt_of_le (hxhat_nn i) with hx0 | hx_pos
    · have h0 : dReal d 0 0 = 0 := dReal_self_eq_zero hSpec i.pos le_rfl (hx0 ▸ hdom i)
      have hc : (fun γ ↦ dReal d (eigenvalueMap d γ (xhat i)) (xhat i)) = fun _ ↦ 0 := by
        ext γ; rw [← hx0, eigenvalueMap_zero_right, h0]
      rw [hc]; exact tendsto_const_nhds
    · simpa only [Function.comp_def, dReal_self_eq_zero_of_pos hSpec i.pos hConv hx_pos] using
        (differentiableAt_dReal hConv hx_pos hx_pos).continuousAt.tendsto.comp
          (tendsto_eigenvalueMap_atTop hSpec i.pos hConv hx_pos)
  rw [Finset.sum_const_zero] at hsum
  simpa [funext (gammaResidual_apply d xhat ε)] using hsum.sub tendsto_const_nhds
private lemma exists_pos_gammaResidual_pos (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hReg : InputRegularity d xhat ε) : ∃ γ > 0, 0 < gammaResidual d xhat ε γ := by
  have hp : 0 < p := hReg.pos_p
  have htend_term : ∀ i : Fin p, 0 < xhat i →
      Tendsto (fun γ ↦ d (eigenvalueMap d γ (xhat i)) (xhat i)) (𝓝[>] 0) (𝓝 (d 0 (xhat i))) :=
    fun i hi ↦ (hSpec.continuousOn_first (xhat i) hi 0 (le_rfl : (0 : ℝ) ∈ Set.Ici 0)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within (s := Set.Ici 0) _
        (tendsto_eigenvalueMap_nhdsWithin_zero hSpec hp hConv hi)
        (Filter.Eventually.of_forall fun γ ↦ eigenvalueMap_nonneg d γ (xhat i)))
  by_cases htop : ∃ i : Fin p, d 0 (xhat i) = ⊤
  · obtain ⟨i₀, hi₀_top⟩ := htop
    have hi₀_pos :=
      (eq_or_lt_of_le (hxhat_nn i₀)).resolve_left fun hx0 ↦ hReg.diag_dom i₀ (hx0 ▸ hi₀_top)
    have ht₀ := htend_term i₀ hi₀_pos; rw [hi₀_top] at ht₀
    obtain ⟨γ, hγ_gt, hγ_pos⟩ :=
      ((ht₀.eventually (Ioi_mem_nhds (WithTop.coe_lt_top (ε + 1)))).and self_mem_nhdsWithin).exists
    have hfin₀ := d_eigenvalueMap_ne_top hSpec hConv hxhat_nn hReg.diag_dom hγ_pos i₀
    change ((ε + 1 : ℝ) : WithTop ℝ) < d (eigenvalueMap d γ (xhat i₀)) (xhat i₀) at hγ_gt
    rw [← coe_dReal hfin₀, WithTop.coe_lt_coe] at hγ_gt; refine ⟨γ, hγ_pos, ?_⟩
    rw [gammaResidual_apply]; linarith [Finset.single_le_sum (fun i _ ↦ dReal_nonneg hSpec hp
      (eigenvalueMap_nonneg d γ (xhat i)) (hxhat_nn i)) (mem_univ i₀)]
  · push Not at htop
    have htend_r : Tendsto (gammaResidual d xhat ε) (𝓝[>] 0)
        (𝓝 ((∑ i, dReal d 0 (xhat i)) - ε)) := by
      rw [funext (gammaResidual_apply d xhat ε)]
      refine (tendsto_sum_real Finset.univ fun i _ ↦ ?_).sub tendsto_const_nhds
      rcases eq_or_lt_of_le (hxhat_nn i) with hx0 | hx_pos
      · have hc : (fun γ ↦ dReal d (eigenvalueMap d γ (xhat i)) (xhat i)) =
            fun _ ↦ dReal d 0 (xhat i) := by ext γ; rw [← hx0, eigenvalueMap_zero_right]
        rw [hc]; exact tendsto_const_nhds
      · have ht := htend_term i hx_pos; rw [← coe_dReal (htop i)] at ht
        refine tendsto_untopD_of_ne_top ht ?_; filter_upwards [self_mem_nhdsWithin] with γ hγ
        exact d_eigenvalueMap_ne_top hSpec hConv hxhat_nn hReg.diag_dom hγ i
    have hcoe : ((∑ i, dReal d 0 (xhat i) : ℝ) : WithTop ℝ) = ∑ i, d 0 (xhat i) := by
      rw [WithTop.coe_sum]; exact sum_congr rfl fun i _ ↦ coe_dReal (htop i)
    have hpos : 0 < (∑ i, dReal d 0 (xhat i)) - ε := by
      have hb := hReg.eps_lt_bar; rw [← hcoe, WithTop.coe_lt_coe] at hb; linarith
    obtain ⟨γ, hγ_val, hγ_pos⟩ :=
      ((htend_r.eventually (Ioi_mem_nhds hpos)).and self_mem_nhdsWithin).exists
    exact ⟨γ, hγ_pos, hγ_val⟩

/-- Existence and uniqueness of a positive root $\gamma^\star > 0$ of $F(\gamma) = 0$. -/
theorem lem_F_root (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε) :
    (∃! γ : ℝ, 0 < γ ∧ gammaResidual d xhat ε γ = 0) ∧
      (∃! γ : ℝ, 0 ≤ γ ∧ gammaDualEq d xhat γ = (ε : WithTop ℝ)) := by
  have hanti := strictAntiOn_gammaResidual_Ioi hSpec hConv hxhat_nn hReg
  obtain ⟨γ_lo, hlo, hF_lo⟩ := exists_pos_gammaResidual_pos hSpec hConv hxhat_nn hReg
  obtain ⟨γ_hi, hF_hi, hhi⟩ :=
    (((tendsto_gammaResidual_atTop hSpec hConv ε hxhat_nn hReg.diag_dom).eventually
      (Iio_mem_nhds (neg_lt_zero.mpr hReg.eps_pos))).and (eventually_gt_atTop (0 : ℝ))).exists
  have hu : 0 < min γ_lo γ_hi := lt_min hlo hhi
  have huv : min γ_lo γ_hi ≤ max γ_lo γ_hi := le_trans (min_le_left _ _) (le_max_left _ _)
  obtain ⟨γS, hγ_Icc, hF_S⟩ := intermediate_value_Icc' huv
    ((differentiableOn_gammaResidual_Ioi hSpec hConv ε hxhat_nn).continuousOn.mono
      fun _ hx ↦ lt_of_lt_of_le hu hx.1)
    ⟨(lt_of_le_of_lt (hanti.antitoneOn hhi (lt_of_lt_of_le hu huv) (le_max_right _ _)) hF_hi).le,
     (lt_of_lt_of_le hF_lo (hanti.antitoneOn hu hlo (min_le_left _ _))).le⟩
  have hγS_pos : 0 < γS := lt_of_lt_of_le hu hγ_Icc.1
  have hex : ∃! γ : ℝ, 0 < γ ∧ gammaResidual d xhat ε γ = 0 :=
    ⟨γS, ⟨hγS_pos, hF_S⟩, fun _ ⟨hγ_p, hF_γ⟩ ↦ hanti.injOn hγ_p hγS_pos (hF_γ.trans hF_S.symm)⟩
  refine ⟨hex, γS, ⟨hγS_pos.le,
    (gammaResidual_eq_zero_iff hSpec hConv hxhat_nn hReg.diag_dom hγS_pos).mp hF_S⟩, ?_⟩
  rintro γ ⟨hγ_nn, hD_γ⟩; rcases eq_or_lt_of_le hγ_nn with rfl | hγ_p
  · rw [gammaDualEq_apply] at hD_γ; simp only [eigenvalueMap_zero_left] at hD_γ
    exact False.elim ((ne_of_gt hReg.eps_lt_bar) hD_γ)
  · exact hex.unique ⟨hγ_p,
      (gammaResidual_eq_zero_iff hSpec hConv hxhat_nn hReg.diag_dom hγ_p).mpr hD_γ⟩ ⟨hγS_pos, hF_S⟩
theorem optGamma_pos (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε) : 0 < optGamma d xhat ε := by
  have hex := (lem_F_root hSpec hConv hxhat_nn hReg).1
  rw [optGamma_def]; split_ifs; exact hex.choose_spec.1.1
theorem optGamma_spec (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε) :
    gammaResidual d xhat ε (optGamma d xhat ε) = 0 := by
  have hex := (lem_F_root hSpec hConv hxhat_nn hReg).1
  rw [optGamma_def]; split_ifs; exact hex.choose_spec.1.2
theorem optGamma_dualEq (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε) :
    gammaDualEq d xhat (optGamma d xhat ε) = (ε : WithTop ℝ) :=
  (gammaResidual_eq_zero_iff hSpec hConv hxhat_nn hReg.diag_dom
    (optGamma_pos hSpec hConv hxhat_nn hReg)).mp (optGamma_spec hSpec hConv hxhat_nn hReg)
theorem optGamma_unique (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε)
    (hγ : 0 < γ) (hres : gammaResidual d xhat ε γ = 0) : γ = optGamma d xhat ε :=
  (lem_F_root hSpec hConv hxhat_nn hReg).1.unique ⟨hγ, hres⟩
    ⟨optGamma_pos hSpec hConv hxhat_nn hReg, optGamma_spec hSpec hConv hxhat_nn hReg⟩
theorem optVec_mem_Ioo_of_pos (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε)
    {i : Fin p} (hi : 0 < xhat i) : optVec d xhat ε i ∈ Set.Ioo 0 (xhat i) :=
  eigenvalueMap_mem_Ioo hSpec hReg.pos_p hConv (optGamma_pos hSpec hConv hxhat_nn hReg) hi
theorem optVec_foc_of_pos (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε)
    {i : Fin p} (hi : 0 < xhat i) :
    2 * optVec d xhat ε i +
      optGamma d xhat ε * deriv (fun a ↦ dReal d a (xhat i)) (optVec d xhat ε i) = 0 :=
  eigenvalueMap_foc hSpec hReg.pos_p hConv (optGamma_pos hSpec hConv hxhat_nn hReg) hi

private lemma univariate_lagrangian_bound (hSpec : SpectralDivergence D d) (hp : 0 < p)
    (hConv : GeneratorConvexSmooth d) {a b : ℝ} (hγ : 0 < γ) (ha_nn : 0 ≤ a)
    (hab : a ≤ b) (hfin : d a b ≠ ⊤) :
    (eigenvalueMap d γ b ^ 2 + γ * dReal d (eigenvalueMap d γ b) b) +
      (a - eigenvalueMap d γ b) ^ 2 ≤ a ^ 2 + γ * dReal d a b := by
  rcases eq_or_lt_of_le (le_trans ha_nn hab) with rfl | hb_pos
  · have ha0 : a = 0 := le_antisymm hab ha_nn; subst ha0; simp
  · set aS := eigenvalueMap d γ b; have haS := eigenvalueMap_mem_Ioo hSpec hp hConv hγ hb_pos
    have hfoc := eigenvalueMap_foc hSpec hp hConv hγ hb_pos
    have hdiff := differentiableAt_dReal hConv hb_pos haS.1
    have hsub : dReal d aS b + deriv (fun x ↦ dReal d x b) aS * (a - aS) ≤ dReal d a b := by
      rcases eq_or_lt_of_le ha_nn with rfl | ha_pos
      · exact convexOn_subgrad_le (hConv.convexOn_Icc_of_ne_top b hb_pos hfin)
          ⟨haS.1.le, haS.2.le⟩ ⟨le_rfl, hb_pos.le⟩ hdiff
      · exact convexOn_subgrad_le (hConv.convexOn_Ioc b hb_pos)
          ⟨haS.1, haS.2.le⟩ ⟨ha_pos, hab⟩ hdiff
    have hid : (aS ^ 2 + γ * dReal d aS b) + (a - aS) ^ 2 =
        a ^ 2 + γ * (dReal d aS b + deriv (fun x ↦ dReal d x b) aS * (a - aS)) := by
      linear_combination -(a - aS) * hfoc
    linarith [mul_le_mul_of_nonneg_left hsub hγ.le]
private lemma optVec_strong_convex_bound (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hReg : InputRegularity d xhat ε) (hx : x ∈ VecBoxFeasible d xhat ε) :
    euclidNormSq (optVec d xhat ε) + euclidNormSq (fun i ↦ x i - optVec d xhat ε i) ≤
      euclidNormSq x := by
  have hγ_pos : 0 < optGamma d xhat ε := optGamma_pos hSpec hConv hxhat_nn hReg
  have hdom_x : x ∈ VecDomFeasible d xhat ε := (vecBoxFeasible_eq_vecDomFeasible d xhat ε) ▸ hx
  have hsum_ineq := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin p) _ ↦
    univariate_lagrangian_bound hSpec hReg.pos_p hConv hγ_pos
      (hdom_x.1 i).1 (hdom_x.1 i).2.1 (hdom_x.1 i).2.2
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← optVec_apply] at hsum_ineq
  rw [← euclidNormSq_def, ← euclidNormSq_def, ← euclidNormSq_def] at hsum_ineq
  have hsum_star : ∑ i, dReal d (optVec d xhat ε i) (xhat i) = ε := by
    have hres := optGamma_spec hSpec hConv hxhat_nn hReg
    rw [gammaResidual_apply] at hres; simpa [optVec_apply] using sub_eq_zero.mp hres
  have hsum_x : ∑ i, dReal d (x i) (xhat i) ≤ ε := by
    have hcoe : ((∑ i, dReal d (x i) (xhat i) : ℝ) : WithTop ℝ) = ∑ i, d (x i) (xhat i) := by
      rw [WithTop.coe_sum]; exact sum_congr rfl fun i _ ↦ coe_dReal (hdom_x.1 i).2.2
    have hle := hdom_x.2; rw [← hcoe, WithTop.coe_le_coe] at hle; exact hle
  linarith [mul_le_mul_of_nonneg_left hsum_x hγ_pos.le,
    congrArg (optGamma d xhat ε * ·) hsum_star]
theorem isVecOpt_iff_eq_optVec (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε) :
    IsVecOpt d xhat ε x ↔ x = optVec d xhat ε := by
  rw [isVecOpt_iff_isVecBoxOpt hSpec hxhat_nn hReg.diag_dom]
  have hS_box : optVec d xhat ε ∈ VecBoxFeasible d xhat ε := by
    refine ⟨fun i ↦ ⟨optVec_nonneg d xhat ε i, optVec_le d ε hxhat_nn i⟩, ?_⟩
    simpa [gammaDualEq_apply, optVec_apply] using (optGamma_dualEq hSpec hConv hxhat_nn hReg).le
  have hS_opt : IsVecBoxOpt d xhat ε (optVec d xhat ε) :=
    ⟨hS_box, fun y hy ↦ by
      have hb := optVec_strong_convex_bound hSpec hConv hxhat_nn hReg hy
      change euclidNormSq (optVec d xhat ε) ≤ euclidNormSq y
      linarith [euclidNormSq_nonneg (fun i ↦ y i - optVec d xhat ε i)]⟩
  refine ⟨fun hxB ↦ ?_, fun hEq ↦ hEq ▸ hS_opt⟩
  have hle : euclidNormSq x ≤ euclidNormSq (optVec d xhat ε) := hxB.2 hS_box
  have hb := optVec_strong_convex_bound hSpec hConv hxhat_nn hReg hxB.1
  have h0 : euclidNormSq (fun i ↦ x i - optVec d xhat ε i) = 0 := by
    linarith [euclidNormSq_nonneg (fun i ↦ x i - optVec d xhat ε i)]
  ext i; exact sub_eq_zero.mp (congrFun ((euclidNormSq_eq_zero_iff _).mp h0) i)

/-- First-order optimality characterization of the unique minimizer of the spectral vector
problem. -/
theorem prop_opt_vec_solution (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε) :
    IsVecOpt d xhat ε (optVec d xhat ε) ∧ (∀ x, IsVecOpt d xhat ε x ↔ x = optVec d xhat ε) ∧
    (∀ i, xhat i = 0 → optVec d xhat ε i = 0) ∧
    (∀ i, 0 < xhat i → optVec d xhat ε i ∈ Set.Ioo 0 (xhat i) ∧
      2 * optVec d xhat ε i +
        optGamma d xhat ε * deriv (fun a ↦ dReal d a (xhat i)) (optVec d xhat ε i) = 0) ∧
    0 < optGamma d xhat ε ∧ gammaResidual d xhat ε (optGamma d xhat ε) = 0 :=
  ⟨(isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mpr rfl,
   fun _ ↦ isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg,
   fun _ hi ↦ optVec_eq_zero_of_eq_zero d ε hi,
   fun _ hi ↦ ⟨optVec_mem_Ioo_of_pos hSpec hConv hxhat_nn hReg hi,
     optVec_foc_of_pos hSpec hConv hxhat_nn hReg hi⟩,
   optGamma_pos hSpec hConv hxhat_nn hReg, optGamma_spec hSpec hConv hxhat_nn hReg⟩
/-- Quasi-analytical reconstruction of the unique solution $x^\star$ of the spectral vector problem
from the unique positive root $\gamma^\star$. -/
theorem prop_gamma_reconstruction (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hReg : InputRegularity d xhat ε) :
    (∃! x : Fin p → ℝ, IsVecOpt d xhat ε x) ∧ IsVecOpt d xhat ε (optVec d xhat ε) ∧
    (∃! γ : ℝ, 0 < γ ∧ gammaDualEq d xhat γ = (ε : WithTop ℝ)) ∧
    0 < optGamma d xhat ε ∧ gammaDualEq d xhat (optGamma d xhat ε) = (ε : WithTop ℝ) ∧
    (∀ i, optVec d xhat ε i = eigenvalueMap d (optGamma d xhat ε) (xhat i)) ∧
    (∀ i, 0 < xhat i → optVec d xhat ε i ∈ Set.Ioo 0 (xhat i)) ∧
    (∀ i, xhat i = 0 → optVec d xhat ε i = 0) :=
  ⟨⟨optVec d xhat ε, (isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mpr rfl,
     fun _ hx ↦ (isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mp hx⟩,
   (isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mpr rfl,
   ⟨optGamma d xhat ε,
     ⟨optGamma_pos hSpec hConv hxhat_nn hReg, optGamma_dualEq hSpec hConv hxhat_nn hReg⟩,
     fun _ hγ ↦ (lem_F_root hSpec hConv hxhat_nn hReg).2.unique ⟨hγ.1.le, hγ.2⟩
       ⟨(optGamma_pos hSpec hConv hxhat_nn hReg).le, optGamma_dualEq hSpec hConv hxhat_nn hReg⟩⟩,
   optGamma_pos hSpec hConv hxhat_nn hReg, optGamma_dualEq hSpec hConv hxhat_nn hReg,
   fun _ ↦ optVec_apply d xhat ε _, fun _ hi ↦ optVec_mem_Ioo_of_pos hSpec hConv hxhat_nn hReg hi,
   fun _ hi ↦ optVec_eq_zero_of_eq_zero d ε hi⟩

theorem monotone_optVec (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hxhat_mono : Monotone xhat) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hReg : InputRegularity d xhat ε) : Monotone (optVec d xhat ε) := by
  let S0 : Matrix (Fin p) (Fin p) ℝ := 1 * Matrix.diagonal xhat * (1 : Matrix (Fin p) (Fin p) ℝ)ᵀ
  have h1 : (1 : Matrix (Fin p) (Fin p) ℝ) ∈ Matrix.orthogonalGroup (Fin p) ℝ := one_mem _
  have hMat : IsMatOpt D S0 ε (1 * Matrix.diagonal (optVec d xhat ε) * 1ᵀ) :=
    prop_vec_equivalence_ii hSpec h1 hxhat_mono hxhat_nn rfl
      ((isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mpr rfl)
  have hEq : eigAsc hMat.1.1.1 = optVec d xhat ε :=
    (isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mp
      (prop_vec_equivalence_iii hSpec h1 hxhat_mono hxhat_nn rfl hMat)
  exact hEq ▸ monotone_eigAsc hMat.1.1.1
theorem isMatOpt_iff_eq_optMat (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ)
    (hReg : InputRegularity d xhat ε) : IsMatOpt D Shat ε S ↔ S = optMat d Vhat xhat ε := by
  have hMatStar : IsMatOpt D Shat ε (optMat d Vhat xhat ε) := by
    rw [optMat_def]; exact prop_vec_equivalence_ii hSpec hVhat hxhat_mono hxhat_nn hShat_eq
      ((isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mpr rfl)
  refine ⟨fun hMat ↦ ?_, fun hEq ↦ hEq ▸ hMatStar⟩
  obtain ⟨VS, hVS, hS_spec⟩ := exists_orthogonal_spectral_asc hMat.1.1.1
  have heig_eq : eigAsc hMat.1.1.1 = optVec d xhat ε :=
    (isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mp
      (prop_vec_equivalence_iii hSpec hVhat hxhat_mono hxhat_nn hShat_eq hMat)
  rw [heig_eq] at hS_spec; set xS := optVec d xhat ε; set W : Matrix (Fin p) (Fin p) ℝ := Vhatᵀ * VS
  have hW : W ∈ Matrix.orthogonalGroup (Fin p) ℝ := orth_transpose_mul hVhat hVS
  have hVhat_W : Vhat * (W * Matrix.diagonal xS * Wᵀ) * Vhatᵀ = S :=
    (conj_orth_transpose_mul hVhat).trans hS_spec.symm
  have hxS_nn : ∀ i, 0 ≤ xS i := optVec_nonneg d xhat ε
  have hxS_mono : Monotone xS := monotone_optVec hSpec hConv hxhat_mono hxhat_nn hReg
  have hD_diag : D (Matrix.diagonal xS) (Matrix.diagonal xhat) = (ε : WithTop ℝ) :=
    (hSpec.spectral _ _ hxS_nn hxhat_nn).trans (optGamma_dualEq hSpec hConv hxhat_nn hReg)
  have hD_W : D (W * Matrix.diagonal xS * Wᵀ) (Matrix.diagonal xhat) = D S Shat := by
    have h := hSpec.orth_equiv (W * Matrix.diagonal xS * Wᵀ) (Matrix.diagonal xhat) Vhat
      (conj_diagonal_posSemidef W hxS_nn) (Matrix.PosSemidef.diagonal hxhat_nn) hVhat
    rw [hVhat_W, ← hShat_eq] at h; exact h.symm
  have hD_le : D (W * Matrix.diagonal xS * Wᵀ) (Matrix.diagonal xhat) ≤ (ε : WithTop ℝ) :=
    hD_W ▸ hMat.1.2
  have hD_eq := (le_antisymm hD_le (hD_diag ▸
    hSpec.rearrange_le xS xhat hxS_mono hxhat_mono hxS_nn hxhat_nn W hW)).trans hD_diag.symm
  have hAlign := (hSpec.rearrange_eq_iff xS xhat hxS_mono hxhat_mono hxS_nn hxhat_nn W hW
    (ne_of_lt (lt_of_le_of_lt hD_le (WithTop.coe_lt_top ε)))).mp hD_eq
  rw [← hVhat_W, conj_diagonal_eq_of_rearrangementAligned hW
    (fun a a' hy ↦ by simp only [xS, optVec_apply, hy]) hAlign, optMat_def]
theorem isDualOpt_iff_eq_optMat (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ)
    (hReg : InputRegularity d xhat ε) : IsDualOpt D Shat ε S ↔ S = optMat d Vhat xhat ε :=
  isDualOpt_iff_isMatOpt.trans
    (isMatOpt_iff_eq_optMat hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq hReg)
theorem isPrimalOpt_iff_eq_optMat {X : Matrix (Fin p) (Fin p) ℝ}
    (hMM : MinimaxProp D Shat ε) (hSpec : SpectralDivergence D d)
    (hConv : GeneratorConvexSmooth d) (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ)
    (hxhat_mono : Monotone xhat) (hxhat_nn : ∀ i, 0 ≤ xhat i)
    (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ) (hReg : InputRegularity d xhat ε) :
    IsPrimalOpt D Shat ε X ↔ X = optMat d Vhat xhat ε := by
  obtain ⟨hPStar, hDStar⟩ := prop_exist_i hMM
    ((isMatOpt_iff_eq_optMat hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq hReg).mpr rfl)
  exact ⟨fun hP ↦ (prop_exist_ii hMM hP hDStar).1, fun hEq ↦ hEq ▸ hPStar⟩

/-- Existence and uniqueness of optimal solutions for the spectral vector, matrix, and primal
problems. -/
theorem prop_opt_sol_existence (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ)
    (hReg : InputRegularity d xhat ε) :
    (∃! x : Fin p → ℝ, IsVecOpt d xhat ε x) ∧
    (∃! S : Matrix (Fin p) (Fin p) ℝ, IsMatOpt D Shat ε S) ∧
    (MinimaxProp D Shat ε → ∃! X : Matrix (Fin p) (Fin p) ℝ, IsPrimalOpt D Shat ε X) :=
  ⟨⟨optVec d xhat ε, (isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mpr rfl,
     fun _ hx ↦ (isVecOpt_iff_eq_optVec hSpec hConv hxhat_nn hReg).mp hx⟩,
   ⟨optMat d Vhat xhat ε,
     (isMatOpt_iff_eq_optMat hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq hReg).mpr rfl,
     fun _ hS ↦ (isMatOpt_iff_eq_optMat hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq hReg).mp hS⟩,
   fun hMM ↦ ⟨optMat d Vhat xhat ε,
     (isPrimalOpt_iff_eq_optMat hMM hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq hReg).mpr rfl,
     fun _ hX ↦
       (isPrimalOpt_iff_eq_optMat hMM hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq hReg).mp hX⟩⟩
theorem optMat_posDef (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_pos : ∀ i, 0 < xhat i)
    (hReg : InputRegularity d xhat ε) : (optMat d Vhat xhat ε).PosDef := by
  have hx_pos : ∀ i, 0 < optVec d xhat ε i := fun i ↦
    (optVec_mem_Ioo_of_pos hSpec hConv (fun k ↦ (hxhat_pos k).le) hReg (hxhat_pos i)).1
  have hV_unit : IsUnit Vhat := ⟨⟨Vhat, Vhatᵀ, hVhat.2, hVhat.1⟩, rfl⟩
  have hVt : Vhatᵀ = star Vhat := rfl
  simpa [optMat_def, ← hVt] using
    hV_unit.posDef_star_right_conjugate_iff.mpr (Matrix.posDef_diagonal_iff.mpr hx_pos)
theorem eigAsc_optMat (hSpec : SpectralDivergence D d) (hConv : GeneratorConvexSmooth d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hReg : InputRegularity d xhat ε)
    (hHerm : (optMat d Vhat xhat ε).IsHermitian) : eigAsc hHerm = optVec d xhat ε := by
  have hD_herm := Matrix.isHermitian_diagonal (optVec d xhat ε)
  have hHerm' : (Vhat * Matrix.diagonal (optVec d xhat ε) * Vhatᵀ).IsHermitian :=
    optMat_def d Vhat xhat ε ▸ hHerm
  have heq : eigAsc hHerm = eigAsc hHerm' := by congr 1
  exact heq.trans ((eigAsc_conj_orthogonal hD_herm hVhat hHerm').trans
    (eigAsc_diagonal_of_monotone (monotone_optVec hSpec hConv hxhat_mono hxhat_nn hReg) hD_herm))

/-- Formal characterization of the distributionally robust covariance estimator: existence,
uniqueness, dual coincidence, and nonlinear spectral shrinkage formula. -/
theorem thm_general_CSE (hMM : MinimaxProp D Shat ε) (hSpec : SpectralDivergence D d)
    (hReg : InputRegularity d xhat ε) (hConv : GeneratorConvexSmooth d)
    (hVhat : Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ) (hxhat_mono : Monotone xhat)
    (hxhat_nn : ∀ i, 0 ≤ xhat i) (hShat_eq : Shat = Vhat * Matrix.diagonal xhat * Vhatᵀ) :
    (∃! X : Matrix (Fin p) (Fin p) ℝ, IsPrimalOpt D Shat ε X) ∧
    (∀ X, IsPrimalOpt D Shat ε X ↔ X = optMat d Vhat xhat ε) ∧
    (∀ S, IsDualOpt D Shat ε S ↔ S = optMat d Vhat xhat ε) ∧
    (∃! γ : ℝ, 0 < γ ∧ gammaResidual d xhat ε γ = 0) ∧
    (∀ γStar, 0 < γStar → gammaResidual d xhat ε γStar = 0 →
      optMat d Vhat xhat ε =
        Vhat * Matrix.diagonal (fun i ↦ eigenvalueMap d γStar (xhat i)) * Vhatᵀ) ∧
    (∀ i, 0 < xhat i → optVec d xhat ε i ∈ Set.Ioo 0 (xhat i)) ∧
    (∀ i, xhat i = 0 → optVec d xhat ε i = 0) := by
  have hP := fun X ↦ isPrimalOpt_iff_eq_optMat hMM hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq
    hReg (X := X)
  refine ⟨⟨optMat d Vhat xhat ε, (hP _).mpr rfl, fun _ hX ↦ (hP _).mp hX⟩, hP,
    fun _ ↦ isDualOpt_iff_eq_optMat hSpec hConv hVhat hxhat_mono hxhat_nn hShat_eq hReg,
    (lem_F_root hSpec hConv hxhat_nn hReg).1, fun γStar hγ_pos hγ_res ↦ ?_,
    fun _ hi ↦ optVec_mem_Ioo_of_pos hSpec hConv hxhat_nn hReg hi,
    fun _ hi ↦ optVec_eq_zero_of_eq_zero d ε hi⟩
  rw [optGamma_unique hSpec hConv hxhat_nn hReg hγ_pos hγ_res, optMat_def,
    funext (optVec_apply d xhat ε)]

/-- Spectral-basis-free formulation of the master distributionally robust covariance estimation
theorem depending directly on $\widehat{\Sigma} \succeq 0$ and its ascending spectrum. -/
theorem existsUnique_general_CSE (hShat : Shat.PosSemidef) (hMM : MinimaxProp D Shat ε)
    (hSpec : SpectralDivergence D d) (hReg : InputRegularity d (eigAsc hShat.1) ε)
    (hConv : GeneratorConvexSmooth d) :
    (∃! X : Matrix (Fin p) (Fin p) ℝ, IsPrimalOpt D Shat ε X) ∧
    (∃! S : Matrix (Fin p) (Fin p) ℝ, IsDualOpt D Shat ε S) ∧
    (∃! γ : ℝ, 0 < γ ∧ gammaResidual d (eigAsc hShat.1) ε γ = 0) ∧
    (∀ Vhat ∈ Matrix.orthogonalGroup (Fin p) ℝ,
      Shat = Vhat * Matrix.diagonal (eigAsc hShat.1) * Vhatᵀ →
      IsPrimalOpt D Shat ε (optMat d Vhat (eigAsc hShat.1) ε) ∧
      IsDualOpt D Shat ε (optMat d Vhat (eigAsc hShat.1) ε) ∧
      IsShrinkageEstimator (optMat d Vhat (eigAsc hShat.1) ε) Shat) := by
  obtain ⟨V₀, hV₀, hS₀⟩ := exists_orthogonal_spectral_asc hShat.1
  have hx_mono := monotone_eigAsc hShat.1; have hx_nn := eigAsc_posSemidef_nonneg hShat
  have hCSE₀ := thm_general_CSE hMM hSpec hReg hConv hV₀ hx_mono hx_nn hS₀
  refine ⟨hCSE₀.1,
    ⟨optMat d V₀ (eigAsc hShat.1) ε, (hCSE₀.2.2.1 _).mpr rfl, fun _ hS ↦ (hCSE₀.2.2.1 _).mp hS⟩,
    hCSE₀.2.2.2.1, fun Vhat hVhat hShat_eq ↦ ?_⟩
  exact ⟨(isPrimalOpt_iff_eq_optMat hMM hSpec hConv hVhat hx_mono hx_nn hShat_eq hReg).mpr rfl,
    (isDualOpt_iff_eq_optMat hSpec hConv hVhat hx_mono hx_nn hShat_eq hReg).mpr rfl,
    isShrinkageEstimator_optMat d ε hVhat hx_nn hShat_eq⟩

end DualRootAndMaster

end Papers.arxiv_2405_20124
