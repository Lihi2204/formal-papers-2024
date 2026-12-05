module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Analysis.InnerProductSpace.MetricProjection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2403_02543.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Farkas
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.MetricSpace.Bounded

/-!
# Aaronson's Flow Hidden-Variable Theory (`T_flow`): Core Construction

This module proves the unitary cut inequality for density matrices, bipartite max-flow min-cut via
Farkas' lemma and discrete layer-cake telescoping, and constructs Aaronson's Flow hidden-variable
theory `T_flow` satisfying Marginalization and Indifference.

## Main definitions

* `Papers.arxiv_2403_02543.flowPolytope`: feasible capacity-constrained transportation polytope.
* `Papers.arxiv_2403_02543.flowJoint`: minimum-`L²`-norm flow via `Cslib.metricProjection`.
* `Papers.arxiv_2403_02543.T_flow`: Aaronson's Flow hidden-variable theory.

## Main results

* `Papers.arxiv_2403_02543.density_unitarity_cut_bound`: unitary cut inequality with constant `3`.
* `Papers.arxiv_2403_02543.exists_bipartite_flow_of_cut_bound`: Farkas + layer-cake max-flow
  min-cut theorem.
* `Papers.arxiv_2403_02543.marginalization_T_flow`,
  `Papers.arxiv_2403_02543.indifference_T_flow`: Marginalization and Indifference axioms.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Matrix Finset Real
open scoped RealInnerProductSpace BigOperators ComplexOrder

/-! ### Part 1: Unitarity Cut Bound for Density Matrices -/

/-- For a unitary matrix `U`, `∑ j, ‖(U *ᵥ v) j‖ ^ 2 = ∑ i, ‖v i‖ ^ 2`. -/
theorem unitary_sum_norm_sq {d : ℕ} (U : unitaryGroup (Fin d) ℂ) (v : Fin d → ℂ) :
    (∑ j : Fin d, ‖((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) j‖ ^ 2) = ∑ i : Fin d, ‖v i‖ ^ 2 := by
  let M : Matrix (Fin d) (Fin d) ℂ := U
  have hU : Mᴴ * M = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have h1 : (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  have hre := congrArg Complex.re h1
  have hlhs : (star (M *ᵥ v) ⬝ᵥ (M *ᵥ v)).re = ∑ j : Fin d, ‖(M *ᵥ v) j‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hrhs : (star v ⬝ᵥ v).re = ∑ i : Fin d, ‖v i‖ ^ 2 := by
    rw [dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  rw [← hlhs, ← hrhs, hre]

/-- Componentwise norm-squared bound for pure vectors under any unitary `U` and cuts `S, T`. -/
theorem pure_unitarity_cut_bound {d : ℕ} (U : unitaryGroup (Fin d) ℂ) (v : Fin d → ℂ)
    (S T : Finset (Fin d)) :
    (∑ j ∈ T, ‖((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ v) j‖ ^ 2) - (∑ i ∈ S, ‖v i‖ ^ 2) ≤
      3 * (∑ j ∈ T, ∑ i ∈ Sᶜ, ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖) * (∑ i : Fin d, ‖v i‖ ^ 2) := by
  let M : Matrix (Fin d) (Fin d) ℂ := U
  let u : Fin d → ℂ := fun i => if i ∈ S then v i else 0
  let w : Fin d → ℂ := fun i => if i ∉ S then v i else 0
  set R : ℝ := ∑ i : Fin d, ‖v i‖ ^ 2
  have hR_nn : 0 ≤ R := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hv_eq : v = u + w := funext fun i => by
    dsimp only [u, w, Pi.add_apply]; by_cases hi : i ∈ S <;> simp [hi]
  have hMu_sum : (∑ j : Fin d, ‖(M *ᵥ u) j‖ ^ 2) = ∑ i ∈ S, ‖v i‖ ^ 2 := by
    rw [unitary_sum_norm_sq U u]
    have h1 : ∀ i : Fin d, ‖u i‖ ^ 2 = if i ∈ S then ‖v i‖ ^ 2 else 0 := fun i => by
      dsimp only [u]; split_ifs <;> simp
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext i; simp
  have hMw_sum : (∑ j : Fin d, ‖(M *ᵥ w) j‖ ^ 2) = ∑ i ∈ Sᶜ, ‖v i‖ ^ 2 := by
    rw [unitary_sum_norm_sq U w]
    have h1 : ∀ i : Fin d, ‖w i‖ ^ 2 = if i ∈ Sᶜ then ‖v i‖ ^ 2 else 0 := fun i => by
      dsimp only [w]; by_cases hi : i ∈ S <;> simp [hi]
    simp_rw [h1, ← Finset.sum_filter]
    congr 1; ext i; simp
  have hMu_le_R (j : Fin d) : ‖(M *ᵥ u) j‖ ≤ Real.sqrt R := by
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖(M *ᵥ u) j‖ ^ 2 ≤ ∑ j' : Fin d, ‖(M *ᵥ u) j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖(M *ᵥ u) j'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ = ∑ i ∈ S, ‖v i‖ ^ 2 := hMu_sum
      _ ≤ R := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hMw_le_R (j : Fin d) : ‖(M *ᵥ w) j‖ ≤ Real.sqrt R := by
    refine Real.le_sqrt_of_sq_le ?_
    calc ‖(M *ᵥ w) j‖ ^ 2 ≤ ∑ j' : Fin d, ‖(M *ᵥ w) j'‖ ^ 2 :=
          Finset.single_le_sum (f := fun j' => ‖(M *ᵥ w) j'‖ ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      _ = ∑ i ∈ Sᶜ, ‖v i‖ ^ 2 := hMw_sum
      _ ≤ R := Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hv_le_R (i : Fin d) : ‖v i‖ ≤ Real.sqrt R :=
    Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun j => ‖v j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i))
  have hMw_bound (j : Fin d) : ‖(M *ᵥ w) j‖ ≤ (∑ i ∈ Sᶜ, ‖M j i‖) * Real.sqrt R := by
    have h1 : (M *ᵥ w) j = ∑ i ∈ Sᶜ, M j i * v i := by
      rw [Matrix.mulVec, dotProduct]
      have hterm (i : Fin d) : M j i * w i = if i ∈ Sᶜ then M j i * v i else 0 := by
        dsimp only [w]; by_cases hi : i ∈ S <;> simp [hi]
      simp_rw [hterm, ← Finset.sum_filter]
      congr 1; ext i; simp
    rw [h1]
    calc ‖∑ i ∈ Sᶜ, M j i * v i‖
        ≤ ∑ i ∈ Sᶜ, ‖M j i * v i‖ := norm_sum_le _ _
      _ = ∑ i ∈ Sᶜ, ‖M j i‖ * ‖v i‖ := by simp_rw [norm_mul]
      _ ≤ ∑ i ∈ Sᶜ, ‖M j i‖ * Real.sqrt R :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hv_le_R i) (norm_nonneg _)
      _ = (∑ i ∈ Sᶜ, ‖M j i‖) * Real.sqrt R := (Finset.sum_mul _ _ _).symm
  have hterm_j (j : Fin d) :
      ‖(M *ᵥ v) j‖ ^ 2 ≤ ‖(M *ᵥ u) j‖ ^ 2 + 3 * (∑ i ∈ Sᶜ, ‖M j i‖) * R := by
    have hadd : (M *ᵥ v) j = (M *ᵥ u) j + (M *ᵥ w) j := by
      rw [hv_eq, Matrix.mulVec_add, Pi.add_apply]
    rw [hadd]
    have htri : ‖(M *ᵥ u) j + (M *ᵥ w) j‖ ≤ ‖(M *ᵥ u) j‖ + ‖(M *ᵥ w) j‖ := norm_add_le _ _
    have hsq : ‖(M *ᵥ u) j + (M *ᵥ w) j‖ ^ 2 ≤ (‖(M *ᵥ u) j‖ + ‖(M *ᵥ w) j‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hmul1 : ‖(M *ᵥ u) j‖ * ‖(M *ᵥ w) j‖ ≤ (∑ i ∈ Sᶜ, ‖M j i‖) * R := by
      calc ‖(M *ᵥ u) j‖ * ‖(M *ᵥ w) j‖
          ≤ Real.sqrt R * ((∑ i ∈ Sᶜ, ‖M j i‖) * Real.sqrt R) :=
            mul_le_mul (hMu_le_R j) (hMw_bound j) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = (∑ i ∈ Sᶜ, ‖M j i‖) * (Real.sqrt R * Real.sqrt R) := by ring
        _ = (∑ i ∈ Sᶜ, ‖M j i‖) * R := by rw [Real.mul_self_sqrt hR_nn]
    have hmul2 : ‖(M *ᵥ w) j‖ ^ 2 ≤ (∑ i ∈ Sᶜ, ‖M j i‖) * R := by
      calc ‖(M *ᵥ w) j‖ ^ 2 = ‖(M *ᵥ w) j‖ * ‖(M *ᵥ w) j‖ := sq _
        _ ≤ Real.sqrt R * ((∑ i ∈ Sᶜ, ‖M j i‖) * Real.sqrt R) :=
            mul_le_mul (hMw_le_R j) (hMw_bound j) (norm_nonneg _) (Real.sqrt_nonneg _)
        _ = (∑ i ∈ Sᶜ, ‖M j i‖) * (Real.sqrt R * Real.sqrt R) := by ring
        _ = (∑ i ∈ Sᶜ, ‖M j i‖) * R := by rw [Real.mul_self_sqrt hR_nn]
    have hexp : (‖(M *ᵥ u) j‖ + ‖(M *ᵥ w) j‖) ^ 2 =
        ‖(M *ᵥ u) j‖ ^ 2 + 2 * (‖(M *ᵥ u) j‖ * ‖(M *ᵥ w) j‖) + ‖(M *ᵥ w) j‖ ^ 2 := by ring
    linarith
  have hT_le : (∑ j ∈ T, ‖(M *ᵥ u) j‖ ^ 2) ≤ ∑ i ∈ S, ‖v i‖ ^ 2 := by
    rw [← hMu_sum]
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => sq_nonneg _
  have hsum : (∑ j ∈ T, ‖(M *ᵥ v) j‖ ^ 2) ≤
      (∑ j ∈ T, ‖(M *ᵥ u) j‖ ^ 2) + 3 * (∑ j ∈ T, ∑ i ∈ Sᶜ, ‖M j i‖) * R := by
    calc (∑ j ∈ T, ‖(M *ᵥ v) j‖ ^ 2)
        ≤ ∑ j ∈ T, (‖(M *ᵥ u) j‖ ^ 2 + 3 * (∑ i ∈ Sᶜ, ‖M j i‖) * R) :=
          Finset.sum_le_sum fun j _ => hterm_j j
      _ = (∑ j ∈ T, ‖(M *ᵥ u) j‖ ^ 2) + ∑ j ∈ T, 3 * (∑ i ∈ Sᶜ, ‖M j i‖) * R :=
          Finset.sum_add_distrib
      _ = (∑ j ∈ T, ‖(M *ᵥ u) j‖ ^ 2) + 3 * (∑ j ∈ T, ∑ i ∈ Sᶜ, ‖M j i‖) * R := by
          congr 1; rw [← Finset.sum_mul, ← Finset.mul_sum]
  linarith

/-- Spectral decomposition of a density matrix `ρ` into unnormalized pure vectors `v k`. -/
theorem density_spectral_vectors {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    ∃ v : Fin d → Fin d → ℂ,
      (∀ i j, ρ i j = ∑ k : Fin d, v k i * star (v k j)) ∧
      (∀ i, (ρ i i).re = ∑ k : Fin d, ‖v k i‖ ^ 2) ∧
      (∑ k : Fin d, ∑ i : Fin d, ‖v k i‖ ^ 2) = 1 ∧
      ∀ (U : unitaryGroup (Fin d) ℂ) (j : Fin d),
        (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re =
          ∑ k : Fin d, ‖((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ v k) j‖ ^ 2 := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  let V : Matrix (Fin d) (Fin d) ℂ := hH.eigenvectorUnitary
  let ev : Fin d → ℝ := hH.eigenvalues
  have hev_nn : ∀ k, 0 ≤ ev k := hρ.1.eigenvalues_nonneg
  let v : Fin d → Fin d → ℂ := fun k i => ((Real.sqrt (ev k) : ℝ) : ℂ) * V i k
  have hρ_entry (i j : Fin d) : ρ i j = ∑ k : Fin d, v k i * star (v k j) := by
    have hsp := hH.spectral_theorem
    have hij := congrFun (congrFun hsp i) j
    simp only [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, Function.comp_apply] at hij
    rw [hij]
    have hinner (x : Fin d) :
        (∑ y : Fin d, V i y * (if y = x then (ev y : ℂ) else 0)) * star (V j x) =
          v x i * star (v x j) := by
      rw [Finset.sum_eq_single x]
      · simp only [↓reduceIte, v, star_mul, Complex.star_def, Complex.conj_ofReal]
        have hsq : ((Real.sqrt (ev x) : ℝ) : ℂ) * ((Real.sqrt (ev x) : ℝ) : ℂ) = (ev x : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nn x)]
        calc V i x * (ev x : ℂ) * (starRingEnd ℂ) (V j x)
            = V i x * (((Real.sqrt (ev x) : ℝ) : ℂ) * ((Real.sqrt (ev x) : ℝ) : ℂ)) *
                (starRingEnd ℂ) (V j x) := by rw [hsq]
          _ = ((Real.sqrt (ev x) : ℝ) : ℂ) * V i x *
                ((starRingEnd ℂ) (V j x) * ((Real.sqrt (ev x) : ℝ) : ℂ)) := by ring
      · intro y _ hyx; simp [hyx]
      · intro h; exact absurd (Finset.mem_univ x) h
    exact Finset.sum_congr rfl fun x _ => hinner x
  have hdiag (i : Fin d) : (ρ i i).re = ∑ k : Fin d, ‖v k i‖ ^ 2 := by
    rw [hρ_entry i i, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hsum1 : (∑ k : Fin d, ∑ i : Fin d, ‖v k i‖ ^ 2) = 1 := by
    rw [Finset.sum_comm]
    simp_rw [← hdiag]
    have htr := congrArg Complex.re hρ.2
    rw [Matrix.trace, Complex.re_sum] at htr
    simpa [Matrix.diag_apply] using htr
  refine ⟨v, hρ_entry, hdiag, hsum1, fun U j => ?_⟩
  let M : Matrix (Fin d) (Fin d) ℂ := U
  have h1 : (M * ρ * Mᴴ) j j = ∑ k : Fin d, (M *ᵥ v k) j * star ((M *ᵥ v k) j) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct]
    simp_rw [hρ_entry, Finset.mul_sum, Finset.sum_mul]
    have hswap : ∀ b : Fin d,
        (∑ a : Fin d, ∑ k : Fin d, M j a * (v k a * star (v k b)) * star (M j b)) =
        ∑ k : Fin d, ∑ a : Fin d, M j a * (v k a * star (v k b)) * star (M j b) :=
      fun _ => Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm, star_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp only [star_mul]; ring
  change ((M * ρ * Mᴴ) j j).re = ∑ k : Fin d, ‖(M *ᵥ v k) j‖ ^ 2
  rw [h1, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

theorem density_diag_nonneg {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (i : Fin d) : 0 ≤ (ρ i i).re := by
  obtain ⟨v, _, hdiag, _, _⟩ := density_spectral_vectors hρ
  rw [hdiag]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem density_sum_diag {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    (∑ i : Fin d, (ρ i i).re) = 1 := by
  have h := congrArg Complex.re hρ.2
  rw [Matrix.trace, Complex.re_sum] at h
  simpa [Matrix.diag_apply] using h

theorem density_unitary_diag_nonneg {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (U : unitaryGroup (Fin d) ℂ) (j : Fin d) :
    0 ≤ (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re := by
  obtain ⟨v, _, _, _, hU⟩ := density_spectral_vectors hρ
  rw [hU]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem density_unitary_sum_diag {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (U : unitaryGroup (Fin d) ℂ) :
    (∑ j : Fin d, (((U : Matrix (Fin d) (Fin d) ℂ) * ρ *
      (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re) = 1 := by
  obtain ⟨v, _, _, hsum1, hU⟩ := density_spectral_vectors hρ
  simp_rw [hU]
  rw [Finset.sum_comm]
  simp_rw [unitary_sum_norm_sq U]
  exact hsum1

/-- **Density-matrix unitarity cut bound**: for any density matrix `ρ`, unitary `U`, and subsets
`A, B ⊆ Fin d`, `∑_{i ∈ A} p_i - ∑_{j ∈ B} q_j ≤ 3 * ∑_{i ∈ A, j ∉ B} ‖U_{j, i}‖`. -/
theorem density_unitarity_cut_bound {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (U : unitaryGroup (Fin d) ℂ) (A B : Finset (Fin d)) :
    (∑ i ∈ A, (ρ i i).re) -
      (∑ j ∈ B, (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re) ≤
      ∑ i ∈ A, ∑ j ∈ Bᶜ, 3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖ := by
  obtain ⟨v, _, hdiag, hsum1, hU⟩ := density_spectral_vectors hρ
  have hp_compl : (∑ i ∈ A, (ρ i i).re) = 1 - ∑ i ∈ Aᶜ, (ρ i i).re := by
    have h := Finset.sum_add_sum_compl A (fun i => (ρ i i).re)
    rw [density_sum_diag hρ] at h; linarith
  have hq_compl :
      (∑ j ∈ B, (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re) =
      1 - ∑ j ∈ Bᶜ,
        (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re := by
    have h := Finset.sum_add_sum_compl B
      (fun j => (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re)
    rw [density_unitary_sum_diag hρ U] at h; linarith
  rw [hp_compl, hq_compl]
  have hcut :
      (∑ j ∈ Bᶜ, (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re) -
        (∑ i ∈ Aᶜ, (ρ i i).re) ≤
        3 * (∑ j ∈ Bᶜ, ∑ i ∈ A, ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖) := by
    simp_rw [hU, hdiag]
    rw [Finset.sum_comm (s := Bᶜ), Finset.sum_comm (s := Aᶜ), ← Finset.sum_sub_distrib]
    calc (∑ k : Fin d, ((∑ j ∈ Bᶜ, ‖((U : Matrix (Fin d) (Fin d) ℂ) *ᵥ v k) j‖ ^ 2) -
            (∑ i ∈ Aᶜ, ‖v k i‖ ^ 2)))
        ≤ ∑ k : Fin d, 3 * (∑ j ∈ Bᶜ, ∑ i ∈ Aᶜᶜ, ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖) *
            (∑ i : Fin d, ‖v k i‖ ^ 2) :=
          Finset.sum_le_sum fun k _ => pure_unitarity_cut_bound U (v k) Aᶜ Bᶜ
      _ = 3 * (∑ j ∈ Bᶜ, ∑ i ∈ A, ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖) *
            (∑ k : Fin d, ∑ i : Fin d, ‖v k i‖ ^ 2) := by
          simp only [compl_compl, ← Finset.mul_sum]
      _ = 3 * (∑ j ∈ Bᶜ, ∑ i ∈ A, ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖) := by rw [hsum1, mul_one]
  have hrhs : (∑ i ∈ A, ∑ j ∈ Bᶜ, 3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖) =
      3 * (∑ j ∈ Bᶜ, ∑ i ∈ A, ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
  rw [hrhs]; linarith

/-! ### Part 2: General Bipartite Max-Flow Min-Cut via Farkas and Layer-Cake Telescoping -/

/-- Discrete layer-cake telescoping on a sorted list `ts`: any `x ∈ ts` decomposes as
`ts[0] + ∑_{k < ts.length - 1} (ts[k+1] - ts[k]) * 1[ts[k+1] ≤ x]`, and for any `x, y ∈ ts`,
`max 0 (x - y) = ∑_{k < ts.length - 1} (ts[k+1] - ts[k]) * 1[y < ts[k+1] ∧ ts[k+1] ≤ x]`. -/
private theorem layer_cake_sorted {ts : List ℝ} (hne : ts ≠ []) (hsort : ts.Pairwise (· ≤ ·)) :
    let m := ts.length - 1
    let t (k : ℕ) : ℝ := ts.getD k 0
    (∀ k < m, 0 ≤ t (k + 1) - t k) ∧
    (∀ x ∈ ts, x = t 0 + ∑ k : Fin m, if t (k.val + 1) ≤ x then t (k.val + 1) - t k.val else 0) ∧
    (∀ x ∈ ts, ∀ y ∈ ts,
      max 0 (x - y) = ∑ k : Fin m,
        if y < t (k.val + 1) ∧ t (k.val + 1) ≤ x then t (k.val + 1) - t k.val else 0) := by
  have hlen_pos : 0 < ts.length := List.length_pos_iff.mpr hne
  have hmono : ∀ {i j : ℕ} (hi : i < ts.length) (hj : j < ts.length), i ≤ j → ts[i] ≤ ts[j] := by
    intro i j hi hj hij
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hsort i j hi hj hlt
  have hstep : ∀ k < ts.length - 1, 0 ≤ ts.getD (k + 1) 0 - ts.getD k 0 := by
    intro k hk
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    exact sub_nonneg.mpr (hmono (by omega) (by omega) (Nat.le_succ k))
  have htel : ∀ {a b : ℕ} (ha : a < ts.length) (hb : b < ts.length) (hab : a ≤ b),
      (∑ k ∈ Finset.Ico a b, (ts.getD (k + 1) 0 - ts.getD k 0)) = ts.getD b 0 - ts.getD a 0 := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0; simp
    | succ b ih =>
      rcases eq_or_lt_of_le hab with rfl | hlt
      · simp
      · have hab' : a ≤ b := by omega
        rw [Finset.sum_Ico_succ_top hab', ih (by omega) hab']
        ring
  have hpart (x : ℝ) (hx : x ∈ ts) :
      x = ts.getD 0 0 + ∑ k : Fin (ts.length - 1),
        if ts.getD (k.val + 1) 0 ≤ x then ts.getD (k.val + 1) 0 - ts.getD k.val 0 else 0 := by
    -- Pick the LAST index r with ts[r] = x (or any index r with ts[r] = x; steps with ts[k+1]=x
    -- have ts[k+1] - ts[k] = 0 if k >= r).
    obtain ⟨r, hr_lt, hr_eq⟩ := List.mem_iff_getElem.mp hx
    have hr_val : ts.getD r 0 = x := by rw [List.getD_eq_getElem _ _ hr_lt, hr_eq]
    have hsum_eq : (∑ k : Fin (ts.length - 1),
          if ts.getD (k.val + 1) 0 ≤ x then ts.getD (k.val + 1) 0 - ts.getD k.val 0 else 0) =
        ∑ k ∈ Finset.range (ts.length - 1),
          if k < r then ts.getD (k + 1) 0 - ts.getD k 0 else 0 := by
      rw [← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases hkr : k.val < r
      · have hle : ts.getD (k.val + 1) 0 ≤ x := by
          rw [← hr_val, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hr_lt]
          exact hmono (by omega) hr_lt (by omega)
        rw [ite_eq_left_of_eq_true _ _ (eq_true hle), ite_eq_left_of_eq_true _ _ (eq_true hkr)]
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hkr)]
        by_cases hle : ts.getD (k.val + 1) 0 ≤ x
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]
          have hge1 : x ≤ ts.getD k.val 0 := by
            rw [← hr_val, List.getD_eq_getElem _ _ hr_lt, List.getD_eq_getElem _ _ (by omega)]
            exact hmono hr_lt (by omega) (by omega)
          have hge2 : ts.getD k.val 0 ≤ ts.getD (k.val + 1) 0 := by
            rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
            exact hmono (by omega) (by omega) (Nat.le_succ _)
          linarith
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]
    rw [hsum_eq, ← Finset.sum_filter]
    have hfilt : (Finset.range (ts.length - 1)).filter (· < r) = Finset.Ico 0 r := by
      ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, zero_le, true_and]
      omega
    rw [hfilt, htel hlen_pos hr_lt (Nat.zero_le r), hr_val]
    ring
  refine ⟨hstep, hpart, fun x hx y hy => ?_⟩
  obtain ⟨rx, hrx_lt, hrx_eq⟩ := List.mem_iff_getElem.mp hx
  obtain ⟨ry, hry_lt, hry_eq⟩ := List.mem_iff_getElem.mp hy
  have hrx_val : ts.getD rx 0 = x := by rw [List.getD_eq_getElem _ _ hrx_lt, hrx_eq]
  have hry_val : ts.getD ry 0 = y := by rw [List.getD_eq_getElem _ _ hry_lt, hry_eq]
  by_cases hxy : x ≤ y
  · rw [max_eq_left (sub_nonpos.mpr hxy)]
    symm
    refine Finset.sum_eq_zero fun k _ => ?_
    have hnot : ¬ (y < ts.getD (k.val + 1) 0 ∧ ts.getD (k.val + 1) 0 ≤ x) := fun ⟨h1, h2⟩ => by
      linarith
    exact ite_eq_right_of_eq_false _ _ (eq_false hnot)
  · have hyx : y < x := lt_of_not_ge hxy
    rw [max_eq_right (sub_nonneg.mpr hyx.le)]
    have hryx : ry < rx := by
      by_contra h
      have hge : rx ≤ ry := Nat.le_of_not_lt h
      have := hmono hrx_lt hry_lt hge
      rw [hrx_eq, hry_eq] at this; linarith
    have hsum_eq : (∑ k : Fin (ts.length - 1),
          if y < ts.getD (k.val + 1) 0 ∧ ts.getD (k.val + 1) 0 ≤ x then
            ts.getD (k.val + 1) 0 - ts.getD k.val 0
          else 0) =
        ∑ k ∈ Finset.Ico ry rx, (ts.getD (k + 1) 0 - ts.getD k 0) := by
      rw [Fin.sum_univ_eq_sum_range (f := fun k =>
        if y < ts.getD (k + 1) 0 ∧ ts.getD (k + 1) 0 ≤ x then
          ts.getD (k + 1) 0 - ts.getD k 0
        else 0)]
      have hsub : Finset.Ico ry rx ⊆ Finset.range (ts.length - 1) := fun k hk => by
        rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
      rw [← Finset.sum_sdiff hsub]
      have hzero : (∑ k ∈ Finset.range (ts.length - 1) \ Finset.Ico ry rx,
          if y < ts.getD (k + 1) 0 ∧ ts.getD (k + 1) 0 ≤ x then
            ts.getD (k + 1) 0 - ts.getD k 0
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_Ico] at hk
        by_cases hcond : y < ts.getD (k + 1) 0 ∧ ts.getD (k + 1) 0 ≤ x
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hcond)]
          by_cases hkry : k < ry
          · have hle : ts.getD (k + 1) 0 ≤ y := by
              rw [← hry_val, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hry_lt]
              exact hmono (by omega) hry_lt (by omega)
            linarith
          · have hkrx : rx ≤ k := by omega
            have hge : x ≤ ts.getD k 0 := by
              rw [← hrx_val, List.getD_eq_getElem _ _ hrx_lt, List.getD_eq_getElem _ _ (by omega)]
              exact hmono hrx_lt (by omega) hkrx
            have hle : ts.getD k 0 ≤ ts.getD (k + 1) 0 := by
              rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
              exact hmono (by omega) (by omega) (Nat.le_succ _)
            linarith
        · exact ite_eq_right_of_eq_false _ _ (eq_false hcond)
      rw [hzero, zero_add]
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hle_x : ts.getD (k + 1) 0 ≤ x := by
        rw [← hrx_val, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hrx_lt]
        exact hmono (by omega) hrx_lt (by omega)
      by_cases hgt_y : y < ts.getD (k + 1) 0
      · exact ite_eq_left_of_eq_true _ _ (eq_true ⟨hgt_y, hle_x⟩)
      · simp only [hgt_y, false_and, ↓reduceIte]
        have hge_y : y ≤ ts.getD k 0 := by
          rw [← hry_val, List.getD_eq_getElem _ _ hry_lt, List.getD_eq_getElem _ _ (by omega)]
          exact hmono hry_lt (by omega) hk.1
        have hstep_k : ts.getD k 0 ≤ ts.getD (k + 1) 0 := by
          rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
          exact hmono (by omega) (by omega) (Nat.le_succ _)
        linarith
    rw [hsum_eq, htel hry_lt hrx_lt hryx.le, hrx_val, hry_val]

/-- **Bipartite max-flow min-cut theorem** via Farkas' lemma (`Matrix.exists_nonneg_mulVec_eq_iff`)
and discrete layer-cake telescoping. -/
theorem exists_bipartite_flow_of_cut_bound {d : ℕ}
    (p q : Fin d → ℝ) (c : Fin d → Fin d → ℝ)
    (hc : ∀ i j, 0 ≤ c i j) (hsum : (∑ i, p i) = ∑ j, q j)
    (hcut : ∀ A B : Finset (Fin d), (∑ i ∈ A, p i) - (∑ j ∈ B, q j) ≤ ∑ i ∈ A, ∑ j ∈ Bᶜ, c i j) :
    ∃ P : Fin d → Fin d → ℝ,
      (∀ i j, 0 ≤ P i j ∧ P i j ≤ c i j) ∧
      (∀ i, ∑ j, P i j = p i) ∧
      (∀ j, ∑ i, P i j = q j) := by
  by_cases hd : d = 0
  · subst hd
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun j => Fin.elim0 j⟩
  have hne_d : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  -- Formulate as A *ᵥ x = b, x ≥ 0 where x = (P, s) : (Fin d × Fin d) ⊕ (Fin d × Fin d) → ℝ
  let Row := Fin d ⊕ Fin d ⊕ (Fin d × Fin d)
  let Col := (Fin d × Fin d) ⊕ (Fin d × Fin d)
  let A : Matrix Row Col ℝ := Matrix.of fun r col =>
    match r, col with
    | .inl i, .inl (i', _) => if i = i' then 1 else 0
    | .inl _, .inr _ => 0
    | .inr (.inl j), .inl (_, j') => if j = j' then 1 else 0
    | .inr (.inl _), .inr _ => 0
    | .inr (.inr e), .inl e' => if e = e' then 1 else 0
    | .inr (.inr e), .inr e' => if e = e' then 1 else 0
  let b : Row → ℝ := fun r =>
    match r with
    | .inl i => p i
    | .inr (.inl j) => q j
    | .inr (.inr e) => c e.1 e.2
  have hex : ∃ x : Col → ℝ, 0 ≤ x ∧ A *ᵥ x = b := by
    rw [Matrix.exists_nonneg_mulVec_eq_iff]
    intro y hy
    let α : Fin d → ℝ := fun i => y (.inl i)
    let β : Fin d → ℝ := fun j => y (.inr (.inl j))
    let γ : Fin d → Fin d → ℝ := fun i j => y (.inr (.inr (i, j)))
    have hγ_nn (i j : Fin d) : 0 ≤ γ i j := by
      have h := hy (.inr (i, j))
      simp only [Row, Col, Pi.zero_apply, vecMul, dotProduct, A, Matrix.of_apply,
        Fintype.sum_sum_type, mul_zero, Finset.sum_const_zero, zero_add, mul_ite, mul_one,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
      exact h
    have hdual (i j : Fin d) : 0 ≤ α i + β j + γ i j := by
      have h := hy (.inl (i, j))
      simp only [Row, Col, Pi.zero_apply, vecMul, dotProduct, A, Matrix.of_apply,
        Fintype.sum_sum_type, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte] at h
      linarith
    have hγ_ge (i j : Fin d) : max 0 ((-α i) - β j) ≤ γ i j :=
      max_le (hγ_nn i j) (by linarith [hdual i j])
    let a : Fin d → ℝ := fun i => -α i
    let vals : Finset ℝ := Finset.univ.image a ∪ Finset.univ.image β
    have hvals_ne : vals.Nonempty := by
      obtain ⟨i0⟩ := hne_d
      exact ⟨a i0, Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
    let ts : List ℝ := vals.sort (· ≤ ·)
    have hts_ne : ts ≠ [] := by
      intro h0
      obtain ⟨v, hv⟩ := hvals_ne
      have : v ∈ ts := (Finset.mem_sort (· ≤ ·)).mpr hv
      rw [h0] at this; simp at this
    have hts_sort : ts.Pairwise (· ≤ ·) := Finset.pairwise_sort vals (· ≤ ·)
    obtain ⟨hstep, hpart, hmax⟩ := layer_cake_sorted hts_ne hts_sort
    have ha_mem (i : Fin d) : a i ∈ ts :=
      (Finset.mem_sort (· ≤
        ·)).mpr (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (mem_univ _)))
    have hβ_mem (j : Fin d) : β j ∈ ts :=
      (Finset.mem_sort (· ≤
        ·)).mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (mem_univ _)))
    have h_ab : (∑ i : Fin d, a i * p i) - (∑ j : Fin d, β j * q j) ≤
        ∑ i : Fin d, ∑ j : Fin d, max 0 (a i - β j) * c i j := by
      have h1 : (∑ i : Fin d, a i * p i) - (∑ j : Fin d, β j * q j) =
          ∑ k : Fin (ts.length - 1),
            (ts.getD (k.val + 1) 0 - ts.getD k.val 0) *
              ((∑ i ∈ Finset.univ.filter fun i => ts.getD (k.val + 1) 0 ≤ a i, p i) -
                (∑ j ∈ Finset.univ.filter fun j => ts.getD (k.val + 1) 0 ≤ β j, q j)) := by
        have hpa : (∑ i : Fin d, a i * p i) = ts.getD 0 0 * (∑ i : Fin d, p i) +
            ∑ k : Fin (ts.length - 1), (ts.getD (k.val + 1) 0 - ts.getD k.val 0) *
              ∑ i ∈ Finset.univ.filter fun i => ts.getD (k.val + 1) 0 ≤ a i, p i := by
          have hexp : ∀ i : Fin d, a i * p i = ts.getD 0 0 * p i +
              ∑ k : Fin (ts.length - 1),
                if ts.getD (k.val + 1) 0 ≤ a i then
                  (ts.getD (k.val + 1) 0 - ts.getD k.val 0) * p i else 0 := fun i => by
            conv_lhs => rw [hpart (a i) (ha_mem i)]
            rw [add_mul, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
        have hqb : (∑ j : Fin d, β j * q j) = ts.getD 0 0 * (∑ j : Fin d, q j) +
            ∑ k : Fin (ts.length - 1), (ts.getD (k.val + 1) 0 - ts.getD k.val 0) *
              ∑ j ∈ Finset.univ.filter fun j => ts.getD (k.val + 1) 0 ≤ β j, q j := by
          have hexp : ∀ j : Fin d, β j * q j = ts.getD 0 0 * q j +
              ∑ k : Fin (ts.length - 1),
                if ts.getD (k.val + 1) 0 ≤ β j then
                  (ts.getD (k.val + 1) 0 - ts.getD k.val 0) * q j else 0 := fun j => by
            conv_lhs => rw [hpart (β j) (hβ_mem j)]
            rw [add_mul, Finset.sum_mul]
            congr 1; refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
          simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [← Finset.sum_filter, Finset.mul_sum]
        rw [hpa, hqb, hsum, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      have h2 : (∑ i : Fin d, ∑ j : Fin d, max 0 (a i - β j) * c i j) =
          ∑ k : Fin (ts.length - 1),
            (ts.getD (k.val + 1) 0 - ts.getD k.val 0) *
              ∑ i ∈ Finset.univ.filter fun i => ts.getD (k.val + 1) 0 ≤ a i,
                ∑ j ∈ (Finset.univ.filter fun j => ts.getD (k.val + 1) 0 ≤ β j)ᶜ, c i j := by
        have hexp (i j : Fin d) : max 0 (a i - β j) * c i j =
            ∑ k : Fin (ts.length - 1),
              if β j < ts.getD (k.val + 1) 0 ∧ ts.getD (k.val + 1) 0 ≤ a i then
                (ts.getD (k.val + 1) 0 - ts.getD k.val 0) * c i j else 0 := by
          rw [hmax (a i) (ha_mem i) (β j) (hβ_mem j), Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by split_ifs <;> simp
        simp_rw [hexp]
        trans ∑ k : Fin (ts.length - 1), ∑ i : Fin d, ∑ j : Fin d,
            if β j < ts.getD (k.val + 1) 0 ∧ ts.getD (k.val + 1) 0 ≤ a i then
              (ts.getD (k.val + 1) 0 - ts.getD k.val 0) * c i j else 0
        · conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
          exact Finset.sum_comm
        · refine Finset.sum_congr rfl fun k _ => ?_
          rw [Finset.mul_sum]
          have hinner (i : Fin d) :
              (∑ j : Fin d, if β j < ts.getD (k.val + 1) 0 ∧ ts.getD (k.val + 1) 0 ≤ a i then
                (ts.getD (k.val + 1) 0 - ts.getD k.val 0) * c i j else 0) =
              if ts.getD (k.val + 1) 0 ≤ a i then
                (ts.getD (k.val + 1) 0 - ts.getD k.val 0) *
                  ∑ j ∈ (Finset.univ.filter fun j => ts.getD (k.val + 1) 0 ≤ β j)ᶜ, c i j
              else 0 := by
            by_cases hi : ts.getD (k.val + 1) 0 ≤ a i
            · simp only [hi, and_true, ↓reduceIte, Finset.mul_sum]
              rw [← Finset.sum_filter]
              congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_compl, not_le]
            · simp only [hi, and_false, ↓reduceIte, Finset.sum_const_zero]
          simp_rw [hinner, ← Finset.sum_filter]
      rw [h1, h2]
      refine Finset.sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hcut _ _) (hstep k.val k.isLt)
    have hdot : y ⬝ᵥ b = (∑ i : Fin d, α i * p i) + (∑ j : Fin d, β j * q j) +
        ∑ i : Fin d, ∑ j : Fin d, γ i j * c i j := by
      simp only [Row, dotProduct, Fintype.sum_sum_type, b, α, β, γ, Fintype.sum_prod_type]
      ring
    have hγc : (∑ i : Fin d, ∑ j : Fin d, max 0 (a i - β j) * c i j) ≤
        ∑ i : Fin d, ∑ j : Fin d, γ i j * c i j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_right (hγ_ge i j) (hc i j)
    have ha_neg : (∑ i : Fin d, a i * p i) = -(∑ i : Fin d, α i * p i) := by
      simp only [a, neg_mul, Finset.sum_neg_distrib]
    rw [hdot]; linarith
  obtain ⟨x, hx_nn, hAx⟩ := hex
  refine ⟨fun i j => x (.inl (i, j)), fun i j => ⟨hx_nn (.inl (i, j)), ?_⟩, fun i => ?_,
    fun j => ?_⟩
  · have h := congrFun hAx (.inr (.inr (i, j)))
    simp only [Row, Col, Matrix.mulVec, dotProduct, A, Matrix.of_apply, Fintype.sum_sum_type,
      ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, b] at h
    have hnn : 0 ≤ x (.inr (i, j)) := hx_nn (.inr (i, j))
    dsimp only
    linarith
  · have h := congrFun hAx (.inl i)
    simp only [Row, Col, Matrix.mulVec, dotProduct, A, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, b] at h
    rw [← h]
    symm
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; simp [Ne.symm hi']
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have h := congrFun hAx (.inr (.inl j))
    simp only [Row, Col, Matrix.mulVec, dotProduct, A, Matrix.of_apply, Fintype.sum_sum_type,
      zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type, b] at h
    rw [← h]
    symm
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro j' _ hj'; simp [Ne.symm hj']
    · intro hj; exact absurd (Finset.mem_univ j) hj

/-! ### Part 3: The Flow Polytope and Aaronson's Flow Theory `T_flow` -/

/-- Real Euclidean space of `d × d` joint flow matrices. -/
abbrev FlowVec (d : ℕ) : Type := EuclideanSpace ℝ (Fin d × Fin d)

/-- General capacity-constrained bipartite flow polytope `K(p, q, c) ⊆ FlowVec d`. -/
@[expose] def generalFlowPolytope {d : ℕ} (p q : Fin d → ℝ) (c : Fin d → Fin d → ℝ) :
    Set (FlowVec d) :=
  {x | (∀ i j, 0 ≤ x.ofLp (i, j) ∧ x.ofLp (i, j) ≤ c i j) ∧
    (∀ i, ∑ j : Fin d, x.ofLp (i, j) = p i) ∧
    (∀ j, ∑ i : Fin d, x.ofLp (i, j) = q j)}

/-- Feasible flow polytope for `(ρ, U)` with capacities `c_{i, j} = 3 * ‖U_{j, i}‖`. -/
@[expose] noncomputable def flowPolytope {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (U : unitaryGroup (Fin d) ℂ) : Set (FlowVec d) :=
  generalFlowPolytope (fun i => (ρ i i).re)
    (fun j => (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re)
    (fun i j => 3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖)

theorem generalFlowPolytope_convex {d : ℕ} (p q : Fin d → ℝ) (c : Fin d → Fin d → ℝ) :
    Convex ℝ (generalFlowPolytope p q c) := by
  intro x hx y hy a b ha hb hab
  refine ⟨fun i j => ⟨?_, ?_⟩, fun i => ?_, fun j => ?_⟩
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact add_nonneg (mul_nonneg ha (hx.1 i j).1) (mul_nonneg hb (hy.1 i j).1)
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    calc a * x.ofLp (i, j) + b * y.ofLp (i, j)
        ≤ a * c i j + b * c i j :=
          add_le_add (mul_le_mul_of_nonneg_left (hx.1 i j).2 ha)
            (mul_le_mul_of_nonneg_left (hy.1 i j).2 hb)
      _ = (a + b) * c i j := by ring
      _ = c i j := by rw [hab, one_mul]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.1 i, hy.2.1 i]
    rw [← add_mul, hab, one_mul]
  · simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Finset.sum_add_distrib, ← Finset.mul_sum, hx.2.2 j, hy.2.2 j]
    rw [← add_mul, hab, one_mul]

theorem continuous_finset_sum_real {X ι : Type*} [TopologicalSpace X] (s : Finset ι)
    {f : ι → X → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun x => ∑ i ∈ s, f i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
      funext x; exact Finset.sum_insert ha
    rw [h1]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem generalFlowPolytope_isClosed {d : ℕ} (p q : Fin d → ℝ) (c : Fin d → Fin d → ℝ) :
    IsClosed (generalFlowPolytope p q c) := by
  have heq : generalFlowPolytope p q c =
      (⋂ e : Fin d × Fin d, {x : FlowVec d | 0 ≤ x.ofLp e}) ∩
      (⋂ e : Fin d × Fin d, {x : FlowVec d | x.ofLp e ≤ c e.1 e.2}) ∩
      (⋂ i : Fin d, {x : FlowVec d | ∑ j : Fin d, x.ofLp (i, j) = p i}) ∩
      (⋂ j : Fin d, {x : FlowVec d | ∑ i : Fin d, x.ofLp (i, j) = q j}) := by
    ext x
    simp only [generalFlowPolytope, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      Prod.forall]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨⟨⟨fun i j => (h1 i j).1, fun i j => (h1 i j).2⟩, h2⟩, h3⟩,
      fun ⟨⟨⟨h1a, h1b⟩, h2⟩, h3⟩ => ⟨fun i j => ⟨h1a i j, h1b i j⟩, h2, h3⟩⟩
  rw [heq]
  have hcoord (e : Fin d × Fin d) : Continuous (fun x : FlowVec d => x.ofLp e) :=
    (EuclideanSpace.proj e).continuous
  refine (((isClosed_iInter fun e => isClosed_le continuous_const (hcoord e)).inter
    (isClosed_iInter fun e => isClosed_le (hcoord e) continuous_const)).inter
    (isClosed_iInter fun i =>
      isClosed_eq (continuous_finset_sum_real _ fun j _ => hcoord (i, j)) continuous_const)).inter
    (isClosed_iInter fun j =>
      isClosed_eq (continuous_finset_sum_real _ fun i _ => hcoord (i, j)) continuous_const)

theorem generalFlowPolytope_isComplete {d : ℕ} (p q : Fin d → ℝ) (c : Fin d → Fin d → ℝ) :
    IsComplete (generalFlowPolytope p q c) :=
  (generalFlowPolytope_isClosed p q c).isComplete

theorem generalFlowPolytope_isCompact {d : ℕ} (p q : Fin d → ℝ) (c : Fin d → Fin d → ℝ) :
    IsCompact (generalFlowPolytope p q c) := by
  refine Metric.isCompact_of_isClosed_isBounded (generalFlowPolytope_isClosed p q c) ?_
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨∑ e : Fin d × Fin d, max 0 (c e.1 e.2), fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hsq : ‖x‖ ^ 2 ≤ (∑ e : Fin d × Fin d, max 0 (c e.1 e.2)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have h1 : ∀ e : Fin d × Fin d, ‖x.ofLp e‖ ≤ max 0 (c e.1 e.2) := fun e => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hx.1 e.1 e.2).1]
      exact (hx.1 e.1 e.2).2.trans (le_max_right _ _)
    have hsum_nn : ∀ e : Fin d × Fin d, 0 ≤ max 0 (c e.1 e.2) := fun _ => le_max_left _ _
    calc ∑ e : Fin d × Fin d, ‖x.ofLp e‖ ^ 2
        ≤ ∑ e : Fin d × Fin d, (max 0 (c e.1 e.2)) ^ 2 :=
          Finset.sum_le_sum fun e _ => pow_le_pow_left₀ (norm_nonneg _) (h1 e) 2
      _ ≤ (∑ e : Fin d × Fin d, max 0 (c e.1 e.2)) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => hsum_nn e
  exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ => le_max_left _ _)

theorem flowPolytope_nonempty {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (U : unitaryGroup (Fin d) ℂ) : (flowPolytope ρ U).Nonempty := by
  obtain ⟨P, hP_bnd, hP_row, hP_col⟩ :=
    exists_bipartite_flow_of_cut_bound
      (fun i => (ρ i i).re)
      (fun j => (((U : Matrix (Fin d) (Fin d) ℂ) * ρ * (U : Matrix (Fin d) (Fin d) ℂ)ᴴ) j j).re)
      (fun i j => 3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖)
      (fun _ _ => by positivity)
      (by rw [density_sum_diag hρ, density_unitary_sum_diag hρ U])
      (density_unitarity_cut_bound hρ U)
  exact ⟨WithLp.toLp 2 (fun e : Fin d × Fin d => P e.1 e.2), hP_bnd, hP_row, hP_col⟩

/-- Minimum-`L²`-norm joint flow matrix for `(ρ, U)`. -/
@[expose] noncomputable def flowJoint {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ)
    (U : unitaryGroup (Fin d) ℂ) : FlowVec d :=
  Cslib.metricProjection (flowPolytope ρ U) 0

theorem flowJoint_mem {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (U : unitaryGroup (Fin d) ℂ) : flowJoint ρ U ∈ flowPolytope ρ U :=
  Cslib.metricProjection_mem (flowPolytope_nonempty hρ U)
    (generalFlowPolytope_isComplete _ _ _) (generalFlowPolytope_convex _ _ _) 0

theorem norm_flowJoint_le_one {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (U : unitaryGroup (Fin d) ℂ) : ‖flowJoint ρ U‖ ≤ 1 := by
  have hmem := flowJoint_mem hρ U
  have hsq : ‖flowJoint ρ U‖ ^ 2 ≤ 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, one_pow]
    have hsum1 : (∑ e : Fin d × Fin d, (flowJoint ρ U).ofLp e) = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [hmem.2.1]
      exact density_sum_diag hρ
    calc ∑ e : Fin d × Fin d, ‖(flowJoint ρ U).ofLp e‖ ^ 2
        = ∑ e : Fin d × Fin d, ((flowJoint ρ U).ofLp e) ^ 2 := by
          refine Finset.sum_congr rfl fun e _ => by rw [Real.norm_eq_abs, sq_abs]
      _ ≤ (∑ e : Fin d × Fin d, (flowJoint ρ U).ofLp e) ^ 2 :=
          Finset.sum_sq_le_sq_sum_of_nonneg fun e _ => (hmem.1 e.1 e.2).1
      _ = 1 := by rw [hsum1, one_pow]
  exact le_of_sq_le_sq hsq (by norm_num)

/-- **Aaronson's Flow hidden-variable theory `T_flow`**: transitions with joint distribution
`flowJoint ρ U = metricProjection (flowPolytope ρ U) 0` (identity on zero-probability rows). -/
@[expose] noncomputable def T_flow : HiddenVariableTheory where
  S d ρ U := Matrix.of fun i j =>
    @ite _ (IsDensityMatrix ρ ∧ 0 < (ρ i i).re)
      (@instDecidableAnd _ _ (Classical.propDecidable _) (Classical.propDecidable _))
      ((flowJoint ρ U).ofLp (i, j) / (ρ i i).re)
      (if i = j then 1 else 0)
  rowStochastic d ρ U hρ := by
    classical
    constructor
    · intro i j
      simp only [Matrix.of_apply]
      split_ifs with h
      · exact div_nonneg ((flowJoint_mem hρ U).1 i j).1 h.2.le
      · norm_num
      · norm_num
    · intro i
      simp only [Matrix.of_apply]
      by_cases hpos : 0 < (ρ i i).re
      · have hcond : IsDensityMatrix ρ ∧ 0 < (ρ i i).re := ⟨hρ, hpos⟩
        simp only [hcond.1, hcond.2, and_self, ↓reduceIte, ← Finset.sum_div,
          (flowJoint_mem hρ U).2.1 i, div_self hpos.ne']
      · have hcond : ¬ (IsDensityMatrix ρ ∧ 0 < (ρ i i).re) := fun h => hpos h.2
        simp [hcond]

theorem T_flow_jointProb_eq {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (U : unitaryGroup (Fin d) ℂ) (i j : Fin d) :
    T_flow.jointProb ρ U i j = (flowJoint ρ U).ofLp (i, j) := by
  classical
  have hmem := flowJoint_mem hρ U
  simp only [HiddenVariableTheory.jointProb_apply, T_flow, Matrix.of_apply]
  by_cases hpos : 0 < (ρ i i).re
  · have hcond : IsDensityMatrix ρ ∧ 0 < (ρ i i).re := ⟨hρ, hpos⟩
    rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), div_mul_cancel₀ _ hpos.ne']
  · have hcond : ¬ (IsDensityMatrix ρ ∧ 0 < (ρ i i).re) := fun h => hpos h.2
    have hzero : (ρ i i).re = 0 := le_antisymm (le_of_not_gt hpos) (density_diag_nonneg hρ i)
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), hzero, mul_zero]
    have hle : (flowJoint ρ U).ofLp (i, j) ≤ ∑ j' : Fin d, (flowJoint ρ U).ofLp (i, j') :=
      Finset.single_le_sum (fun j' _ => (hmem.1 i j').1) (Finset.mem_univ j)
    have hrow : (∑ j' : Fin d, (flowJoint ρ U).ofLp (i, j')) = (ρ i i).re := hmem.2.1 i
    rw [hrow, hzero] at hle
    exact (le_antisymm hle (hmem.1 i j).1).symm

theorem marginalization_T_flow : MarginalizationAxiom T_flow := by
  intro d ρ U hρ j
  have h1 : ∀ i : Fin d, T_flow.S d ρ U i j * (ρ i i).re = (flowJoint ρ U).ofLp (i, j) :=
    fun i => T_flow_jointProb_eq hρ U i j
  simp_rw [h1]
  exact (flowJoint_mem hρ U).2.2 j

theorem indifference_T_flow : IndifferenceAxiom T_flow := by
  intro d ρ U hρ B hB i j hij
  have hne : i ≠ j := by
    rintro rfl
    rcases hij with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h2 h1
    · exact h1 h2
  have hUji : (U : Matrix (Fin d) (Fin d) ℂ) j i = 0 :=
    hB j i (hij.elim (fun ⟨hi, hj⟩ => Or.inr ⟨hj, hi⟩) (fun ⟨hi, hj⟩ => Or.inl ⟨hj, hi⟩))
  have hmem := flowJoint_mem hρ U
  have hP0 : (flowJoint ρ U).ofLp (i, j) = 0 := by
    have hle : (flowJoint ρ U).ofLp (i, j) ≤ 3 * ‖(U : Matrix (Fin d) (Fin d) ℂ) j i‖ :=
      (hmem.1 i j).2
    rw [hUji, norm_zero, mul_zero] at hle
    exact le_antisymm hle (hmem.1 i j).1
  simp only [T_flow, Matrix.of_apply, hP0, zero_div, hne, ↓reduceIte, ite_self]

end Papers.arxiv_2403_02543
