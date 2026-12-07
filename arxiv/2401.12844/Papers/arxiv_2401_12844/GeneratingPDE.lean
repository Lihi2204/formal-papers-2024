module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jochem Hoogendijk, Ivan Kryven, Camillo
   Schenone, "Gelation and localization in multicomponent coagulation with multiplicative kernel
   through branching processes", arXiv:2401.12844 (v1), https://arxiv.org/abs/2401.12844.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12844.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Generating Function PDE Transform for Multicomponent Smoluchowski Coagulation

Formalization of Proposition 2.1 (`prop:reduced_equivalent`) and Theorem 2.2 (`thm:gf_transform`)
from `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2401.12844».isReducedSmoluchowskiSolution_of_isSmoluchowskiSolution`,
  `Papers.«arxiv-2401.12844».eq_reducedSmoluchowskiSol_of_isSmoluchowskiSolution`,
  `Papers.«arxiv-2401.12844».isSmoluchowskiSolution_reducedSmoluchowskiSol`: equivalence between
  the full and reduced multicomponent Smoluchowski systems prior to gelation.
* `Papers.«arxiv-2401.12844».totalMassVec_antitone_of_isGlobalSmoluchowskiSolution`,
  `Papers.«arxiv-2401.12844».reducedSmoluchowskiSol_le_of_isGlobalSmoluchowskiSolution`,
  `Papers.«arxiv-2401.12844».isGelationTime_iff_reducedSmoluchowskiSol`: monotonicity of the total
  mass vector, dominance of `reducedSmoluchowskiSol`, and equivalence of gelation times.
* `Papers.«arxiv-2401.12844».hasDerivAt_coagGF`, `Papers.«arxiv-2401.12844».hasFDerivAt_coagGF`,
  `Papers.«arxiv-2401.12844».hasDerivAt_coagGFVec`,
  `Papers.«arxiv-2401.12844».hasFDerivAt_coagGFVec`: termwise time and spatial differentiation of
  the generating function and its negative gradient.
* `Papers.«arxiv-2401.12844».solvesCoagulationPDE_coagGFVec`: forward transformation mapping
  solutions of the reduced Smoluchowski equation to solutions of the inviscid Burgers PDE.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 2 (Proposition 2.1, Theorem 2.2) and Sections 3.1–3.2
(proofs of Proposition 2.1 and Theorem 2.2).
-/

public section

noncomputable section

open Filter MeasureTheory Real
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2401_12844

/-! ### 1. Equivalence of Full and Reduced Smoluchowski Equations (Proposition 2.1) -/

section ReducedEquivalence

private lemma summable_coagKernel_mul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {u : (Fin m → ℕ) → ℝ} (hu : ∀ j : Fin m, Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * u k))
    (n : Fin m → ℕ) :
    Summable (fun k : Fin m → ℕ ↦ coagKernel A n k * u n * u k) := by
  have hterm : ∀ i j : Fin m,
      Summable (fun k : Fin m → ℕ ↦ ((n i : ℝ) * A i j * u n) * ((k j : ℝ) * u k)) :=
    fun i j ↦ (hu j).mul_left ((n i : ℝ) * A i j * u n)
  have hsum : Summable (fun k : Fin m → ℕ ↦
      ∑ i : Fin m, ∑ j : Fin m, ((n i : ℝ) * A i j * u n) * ((k j : ℝ) * u k)) :=
    summable_sum fun i _ ↦ summable_sum fun j _ ↦ hterm i j
  refine hsum.congr fun k ↦ ?_
  rw [coagKernel_apply, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma tsum_coagKernel_mul {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {u : (Fin m → ℕ) → ℝ} (hu : ∀ j : Fin m, Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * u k))
    (n : Fin m → ℕ) :
    (∑' k : Fin m → ℕ, coagKernel A n k * u n * u k) =
      dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec u) * u n := by
  have hterm : ∀ i j : Fin m,
      Summable (fun k : Fin m → ℕ ↦ ((n i : ℝ) * A i j * u n) * ((k j : ℝ) * u k)) :=
    fun i j ↦ (hu j).mul_left ((n i : ℝ) * A i j * u n)
  have heq : (fun k : Fin m → ℕ ↦ coagKernel A n k * u n * u k) =
      fun k : Fin m → ℕ ↦
        ∑ i : Fin m, ∑ j : Fin m, ((n i : ℝ) * A i j * u n) * ((k j : ℝ) * u k) := by
    ext k
    rw [coagKernel_apply, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [heq, Summable.tsum_finsetSum (fun i _ ↦ summable_sum fun j _ ↦ hterm i j)]
  have hinner : ∀ i : Fin m,
      (∑' k : Fin m → ℕ, ∑ j : Fin m, ((n i : ℝ) * A i j * u n) * ((k j : ℝ) * u k)) =
        ∑ j : Fin m, ((n i : ℝ) * A i j * u n) * totalMassVec u j := by
    intro i
    rw [Summable.tsum_finsetSum (fun j _ ↦ hterm i j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [tsum_mul_left, totalMassVec_apply]
  simp_rw [hinner]
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- A solution to the full multicomponent Smoluchowski equation whose total mass vector is
conserved on $[0, T)$ solves the reduced multicomponent Smoluchowski equation on $[0, T)$. -/
theorem isReducedSmoluchowskiSolution_of_isSmoluchowskiSolution
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {w₀ : (Fin m → ℕ) → ℝ}
    {w : ℝ → (Fin m → ℕ) → ℝ} {T : ℝ}
    (hw : IsSmoluchowskiSolution A w₀ w T)
    (hw_mom : ∀ t ∈ Set.Ico 0 T, ∀ j : Fin m,
      Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * w t k))
    (hw_mass : ∀ t ∈ Set.Ico 0 T, ∀ j : Fin m,
      totalMassVec (w t) j = totalMassVec w₀ j) :
    IsReducedSmoluchowskiSolution A w₀ w T := by
  obtain ⟨hw0, _, hw_deriv⟩ := (isSmoluchowskiSolution_iff A w₀ w T).mp hw
  refine (isReducedSmoluchowskiSolution_iff A w₀ w T).mpr ⟨hw0, fun n t ht ↦ ?_⟩
  have htsum := tsum_coagKernel_mul A (hw_mom t ht) n
  have hmass_vec : totalMassVec (w t) = totalMassVec w₀ := funext (hw_mass t ht)
  rw [hmass_vec] at htsum
  have hd := hw_deriv n t ht
  rwa [htsum] at hd

/-- Any mass-conserving solution to the full multicomponent Smoluchowski equation on $[0, T)$
coincides with `reducedSmoluchowskiSol` on $[0, T)$. -/
theorem eq_reducedSmoluchowskiSol_of_isSmoluchowskiSolution
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {w₀ : (Fin m → ℕ) → ℝ}
    {w : ℝ → (Fin m → ℕ) → ℝ} {T : ℝ}
    (hw : IsSmoluchowskiSolution A w₀ w T)
    (hw_mom : ∀ t ∈ Set.Ico 0 T, ∀ j : Fin m,
      Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * w t k))
    (hw_mass : ∀ t ∈ Set.Ico 0 T, ∀ j : Fin m,
      totalMassVec (w t) j = totalMassVec w₀ j)
    {t : ℝ} (ht : t ∈ Set.Ico 0 T) (n : Fin m → ℕ) :
    w t n = reducedSmoluchowskiSol A w₀ t n :=
  eq_reducedSmoluchowskiSol_of_Ico
    (isReducedSmoluchowskiSolution_of_isSmoluchowskiSolution hw hw_mom hw_mass) n ht

/-- If `reducedSmoluchowskiSol` has summable first moments and conserves the total mass vector
on $[0, T)$, then it solves the full multicomponent Smoluchowski equation on $[0, T)$. -/
theorem isSmoluchowskiSolution_reducedSmoluchowskiSol
    {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (w₀ : (Fin m → ℕ) → ℝ) (T : ℝ)
    (hmass : ∀ t ∈ Set.Ico 0 T, ∀ j : Fin m,
      Summable (fun k : Fin m → ℕ ↦ (k j : ℝ) * reducedSmoluchowskiSol A w₀ t k) ∧
      totalMassVec (reducedSmoluchowskiSol A w₀ t) j = totalMassVec w₀ j) :
    IsSmoluchowskiSolution A w₀ (reducedSmoluchowskiSol A w₀) T := by
  refine (isSmoluchowskiSolution_iff A w₀ (reducedSmoluchowskiSol A w₀) T).mpr
    ⟨reducedSmoluchowskiSol_zero_time A w₀, ?_, ?_⟩
  · intro n t ht
    exact summable_coagKernel_mul A (fun j ↦ (hmass t ht j).1) n
  · intro n t ht
    have htsum := tsum_coagKernel_mul A (fun j ↦ (hmass t ht j).1) n
    have hmass_vec : totalMassVec (reducedSmoluchowskiSol A w₀ t) = totalMassVec w₀ :=
      funext fun j ↦ (hmass t ht j).2
    rw [hmass_vec] at htsum
    have hd := (hasDerivAt_reducedSmoluchowskiSol A w₀ n t).hasDerivWithinAt (s := Set.Ico 0 T)
    rwa [← htsum] at hd

private def clusterCutoff (m N : ℕ) : Finset (Fin m → ℕ) :=
  (Fintype.piFinset fun _ : Fin m ↦ Finset.range (N + 1)).filter
    (fun n ↦ clusterSize n ≤ N)

private lemma mem_clusterCutoff_iff {m N : ℕ} {n : Fin m → ℕ} :
    n ∈ clusterCutoff m N ↔ clusterSize n ≤ N := by
  refine ⟨fun hn ↦ (Finset.mem_filter.mp hn).2, fun hn ↦ Finset.mem_filter.mpr ⟨?_, hn⟩⟩
  refine Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le ?_)
  rw [clusterSize_apply] at hn
  exact (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans hn

private lemma tendsto_sum_clusterCutoff {m : ℕ} {f : (Fin m → ℕ) → ℝ} (hf : Summable f) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ clusterCutoff m N, f n) atTop (𝓝 (∑' n : Fin m → ℕ, f n)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (Metric.tendsto_nhds.mp hf.hasSum ε hε)
  refine ⟨S.sup clusterSize, fun N hN ↦ hS _ fun n hn ↦ ?_⟩
  exact mem_clusterCutoff_iff.mpr ((Finset.le_sup hn).trans hN)

private lemma cutoff_gain_sum_eq {m N : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    (hA_symm : A.IsSymm) (u : (Fin m → ℕ) → ℝ) (i : Fin m) :
    (1 / 2 : ℝ) * (∑ n ∈ clusterCutoff m N, (n i : ℝ) *
      ∑ k ∈ clusterBox n, coagKernel A k (n - k) * u k * u (n - k)) =
      ∑ k ∈ clusterCutoff m N,
        ∑ l ∈ (clusterCutoff m N).filter (fun l ↦ clusterSize k + clusterSize l ≤ N),
          (k i : ℝ) * coagKernel A k l * u k * u l := by
  let P : Finset ((Fin m → ℕ) × (Fin m → ℕ)) :=
    (clusterCutoff m N ×ˢ clusterCutoff m N).filter
      (fun p ↦ clusterSize p.1 + clusterSize p.2 ≤ N)
  have hP_mem : ∀ k l : Fin m → ℕ,
      (k, l) ∈ P ↔ clusterSize k + clusterSize l ≤ N := by
    intro k l
    simp only [P, Finset.mem_filter, Finset.mem_product, mem_clusterCutoff_iff]
    omega
  have hsplit : (∑ n ∈ clusterCutoff m N, (n i : ℝ) *
      ∑ k ∈ clusterBox n, coagKernel A k (n - k) * u k * u (n - k)) =
      ∑ p ∈ P, ((p.1 i : ℝ) + (p.2 i : ℝ)) * coagKernel A p.1 p.2 * u p.1 * u p.2 := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_sigma' (clusterCutoff m N) clusterBox
      (fun n k ↦ (n i : ℝ) * (coagKernel A k (n - k) * u k * u (n - k)))]
    refine Finset.sum_bij'
      (fun x _ ↦ (x.2, x.1 - x.2))
      (fun p _ ↦ ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_sigma, mem_clusterCutoff_iff] at hx
      rw [hP_mem, ← clusterSize_add, add_sub_of_mem_clusterBox hx.2]
      exact hx.1
    · intro p hp
      rw [hP_mem] at hp
      rw [Finset.mem_sigma, mem_clusterCutoff_iff, clusterSize_add]
      exact ⟨hp, mem_clusterBox_iff.mpr fun j ↦ Nat.le_add_right (p.1 j) (p.2 j)⟩
    · intro x hx
      rw [Finset.mem_sigma] at hx
      exact Sigma.ext (add_sub_of_mem_clusterBox hx.2) HEq.rfl
    · intro p _
      ext <;> simp
    · intro x hx
      rw [Finset.mem_sigma] at hx
      have hadd := add_sub_of_mem_clusterBox hx.2
      have hi : (x.1 i : ℝ) = (x.2 i : ℝ) + ((x.1 - x.2) i : ℝ) := by
        have := congr_fun hadd i
        simp only [Pi.add_apply] at this
        exact_mod_cast this.symm
      rw [hi]
      ring
  have hsymm : (∑ p ∈ P, (p.2 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2) =
      ∑ p ∈ P, (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 := by
    refine Finset.sum_bij' (fun p _ ↦ (p.2, p.1)) (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by rw [hP_mem] at hp ⊢; omega)
      (fun p hp ↦ by rw [hP_mem] at hp ⊢; omega)
      (fun p _ ↦ by ext <;> rfl) (fun p _ ↦ by ext <;> rfl) ?_
    intro p _
    rw [coagKernel_symm hA_symm p.1 p.2]
    ring
  have hcomb : (1 / 2 : ℝ) * (∑ p ∈ P,
      ((p.1 i : ℝ) + (p.2 i : ℝ)) * coagKernel A p.1 p.2 * u p.1 * u p.2) =
      ∑ p ∈ P, (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 := by
    have hadd : (∑ p ∈ P,
        ((p.1 i : ℝ) + (p.2 i : ℝ)) * coagKernel A p.1 p.2 * u p.1 * u p.2) =
        (∑ p ∈ P, (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2) +
        (∑ p ∈ P, (p.2 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      ring
    rw [hadd, hsymm]
    ring
  rw [hsplit, hcomb]
  simp only [P]
  rw [Finset.sum_filter, Finset.sum_product]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_filter]

/-- Componentwise total mass is antitone in time for any nonnegative global solution of the full
multicomponent Smoluchowski equation with symmetric, entrywise nonnegative matrix $A$. -/
theorem totalMassVec_antitone_of_isGlobalSmoluchowskiSolution
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {w₀ : (Fin m → ℕ) → ℝ}
    {w : ℝ → (Fin m → ℕ) → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j)
    (hw : IsGlobalSmoluchowskiSolution A w₀ w)
    (hw_nn : ∀ t ≥ 0, ∀ n, 0 ≤ w t n)
    (hw_mom : ∀ t ≥ 0, ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦ (n i : ℝ) * w t n))
    {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₁₂ : t₁ ≤ t₂) (i : Fin m) :
    totalMassVec (w t₂) i ≤ totalMassVec (w t₁) i := by
  obtain ⟨_, hw_sum, hw_deriv⟩ := (isGlobalSmoluchowskiSolution_def A w₀ w).mp hw
  have ht₂ : 0 ≤ t₂ := ht₁.trans ht₁₂
  let M : ℕ → ℝ → ℝ := fun N t ↦ ∑ n ∈ clusterCutoff m N, (n i : ℝ) * w t n
  have hM_anti : ∀ N : ℕ, M N t₂ ≤ M N t₁ := by
    intro N
    let M' : ℝ → ℝ := fun t ↦ ∑ n ∈ clusterCutoff m N, (n i : ℝ) *
      ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * w t k * w t (n - k)) -
        ∑' k : Fin m → ℕ, coagKernel A n k * w t n * w t k)
    have hderiv : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt (M N) (M' t) (Set.Ici 0) t := by
      intro t ht
      simpa only [M, M'] using
        HasDerivWithinAt.fun_sum fun n _ ↦ (hw_deriv n t ht).const_mul (n i : ℝ)
    have hnonpos : ∀ t ∈ Set.Ici (0 : ℝ), M' t ≤ 0 := by
      intro t ht
      have hsplit : M' t =
          ((1 / 2 : ℝ) * ∑ n ∈ clusterCutoff m N, (n i : ℝ) *
            ∑ k ∈ clusterBox n, coagKernel A k (n - k) * w t k * w t (n - k)) -
          ∑ n ∈ clusterCutoff m N,
            ∑' k : Fin m → ℕ, (n i : ℝ) * coagKernel A n k * w t n * w t k := by
        simp only [M', mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          ring_nf
        · refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [← tsum_mul_left]
          refine tsum_congr fun k ↦ ?_
          ring
      rw [hsplit, cutoff_gain_sum_eq hA_symm (w t) i, sub_nonpos]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hsum_k : Summable (fun l : Fin m → ℕ ↦ (k i : ℝ) * coagKernel A k l * w t k * w t l) :=
        ((hw_sum k t ht).mul_left (k i : ℝ)).congr fun l ↦ by ring
      have hnn_k : ∀ l : Fin m → ℕ, 0 ≤ (k i : ℝ) * coagKernel A k l * w t k * w t l := fun l ↦
        mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (coagKernel_nonneg hA_nn k l)) (hw_nn t ht k)) (hw_nn t ht l)
      exact hsum_k.sum_le_tsum _ fun l _ ↦ hnn_k l
    have hcont : ContinuousOn (M N) (Set.Ici 0) :=
      fun t ht ↦ (hderiv t ht).continuousWithinAt
    have hderiv_open : ∀ t ∈ interior (Set.Ici (0 : ℝ)), deriv (M N) t ≤ 0 := by
      intro t ht
      rw [interior_Ici] at ht
      have hd : HasDerivAt (M N) (M' t) t :=
        (hderiv t ht.le).hasDerivAt (Ici_mem_nhds ht)
      rw [hd.deriv]
      exact hnonpos t ht.le
    exact antitoneOn_of_deriv_nonpos (convex_Ici 0) hcont
      (fun t ht ↦ (hderiv t (interior_subset ht)).differentiableWithinAt.mono interior_subset)
      hderiv_open ht₁ ht₂ ht₁₂
  have hle_mass : ∀ N : ℕ, M N t₁ ≤ totalMassVec (w t₁) i := by
    intro N
    rw [totalMassVec_apply]
    exact (hw_mom t₁ ht₁ i).sum_le_tsum (clusterCutoff m N) fun n _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hw_nn t₁ ht₁ n)
  rw [totalMassVec_apply]
  exact le_of_tendsto (tendsto_sum_clusterCutoff (hw_mom t₂ ht₂ i))
    (Eventually.of_forall fun N ↦ (hM_anti N).trans (hle_mass N))

/-- Every nonnegative global solution of the full multicomponent Smoluchowski equation dominates
`reducedSmoluchowskiSol` pointwise for all $t \ge 0$. -/
theorem reducedSmoluchowskiSol_le_of_isGlobalSmoluchowskiSolution
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {w₀ : (Fin m → ℕ) → ℝ}
    {w : ℝ → (Fin m → ℕ) → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j)
    (hw : IsGlobalSmoluchowskiSolution A w₀ w)
    (hw_nn : ∀ t ≥ 0, ∀ n, 0 ≤ w t n)
    (hw_mom : ∀ t ≥ 0, ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦ (n i : ℝ) * w t n))
    {t : ℝ} (ht : 0 ≤ t) (n : Fin m → ℕ) :
    reducedSmoluchowskiSol A w₀ t n ≤ w t n := by
  obtain ⟨hw0, _, hw_deriv⟩ := (isGlobalSmoluchowskiSolution_def A w₀ w).mp hw
  have hw₀_nn : ∀ k : Fin m → ℕ, 0 ≤ w₀ k := fun k ↦ by
    rw [← hw0 k]
    exact hw_nn 0 le_rfl k
  suffices h : ∀ (N : ℕ) (k : Fin m → ℕ), clusterSize k ≤ N →
      ∀ s : ℝ, 0 ≤ s → reducedSmoluchowskiSol A w₀ s k ≤ w s k from
    h (clusterSize n) n le_rfl t ht
  intro N
  induction N with
  | zero =>
    intro k hk s hs
    obtain rfl : k = 0 := clusterSize_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hk)
    have hderiv0 : ∀ τ ∈ Set.Ici (0 : ℝ),
        HasDerivWithinAt (fun r ↦ w r 0) 0 (Set.Ici 0) τ := by
      intro τ hτ
      have hd := hw_deriv 0 τ hτ
      have hgain : (∑ r ∈ clusterBox (0 : Fin m → ℕ),
          coagKernel A r (0 - r) * w τ r * w τ (0 - r)) = 0 := by
        refine Finset.sum_eq_zero fun r hr ↦ ?_
        obtain rfl : r = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (mem_clusterBox_iff.mp hr j)
        simp
      have hloss : (∑' r : Fin m → ℕ, coagKernel A 0 r * w τ 0 * w τ r) = 0 := by simp
      rwa [hgain, hloss, mul_zero, sub_zero] at hd
    have hconst : w s 0 = w 0 0 :=
      (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
        (fun τ hτ ↦ (hderiv0 τ hτ).differentiableWithinAt)
        (fun τ hτ ↦ by
          rw [(hderiv0 τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 τ hτ)]
          ext
          simp)
        hs le_rfl
    rw [reducedSmoluchowskiSol_zero_cluster, hconst, hw0 0]
  | succ N ih =>
    intro k hk s hs
    by_cases hk0 : k = 0
    · subst hk0
      have hderiv0 : ∀ τ ∈ Set.Ici (0 : ℝ),
          HasDerivWithinAt (fun r ↦ w r 0) 0 (Set.Ici 0) τ := by
        intro τ hτ
        have hd := hw_deriv 0 τ hτ
        have hgain : (∑ r ∈ clusterBox (0 : Fin m → ℕ),
            coagKernel A r (0 - r) * w τ r * w τ (0 - r)) = 0 := by
          refine Finset.sum_eq_zero fun r hr ↦ ?_
          obtain rfl : r = 0 := funext fun j ↦ Nat.eq_zero_of_le_zero (mem_clusterBox_iff.mp hr j)
          simp
        have hloss : (∑' r : Fin m → ℕ, coagKernel A 0 r * w τ 0 * w τ r) = 0 := by simp
        rwa [hgain, hloss, mul_zero, sub_zero] at hd
      have hconst : w s 0 = w 0 0 :=
        (convex_Ici (0 : ℝ)).is_const_of_fderivWithin_eq_zero
          (fun τ hτ ↦ (hderiv0 τ hτ).differentiableWithinAt)
          (fun τ hτ ↦ by
            rw [(hderiv0 τ hτ).hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici 0 τ hτ)]
            ext
            simp)
          hs le_rfl
      rw [reducedSmoluchowskiSol_zero_cluster, hconst, hw0 0]
    · set c : ℝ := dotProduct (fun i ↦ (k i : ℝ)) (A *ᵥ totalMassVec w₀)
      set v : ℝ → (Fin m → ℕ) → ℝ := reducedSmoluchowskiSol A w₀
      let φ : ℝ → ℝ := fun τ ↦ Real.exp (c * τ) * (w τ k - v τ k)
      let φ' : ℝ → ℝ := fun τ ↦ Real.exp (c * τ) *
        (((1 / 2 : ℝ) * ∑ r ∈ clusterBox k,
            coagKernel A r (k - r) * (w τ r * w τ (k - r) - v τ r * v τ (k - r))) +
          (c - dotProduct (fun i ↦ (k i : ℝ)) (A *ᵥ totalMassVec (w τ))) * w τ k)
      have hderiv : ∀ τ ∈ Set.Ici (0 : ℝ), HasDerivWithinAt φ (φ' τ) (Set.Ici 0) τ := by
        intro τ hτ
        have hexp : HasDerivWithinAt (fun r : ℝ ↦ Real.exp (c * r))
            (Real.exp (c * τ) * c) (Set.Ici 0) τ := by
          simpa using ((hasDerivAt_id τ).const_mul c).exp.hasDerivWithinAt
        have hloss : (∑' r : Fin m → ℕ, coagKernel A k r * w τ k * w τ r) =
            dotProduct (fun i ↦ (k i : ℝ)) (A *ᵥ totalMassVec (w τ)) * w τ k :=
          tsum_coagKernel_mul A (hw_mom τ hτ) k
        have hdw := hw_deriv k τ hτ
        rw [hloss] at hdw
        have hdv := (hasDerivAt_reducedSmoluchowskiSol A w₀ k τ).hasDerivWithinAt (s := Set.Ici 0)
        have hmul := hexp.mul (hdw.sub hdv)
        have hsum_sub :
            (∑ r ∈ clusterBox k,
              coagKernel A r (k - r) * (w τ r * w τ (k - r) - v τ r * v τ (k - r))) =
            (∑ r ∈ clusterBox k, coagKernel A r (k - r) * w τ r * w τ (k - r)) -
            (∑ r ∈ clusterBox k, coagKernel A r (k - r) * v τ r * v τ (k - r)) := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          ring
        have harith :
            Real.exp (c * τ) * c * (w τ k - v τ k) +
              Real.exp (c * τ) *
                (((1 / 2 : ℝ) * ∑ r ∈ clusterBox k,
                    coagKernel A r (k - r) * w τ r * w τ (k - r) -
                  dotProduct (fun i ↦ (k i : ℝ)) (A *ᵥ totalMassVec (w τ)) * w τ k) -
                ((1 / 2 : ℝ) * ∑ r ∈ clusterBox k,
                    coagKernel A r (k - r) * v τ r * v τ (k - r) -
                  c * v τ k)) = φ' τ := by
          dsimp only [φ']
          rw [hsum_sub]
          ring
        change HasDerivWithinAt (fun r ↦ Real.exp (c * r) * (w r k - v r k)) (φ' τ) (Set.Ici 0) τ
        rw [← harith]
        exact hmul
      have hnonneg : ∀ τ ∈ Set.Ici (0 : ℝ), 0 ≤ φ' τ := by
        intro τ hτ
        refine mul_nonneg (Real.exp_pos _).le (add_nonneg (mul_nonneg (by positivity)
          (Finset.sum_nonneg fun r hr ↦ ?_)) (mul_nonneg ?_ (hw_nn τ hτ k)))
        · by_cases hrk : r = 0 ∨ r = k
          · rcases hrk with rfl | rfl
            · simp
            · simp [coagKernel_apply]
          · push Not at hrk
            have hr_le : clusterSize r ≤ N :=
              Nat.lt_succ_iff.mp ((clusterSize_lt_of_mem_clusterBox hr hrk.2).trans_le hk)
            have hsub_le : clusterSize (k - r) ≤ N :=
              Nat.lt_succ_iff.mp ((clusterSize_sub_lt_of_mem_clusterBox hr hrk.1).trans_le hk)
            have h1 : v τ r ≤ w τ r := ih r hr_le τ hτ
            have h2 : v τ (k - r) ≤ w τ (k - r) := ih (k - r) hsub_le τ hτ
            have hv2 : 0 ≤ v τ (k - r) := reducedSmoluchowskiSol_nonneg hA_nn hw₀_nn hτ (k - r)
            exact mul_nonneg (coagKernel_nonneg hA_nn r (k - r))
              (sub_nonneg.mpr (mul_le_mul h1 h2 hv2 (hw_nn τ hτ r)))
        · have hsub_eq : c - dotProduct (fun i ↦ (k i : ℝ)) (A *ᵥ totalMassVec (w τ)) =
              ∑ i : Fin m, ∑ j : Fin m,
                (k i : ℝ) * A i j * (totalMassVec (w 0) j - totalMassVec (w τ) j) := by
            have hw0_eq : totalMassVec (w 0) = totalMassVec w₀ := by
              ext j
              simp [totalMassVec_apply, hw0]
            simp only [c, ← hw0_eq, dotProduct, Matrix.mulVec, Finset.mul_sum,
              ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            ring
          rw [hsub_eq]
          refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
          refine mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hA_nn i j)) (sub_nonneg.mpr ?_)
          exact totalMassVec_antitone_of_isGlobalSmoluchowskiSolution
            hA_symm hA_nn hw hw_nn hw_mom le_rfl hτ j
      have hcont : ContinuousOn φ (Set.Ici 0) :=
        fun τ hτ ↦ (hderiv τ hτ).continuousWithinAt
      have hderiv_open : ∀ τ ∈ interior (Set.Ici (0 : ℝ)), 0 ≤ deriv φ τ := by
        intro τ hτ
        rw [interior_Ici] at hτ
        have hd : HasDerivAt φ (φ' τ) τ := (hderiv τ hτ.le).hasDerivAt (Ici_mem_nhds hτ)
        rw [hd.deriv]
        exact hnonneg τ hτ.le
      have hmono : MonotoneOn φ (Set.Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0) hcont
          (fun τ hτ ↦ (hderiv τ (interior_subset hτ)).differentiableWithinAt.mono interior_subset)
          hderiv_open
      have hφ0 : φ 0 = 0 := by
        simp [φ, v, hw0 k]
      have hφs : 0 ≤ φ s := hφ0 ▸ hmono le_rfl hs hs
      rcases mul_nonneg_iff.mp hφs with ⟨_, hdiff⟩ | ⟨hexp_nonpos, _⟩
      · exact sub_nonneg.mp hdiff
      · exact absurd hexp_nonpos (Real.exp_pos _).not_ge

/-- A nonnegative global solution of the full multicomponent Smoluchowski equation undergoes
gelation at $T_c$ if and only if `reducedSmoluchowskiSol` undergoes gelation at $T_c$. -/
theorem isGelationTime_iff_reducedSmoluchowskiSol
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {w₀ : (Fin m → ℕ) → ℝ}
    {w : ℝ → (Fin m → ℕ) → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j)
    (hw : IsGlobalSmoluchowskiSolution A w₀ w)
    (hw_nn : ∀ t ≥ 0, ∀ n, 0 ≤ w t n)
    (hw_mom : ∀ t ≥ 0, ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦ (n i : ℝ) * w t n))
    (T_c : ℝ) :
    IsGelationTime w T_c ↔ IsGelationTime (reducedSmoluchowskiSol A w₀) T_c := by
  obtain ⟨hw0, _, _⟩ := (isGlobalSmoluchowskiSolution_def A w₀ w).mp hw
  set v : ℝ → (Fin m → ℕ) → ℝ := reducedSmoluchowskiSol A w₀
  have hw₀_nn : ∀ n : Fin m → ℕ, 0 ≤ w₀ n := fun n ↦ by
    rw [← hw0 n]
    exact hw_nn 0 le_rfl n
  have hmass0 : ∀ i : Fin m, totalMassVec (v 0) i = totalMassVec (w 0) i := by
    intro i
    simp [totalMassVec_apply, v, hw0]
  have hv_le_mass :
      ∀ {t : ℝ}, 0 ≤ t → ∀ i : Fin m, totalMassVec (v t) i ≤ totalMassVec (w t) i := by
    intro t ht i
    have hle : ∀ n : Fin m → ℕ, (n i : ℝ) * v t n ≤ (n i : ℝ) * w t n := fun n ↦
      mul_le_mul_of_nonneg_left
        (reducedSmoluchowskiSol_le_of_isGlobalSmoluchowskiSolution
          hA_symm hA_nn hw hw_nn hw_mom ht n)
        (Nat.cast_nonneg _)
    have hnn : ∀ n : Fin m → ℕ, 0 ≤ (n i : ℝ) * v t n := fun n ↦
      mul_nonneg (Nat.cast_nonneg _) (reducedSmoluchowskiSol_nonneg hA_nn hw₀_nn ht n)
    have hsum_v : Summable (fun n : Fin m → ℕ ↦ (n i : ℝ) * v t n) :=
      (hw_mom t ht i).of_nonneg_of_le hnn hle
    rw [totalMassVec_apply, totalMassVec_apply]
    exact hsum_v.tsum_le_tsum hle (hw_mom t ht i)
  rw [isGelationTime_iff, isGelationTime_iff]
  constructor
  · rintro ⟨hTc, _, hpre, hpost⟩
    refine ⟨hTc, fun t ht i ↦ ?_, ?_, ?_⟩
    · have hle : ∀ n : Fin m → ℕ, (n i : ℝ) * v t n ≤ (n i : ℝ) * w t n := fun n ↦
        mul_le_mul_of_nonneg_left
          (reducedSmoluchowskiSol_le_of_isGlobalSmoluchowskiSolution
            hA_symm hA_nn hw hw_nn hw_mom ht n)
          (Nat.cast_nonneg _)
      have hnn : ∀ n : Fin m → ℕ, 0 ≤ (n i : ℝ) * v t n := fun n ↦
        mul_nonneg (Nat.cast_nonneg _) (reducedSmoluchowskiSol_nonneg hA_nn hw₀_nn ht n)
      exact (hw_mom t ht i).of_nonneg_of_le hnn hle
    · intro t ht i
      have heq := eq_reducedSmoluchowskiSol_of_isSmoluchowskiSolution
        (hw.to_isSmoluchowskiSolution T_c)
        (fun s hs j ↦ hw_mom s hs.1 j)
        (fun s hs j ↦ by rw [hpre s hs j, funext hw0])
        ht
      have hvw : v t = w t := funext fun n ↦ (heq n).symm
      rw [hvw, hpre t ht i, hmass0 i]
    · intro t ht
      obtain ⟨i, hi⟩ := hpost t ht
      refine ⟨i, ?_⟩
      calc
        totalMassVec (v t) i ≤ totalMassVec (w t) i := hv_le_mass (hTc.le.trans ht.le) i
        _ < totalMassVec (w 0) i := hi
        _ = totalMassVec (v 0) i := (hmass0 i).symm
  · rintro ⟨hTc, _, hpre, hpost⟩
    refine ⟨hTc, hw_mom, ?_, ?_⟩
    · intro t ht i
      refine le_antisymm ?_ ?_
      · exact totalMassVec_antitone_of_isGlobalSmoluchowskiSolution
          hA_symm hA_nn hw hw_nn hw_mom le_rfl ht.1 i
      · calc
          totalMassVec (w 0) i = totalMassVec (v 0) i := (hmass0 i).symm
          _ = totalMassVec (v t) i := (hpre t ht i).symm
          _ ≤ totalMassVec (w t) i := hv_le_mass ht.1 i
    · intro t₀ ht₀
      by_contra! hnot
      have hcons : ∀ t ∈ Set.Ico 0 t₀, ∀ i : Fin m, totalMassVec (w t) i = totalMassVec w₀ i := by
        intro t ht i
        have hw0_eq : totalMassVec (w 0) i = totalMassVec w₀ i := by rw [funext hw0]
        rw [← hw0_eq]
        refine le_antisymm ?_ ?_
        · exact totalMassVec_antitone_of_isGlobalSmoluchowskiSolution
            hA_symm hA_nn hw hw_nn hw_mom le_rfl ht.1 i
        · exact (hnot i).trans (totalMassVec_antitone_of_isGlobalSmoluchowskiSolution
            hA_symm hA_nn hw hw_nn hw_mom ht.1 ht.2.le i)
      set t₁ : ℝ := (T_c + t₀) / 2
      have ht₁_mem : t₁ ∈ Set.Ico 0 t₀ := by
        dsimp only [t₁]
        exact ⟨by linarith [hTc.le], by linarith⟩
      have ht₁_gt : T_c < t₁ := by
        dsimp only [t₁]
        linarith
      have heq := eq_reducedSmoluchowskiSol_of_isSmoluchowskiSolution
        (hw.to_isSmoluchowskiSolution t₀)
        (fun s hs j ↦ hw_mom s hs.1 j)
        hcons ht₁_mem
      obtain ⟨i, hi⟩ := hpost t₁ ht₁_gt
      have hvw₁ : v t₁ = w t₁ := funext fun n ↦ (heq n).symm
      rw [hvw₁, hcons t₁ ht₁_mem i, hmass0 i, show totalMassVec (w 0) i = totalMassVec w₀ i by
        rw [funext hw0]] at hi
      exact hi.false

end ReducedEquivalence

/-! ### 2. Generating Function PDE Transform (Theorem 2.2) -/

section GeneratingFunctionPDE

private def coordLin {m : ℕ} (n : Fin m → ℕ) : (Fin m → ℝ) →L[ℝ] ℝ :=
  ∑ j : Fin m, (n j : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j

private lemma coordLin_apply {m : ℕ} (n : Fin m → ℕ) (x : Fin m → ℝ) :
    coordLin n x = dotProduct x fun j ↦ (n j : ℝ) := by
  simp only [coordLin, FunLike.coe_sum, FunLike.coe_smul,
    Finset.sum_apply, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma opNorm_coordLin_le {m : ℕ} (n : Fin m → ℕ) :
    ‖coordLin n‖ ≤ (clusterSize n : ℝ) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Nat.cast_nonneg _) fun x ↦ ?_
  rw [coordLin_apply, dotProduct, clusterSize_apply, Nat.cast_sum, Finset.sum_mul]
  calc
    |∑ j : Fin m, x j * (n j : ℝ)|
      ≤ ∑ j : Fin m, |x j * (n j : ℝ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j : Fin m, (n j : ℝ) * ‖x‖ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [abs_mul, Nat.abs_cast, mul_comm]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) (Nat.cast_nonneg _)

private lemma hasFDerivAt_exp_neg_dotProduct {m : ℕ} (n : Fin m → ℕ) (x : Fin m → ℝ) :
    HasFDerivAt (fun y : Fin m → ℝ ↦ Real.exp (-dotProduct y fun j ↦ (n j : ℝ)))
      (Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) • (-coordLin n)) x := by
  have hlin : HasFDerivAt (fun y : Fin m → ℝ ↦ -dotProduct y fun j ↦ (n j : ℝ))
      (-coordLin n) x := by
    have hfun : (fun y : Fin m → ℝ ↦ -dotProduct y fun j ↦ (n j : ℝ)) = ⇑(-coordLin n) := by
      ext y
      simp [coordLin_apply]
    rw [hfun]
    exact (-coordLin n).hasFDerivAt
  exact hlin.exp

/-- Termwise time differentiation of the generating function $U(t, \mathbf{x})$ under a local
uniform Weierstrass M-test majorant. -/
theorem hasDerivAt_coagGF
    {m : ℕ} {w w' : ℝ → (Fin m → ℕ) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {t : ℝ} (ht : t ∈ I) (x : Fin m → ℝ)
    (hw_deriv : ∀ n, ∀ s ∈ I, HasDerivAt (fun τ ↦ w τ n) (w' s n) s)
    {M : (Fin m → ℕ) → ℝ} (hM : Summable M)
    (hbound : ∀ n, ∀ s ∈ I,
      |w' s n| * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) ≤ M n)
    (hsum : Summable (fun n ↦ w t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)))) :
    HasDerivAt (fun s ↦ coagGF w s x)
      (∑' n : Fin m → ℕ, w' t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ))) t := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI t ht
  have hd : HasDerivAt
      (fun s ↦ ∑' n : Fin m → ℕ, w s n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)))
      (∑' n : Fin m → ℕ, w' t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ))) t := by
    refine hasDerivAt_tsum_of_isPreconnected (g' := fun n s ↦
        w' s n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ))) hM Metric.isOpen_ball
      (convex_ball t r).isPreconnected ?_ ?_ (Metric.mem_ball_self hr) hsum
      (Metric.mem_ball_self hr)
    · intro n s hs
      exact (hw_deriv n s (hball hs)).mul_const _
    · intro n s hs
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact hbound n s (hball hs)
  simpa only [coagGF_apply] using hd

/-- Termwise spatial Fréchet differentiation of the generating function $U(t, \mathbf{x})$ under a
local uniform Weierstrass M-test majorant, yielding $\nabla_{\mathbf{x}} U(t, \mathbf{x}) =
-\mathbf{u}(t, \mathbf{x})$. -/
theorem hasFDerivAt_coagGF
    {m : ℕ} {w : ℝ → (Fin m → ℕ) → ℝ} (t : ℝ) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {x : Fin m → ℝ} (hx : x ∈ U)
    {M : (Fin m → ℕ) → ℝ} (hM : Summable M)
    (hbound : ∀ n, ∀ y ∈ U,
      (clusterSize n : ℝ) * |w t n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n)
    (hsum : Summable (fun n ↦ w t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)))) :
    HasFDerivAt (fun y ↦ coagGF w t y)
      (∑ j : Fin m, (-coagGFVec w t x j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let f' : (Fin m → ℕ) → (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ := fun n y ↦
    w t n • (Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) • (-coordLin n))
  have hf : HasFDerivAt
      (fun y ↦ ∑' n : Fin m → ℕ, w t n * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)))
      (∑' n : Fin m → ℕ, f' n x) x := by
    refine hasFDerivAt_tsum_of_isPreconnected hM Metric.isOpen_ball
      (convex_ball x r).isPreconnected ?_ ?_ (Metric.mem_ball_self hr) hsum
      (Metric.mem_ball_self hr)
    · intro n y _
      exact (hasFDerivAt_exp_neg_dotProduct n y).const_smul (w t n)
    · intro n y hy
      dsimp only [f']
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        |w t n| * (Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) * ‖coordLin n‖)
          ≤ |w t n| * (Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) * (clusterSize n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (opNorm_coordLin_le n) (Real.exp_pos _).le)
              (abs_nonneg _)
        _ = (clusterSize n : ℝ) * |w t n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) := by ring
        _ ≤ M n := hbound n y (hball hy)
  have hsum_j : ∀ j : Fin m,
      Summable (fun n : Fin m → ℕ ↦
        (n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))) := by
    intro j
    refine hM.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
    have hj_le : (n j : ℝ) ≤ (clusterSize n : ℝ) := by
      rw [clusterSize_apply, Nat.cast_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
    calc
      (n j : ℝ) * |w t n| * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))
        ≤ (clusterSize n : ℝ) * |w t n| * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hj_le (abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ M n := hbound n x hx
  have hterm_eq : ∀ n : Fin m → ℕ, f' n x =
      ∑ j : Fin m, (-((n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j := by
    intro n
    simp only [f', coordLin, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  have hclm_sum : ∀ j : Fin m,
      Summable (fun n : Fin m → ℕ ↦
        (-((n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)) :=
    fun j ↦ (hsum_j j).neg.smul_const _
  have htsum_eq : (∑' n : Fin m → ℕ, f' n x) =
      ∑ j : Fin m, (-coagGFVec w t x j) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j := by
    simp_rw [hterm_eq]
    rw [Summable.tsum_finsetSum (fun j _ ↦ hclm_sum j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hsum_j j).neg.tsum_smul_const, tsum_neg, coagGFVec_apply]
  rw [htsum_eq] at hf
  simpa only [coagGF_apply] using hf

/-- Termwise time differentiation of the negative gradient $\mathbf{u}(t, \mathbf{x})$ under a
local uniform Weierstrass M-test majorant. -/
theorem hasDerivAt_coagGFVec
    {m : ℕ} {w w' : ℝ → (Fin m → ℕ) → ℝ} {I : Set ℝ} (hI : IsOpen I)
    {t : ℝ} (ht : t ∈ I) (x : Fin m → ℝ) (i : Fin m)
    (hw_deriv : ∀ n, ∀ s ∈ I, HasDerivAt (fun τ ↦ w τ n) (w' s n) s)
    {M : (Fin m → ℕ) → ℝ} (hM : Summable M)
    (hbound : ∀ n, ∀ s ∈ I,
      (n i : ℝ) * |w' s n| * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) ≤ M n)
    (hsum : Summable (fun n ↦
      (n i : ℝ) * w t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)))) :
    HasDerivAt (fun s ↦ coagGFVec w s x i)
      (∑' n : Fin m → ℕ,
        (n i : ℝ) * w' t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ))) t := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hI t ht
  have hd : HasDerivAt
      (fun s ↦ ∑' n : Fin m → ℕ,
        (n i : ℝ) * w s n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)))
      (∑' n : Fin m → ℕ,
        (n i : ℝ) * w' t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ))) t := by
    refine hasDerivAt_tsum_of_isPreconnected (g' := fun n s ↦
        (n i : ℝ) * w' s n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ))) hM Metric.isOpen_ball
      (convex_ball t r).isPreconnected ?_ ?_ (Metric.mem_ball_self hr) hsum
      (Metric.mem_ball_self hr)
    · intro n s hs
      exact ((hw_deriv n s (hball hs)).const_mul (n i : ℝ)).mul_const
        (Real.exp (-dotProduct x fun j ↦ (n j : ℝ)))
    · intro n s hs
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
      exact hbound n s (hball hs)
  simpa only [coagGFVec_apply] using hd

/-- Termwise spatial Fréchet differentiation of the negative gradient $\mathbf{u}(t, \mathbf{x})$
under a local uniform Weierstrass M-test majorant. -/
theorem hasFDerivAt_coagGFVec
    {m : ℕ} {w : ℝ → (Fin m → ℕ) → ℝ} (t : ℝ) {U : Set (Fin m → ℝ)} (hU : IsOpen U)
    {x : Fin m → ℝ} (hx : x ∈ U) (i : Fin m)
    {M : (Fin m → ℕ) → ℝ} (hM : Summable M)
    (hbound : ∀ n, ∀ y ∈ U,
      (clusterSize n : ℝ) * (n i : ℝ) * |w t n| *
        Real.exp (-dotProduct y fun k ↦ (n k : ℝ)) ≤ M n)
    (hsum : Summable (fun n ↦
      (n i : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) :
    HasFDerivAt (fun y ↦ coagGFVec w t y i)
      (∑ j : Fin m,
        (-(∑' n : Fin m → ℕ,
          (n i : ℝ) * (n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) x := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU x hx
  let f' : (Fin m → ℕ) → (Fin m → ℝ) → (Fin m → ℝ) →L[ℝ] ℝ := fun n y ↦
    ((n i : ℝ) * w t n) • (Real.exp (-dotProduct y fun k ↦ (n k : ℝ)) • (-coordLin n))
  have hf : HasFDerivAt
      (fun y ↦ ∑' n : Fin m → ℕ,
        (n i : ℝ) * w t n * Real.exp (-dotProduct y fun k ↦ (n k : ℝ)))
      (∑' n : Fin m → ℕ, f' n x) x := by
    refine hasFDerivAt_tsum_of_isPreconnected hM Metric.isOpen_ball
      (convex_ball x r).isPreconnected ?_ ?_ (Metric.mem_ball_self hr) hsum
      (Metric.mem_ball_self hr)
    · intro n y _
      have h1 := (hasFDerivAt_exp_neg_dotProduct n y).const_smul ((n i : ℝ) * w t n)
      convert h1 using 1
    · intro n y hy
      dsimp only [f']
      rw [norm_smul, norm_smul, norm_neg, Real.norm_eq_abs, abs_mul, Nat.abs_cast,
        Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        (n i : ℝ) * |w t n| * (Real.exp (-dotProduct y fun k ↦ (n k : ℝ)) * ‖coordLin n‖)
          ≤ (n i : ℝ) * |w t n| *
              (Real.exp (-dotProduct y fun k ↦ (n k : ℝ)) * (clusterSize n : ℝ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (opNorm_coordLin_le n) (Real.exp_pos _).le)
              (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
        _ = (clusterSize n : ℝ) * (n i : ℝ) * |w t n| *
              Real.exp (-dotProduct y fun k ↦ (n k : ℝ)) := by ring
        _ ≤ M n := hbound n y (hball hy)
  have hsum_j : ∀ j : Fin m,
      Summable (fun n : Fin m → ℕ ↦
        (n i : ℝ) * (n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))) := by
    intro j
    refine hM.of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast,
      abs_of_pos (Real.exp_pos _)]
    have hj_le : (n j : ℝ) ≤ (clusterSize n : ℝ) := by
      rw [clusterSize_apply, Nat.cast_sum]
      exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ j)
    calc
      (n i : ℝ) * (n j : ℝ) * |w t n| * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))
        ≤ (clusterSize n : ℝ) * (n i : ℝ) * |w t n| *
            Real.exp (-dotProduct x fun k ↦ (n k : ℝ)) := by
          have h1 : (n i : ℝ) * (n j : ℝ) ≤ (clusterSize n : ℝ) * (n i : ℝ) := by
            rw [mul_comm (clusterSize n : ℝ)]
            exact mul_le_mul_of_nonneg_left hj_le (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (abs_nonneg _)) (Real.exp_pos _).le
      _ ≤ M n := hbound n x hx
  have hterm_eq : ∀ n : Fin m → ℕ, f' n x =
      ∑ j : Fin m,
        (-((n i : ℝ) * (n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j := by
    intro n
    simp only [f', coordLin, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [smul_smul, smul_smul, ← neg_smul]
    congr 1
    ring
  have hclm_sum : ∀ j : Fin m,
      Summable (fun n : Fin m → ℕ ↦
        (-((n i : ℝ) * (n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) •
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)) :=
    fun j ↦ (hsum_j j).neg.smul_const _
  have htsum_eq : (∑' n : Fin m → ℕ, f' n x) =
      ∑ j : Fin m,
        (-(∑' n : Fin m → ℕ,
          (n i : ℝ) * (n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j := by
    simp_rw [hterm_eq]
    rw [Summable.tsum_finsetSum (fun j _ ↦ hclm_sum j)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [(hsum_j j).neg.tsum_smul_const, tsum_neg]
  rw [htsum_eq] at hf
  simpa only [coagGFVec_apply] using hf

/-! #### Algebraic Cauchy-product identity and bounded majorant helpers -/

private def clusterPairEquiv (m : ℕ) :
    (Σ n : Fin m → ℕ, {k : Fin m → ℕ // k ∈ clusterBox n}) ≃ (Fin m → ℕ) × (Fin m → ℕ) where
  toFun x := (x.2.1, x.1 - x.2.1)
  invFun p := ⟨p.1 + p.2, ⟨p.1, mem_clusterBox_iff.mpr fun i ↦ Nat.le_add_right (p.1 i) (p.2 i)⟩⟩
  left_inv x := by
    rcases x with ⟨n, ⟨k, hk⟩⟩
    apply Sigma.ext
    · exact add_sub_of_mem_clusterBox hk
    · exact (Subtype.heq_iff_coe_eq
        (fun _ ↦ by dsimp only; rw [add_sub_of_mem_clusterBox hk])).mpr rfl
  right_inv p := by
    rcases p with ⟨k, r⟩
    ext i <;> simp

private lemma summable_prod_of_abs {α β : Type*} {f : α → ℝ} {g : β → ℝ}
    (hf : Summable (fun a ↦ |f a|)) (hg : Summable (fun b ↦ |g b|)) :
    Summable (fun p : α × β ↦ f p.1 * g p.2) := by
  have hprod := hf.mul_of_nonneg hg (fun _ ↦ abs_nonneg _) (fun _ ↦ abs_nonneg _)
  exact (hprod.congr fun p ↦ by rw [← abs_mul, Real.norm_eq_abs]).of_norm

/-- Algebraic identity equating the Burgers PDE nonlinearity to the Laplace-Dirichlet transform
of the reduced multicomponent Smoluchowski right-hand side. -/
lemma pde_rhs_eq_tsum {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} (hA_symm : A.IsSymm)
    (u : (Fin m → ℕ) → ℝ) (M₀ : Fin m → ℝ) (x : Fin m → ℝ)
    (hsum1 : ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦
      ‖(n i : ℝ) * u n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))‖))
    (hsum2 : ∀ i j : Fin m, Summable (fun n : Fin m → ℕ ↦
      ‖(n i : ℝ) * (n j : ℝ) * u n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))‖))
    (i : Fin m) :
    Summable (fun n : Fin m → ℕ ↦
      (n i : ℝ) * ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * u k * u (n - k)) -
        dotProduct (fun r ↦ (n r : ℝ)) (A *ᵥ M₀) * u n) *
        Real.exp (-dotProduct x fun k ↦ (n k : ℝ))) ∧
    - ∑ j : Fin m, ∑ l : Fin m,
        (-(∑' n : Fin m → ℕ,
          (n i : ℝ) * (n j : ℝ) * u n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) *
          A j l *
          ((∑' n : Fin m → ℕ,
            (n l : ℝ) * u n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))) - M₀ l) =
      ∑' n : Fin m → ℕ,
        (n i : ℝ) * ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
          coagKernel A k (n - k) * u k * u (n - k)) -
          dotProduct (fun r ↦ (n r : ℝ)) (A *ᵥ M₀) * u n) *
          Real.exp (-dotProduct x fun k ↦ (n k : ℝ)) := by
  let E : (Fin m → ℕ) → ℝ := fun n ↦ Real.exp (-dotProduct x fun k ↦ (n k : ℝ))
  have hE_add : ∀ k r : Fin m → ℕ, E (k + r) = E k * E r := by
    intro k r
    dsimp only [E]
    rw [← Real.exp_add]
    congr 1
    simp only [dotProduct, Nat.cast_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    ring
  have hs1 : ∀ l : Fin m, Summable (fun n : Fin m → ℕ ↦ (n l : ℝ) * u n * E n) :=
    fun l ↦ (hsum1 l).of_norm
  have hs2 : ∀ j : Fin m, Summable (fun n : Fin m → ℕ ↦ (n i : ℝ) * (n j : ℝ) * u n * E n) :=
    fun j ↦ (hsum2 i j).of_norm
  have hpair_term : ∀ j l : Fin m, Summable (fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦
      ((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
        ((p.2 l : ℝ) * u p.2 * E p.2)) :=
    fun j l ↦ summable_prod_of_abs (hsum2 i j) (hsum1 l)
  have hpair_all : Summable (fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦
      (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * E (p.1 + p.2)) := by
    have hsum_l : ∀ j : Fin m, Summable (fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦
        ∑ l : Fin m, A j l *
          (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
            ((p.2 l : ℝ) * u p.2 * E p.2))) :=
      fun j ↦ summable_sum fun l _ ↦ (hpair_term j l).mul_left (A j l)
    have hsum_jl : Summable (fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦
        ∑ j : Fin m, ∑ l : Fin m, A j l *
          (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
            ((p.2 l : ℝ) * u p.2 * E p.2))) :=
      summable_sum fun j _ ↦ hsum_l j
    refine hsum_jl.congr fun p ↦ ?_
    have hjl : (∑ j : Fin m, ∑ l : Fin m, A j l *
        (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
          ((p.2 l : ℝ) * u p.2 * E p.2))) =
        (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * (E p.1 * E p.2) := by
      rw [coagKernel_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
      rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
      ring
    rw [hE_add, hjl]
  have hpair_swap : Summable (fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦
      (p.2 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * E (p.1 + p.2)) := by
    have h1 := (Equiv.prodComm (Fin m → ℕ) (Fin m → ℕ)).summable_iff.mpr hpair_all
    refine h1.congr fun p ↦ ?_
    dsimp only [Function.comp_apply]
    rw [Equiv.prodComm_apply]
    simp only [Prod.fst_swap, Prod.snd_swap]
    rw [coagKernel_symm hA_symm p.2 p.1, add_comm p.2 p.1]
    ring
  have hpair_avg : Summable (fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦
      ((p.1 + p.2) i : ℝ) * ((1 / 2 : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2) *
        E (p.1 + p.2)) := by
    have h1 := (hpair_all.add hpair_swap).mul_left (1 / 2 : ℝ)
    refine h1.congr fun p ↦ ?_
    simp only [Pi.add_apply, Nat.cast_add]
    ring
  have hsig_sum : Summable (fun x_1 : Σ n : Fin m → ℕ, {k : Fin m → ℕ // k ∈ clusterBox n} ↦
      (x_1.1 i : ℝ) * ((1 / 2 : ℝ) * coagKernel A x_1.2.1 (x_1.1 - x_1.2.1) *
        u x_1.2.1 * u (x_1.1 - x_1.2.1)) * E x_1.1) := by
    have h1 := (clusterPairEquiv m).summable_iff.mpr hpair_avg
    refine h1.congr fun ⟨n, ⟨k, hk⟩⟩ ↦ ?_
    change ((k + (n - k)) i : ℝ) * ((1 / 2 : ℝ) * coagKernel A k (n - k) * u k * u (n - k)) *
      E (k + (n - k)) = _
    rw [add_sub_of_mem_clusterBox hk]
  have hgain_sum : Summable (fun n : Fin m → ℕ ↦
      (n i : ℝ) * ((1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * u k * u (n - k)) * E n) := by
    have h1 := hsig_sum.sigma
    refine h1.congr fun n ↦ ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (clusterBox n)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hloss_sum : Summable (fun n : Fin m → ℕ ↦
      (n i : ℝ) * (dotProduct (fun r ↦ (n r : ℝ)) (A *ᵥ M₀) * u n) * E n) := by
    have h1 : Summable (fun n : Fin m → ℕ ↦
        ∑ j : Fin m, ∑ l : Fin m, (A j l * M₀ l) * ((n i : ℝ) * (n j : ℝ) * u n * E n)) :=
      summable_sum fun j _ ↦ summable_sum fun l _ ↦ (hs2 j).mul_left (A j l * M₀ l)
    refine h1.congr fun n ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  refine ⟨(hgain_sum.sub hloss_sum).congr fun n ↦ by ring, ?_⟩
  have hquad_eq : (∑ j : Fin m, ∑ l : Fin m,
      (∑' n : Fin m → ℕ, (n i : ℝ) * (n j : ℝ) * u n * E n) * A j l *
        (∑' n : Fin m → ℕ, (n l : ℝ) * u n * E n)) =
      ∑' n : Fin m → ℕ,
        (n i : ℝ) * ((1 / 2 : ℝ) * ∑ k ∈ clusterBox n,
          coagKernel A k (n - k) * u k * u (n - k)) * E n := by
    have hprod_eq : ∀ j l : Fin m,
        (∑' n : Fin m → ℕ, (n i : ℝ) * (n j : ℝ) * u n * E n) * A j l *
          (∑' n : Fin m → ℕ, (n l : ℝ) * u n * E n) =
        ∑' p : (Fin m → ℕ) × (Fin m → ℕ), A j l *
          (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
            ((p.2 l : ℝ) * u p.2 * E p.2)) := by
      intro j l
      rw [mul_assoc, mul_left_comm _ (A j l),
        (hs2 j).tsum_mul_tsum (hs1 l) (hpair_term j l), ← tsum_mul_left]
    simp_rw [hprod_eq]
    have hswap_jl : ∀ j : Fin m,
        (∑ l : Fin m, ∑' p : (Fin m → ℕ) × (Fin m → ℕ), A j l *
          (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
            ((p.2 l : ℝ) * u p.2 * E p.2))) =
        ∑' p : (Fin m → ℕ) × (Fin m → ℕ), ∑ l : Fin m, A j l *
          (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
            ((p.2 l : ℝ) * u p.2 * E p.2)) :=
      fun j ↦ (Summable.tsum_finsetSum (fun l _ ↦ (hpair_term j l).mul_left _)).symm
    simp_rw [hswap_jl]
    have hswap_j : (∑ j : Fin m, ∑' p : (Fin m → ℕ) × (Fin m → ℕ), ∑ l : Fin m, A j l *
          (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
            ((p.2 l : ℝ) * u p.2 * E p.2))) =
        ∑' p : (Fin m → ℕ) × (Fin m → ℕ), ∑ j : Fin m, ∑ l : Fin m, A j l *
          (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
            ((p.2 l : ℝ) * u p.2 * E p.2)) :=
      (Summable.tsum_finsetSum
        (fun j _ ↦ summable_sum fun l _ ↦ (hpair_term j l).mul_left _)).symm
    rw [hswap_j]
    have h1 : (∑' p : (Fin m → ℕ) × (Fin m → ℕ), ∑ j : Fin m, ∑ l : Fin m, A j l *
        (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
          ((p.2 l : ℝ) * u p.2 * E p.2))) =
        ∑' p : (Fin m → ℕ) × (Fin m → ℕ),
          (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * E (p.1 + p.2) := by
      refine tsum_congr fun p ↦ ?_
      have hjl : (∑ j : Fin m, ∑ l : Fin m, A j l *
          (((p.1 i : ℝ) * (p.1 j : ℝ) * u p.1 * E p.1) *
            ((p.2 l : ℝ) * u p.2 * E p.2))) =
          (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * (E p.1 * E p.2) := by
        rw [coagKernel_apply, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr (M := ℝ) rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
        ring
      rw [hE_add, hjl]
    have h2 : (∑' p : (Fin m → ℕ) × (Fin m → ℕ),
        (p.2 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * E (p.1 + p.2)) =
        ∑' p : (Fin m → ℕ) × (Fin m → ℕ),
          (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * E (p.1 + p.2) := by
      rw [← (Equiv.prodComm (Fin m → ℕ) (Fin m → ℕ)).tsum_eq]
      refine tsum_congr fun p ↦ ?_
      rw [Equiv.prodComm_apply]
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [coagKernel_symm hA_symm p.2 p.1, add_comm p.2 p.1]
      ring
    have h3 : (∑' p : (Fin m → ℕ) × (Fin m → ℕ),
          (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * E (p.1 + p.2)) =
        ∑' p : (Fin m → ℕ) × (Fin m → ℕ),
          ((p.1 + p.2) i : ℝ) * ((1 / 2 : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2) *
            E (p.1 + p.2) := by
      have hadd := hpair_all.tsum_add hpair_swap
      have hmul := congrArg ((1 / 2 : ℝ) * ·) hadd
      rw [h2] at hmul
      have hhalf : (1 / 2 : ℝ) * ((∑' p : (Fin m → ℕ) × (Fin m → ℕ),
          (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * E (p.1 + p.2)) +
          (∑' p : (Fin m → ℕ) × (Fin m → ℕ),
          (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * E (p.1 + p.2))) =
          ∑' p : (Fin m → ℕ) × (Fin m → ℕ),
          (p.1 i : ℝ) * coagKernel A p.1 p.2 * u p.1 * u p.2 * E (p.1 + p.2) := by ring
      rw [hhalf] at hmul
      rw [← hmul, ← (hpair_all.add hpair_swap).tsum_mul_left]
      refine tsum_congr fun p ↦ ?_
      simp only [Pi.add_apply, Nat.cast_add]
      ring
    rw [h1, h3, ← (clusterPairEquiv m).tsum_eq]
    have h4 : (∑' x_1 : Σ n : Fin m → ℕ, {k : Fin m → ℕ // k ∈ clusterBox n},
        ((clusterPairEquiv m x_1).1 + (clusterPairEquiv m x_1).2) i *
          ((1 / 2 : ℝ) * coagKernel A (clusterPairEquiv m x_1).1 (clusterPairEquiv m x_1).2 *
            u (clusterPairEquiv m x_1).1 * u (clusterPairEquiv m x_1).2) *
          E ((clusterPairEquiv m x_1).1 + (clusterPairEquiv m x_1).2)) =
        ∑' x_1 : Σ n : Fin m → ℕ, {k : Fin m → ℕ // k ∈ clusterBox n},
          (x_1.1 i : ℝ) * ((1 / 2 : ℝ) * coagKernel A x_1.2.1 (x_1.1 - x_1.2.1) *
            u x_1.2.1 * u (x_1.1 - x_1.2.1)) * E x_1.1 := by
      refine tsum_congr fun ⟨n, ⟨k, hk⟩⟩ ↦ ?_
      change ((k + (n - k)) i : ℝ) * ((1 / 2 : ℝ) * coagKernel A k (n - k) * u k * u (n - k)) *
        E (k + (n - k)) = _
      rw [add_sub_of_mem_clusterBox hk]
    rw [h4, hsig_sum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
    refine tsum_congr fun n ↦ ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (clusterBox n)]
    simp only [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hlin_eq : (∑ j : Fin m, ∑ l : Fin m,
      (∑' n : Fin m → ℕ, (n i : ℝ) * (n j : ℝ) * u n * E n) * A j l * M₀ l) =
      ∑' n : Fin m → ℕ,
        (n i : ℝ) * (dotProduct (fun r ↦ (n r : ℝ)) (A *ᵥ M₀) * u n) * E n := by
    have hterm_eq : ∀ j l : Fin m,
        (∑' n : Fin m → ℕ, (n i : ℝ) * (n j : ℝ) * u n * E n) * A j l * M₀ l =
        ∑' n : Fin m → ℕ, (A j l * M₀ l) * ((n i : ℝ) * (n j : ℝ) * u n * E n) := by
      intro j l
      rw [mul_assoc, mul_comm _ (A j l * M₀ l), ← (hs2 j).tsum_mul_left]
    simp_rw [hterm_eq]
    have hswap_jl : ∀ j : Fin m,
        (∑ l : Fin m, ∑' n : Fin m → ℕ, (A j l * M₀ l) * ((n i : ℝ) * (n j : ℝ) * u n * E n)) =
        ∑' n : Fin m → ℕ, ∑ l : Fin m, (A j l * M₀ l) * ((n i : ℝ) * (n j : ℝ) * u n * E n) :=
      fun j ↦ (Summable.tsum_finsetSum (fun l _ ↦ (hs2 j).mul_left _)).symm
    simp_rw [hswap_jl]
    have hswap_j : (∑ j : Fin m, ∑' n : Fin m → ℕ, ∑ l : Fin m,
          (A j l * M₀ l) * ((n i : ℝ) * (n j : ℝ) * u n * E n)) =
        ∑' n : Fin m → ℕ, ∑ j : Fin m, ∑ l : Fin m,
          (A j l * M₀ l) * ((n i : ℝ) * (n j : ℝ) * u n * E n) :=
      (Summable.tsum_finsetSum
        (fun j _ ↦ summable_sum fun l _ ↦ (hs2 j).mul_left _)).symm
    rw [hswap_j]
    refine tsum_congr fun n ↦ ?_
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have houter : (- ∑ j : Fin m, ∑ l : Fin m,
      (-(∑' n : Fin m → ℕ, (n i : ℝ) * (n j : ℝ) * u n * E n)) * A j l *
        ((∑' n : Fin m → ℕ, (n l : ℝ) * u n * E n) - M₀ l)) =
      (∑ j : Fin m, ∑ l : Fin m,
        (∑' n : Fin m → ℕ, (n i : ℝ) * (n j : ℝ) * u n * E n) * A j l *
          (∑' n : Fin m → ℕ, (n l : ℝ) * u n * E n)) -
      (∑ j : Fin m, ∑ l : Fin m,
        (∑' n : Fin m → ℕ, (n i : ℝ) * (n j : ℝ) * u n * E n) * A j l * M₀ l) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  rw [houter, hquad_eq, hlin_eq, ← hgain_sum.tsum_sub hloss_sum]
  refine tsum_congr fun n ↦ ?_
  ring

/-- Summability of the Cauchy-product majorant for the reduced Smoluchowski right-hand side. -/
lemma summable_coagRHS_majorant {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (M₀ : Fin m → ℝ) {M : (Fin m → ℕ) → ℝ} (hM : Summable M) (hM_nn : ∀ n, 0 ≤ M n) :
    Summable (fun n : Fin m → ℕ ↦
      (∑ i : Fin m, |(A *ᵥ M₀) i|) * M n +
        (∑ i : Fin m, ∑ j : Fin m, |A i j|) * ∑ k ∈ clusterBox n, M k * M (n - k)) := by
  have hM_abs : Summable (fun n ↦ |M n|) := hM.congr fun n ↦ (abs_of_nonneg (hM_nn n)).symm
  have hprod : Summable (fun p : (Fin m → ℕ) × (Fin m → ℕ) ↦ M p.1 * M p.2) :=
    summable_prod_of_abs hM_abs hM_abs
  have hsigma : Summable (fun q : Σ n : Fin m → ℕ, {k : Fin m → ℕ // k ∈ clusterBox n} ↦
      M q.2.1 * M (q.1 - q.2.1)) := (clusterPairEquiv m).summable_iff.mpr hprod
  have hconv : Summable (fun n : Fin m → ℕ ↦ ∑ k ∈ clusterBox n, M k * M (n - k)) := by
    refine hsigma.sigma.congr fun n ↦ ?_
    rw [tsum_fintype, ← Finset.sum_coe_sort (clusterBox n)]
  exact (hM.mul_left _).add (hconv.mul_left _)

private lemma coord_le_clusterSize {m : ℕ} (n : Fin m → ℕ) (i : Fin m) :
    (n i : ℝ) ≤ (clusterSize n : ℝ) := by
  rw [clusterSize_apply, Nat.cast_sum]
  exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i)

lemma clusterSize_le_sq {m : ℕ} (n : Fin m → ℕ) :
    (clusterSize n : ℝ) ≤ (clusterSize n : ℝ) ^ 2 := by
  rcases eq_or_ne (clusterSize n) 0 with h0 | hne
  · simp [h0]
  · have hge1 : (1 : ℝ) ≤ (clusterSize n : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hne)
    nlinarith

lemma clusterSize_sq_mul_exp_neg_le {m : ℕ} {ε : ℝ} (hε : 0 < ε) (n : Fin m → ℕ) :
    (clusterSize n : ℝ) ^ 2 * Real.exp (-ε * (clusterSize n : ℝ)) ≤ 2 / ε ^ 2 := by
  have hsum3 := Real.sum_le_exp_of_nonneg
    (mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (clusterSize n))) 3
  have hquad : (ε * (clusterSize n : ℝ)) ^ 2 / 2 ≤ Real.exp (ε * (clusterSize n : ℝ)) := by
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
      Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum3
    linarith [mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) (clusterSize n))]
  rw [show -ε * (clusterSize n : ℝ) = -(ε * (clusterSize n : ℝ)) by ring, Real.exp_neg]
  rcases eq_or_ne (clusterSize n) 0 with h0 | hne
  · rw [h0, Nat.cast_zero, zero_pow two_ne_zero, zero_mul]; positivity
  · have hcs_pos : (0 : ℝ) < (clusterSize n : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hne)
    have hpos : 0 < (ε * (clusterSize n : ℝ)) ^ 2 / 2 := by positivity
    calc
      (clusterSize n : ℝ) ^ 2 * (Real.exp (ε * (clusterSize n : ℝ)))⁻¹
        ≤ (clusterSize n : ℝ) ^ 2 * ((ε * (clusterSize n : ℝ)) ^ 2 / 2)⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ hpos hquad) (sq_nonneg _)
      _ = 2 / ε ^ 2 := by field_simp [hε.ne', hcs_pos.ne']

/-- Pointwise bound on `(clusterSize n) * |rhs n| * exp(-x·n)` from a quadratic majorant on `u`.
-/
lemma clusterSize_mul_coagRHS_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (M₀ : Fin m → ℝ) (u : (Fin m → ℕ) → ℝ) (x : Fin m → ℝ) {M : (Fin m → ℕ) → ℝ}
    (hbound : ∀ n, (clusterSize n : ℝ) ^ 2 * |u n| *
      Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) ≤ M n)
    (n : Fin m → ℕ) :
    (clusterSize n : ℝ) *
      |(1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * u k * u (n - k)) -
        dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ M₀) * u n| *
      Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) ≤
      (∑ i : Fin m, |(A *ᵥ M₀) i|) * M n +
        (∑ i : Fin m, ∑ j : Fin m, |A i j|) * ∑ k ∈ clusterBox n, M k * M (n - k) := by
  set C₁ : ℝ := ∑ i : Fin m, |(A *ᵥ M₀) i|
  set Aabs : ℝ := ∑ i : Fin m, ∑ j : Fin m, |A i j|
  have hE_pos : ∀ k : Fin m → ℕ, 0 < Real.exp (-dotProduct x fun j ↦ (k j : ℝ)) :=
    fun _ ↦ Real.exp_pos _
  have hM_nn : ∀ k : Fin m → ℕ, 0 ≤ M k := fun k ↦
    le_trans (by positivity) (hbound k)
  have hlin_le : (clusterSize n : ℝ) * |dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ M₀) * u n| *
      Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) ≤ C₁ * M n := by
    have hdot : |dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ M₀)| ≤ C₁ * (clusterSize n : ℝ) := by
      rw [dotProduct]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        ∑ i : Fin m, |(n i : ℝ) * (A *ᵥ M₀) i|
          ≤ ∑ i : Fin m, (clusterSize n : ℝ) * |(A *ᵥ M₀) i| := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_right (coord_le_clusterSize n i) (abs_nonneg _)
        _ = C₁ * (clusterSize n : ℝ) := by
            rw [← Finset.mul_sum, mul_comm]
    rw [abs_mul]
    calc
      (clusterSize n : ℝ) * (|dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ M₀)| * |u n|) *
          Real.exp (-dotProduct x fun j ↦ (n j : ℝ))
        ≤ (clusterSize n : ℝ) * (C₁ * (clusterSize n : ℝ) * |u n|) *
            Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hdot (abs_nonneg _)) (Nat.cast_nonneg _)) (hE_pos n).le
      _ = C₁ * ((clusterSize n : ℝ) ^ 2 * |u n| *
            Real.exp (-dotProduct x fun j ↦ (n j : ℝ))) := by ring
      _ ≤ C₁ * M n := mul_le_mul_of_nonneg_left (hbound n)
          (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hquad_le : (clusterSize n : ℝ) *
      |(1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * u k * u (n - k))| *
      Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) ≤
      Aabs * ∑ k ∈ clusterBox n, M k * M (n - k) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hsum_le : |∑ k ∈ clusterBox n, coagKernel A k (n - k) * u k * u (n - k)| ≤
        ∑ k ∈ clusterBox n, Aabs * (clusterSize k : ℝ) * (clusterSize (n - k) : ℝ) *
          |u k| * |u (n - k)| := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
      rw [abs_mul, abs_mul]
      have hker : |coagKernel A k (n - k)| ≤
          Aabs * (clusterSize k : ℝ) * (clusterSize (n - k) : ℝ) := by
        rw [coagKernel_apply]
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          ∑ i : Fin m, |∑ j : Fin m, (k i : ℝ) * A i j * ((n - k) j : ℝ)|
            ≤ ∑ i : Fin m, ∑ j : Fin m, |(k i : ℝ) * A i j * ((n - k) j : ℝ)| :=
              Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i : Fin m, ∑ j : Fin m,
                (clusterSize k : ℝ) * |A i j| * (clusterSize (n - k) : ℝ) := by
              refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
              rw [abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast]
              exact mul_le_mul
                (mul_le_mul_of_nonneg_right (coord_le_clusterSize k i) (abs_nonneg _))
                (coord_le_clusterSize (n - k) j) (Nat.cast_nonneg _)
                (mul_nonneg (Nat.cast_nonneg _) (abs_nonneg _))
          _ = Aabs * (clusterSize k : ℝ) * (clusterSize (n - k) : ℝ) := by
              simp only [Aabs, ← Finset.mul_sum, ← Finset.sum_mul]; ring
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hker (abs_nonneg _)) (abs_nonneg _)
    calc
      (clusterSize n : ℝ) *
          ((1 / 2 : ℝ) * |∑ k ∈ clusterBox n, coagKernel A k (n - k) * u k * u (n - k)|) *
          Real.exp (-dotProduct x fun j ↦ (n j : ℝ))
        ≤ (clusterSize n : ℝ) * ((1 / 2 : ℝ) *
            ∑ k ∈ clusterBox n, Aabs * (clusterSize k : ℝ) * (clusterSize (n - k) : ℝ) *
              |u k| * |u (n - k)|) * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hsum_le (by positivity)) (Nat.cast_nonneg _))
            (hE_pos n).le
      _ = ∑ k ∈ clusterBox n, (1 / 2 : ℝ) * (clusterSize n : ℝ) *
            (Aabs * (clusterSize k : ℝ) * (clusterSize (n - k) : ℝ) * |u k| * |u (n - k)|) *
            Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ ∑ k ∈ clusterBox n, Aabs * M k * M (n - k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hadd : n = k + (n - k) := (add_sub_of_mem_clusterBox hk).symm
          have hcs_add : (clusterSize n : ℝ) =
              (clusterSize k : ℝ) + (clusterSize (n - k) : ℝ) := by
            conv_lhs => rw [hadd, clusterSize_add, Nat.cast_add]
          have hexp_mul : Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) =
              Real.exp (-dotProduct x fun j ↦ (k j : ℝ)) *
                Real.exp (-dotProduct x fun j ↦ ((n - k) j : ℝ)) := by
            rw [← Real.exp_add]; congr 1; conv_lhs => rw [hadd]
            simp [dotProduct, Finset.sum_add_distrib, mul_add]; ring
          have hpoly : (clusterSize n : ℝ) * (clusterSize k : ℝ) * (clusterSize (n - k) : ℝ) ≤
              2 * ((clusterSize k : ℝ) ^ 2 * (clusterSize (n - k) : ℝ) ^ 2) := by
            rw [hcs_add]
            have h1 : (clusterSize k : ℝ) ^ 2 * (clusterSize (n - k) : ℝ) ≤
                (clusterSize k : ℝ) ^ 2 * (clusterSize (n - k) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_left (clusterSize_le_sq _) (sq_nonneg _)
            have h2 : (clusterSize k : ℝ) * (clusterSize (n - k) : ℝ) ^ 2 ≤
                (clusterSize k : ℝ) ^ 2 * (clusterSize (n - k) : ℝ) ^ 2 :=
              mul_le_mul_of_nonneg_right (clusterSize_le_sq _) (sq_nonneg _)
            linarith
          have hAabs_nn : 0 ≤ Aabs := Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
          calc
            (1 / 2 : ℝ) * (clusterSize n : ℝ) *
                (Aabs * (clusterSize k : ℝ) * (clusterSize (n - k) : ℝ) * |u k| * |u (n - k)|) *
                Real.exp (-dotProduct x fun j ↦ (n j : ℝ))
              = (1 / 2 : ℝ) * Aabs *
                  ((clusterSize n : ℝ) * (clusterSize k : ℝ) * (clusterSize (n - k) : ℝ)) *
                  (|u k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))) *
                  (|u (n - k)| * Real.exp (-dotProduct x fun j ↦ ((n - k) j : ℝ))) := by
                rw [hexp_mul]; ring
            _ ≤ (1 / 2 : ℝ) * Aabs *
                  (2 * ((clusterSize k : ℝ) ^ 2 * (clusterSize (n - k) : ℝ) ^ 2)) *
                  (|u k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))) *
                  (|u (n - k)| * Real.exp (-dotProduct x fun j ↦ ((n - k) j : ℝ))) := by
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_left hpoly (by positivity))
                  (by positivity)) (by positivity)
            _ = Aabs *
                  ((clusterSize k : ℝ) ^ 2 * |u k| * Real.exp (-dotProduct x fun j ↦ (k j : ℝ))) *
                  ((clusterSize (n - k) : ℝ) ^ 2 * |u (n - k)| *
                    Real.exp (-dotProduct x fun j ↦ ((n - k) j : ℝ))) := by ring
            _ ≤ Aabs * M k * M (n - k) := by
                refine mul_le_mul (mul_le_mul_of_nonneg_left (hbound k) hAabs_nn)
                  (hbound (n - k)) (by positivity) (mul_nonneg hAabs_nn (hM_nn k))
      _ = Aabs * ∑ k ∈ clusterBox n, M k * M (n - k) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
  calc
    (clusterSize n : ℝ) *
        |(1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * u k * u (n - k)) -
          dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ M₀) * u n| *
        Real.exp (-dotProduct x fun j ↦ (n j : ℝ))
      ≤ (clusterSize n : ℝ) *
          (|(1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * u k * u (n - k))| +
            |dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ M₀) * u n|) *
          Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (abs_sub _ _) (Nat.cast_nonneg _)) (hE_pos n).le
    _ = (clusterSize n : ℝ) *
          |(1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * u k * u (n - k))| *
          Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) +
        (clusterSize n : ℝ) * |dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ M₀) * u n| *
          Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) := by ring
    _ ≤ Aabs * ∑ k ∈ clusterBox n, M k * M (n - k) + C₁ * M n := add_le_add hquad_le hlin_le
    _ = C₁ * M n + Aabs * ∑ k ∈ clusterBox n, M k * M (n - k) := add_comm _ _

/-- Forward PDE transformation: if $w$ solves the reduced multicomponent Smoluchowski equation
with symmetric matrix $A$ on $[0, T)$, then $\mathbf{u}(t, \mathbf{x}) =
\mathrm{coagGFVec}\, w\, t\, \mathbf{x}$ solves the multidimensional inviscid Burgers PDE on any
domain $S \subseteq (0, T) \times \mathbb{R}^m$ admitting local uniform Weierstrass M-test
majorants for the generating series. -/
theorem solvesCoagulationPDE_coagGFVec
    {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ} {w₀ : (Fin m → ℕ) → ℝ}
    {w : ℝ → (Fin m → ℕ) → ℝ} {T : ℝ}
    (hA_symm : A.IsSymm)
    (hw : IsReducedSmoluchowskiSolution A w₀ w T)
    (S : Set (ℝ × (Fin m → ℝ)))
    (hmaj : ∀ p ∈ S, ∃ (I : Set ℝ) (U : Set (Fin m → ℝ)) (M : (Fin m → ℕ) → ℝ),
      IsOpen I ∧ IsOpen U ∧ p.1 ∈ I ∧ p.2 ∈ U ∧ I ⊆ Set.Ioo 0 T ∧ Summable M ∧
      ∀ n, ∀ s ∈ I, ∀ y ∈ U,
        |w s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n) :
    SolvesCoagulationPDE A (fun _ ↦ totalMassVec w₀) (coagGFVec w) S := by
  obtain ⟨_, hw_deriv⟩ := (isReducedSmoluchowskiSolution_iff A w₀ w T).mp hw
  rw [solvesCoagulationPDE_iff]
  rintro ⟨t, x⟩ hp
  obtain ⟨I, U₀, M₀, hI_open, hU₀_open, htI, hxU₀, hI_sub, hM₀, hbound₀⟩ := hmaj (t, x) hp
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hU₀_open x hxU₀
  let y₀ : Fin m → ℝ := fun j ↦ x j - δ / 2
  have hy₀U₀ : y₀ ∈ U₀ := by
    refine hball (Metric.mem_ball.mpr ((dist_pi_lt_iff hδ_pos).mpr fun j ↦ ?_))
    rw [Real.dist_eq, show y₀ j - x j = -(δ / 2) by dsimp only [y₀]; ring,
      abs_neg, abs_of_pos (half_pos hδ_pos)]
    linarith
  let ε : ℝ := δ / 4
  have hε_pos : 0 < ε := by positivity
  let U : Set (Fin m → ℝ) := Metric.ball x ε
  let C : ℝ := 2 / ε ^ 2
  let M : (Fin m → ℕ) → ℝ := fun n ↦ C * M₀ n
  have hM : Summable M := hM₀.mul_left C
  have hbound_x : ∀ n, ∀ s ∈ I, ∀ y ∈ U,
      (clusterSize n : ℝ) ^ 2 * |w s n| *
        Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n := by
    intro n s hs y hy
    have hexp_shift : Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤
        Real.exp (-ε * (clusterSize n : ℝ)) * Real.exp (-dotProduct y₀ fun j ↦ (n j : ℝ)) := by
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hsum_le : dotProduct y₀ (fun j ↦ (n j : ℝ)) + ε * (clusterSize n : ℝ) ≤
          dotProduct y (fun j ↦ (n j : ℝ)) := by
        rw [dotProduct, dotProduct, clusterSize_apply, Nat.cast_sum, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hdist : |y j - x j| < ε :=
          (Real.dist_eq (y j) (x j)).symm ▸ (dist_le_pi_dist y x j).trans_lt (Metric.mem_ball.mp hy)
        have hgap : y₀ j + ε ≤ y j := by
          dsimp only [y₀, ε] at hdist ⊢; linarith [(abs_lt.mp hdist).1]
        nlinarith [Nat.cast_nonneg (α := ℝ) (n j)]
      linarith
    calc
      (clusterSize n : ℝ) ^ 2 * |w s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ))
        ≤ ((clusterSize n : ℝ) ^ 2 * Real.exp (-ε * (clusterSize n : ℝ))) *
            (|w s n| * Real.exp (-dotProduct y₀ fun j ↦ (n j : ℝ))) :=
          (mul_le_mul_of_nonneg_left hexp_shift (by positivity)).trans_eq (by ring)
      _ ≤ C * M₀ n := mul_le_mul (clusterSize_sq_mul_exp_neg_le hε_pos n)
          (hbound₀ n s hs y₀ hy₀U₀) (by positivity) (by positivity)
  have hM_nn : ∀ n, 0 ≤ M n := fun n ↦ le_trans (by positivity) (hbound_x n t htI x
    (Metric.mem_ball_self hε_pos))
  let M' : (Fin m → ℕ) → ℝ := fun n ↦
    (∑ i : Fin m, |(A *ᵥ totalMassVec w₀) i|) * M n +
      (∑ i : Fin m, ∑ j : Fin m, |A i j|) * ∑ k ∈ clusterBox n, M k * M (n - k)
  have hM' : Summable M' := summable_coagRHS_majorant A (totalMassVec w₀) hM hM_nn
  let w' : ℝ → (Fin m → ℕ) → ℝ := fun s n ↦
    (1 / 2 : ℝ) * (∑ k ∈ clusterBox n, coagKernel A k (n - k) * w s k * w s (n - k)) -
      dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec w₀) * w s n
  have hsum1 : ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦
      (n i : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))) := fun i ↦
    hM.of_norm_bounded fun n ↦ by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, Nat.abs_cast, abs_of_pos (Real.exp_pos _)]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        ((coord_le_clusterSize n i).trans (clusterSize_le_sq n)) (abs_nonneg _))
        (Real.exp_pos _).le).trans (hbound_x n t htI x (Metric.mem_ball_self hε_pos))
  have hsum1_norm : ∀ i : Fin m, Summable (fun n : Fin m → ℕ ↦
      ‖(n i : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))‖) :=
    fun i ↦ (hsum1 i).norm
  have hsum2_norm : ∀ i j : Fin m, Summable (fun n : Fin m → ℕ ↦
      ‖(n i : ℝ) * (n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))‖) := by
    intro i j
    refine hM.of_norm_bounded fun n ↦ ?_
    rw [norm_norm, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, Nat.abs_cast, Nat.abs_cast,
      abs_of_pos (Real.exp_pos _)]
    have hij : (n i : ℝ) * (n j : ℝ) ≤ (clusterSize n : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul (coord_le_clusterSize n i) (coord_le_clusterSize n j)
        (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hij (abs_nonneg _))
      (Real.exp_pos _).le).trans (hbound_x n t htI x (Metric.mem_ball_self hε_pos))
  refine ⟨fun i ↦ ∑' n : Fin m → ℕ,
      (n i : ℝ) * w' t n * Real.exp (-dotProduct x fun j ↦ (n j : ℝ)),
    fun i ↦ ∑ j : Fin m,
      (-(∑' n : Fin m → ℕ,
        (n i : ℝ) * (n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j, ?_, ?_, ?_⟩
  · intro i
    refine hasDerivAt_coagGFVec hI_open htI x i ?_ hM' ?_ (hsum1 i)
    · intro n s hs
      have hs_Ioo := hI_sub hs
      exact (hw_deriv n s (Set.Ioo_subset_Ico_self hs_Ioo)).hasDerivAt
        (Ico_mem_nhds hs_Ioo.1 hs_Ioo.2)
    · intro n s hs
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (coord_le_clusterSize n i) (abs_nonneg _)) (Real.exp_pos _).le).trans
        (clusterSize_mul_coagRHS_le A (totalMassVec w₀) (w s) x
          (fun k ↦ hbound_x k s hs x (Metric.mem_ball_self hε_pos)) n)
  · intro i
    refine hasFDerivAt_coagGFVec t Metric.isOpen_ball (Metric.mem_ball_self hε_pos) i hM ?_
      (hsum1 i)
    intro n y hy
    have hsq : (clusterSize n : ℝ) * (n i : ℝ) ≤ (clusterSize n : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul_of_nonneg_left (coord_le_clusterSize n i) (Nat.cast_nonneg _)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (abs_nonneg _))
      (Real.exp_pos _).le).trans (hbound_x n t htI y hy)
  · intro i
    have hpde := (pde_rhs_eq_tsum hA_symm (w t) (totalMassVec w₀) x hsum1_norm hsum2_norm i).2
    have heval : ∀ j : Fin m,
        (∑ l : Fin m,
          (-(∑' n : Fin m → ℕ,
            (n i : ℝ) * (n l : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ)))) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) l) (Pi.single j 1) =
        -(∑' n : Fin m → ℕ,
          (n i : ℝ) * (n j : ℝ) * w t n * Real.exp (-dotProduct x fun k ↦ (n k : ℝ))) := by
      intro j
      simp [Pi.single_apply]
    simp_rw [heval, coagGFVec_apply]
    exact hpde.symm

end GeneratingFunctionPDE

end Papers.arxiv_2401_12844
