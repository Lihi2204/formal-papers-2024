module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Izzo, Eleonora Messina, Mario
   Pezzella, Antonia Vecchio, "Modified Patankar Linear Multistep methods for
   production-destruction systems", arXiv:2407.12540 (v1), https://arxiv.org/abs/2407.12540,
   DOI: https://doi.org/10.1007/s10915-025-02804-5. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2407_12540.Benchmarks
public import Papers.arxiv_2407_12540.Defs
public import Papers.arxiv_2407_12540.SigmaEmbedding

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Spatial Diffusion Semi-Discretization, Theorem 4.1, and Erratum 5

Formalization of Test 5 from Section 4 of Izzo, Messina, Pezzella, and Vecchio (`arXiv:2407.12540`):
the finite-volume semi-discretization of the 1D spatially heterogeneous diffusion equation with
zero-flux Neumann boundary conditions, symmetry and null-sum properties of `diffusionMatrix`,
Theorem 4.1 on semi-discrete mass conservation, the Erratum 5
disproof for the misprinted diagonal sign in Section 4.5 (line 1166), and an end-to-end
sixth-order convergence instantiation of `mplm106Tree` on `test1PDS`.

## Main declarations

* `Papers.arxiv_2407_12540.diffusionPDS_isNonnegPDS`
* `Papers.arxiv_2407_12540.diffusionPDS_isFullyConservative`
* `Papers.arxiv_2407_12540.diffusionPDS_contDiff`
* `Papers.arxiv_2407_12540.diffusionPDS_isPositivePDS`
* `Papers.arxiv_2407_12540.diffusionMatrix_isSymmetric`
* `Papers.arxiv_2407_12540.diffusionMatrix_mulVec_ones`
* `Papers.arxiv_2407_12540.diffusionPDS_rhsVec_eq_diffusionMatrix_mulVec`
* `Papers.arxiv_2407_12540.diffusionMatrix_mulVec_eq_interior_boundary`
* `Papers.arxiv_2407_12540.semidiscrete_diffusion_mass_conservation`
* `Papers.arxiv_2407_12540.erratum5LiteralRhs`
* `Papers.arxiv_2407_12540.erratum5_sign_flip_not_conservative`
* `Papers.arxiv_2407_12540.test1_mplm106_sixth_order_convergence`

## Source correspondence

* `Izzo_Messina_Pezzella_Vecchio.tex`:
  - Section 4.5:
    `diffusionPDS_isNonnegPDS`, `diffusionPDS_isFullyConservative`, `diffusionPDS_contDiff`,
    `diffusionPDS_isPositivePDS`, `diffusionMatrix_isSymmetric`, `diffusionMatrix_mulVec_ones`,
    `diffusionPDS_rhsVec_eq_diffusionMatrix_mulVec`, `diffusionMatrix_mulVec_eq_interior_boundary`,
    `semidiscrete_diffusion_mass_conservation`, `erratum5LiteralRhs`,
    `erratum5_sign_flip_not_conservative`.

## Formalization Notes

* **Erratum 5 (Section 4.5, line 1166)**: The interior semi-discrete formula
  prints $-(\mathfrak{D}(x_{j+1/2}) - \mathfrak{D}(x_{j-1/2})) v_j(t)$ instead of
  $-(\mathfrak{D}(x_{j+1/2}) + \mathfrak{D}(x_{j-1/2})) v_j(t)$ as written in the Section 4.5
  matrix ODE system (lines 1201–1203). `erratum5LiteralRhs` formalizes the literal printed
  formula and `erratum5_sign_flip_not_conservative` proves that its trajectories fail semi-discrete
  mass conservation whenever `2 ≤ g.nx`, `g.dx ≠ 0`, and `g.diffCoeff (1 * g.dx) ≠ 0`.
-/

public section

open scoped BigOperators ContDiff Matrix

namespace Papers.arxiv_2407_12540

/-! ### Private ODE Positivity and Finite-Sum Helpers -/

section PositivityHelpers

private lemma contDiff_coord {N : ℕ} (i : Fin N) :
    ContDiff ℝ ∞ (fun z : Fin N → ℝ ↦ z i) :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).contDiff

private lemma sum_fin_eq_add {N : ℕ} (f : Fin N → ℝ) (a b : Fin N) (hab : a ≠ b)
    (h0 : ∀ j : Fin N, j ≠ a → j ≠ b → f j = 0) :
    ∑ j : Fin N, f j = f a + f b := by
  rw [← Finset.sum_subset (s₁ := {a, b}) (Finset.subset_univ _)
    (fun j _ hj ↦ h0 j (by simp_all) (by simp_all)),
    Finset.sum_pair hab]

private lemma pos_of_hasDerivWithinAt_ge_mul {T : ℝ} (hT : 0 ≤ T) {y d b : ℝ → ℝ}
    (hy : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt y (d t) (Set.Icc 0 T) t)
    (hb_cont : ContinuousOn b (Set.Icc 0 T))
    (hge : ∀ t ∈ Set.Icc 0 T, b t * y t ≤ d t) (hy0 : 0 < y 0) :
    ∀ t ∈ Set.Icc 0 T, 0 < y t := by
  let clamp : ℝ → ℝ := fun s ↦ max 0 (min T s)
  have hclamp_cont : Continuous clamp :=
    continuous_const.max (continuous_const.min continuous_id)
  have hclamp_mem : ∀ s : ℝ, clamp s ∈ Set.Icc 0 T :=
    fun s ↦ ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  let bExt : ℝ → ℝ := fun s ↦ b (clamp s)
  have hbExt_cont : Continuous bExt := hb_cont.comp_continuous hclamp_cont hclamp_mem
  let F : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, bExt s
  have hF_deriv : ∀ t : ℝ, HasDerivAt F (bExt t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right (hbExt_cont.intervalIntegrable 0 t)
      (hbExt_cont.stronglyMeasurableAtFilter _ _) hbExt_cont.continuousAt
  let φ : ℝ → ℝ := fun t ↦ Real.exp (-F t) * y t
  have hφ_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt φ (Real.exp (-F t) * (d t - b t * y t)) (Set.Icc 0 T) t := by
    intro t ht
    have hb_eq : bExt t = b t := by
      simp [bExt, clamp, min_eq_right ht.2, max_eq_right ht.1]
    have hexp : HasDerivAt (fun s ↦ Real.exp (-F s)) (Real.exp (-F t) * (-b t)) t := by
      simpa [hb_eq] using ((hF_deriv t).neg).exp
    convert hexp.hasDerivWithinAt.mul (hy t ht) using 1
    ring
  have hφ_cont : ContinuousOn φ (Set.Icc 0 T) :=
    fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  have hφ_mono : MonotoneOn φ (Set.Icc 0 T) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 T) hφ_cont
      (fun t ht ↦ (hφ_deriv t (interior_subset ht)).mono interior_subset)
      fun t ht ↦ mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (hge t (interior_subset ht)))
  intro t ht
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  have hφ0 : φ 0 = y 0 := by simp [φ, hF0]
  have hle : y 0 ≤ Real.exp (-F t) * y t := by
    rw [← hφ0]
    exact hφ_mono ⟨le_rfl, hT⟩ ht ht.1
  exact (mul_pos_iff_of_pos_left (Real.exp_pos (-F t))).mp (lt_of_lt_of_le hy0 hle)

private lemma isPositivePDS_of_lower_bound {N : ℕ} (pds : ProdDestruction N)
    (b : Fin N → (Fin N → ℝ) → ℝ) (hb_cont : ∀ i : Fin N, Continuous (b i))
    (hb_bound : ∀ z : Fin N → ℝ, (∀ l, 0 ≤ z l) → ∀ i : Fin N, b i z * z i ≤ pds.rhsVec z i) :
    IsPositivePDS pds where
  pos_of_pos {T} hT {y y₀} hy hy₀ t ht i := by
    have hy' := isODETrajectory_iff.mp hy
    let S : Set ℝ := {s ∈ Set.Icc 0 T | ∃ j : Fin N, y s j ≤ 0}
    by_cases hS : S.Nonempty
    · have hy_cont : ContinuousOn y (Set.Icc 0 T) :=
        fun s hs ↦ (hy'.2 s hs).continuousWithinAt
      have hS_closed : IsClosed S := by
        have hEq : S = ⋃ j : Fin N, (Set.Icc 0 T ∩ (fun s ↦ y s j) ⁻¹' Set.Iic 0) := by
          ext s; simp [S]
        rw [hEq]
        refine isClosed_iUnion_of_finite fun j ↦ ?_
        exact ((continuous_apply j).continuousOn.comp hy_cont
          (Set.mapsTo_univ _ _)).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hS_bdd : BddBelow S := ⟨0, fun _ hs ↦ hs.1.1⟩
      have ht0_mem : sInf S ∈ S := hS_closed.csInf_mem hS hS_bdd
      have ht0_pos : 0 < sInf S := by
        refine lt_of_le_of_ne ht0_mem.1.1 fun h0 ↦ ?_
        rcases ht0_mem.2 with ⟨j, hj⟩
        rw [← h0, congrFun hy'.1 j] at hj
        exact not_le_of_gt (hy₀ j) hj
      have hy_nonneg : ∀ s ∈ Set.Icc 0 (sInf S), ∀ j : Fin N, 0 ≤ y s j := by
        intro s hs j
        by_cases hlt : s < sInf S
        · have hs_not : s ∉ S := notMem_of_lt_csInf hlt hS_bdd
          by_contra hneg
          exact hs_not ⟨⟨hs.1, hs.2.trans ht0_mem.1.2⟩, j, (not_le.mp hneg).le⟩
        · have hseq : s = sInf S := le_antisymm hs.2 (not_lt.mp hlt)
          subst hseq
          have hcont_j : ContinuousWithinAt (fun u ↦ y u j) (Set.Icc 0 T) (sInf S) :=
            (continuous_apply j).continuousAt.comp_continuousWithinAt (hy_cont _ ht0_mem.1)
          have hsub : Set.Ico 0 (sInf S) ⊆ Set.Icc 0 T :=
            fun u hu ↦ ⟨hu.1, hu.2.le.trans ht0_mem.1.2⟩
          have : (nhdsWithin (sInf S) (Set.Ico 0 (sInf S))).NeBot :=
            mem_closure_iff_nhdsWithin_neBot.mp
              (by rw [closure_Ico ht0_pos.ne]; exact ⟨ht0_pos.le, le_rfl⟩)
          refine isClosed_Ici.mem_of_tendsto (hcont_j.mono hsub) ?_
          rw [eventually_nhdsWithin_iff]
          filter_upwards with u hu
          have hu_not : u ∉ S := notMem_of_lt_csInf hu.2 hS_bdd
          by_contra hneg
          exact hu_not ⟨⟨hu.1, hu.2.le.trans ht0_mem.1.2⟩, j, (not_le.mp hneg).le⟩
      have hsub_t0 : Set.Icc 0 (sInf S) ⊆ Set.Icc 0 T :=
        fun s hs ↦ ⟨hs.1, hs.2.trans ht0_mem.1.2⟩
      have hall_pos : ∀ j : Fin N, 0 < y (sInf S) j := by
        intro j
        refine pos_of_hasDerivWithinAt_ge_mul ht0_pos.le
          (fun s hs ↦ ((hasDerivWithinAt_pi.mp (hy'.2 s (hsub_t0 hs))) j).mono hsub_t0)
          ((hb_cont j).comp_continuousOn (hy_cont.mono hsub_t0))
          (fun s hs ↦ hb_bound (y s) (hy_nonneg s hs) j)
          ?_ (sInf S) ⟨ht0_pos.le, le_rfl⟩
        rw [congrFun hy'.1 j]
        exact hy₀ j
      rcases ht0_mem.2 with ⟨j₀, hj₀⟩
      exact False.elim (not_le_of_gt (hall_pos j₀) hj₀)
    · rw [Set.not_nonempty_iff_eq_empty] at hS
      by_contra hneg
      have hmem : t ∈ S := ⟨ht, i, not_lt.mp hneg⟩
      rw [hS] at hmem
      exact hmem

end PositivityHelpers

/-! ### 5. Test 5: Heterogeneous Diffusion PDE, Theorem 4.1, and Erratum 5 -/

section Test5Diffusion

/-- Non-negativity of production and destruction rates for `diffusionPDS g` whenever
`0 ≤ g.diffCoeff x` everywhere. -/
theorem diffusionPDS_isNonnegPDS (g : DiffusionGrid) (hD : ∀ x, 0 ≤ g.diffCoeff x) :
    IsNonnegPDS (diffusionPDS g) where
  nonneg y hy i j := by
    simp only [diffusionPDS_prod, diffusionPDS_dest]
    refine ⟨?_, ?_⟩ <;>
    · split_ifs
      · exact div_nonneg (mul_nonneg (hy _) (hD _)) (sq_nonneg _)
      · exact div_nonneg (mul_nonneg (hy _) (hD _)) (sq_nonneg _)
      · exact le_rfl

/-- Full conservativity of `diffusionPDS g` for any spatial grid `g`. -/
theorem diffusionPDS_isFullyConservative (g : DiffusionGrid) :
    IsFullyConservative (diffusionPDS g) where
  conservative _ _ i j := by
    refine ⟨by simp only [diffusionPDS_prod, diffusionPDS_dest], ?_, ?_⟩
    · simp only [diffusionPDS_prod]
      have hne : ¬ ((i : ℕ) + 1 = (i : ℕ)) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hne]
    · simp only [diffusionPDS_dest]
      have hne : ¬ ((i : ℕ) + 1 = (i : ℕ)) := by omega
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hne]

/-- Smoothness (`ContDiff ℝ ∞`) of all production and destruction entries of `diffusionPDS g`. -/
theorem diffusionPDS_contDiff (g : DiffusionGrid) :
    (∀ i j : Fin (g.nx + 1), ContDiff ℝ ∞ fun z ↦ (diffusionPDS g).prod z i j) ∧
      (∀ i j : Fin (g.nx + 1), ContDiff ℝ ∞ fun z ↦ (diffusionPDS g).dest z i j) := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_⟩
  · simp only [diffusionPDS_prod]
    split_ifs
    · exact ContDiff.div_const (ContDiff.mul (contDiff_coord j) contDiff_const) _
    · exact ContDiff.div_const (ContDiff.mul (contDiff_coord j) contDiff_const) _
    · exact contDiff_const
  · simp only [diffusionPDS_dest]
    split_ifs
    · exact ContDiff.div_const (ContDiff.mul (contDiff_coord i) contDiff_const) _
    · exact ContDiff.div_const (ContDiff.mul (contDiff_coord i) contDiff_const) _
    · exact contDiff_const

private lemma sum_sup_indicator (n : ℕ) (i : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), if (i : ℕ) + 1 = (j : ℕ) then f j else 0) =
      if hi : (i : ℕ) + 1 ≤ n then f ⟨(i : ℕ) + 1, Nat.lt_succ_of_le hi⟩ else 0 := by
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨(i : ℕ) + 1, Nat.lt_succ_of_le hi⟩]
    · simp
    · intro j _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hne
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    have hj := j.isLt
    omega

private lemma sum_sub_indicator (n : ℕ) (i : Fin (n + 1)) (f : Fin (n + 1) → ℝ) :
    (∑ j : Fin (n + 1), if (j : ℕ) + 1 = (i : ℕ) then f j else 0) =
      if hi : 1 ≤ (i : ℕ) then f ⟨(i : ℕ) - 1, by omega⟩ else 0 := by
  split_ifs with hi
  · rw [Finset.sum_eq_single ⟨(i : ℕ) - 1, by omega⟩]
    · simp [show (i : ℕ) - 1 + 1 = (i : ℕ) by omega]
    · intro j _ hne
      refine ite_eq_right_iff.mpr fun h ↦ absurd ?_ hne
      ext
      simp only
      omega
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  · refine Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ ?_
    omega

/-- Strict positivity of continuous trajectories of `diffusionPDS g` whenever
`0 ≤ g.diffCoeff x` everywhere. -/
theorem diffusionPDS_isPositivePDS (g : DiffusionGrid) (hD : ∀ x, 0 ≤ g.diffCoeff x) :
    IsPositivePDS (diffusionPDS g) := by
  refine isPositivePDS_of_lower_bound (diffusionPDS g)
    (fun i _ ↦ -((if (i : ℕ) + 1 ≤ g.nx then g.diffCoeff (((i : ℝ) + 1) * g.dx) else 0) +
      (if 1 ≤ (i : ℕ) then g.diffCoeff ((i : ℝ) * g.dx) else 0)) / g.dx ^ 2)
    (fun _ ↦ continuous_const)
    fun z hz i ↦ ?_
  rw [ProdDestruction.rhsVec_apply]
  have hprod_nonneg : 0 ≤ ∑ j : Fin (g.nx + 1), (diffusionPDS g).prod z i j := by
    refine Finset.sum_nonneg fun j _ ↦ ?_
    simp only [diffusionPDS_prod]
    split_ifs
    · exact div_nonneg (mul_nonneg (hz j) (hD _)) (sq_nonneg _)
    · exact div_nonneg (mul_nonneg (hz j) (hD _)) (sq_nonneg _)
    · exact le_rfl
  have hsplit : ∑ j : Fin (g.nx + 1), (diffusionPDS g).dest z i j =
      (∑ j : Fin (g.nx + 1),
        if (i : ℕ) + 1 = (j : ℕ) then z i * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
        else 0) +
      (∑ j : Fin (g.nx + 1),
        if (j : ℕ) + 1 = (i : ℕ) then z i * g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
        else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [diffusionPDS_dest]
    split_ifs with h1 h2
    · omega
    · ring
    · ring
    · ring
  rw [hsplit, sum_sup_indicator, sum_sub_indicator]
  split_ifs with hi1 hi2
  · have hcast : ((((i : ℕ) - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
      exact_mod_cast (show (i : ℕ) - 1 + 1 = (i : ℕ) by omega)
    rw [hcast]
    have hdiv : -((g.diffCoeff (((i : ℝ) + 1) * g.dx) + g.diffCoeff ((i : ℝ) * g.dx))) /
        g.dx ^ 2 * z i =
        -(z i * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2 +
          z i * g.diffCoeff ((i : ℝ) * g.dx) / g.dx ^ 2) := by ring
    linarith
  · have hdiv : -(g.diffCoeff (((i : ℝ) + 1) * g.dx) + 0) / g.dx ^ 2 * z i =
        -(z i * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2 + 0) := by ring
    linarith
  · have hcast : ((((i : ℕ) - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
      exact_mod_cast (show (i : ℕ) - 1 + 1 = (i : ℕ) by omega)
    rw [hcast]
    have hdiv : -(0 + g.diffCoeff ((i : ℝ) * g.dx)) / g.dx ^ 2 * z i =
        -(0 + z i * g.diffCoeff ((i : ℝ) * g.dx) / g.dx ^ 2) := by ring
    linarith
  · have hdiv : -(0 + 0) / g.dx ^ 2 * z i = 0 := by ring
    linarith

/-- Symmetry $A(\Delta x)^{\mathsf{T}} = A(\Delta x)$ of the tridiagonal diffusion matrix. -/
theorem diffusionMatrix_isSymmetric (g : DiffusionGrid) : (diffusionMatrix g).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, diffusionMatrix_apply g]
  by_cases h1 : (j : ℕ) + 1 = (i : ℕ)
  · have h2 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
    simp [h1, h2]
  · by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
    · simp [h1, h2]
    · by_cases h3 : j = i
      · subst h3; simp
      · have h4 : i ≠ j := Ne.symm h3
        simp [h1, h2, h3, h4]

private lemma diffusionMatrix_mulVec_apply (g : DiffusionGrid) (v : Fin (g.nx + 1) → ℝ)
    (i : Fin (g.nx + 1)) :
    (diffusionMatrix g *ᵥ v) i =
      (if hi : (i : ℕ) + 1 ≤ g.nx then
        g.diffCoeff (((i : ℝ) + 1) * g.dx) *
          (v ⟨(i : ℕ) + 1, Nat.lt_succ_of_le hi⟩ - v i) / g.dx ^ 2
      else 0) +
      (if hi : 1 ≤ (i : ℕ) then
        g.diffCoeff ((i : ℝ) * g.dx) * (v ⟨(i : ℕ) - 1, by omega⟩ - v i) / g.dx ^ 2
      else 0) := by
  simp only [Matrix.mulVec, dotProduct]
  have hsplit : ∑ j : Fin (g.nx + 1), diffusionMatrix g i j * v j =
      (∑ j : Fin (g.nx + 1),
        if (i : ℕ) + 1 = (j : ℕ) then
          g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2 * v j
        else 0) +
      (∑ j : Fin (g.nx + 1),
        if (j : ℕ) + 1 = (i : ℕ) then
          g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2 * v j
        else 0) +
      (∑ j : Fin (g.nx + 1),
        if i = j then
          (-((if (i : ℕ) + 1 ≤ g.nx then g.diffCoeff (((i : ℝ) + 1) * g.dx) else 0) +
            (if 1 ≤ (i : ℕ) then g.diffCoeff ((i : ℝ) * g.dx) else 0)) / g.dx ^ 2) * v j
        else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [diffusionMatrix_apply]
    by_cases h1 : (i : ℕ) + 1 = (j : ℕ)
    · have h2 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
      have h3 : i ≠ j := fun h ↦ by subst h; omega
      simp [h1, h2, h3]
    · by_cases h2 : (j : ℕ) + 1 = (i : ℕ)
      · have h3 : i ≠ j := fun h ↦ by subst h; omega
        simp [h1, h2, h3]
      · by_cases h3 : i = j
        · subst h3; simp
        · simp [h1, h2, h3]
  have hdiag : ∑ j : Fin (g.nx + 1),
      (if i = j then
        (-((if (i : ℕ) + 1 ≤ g.nx then g.diffCoeff (((i : ℝ) + 1) * g.dx) else 0) +
          (if 1 ≤ (i : ℕ) then g.diffCoeff ((i : ℝ) * g.dx) else 0)) / g.dx ^ 2) * v j
      else 0) =
      (-((if (i : ℕ) + 1 ≤ g.nx then g.diffCoeff (((i : ℝ) + 1) * g.dx) else 0) +
        (if 1 ≤ (i : ℕ) then g.diffCoeff ((i : ℝ) * g.dx) else 0)) / g.dx ^ 2) * v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.symm hne
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hsplit, sum_sup_indicator, sum_sub_indicator, hdiag]
  split_ifs with hi1 hi2
  · have hcast : ((((i : ℕ) - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
      exact_mod_cast (show (i : ℕ) - 1 + 1 = (i : ℕ) by omega)
    rw [hcast]; ring
  · ring
  · have hcast : ((((i : ℕ) - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
      exact_mod_cast (show (i : ℕ) - 1 + 1 = (i : ℕ) by omega)
    rw [hcast]; ring
  · ring

/-- Zero row/column sum $A(\Delta x) \bm{e} = \bm{0}$ of the semi-discrete diffusion matrix. -/
theorem diffusionMatrix_mulVec_ones (g : DiffusionGrid) :
    diffusionMatrix g *ᵥ (fun _ ↦ 1) = 0 := by
  ext i
  rw [diffusionMatrix_mulVec_apply g, Pi.zero_apply]
  split_ifs <;> ring

/-- Equivalence `(diffusionPDS g).rhsVec v = diffusionMatrix g *ᵥ v` between the PDS formulation
and the matrix-vector semi-discretization. -/
theorem diffusionPDS_rhsVec_eq_diffusionMatrix_mulVec (g : DiffusionGrid)
    (v : Fin (g.nx + 1) → ℝ) :
    (diffusionPDS g).rhsVec v = diffusionMatrix g *ᵥ v := by
  ext i
  rw [ProdDestruction.rhsVec_apply, diffusionMatrix_mulVec_apply]
  have hsplit : (∑ j : Fin (g.nx + 1), (diffusionPDS g).prod v i j) -
      ∑ j : Fin (g.nx + 1), (diffusionPDS g).dest v i j =
      (∑ j : Fin (g.nx + 1),
        if (i : ℕ) + 1 = (j : ℕ) then
          (v j - v i) * g.diffCoeff (((i : ℝ) + 1) * g.dx) / g.dx ^ 2
        else 0) +
      (∑ j : Fin (g.nx + 1),
        if (j : ℕ) + 1 = (i : ℕ) then
          (v j - v i) * g.diffCoeff (((j : ℝ) + 1) * g.dx) / g.dx ^ 2
        else 0) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [diffusionPDS_prod, diffusionPDS_dest]
    split_ifs with h1 h2
    · omega
    · ring
    · ring
    · ring
  rw [hsplit, sum_sup_indicator, sum_sub_indicator]
  split_ifs with hi1 hi2
  · have hcast : ((((i : ℕ) - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
      exact_mod_cast (show (i : ℕ) - 1 + 1 = (i : ℕ) by omega)
    rw [hcast]; ring
  · ring
  · have hcast : ((((i : ℕ) - 1 : ℕ) : ℝ) + 1) = (i : ℝ) := by
      exact_mod_cast (show (i : ℕ) - 1 + 1 = (i : ℕ) by omega)
    rw [hcast]; ring
  · ring

/-- Entrywise equivalence of `diffusionMatrix g *ᵥ v` with the corrected interior
(`1 ≤ j < g.nx`) and Neumann zero-flux boundary (`j = 0`, `j = g.nx`) finite-volume formulas. -/
theorem diffusionMatrix_mulVec_eq_interior_boundary (g : DiffusionGrid) (hnx : 1 ≤ g.nx)
    (v : Fin (g.nx + 1) → ℝ) :
    ((diffusionMatrix g *ᵥ v) 0 =
        g.diffCoeff (1 * g.dx) * (v ⟨1, Nat.lt_succ_of_le hnx⟩ - v 0) / g.dx ^ 2) ∧
      ((diffusionMatrix g *ᵥ v) (Fin.last g.nx) =
        g.diffCoeff ((g.nx : ℝ) * g.dx) *
          (v ⟨g.nx - 1, by omega⟩ - v (Fin.last g.nx)) / g.dx ^ 2) ∧
      ∀ (j : Fin (g.nx + 1)) (hj1 : 1 ≤ (j : ℕ)) (hj2 : (j : ℕ) < g.nx),
        (diffusionMatrix g *ᵥ v) j =
          (g.diffCoeff (((j : ℝ) + 1) * g.dx) * v ⟨(j : ℕ) + 1, Nat.add_lt_add_right hj2 1⟩ -
            (g.diffCoeff (((j : ℝ) + 1) * g.dx) + g.diffCoeff ((j : ℝ) * g.dx)) * v j +
            g.diffCoeff ((j : ℝ) * g.dx) * v ⟨(j : ℕ) - 1, by omega⟩) / g.dx ^ 2 := by
  have h0_sup : ((0 : Fin (g.nx + 1)) : ℕ) + 1 ≤ g.nx := by simp; omega
  have h0_sub : ¬ (1 ≤ ((0 : Fin (g.nx + 1)) : ℕ)) := by simp
  have hl_sup : ¬ (((Fin.last g.nx : Fin (g.nx + 1)) : ℕ) + 1 ≤ g.nx) := by simp
  have hl_sub : 1 ≤ ((Fin.last g.nx : Fin (g.nx + 1)) : ℕ) := by simp; omega
  refine ⟨?_, ?_, fun j hj1 hj2 ↦ ?_⟩
  · rw [diffusionMatrix_mulVec_apply, dite_eq_left h0_sup, dite_eq_right h0_sub]
    simp
  · rw [diffusionMatrix_mulVec_apply, dite_eq_right hl_sup, dite_eq_left hl_sub]
    simp
  · rw [diffusionMatrix_mulVec_apply, dite_eq_left (by omega), dite_eq_left hj1]
    ring

private lemma sum_diffusionMatrix_mulVec_eq_zero (g : DiffusionGrid) (v : Fin (g.nx + 1) → ℝ) :
    ∑ j : Fin (g.nx + 1), (diffusionMatrix g *ᵥ v) j = 0 := by
  calc ∑ j : Fin (g.nx + 1), (diffusionMatrix g *ᵥ v) j
      = ∑ j : Fin (g.nx + 1), ∑ l : Fin (g.nx + 1), diffusionMatrix g j l * v l := rfl
    _ = ∑ l : Fin (g.nx + 1), (∑ j : Fin (g.nx + 1), diffusionMatrix g l j) * v l := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hsymm := congrFun (congrFun (diffusionMatrix_isSymmetric g) l) j
        simp only [Matrix.transpose_apply] at hsymm
        rw [hsymm]
    _ = 0 := by
        refine Finset.sum_eq_zero fun l _ ↦ ?_
        have hrow : ∑ j : Fin (g.nx + 1), diffusionMatrix g l j = 0 := by
          simpa [Matrix.mulVec, dotProduct] using congrFun (diffusionMatrix_mulVec_ones g) l
        rw [hrow, zero_mul]

/-- Theorem 4.1:
semi-discrete finite-volume mass conservation
$\Delta x \sum_{j=0}^{N_x} v_j(t) = \Delta x \sum_{j=0}^{N_x} f(x_j)$ for all $t \in [0, T]$. -/
theorem semidiscrete_diffusion_mass_conservation (g : DiffusionGrid) {T : ℝ} (hT : 0 ≤ T)
    {v : ℝ → Fin (g.nx + 1) → ℝ} {f_grid : Fin (g.nx + 1) → ℝ}
    (hv0 : v 0 = f_grid)
    (hv_deriv : ∀ t ∈ Set.Icc 0 T,
      HasDerivWithinAt v (diffusionMatrix g *ᵥ v t) (Set.Icc 0 T) t) :
    ∀ t ∈ Set.Icc 0 T,
      g.dx * ∑ j : Fin (g.nx + 1), v t j = g.dx * ∑ j : Fin (g.nx + 1), f_grid j := by
  let M : ℝ → ℝ := fun t ↦ g.dx * ∑ j : Fin (g.nx + 1), v t j
  have hM_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivWithinAt M 0 (Set.Icc 0 T) t := by
    intro t ht
    have hcomp : ∀ j ∈ Finset.univ,
        HasDerivWithinAt (fun s ↦ v s j) ((diffusionMatrix g *ᵥ v t) j) (Set.Icc 0 T) t :=
      fun j _ ↦ (hasDerivWithinAt_pi.mp (hv_deriv t ht)) j
    have hsum_deriv := (HasDerivWithinAt.fun_sum hcomp).const_mul g.dx
    rwa [sum_diffusionMatrix_mulVec_eq_zero, mul_zero] at hsum_deriv
  intro t ht
  have hle : ‖M t - M 0‖ ≤ 0 * ‖t - 0‖ :=
    (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hM_deriv
      (fun _ _ ↦ by simp) ⟨le_rfl, hT⟩ ht
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero] at hle
  simpa [M, hv0] using hle

/-- Literal right-hand side of the Section 4.5 semi-discrete scheme (lines 1166–1171)
with the misprinted minus sign $-(\mathfrak{D}(x_{j+1/2}) - \mathfrak{D}(x_{j-1/2})) v_j$ at
interior cells (Erratum 5). -/
@[expose, nolint defsWithUnderscore]
noncomputable def erratum5LiteralRhs (g : DiffusionGrid) (v : Fin (g.nx + 1) → ℝ)
    (i : Fin (g.nx + 1)) : ℝ :=
  if h0 : (i : ℕ) = 0 then
    if hi : 1 ≤ g.nx then
      g.diffCoeff (1 * g.dx) * (v ⟨1, Nat.lt_succ_of_le hi⟩ - v 0) / g.dx ^ 2
    else 0
  else if hnx : (i : ℕ) = g.nx then
    if hi : 1 ≤ g.nx then
      g.diffCoeff ((g.nx : ℝ) * g.dx) * (v ⟨g.nx - 1, by omega⟩ - v i) / g.dx ^ 2
    else 0
  else
    (g.diffCoeff (((i : ℝ) + 1) * g.dx) * v ⟨(i : ℕ) + 1, by have := i.2; omega⟩ -
      (g.diffCoeff (((i : ℝ) + 1) * g.dx) - g.diffCoeff ((i : ℝ) * g.dx)) * v i +
      g.diffCoeff ((i : ℝ) * g.dx) * v ⟨(i : ℕ) - 1, by omega⟩) / g.dx ^ 2

/-- Definitional unfolding of `erratum5LiteralRhs`. -/
lemma erratum5LiteralRhs_def (g : DiffusionGrid) (v : Fin (g.nx + 1) → ℝ) :
    erratum5LiteralRhs g v = fun (i : Fin (g.nx + 1)) ↦
      if h0 : (i : ℕ) = 0 then
        if hi : 1 ≤ g.nx then
          g.diffCoeff (1 * g.dx) * (v ⟨1, Nat.lt_succ_of_le hi⟩ - v 0) / g.dx ^ 2
        else 0
      else if hnx : (i : ℕ) = g.nx then
        if hi : 1 ≤ g.nx then
          g.diffCoeff ((g.nx : ℝ) * g.dx) * (v ⟨g.nx - 1, by omega⟩ - v i) / g.dx ^ 2
        else 0
      else
        (g.diffCoeff (((i : ℝ) + 1) * g.dx) * v ⟨(i : ℕ) + 1, by have := i.2; omega⟩ -
          (g.diffCoeff (((i : ℝ) + 1) * g.dx) - g.diffCoeff ((i : ℝ) * g.dx)) * v i +
          g.diffCoeff ((i : ℝ) * g.dx) * v ⟨(i : ℕ) - 1, by omega⟩) / g.dx ^ 2 := rfl

/-- Coordinate evaluation of `erratum5LiteralRhs`. -/
@[simp, grind =] lemma erratum5LiteralRhs_apply (g : DiffusionGrid) (v : Fin (g.nx + 1) → ℝ)
    (i : Fin (g.nx + 1)) :
    erratum5LiteralRhs g v i =
      if h0 : (i : ℕ) = 0 then
        if hi : 1 ≤ g.nx then
          g.diffCoeff (1 * g.dx) * (v ⟨1, Nat.lt_succ_of_le hi⟩ - v 0) / g.dx ^ 2
        else 0
      else if hnx : (i : ℕ) = g.nx then
        if hi : 1 ≤ g.nx then
          g.diffCoeff ((g.nx : ℝ) * g.dx) * (v ⟨g.nx - 1, by omega⟩ - v i) / g.dx ^ 2
        else 0
      else
        (g.diffCoeff (((i : ℝ) + 1) * g.dx) * v ⟨(i : ℕ) + 1, by have := i.2; omega⟩ -
          (g.diffCoeff (((i : ℝ) + 1) * g.dx) - g.diffCoeff ((i : ℝ) * g.dx)) * v i +
          g.diffCoeff ((i : ℝ) * g.dx) * v ⟨(i : ℕ) - 1, by omega⟩) / g.dx ^ 2 := rfl

/-- Erratum 5 disproof: whenever `2 ≤ g.nx`, `g.dx ≠ 0`, and `g.diffCoeff (1 * g.dx) ≠ 0`, the
literal interior formula of Section 4.5 (line 1166, `erratum5LiteralRhs`) fails semi-discrete
mass conservation along a smooth ODE trajectory on `[0, 1]`. -/
theorem erratum5_sign_flip_not_conservative (g : DiffusionGrid) (hnx : 2 ≤ g.nx)
    (hdx : g.dx ≠ 0) (hD1 : g.diffCoeff (1 * g.dx) ≠ 0) :
    ∃ (v : ℝ → Fin (g.nx + 1) → ℝ) (f_grid : Fin (g.nx + 1) → ℝ),
      v 0 = f_grid ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1,
          HasDerivWithinAt v (erratum5LiteralRhs g (v t)) (Set.Icc 0 1) t) ∧
        ¬ ∀ t ∈ Set.Icc (0 : ℝ) 1,
          g.dx * ∑ j : Fin (g.nx + 1), v t j = g.dx * ∑ j : Fin (g.nx + 1), f_grid j := by
  let L : (Fin (g.nx + 1) → ℝ) →ₗ[ℝ] (Fin (g.nx + 1) → ℝ) :=
    { toFun := erratum5LiteralRhs g
      map_add' := fun u w ↦ by
        ext i; simp only [erratum5LiteralRhs_apply, Pi.add_apply]; split_ifs <;> ring
      map_smul' := fun c u ↦ by
        ext i; simp only [erratum5LiteralRhs_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        split_ifs <;> ring }
  let Lc : (Fin (g.nx + 1) → ℝ) →L[ℝ] (Fin (g.nx + 1) → ℝ) := L.toContinuousLinearMap
  let f_grid : Fin (g.nx + 1) → ℝ := Pi.single ⟨1, by omega⟩ 1
  let v : ℝ → Fin (g.nx + 1) → ℝ := fun t ↦ NormedSpace.exp (t • Lc) f_grid
  have hv0 : v 0 = f_grid := by simp [v]
  refine ⟨v, f_grid, hv0, ?_, ?_⟩
  · intro t _
    have hexp_comm : NormedSpace.exp (t • Lc) * Lc = Lc * NormedSpace.exp (t • Lc) :=
      ((Commute.refl Lc).smul_right t).exp_right.symm.eq
    have hd := (hasDerivAt_exp_smul_const Lc t).clm_apply (hasDerivAt_const t f_grid)
    rw [hexp_comm] at hd
    simpa [v, Lc, L] using hd.hasDerivWithinAt
  · intro hcons
    let M : ℝ → ℝ := fun t ↦ g.dx * ∑ j : Fin (g.nx + 1), v t j
    have hv0_deriv : HasDerivWithinAt v (erratum5LiteralRhs g f_grid) (Set.Icc 0 1) 0 := by
      have hd := (hasDerivAt_exp_smul_const Lc 0).clm_apply (hasDerivAt_const 0 f_grid)
      simpa [v, Lc, L] using hd.hasDerivWithinAt
    let c : ℝ := g.dx * ∑ j : Fin (g.nx + 1), erratum5LiteralRhs g f_grid j
    have hM_deriv_rhs : HasDerivWithinAt M c (Set.Icc 0 1) 0 :=
      (HasDerivWithinAt.fun_sum fun j _ ↦ (hasDerivWithinAt_pi.mp hv0_deriv) j).const_mul g.dx
    have hc_zero : c = 0 := by
      by_contra hc_ne
      have hbound := hM_deriv_rhs.isLittleO.bound (half_pos (abs_pos.mpr hc_ne))
      have hnhds : (nhdsWithin (0 : ℝ) (Set.Ioc 0 1)).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp
          (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
      have hev : ∀ᶠ x in nhdsWithin (0 : ℝ) (Set.Ioc 0 1),
          x ∈ Set.Ioc (0 : ℝ) 1 ∧ ‖M x - M 0 - (x - 0) • c‖ ≤ (|c| / 2) * ‖x - 0‖ :=
        Filter.Eventually.and self_mem_nhdsWithin
          (hbound.filter_mono (nhdsWithin_mono 0 Set.Ioc_subset_Icc_self))
      obtain ⟨x, hx_ioc, hx_le⟩ := hev.exists
      have hMx : M x = M 0 := by
        dsimp [M]; rw [hcons x ⟨hx_ioc.1.le, hx_ioc.2⟩, hv0]
      rw [hMx, sub_self, zero_sub, sub_zero, smul_eq_mul, norm_neg, Real.norm_eq_abs,
        Real.norm_eq_abs, abs_mul, abs_of_pos hx_ioc.1] at hx_le
      nlinarith [hx_ioc.1, abs_pos.mpr hc_ne]
    have hsum_diff : ∑ j : Fin (g.nx + 1),
        (erratum5LiteralRhs g f_grid j - (diffusionMatrix g *ᵥ f_grid) j) =
        2 * g.diffCoeff (1 * g.dx) / g.dx ^ 2 := by
      rw [Finset.sum_eq_single ⟨1, by omega⟩]
      · have h1_lt : (1 : ℕ) < g.nx := by omega
        have hmat := (diffusionMatrix_mulVec_eq_interior_boundary g (by omega) f_grid).2.2
          ⟨1, by omega⟩ le_rfl h1_lt
        rw [erratum5LiteralRhs_apply, dite_eq_right (by simp),
          dite_eq_right (by simp; omega), hmat]
        simp only [f_grid, Pi.single_apply, Fin.ext_iff]
        norm_num; ring
      · intro j _ hne
        have hj1 : (j : ℕ) ≠ 1 := fun h1 ↦ hne (Fin.ext h1)
        by_cases hj0 : (j : ℕ) = 0
        · have hj_eq : j = 0 := Fin.ext hj0
          subst hj_eq
          have hmat := (diffusionMatrix_mulVec_eq_interior_boundary g (by omega) f_grid).1
          rw [erratum5LiteralRhs_apply,
            dite_eq_left (by simp : ((0 : Fin (g.nx + 1)) : ℕ) = 0),
            dite_eq_left (by omega : 1 ≤ g.nx), hmat, sub_self]
        · by_cases hjl : (j : ℕ) = g.nx
          · have hj_eq : j = Fin.last g.nx := Fin.ext hjl
            subst hj_eq
            have hmat := (diffusionMatrix_mulVec_eq_interior_boundary g (by omega) f_grid).2.1
            rw [erratum5LiteralRhs_apply, dite_eq_right (by simp; omega),
              dite_eq_left (by simp : ((Fin.last g.nx : Fin (g.nx + 1)) : ℕ) = g.nx),
              dite_eq_left (by omega : 1 ≤ g.nx), hmat, sub_self]
          · have hmat := (diffusionMatrix_mulVec_eq_interior_boundary g (by omega) f_grid).2.2
              j (by omega) (by omega)
            rw [erratum5LiteralRhs_apply, dite_eq_right hj0, dite_eq_right hjl, hmat]
            have hfj : f_grid j = 0 := by simp [f_grid, Fin.ext_iff, hj1]
            rw [hfj]; ring
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ _))
    have hsum_err : ∑ j : Fin (g.nx + 1), erratum5LiteralRhs g f_grid j =
        2 * g.diffCoeff (1 * g.dx) / g.dx ^ 2 := by
      have hsub_eq : (∑ j : Fin (g.nx + 1), erratum5LiteralRhs g f_grid j) -
          ∑ j : Fin (g.nx + 1), (diffusionMatrix g *ᵥ f_grid) j =
          2 * g.diffCoeff (1 * g.dx) / g.dx ^ 2 := by
        rw [← Finset.sum_sub_distrib]; exact hsum_diff
      rw [sum_diffusionMatrix_mulVec_eq_zero] at hsub_eq
      linarith
    have huniq : g.dx * (2 * g.diffCoeff (1 * g.dx) / g.dx ^ 2) = 0 := by
      change g.dx * ∑ j : Fin (g.nx + 1), erratum5LiteralRhs g f_grid j = 0 at hc_zero
      rwa [hsum_err] at hc_zero
    have hprod : g.dx * (2 * g.diffCoeff (1 * g.dx) / g.dx ^ 2) =
        2 * g.diffCoeff (1 * g.dx) / g.dx := by
      field_simp [hdx]
    rw [hprod] at huniq
    exact hD1 (by linarith [(div_eq_zero_iff.mp huniq).resolve_right hdx])

end Test5Diffusion


/-- End-to-end sixth-order convergence instantiation of `mplm106Tree` on `test1PDS 5` over
`[0, 2]` with exact starting values sampled from `test1Traj 5 0.9 0.1`. -/
theorem test1_mplm106_sixth_order_convergence :
    ∃ C ≥ 0, ∃ h₀ > 0, ∀ h : ℝ, 0 < h → h ≤ h₀ → ∀ n : ℕ, (n : ℝ) * h ≤ 2 →
      ‖test1Traj 5 0.9 0.1 ((n : ℝ) * h) -
        mplm106.mplmIterate (test1PDS 5) h
          (fun _ x ↦ sigmaEmbedding (test1PDS 5) mplm106Tree h (sliceHistory x))
          (fun m : Fin 10 ↦ test1Traj 5 0.9 0.1 ((m : ℝ) * h)) n‖ ≤ C * h ^ 6 := by
  have _hnn : IsNonnegPDS (test1PDS 5) := test1PDS_isNonnegPDS (by norm_num)
  have _hfc : IsFullyConservative (test1PDS 5) := test1PDS_isFullyConservative 5
  have _hpos : IsPositivePDS (test1PDS 5) := test1PDS_isPositivePDS (by norm_num)
  have hinit_eq : (![(0.9 : ℝ), 0.1] : Fin 2 → ℝ) = test1Init := by
    ext i; fin_cases i <;> norm_num [test1Init_apply]
  have hy : (test1PDS 5).IsODETrajectory (test1Traj 5 0.9 0.1) test1Init (Set.Icc 0 2) := by
    rw [← hinit_eq]
    exact test1Traj_isODETrajectory (by norm_num) (Set.Icc 0 2)
  obtain ⟨hprod, hdest⟩ := test1PDS_contDiff 5
  exact mplmIterate_convergence_mplm106 (test1PDS 5) (T := 2) (by norm_num) hy test1Init_pos
    (fun i j ↦ (hprod i j).contDiffOn.of_le (by decide))
    (fun i j ↦ (hdest i j).contDiffOn.of_le (by decide))
    (fun h (m : Fin 10) ↦ test1Traj 5 0.9 0.1 ((m : ℝ) * h))
    (C_init := 0) (h_init := 2 / 9) le_rfl (by norm_num)
    (fun h hh0 _ m i ↦ test1Traj_pos (by norm_num) (by norm_num) (by norm_num)
      (mul_nonneg (Nat.cast_nonneg _) hh0.le) i)
    (fun h hh0 hh_le m ↦ by
      have hm_le : (m : ℝ) * h ≤ 2 := by
        have hm10 : (m : ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_lt_succ m.2
        nlinarith
      exact continuous_mass_conservation_of_isPositivePDS (test1PDS 5) (by norm_num) hy
        test1Init_pos ((m : ℝ) * h) ⟨mul_nonneg (Nat.cast_nonneg _) hh0.le, hm_le⟩)
    (fun _ _ _ m ↦ by simp)

end Papers.arxiv_2407_12540
