module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Rose, "Gaussian upper heat kernel
   bounds and Faber-Krahn inequalities on graphs", arXiv:2410.11715,
   https://arxiv.org/abs/2410.11715v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11715.GaussianUpperBounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Scaling Counterexample on $\mathbb{Z}$ to the Un-Repaired General Upper Bound

This module constructs an explicit genuine-carrier counterexample on the integer lattice
$\mathbb{Z}$ under joint edge-weight and measure scaling $(b, m) \mapsto (\lambda b, \lambda m)$
refuting the displayed denominator $(\sqrt{a_x a_y} \, (t \wedge R_2^2))^{n_{xy} / 2}$ of Theorem
6.2 (`main.tex:2095–2118`) when $n_x \ne n_y$, under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2410_11715.exists_counterexample_upperboundgeneral_unrepaired_int`
- `Papers.arxiv_2410_11715.exists_counterexample_upperboundgeneral_unrepaired_int_gamma`

## Source correspondence & errata

Witnesses the erratum documented in `GaussianUpperBounds`: in `main.tex:2105`
(`arXiv:2410.11715v1`), replacing $a_x^{n_x / 4} a_y^{n_y / 4}$ by
$(\sqrt{a_x a_y})^{n_{xy} / 2}$ with $n_{xy} = (n_x + n_y) / 2$ breaks invariance under joint
scaling $(b, m) \mapsto (\lambda b, \lambda m)$ when $n_x \ne n_y$ (here $n_x = 1, n_y = 3$).
-/

public section

namespace Papers.arxiv_2410_11715

open WeightedGraph

/-! ### Scaling Counterexample on $\mathbb{Z}$ for Unequal Dimensions $n_x \ne n_y$ -/

private lemma abs_sub_int_eq_one_iff (j k : ℤ) : |j - k| = 1 ↔ k = j - 1 ∨ k = j + 1 := by
  rw [abs_eq (by norm_num : (0 : ℤ) ≤ 1)]; omega

private lemma scaled_int_isIntrinsicPathMetric {lam : ℝ} (hlam : 0 < lam) :
    IsIntrinsicPathMetric (fun j k ↦ lam * intGraphWeight j k) (fun _ ↦ lam) intDist ∧
      jumpSize (fun j k ↦ lam * intGraphWeight j k) intDist = 1 := by
  let b_lam : ℤ → ℤ → ℝ := fun j k ↦ lam * intGraphWeight j k
  let m_lam : ℤ → ℝ := fun _ ↦ lam
  have hb_lam : IsGraphWeight b_lam :=
    ⟨fun j k ↦ mul_nonneg hlam.le (isGraphWeight_intGraphWeight.nonneg j k),
      fun j k ↦ by dsimp [b_lam]; rw [isGraphWeight_intGraphWeight.symm],
      fun j ↦ by dsimp [b_lam]; rw [isGraphWeight_intGraphWeight.diag, mul_zero],
      fun j ↦ (isGraphWeight_intGraphWeight.summable j).mul_left lam⟩
  have hfin_lam : IsLocallyFiniteWeight b_lam := fun j ↦
    (isLocallyFiniteWeight_intGraphWeight j).subset fun k hk ↦ right_ne_zero_of_mul hk
  have hsupp_eq : supportGraph b_lam hb_lam =
      supportGraph intGraphWeight isGraphWeight_intGraphWeight := by
    ext j k
    simp only [supportGraph_adj, b_lam, mul_pos_iff_of_pos_left hlam]
  have hdeg_lam : weightedDegree b_lam = m_lam := by
    ext j
    rw [weightedDegree_def]
    dsimp only [b_lam, m_lam]
    rw [tsum_mul_left, ← weightedDegree_def, weightedDegree_intGraphWeight, mul_one]
  have hconn_lam : (supportGraph b_lam hb_lam).Connected :=
    hsupp_eq ▸ connected_supportGraph_intGraphWeight
  have hdist_eq : combinatorialDist b_lam hb_lam = intDist := by
    rw [← combinatorialDist_intGraphWeight, combinatorialDist_def, combinatorialDist_def]
    congr 1
  have hG_norm := isIntrinsicPathMetric_normalizing hb_lam hfin_lam hconn_lam
  have hS_eq := jumpSize_combinatorialDist_eq_one hb_lam hconn_lam
  rw [hdeg_lam, hdist_eq] at hG_norm
  rw [hdist_eq] at hS_eq
  exact ⟨hG_norm, hS_eq⟩

private lemma scaled_int_dirichletEigenvalue_eq {lam : ℝ} (hlam : 0 < lam) (U : Set ℤ) :
    dirichletEigenvalue (fun j k ↦ lam * intGraphWeight j k) (fun _ ↦ lam) U =
      dirichletEigenvalue intGraphWeight (fun _ ↦ 1) U := by
  rw [dirichletEigenvalue_def, dirichletEigenvalue_def]
  congr 1; ext r
  refine ⟨fun ⟨φ, hφ, hsupp, hr⟩ ↦ ⟨φ, hφ, hsupp, ?_⟩,
    fun ⟨φ, hφ, hsupp, hr⟩ ↦ ⟨φ, hφ, hsupp, ?_⟩⟩
  · have hform : schrodingerForm (fun j k ↦ lam * intGraphWeight j k) 0 φ =
        lam * schrodingerForm intGraphWeight 0 φ := by
      rw [schrodingerForm_zero_pot_eq intGraphWeight φ,
        schrodingerForm_zero_pot_eq (fun j k ↦ lam * intGraphWeight j k) φ]
      have htsum : (∑' p : ℤ × ℤ, (lam * intGraphWeight p.1 p.2) * (φ p.1 - φ p.2) ^ 2) =
          lam * ∑' p : ℤ × ℤ, intGraphWeight p.1 p.2 * (φ p.1 - φ p.2) ^ 2 := by
        simp_rw [mul_assoc]; exact tsum_mul_left
      rw [htsum]; ring
    have hnorm : weightedNormSq (fun _ : ℤ ↦ lam) φ =
        lam * weightedNormSq (fun _ : ℤ ↦ (1 : ℝ)) φ := by
      rw [weightedNormSq_def, weightedNormSq_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hform, hnorm, mul_div_mul_left _ _ hlam.ne'] at hr
    exact hr
  · have hform : schrodingerForm (fun j k ↦ lam * intGraphWeight j k) 0 φ =
        lam * schrodingerForm intGraphWeight 0 φ := by
      rw [schrodingerForm_zero_pot_eq intGraphWeight φ,
        schrodingerForm_zero_pot_eq (fun j k ↦ lam * intGraphWeight j k) φ]
      have htsum : (∑' p : ℤ × ℤ, (lam * intGraphWeight p.1 p.2) * (φ p.1 - φ p.2) ^ 2) =
          lam * ∑' p : ℤ × ℤ, intGraphWeight p.1 p.2 * (φ p.1 - φ p.2) ^ 2 := by
        simp_rw [mul_assoc]; exact tsum_mul_left
      rw [htsum]; ring
    have hnorm : weightedNormSq (fun _ : ℤ ↦ lam) φ =
        lam * weightedNormSq (fun _ : ℤ ↦ (1 : ℝ)) φ := by
      rw [weightedNormSq_def, weightedNormSq_def, Finset.mul_sum]
      exact Finset.sum_congr rfl fun z _ ↦ by ring
    rw [hform, hnorm, mul_div_mul_left _ _ hlam.ne']
    exact hr

private lemma dirichletEigenvalue_pos_of_finite_int {U : Finset ℤ} (hU : U.Nonempty) :
    0 < dirichletEigenvalue intGraphWeight (fun _ ↦ 1) (U : Set ℤ) := by
  let M : ℕ := U.sup' hU fun z ↦ z.natAbs
  let c : ℝ := 1 / (16 * (U.card : ℝ) * ((M : ℝ) + 1) ^ 2)
  have hcard_pos : 0 < (U.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hU)
  have hc_pos : 0 < c := by dsimp [c]; positivity
  refine lt_of_lt_of_le hc_pos
    (le_dirichletEigenvalue (fun _ ↦ zero_lt_one) (Finset.coe_nonempty.mpr hU) fun φ hsupp ↦ ?_)
  have hφ_supp_U : φ.support ⊆ U := Finset.coe_subset.mp hsupp
  have hφ_out : ∀ z : ℤ, M < z.natAbs → φ z = 0 := by
    intro z hz
    refine Finsupp.notMem_support_iff.mp fun hmem ↦ ?_
    exact not_lt_of_ge (Finset.le_sup' (fun w : ℤ ↦ w.natAbs) (hφ_supp_U hmem)) hz
  have hstep_sq : ∀ z : ℤ, (φ (z + 1) - φ z) ^ 2 ≤
      4 * schrodingerForm intGraphWeight 0 φ := fun z ↦ by
    rw [schrodingerForm_zero_pot_eq intGraphWeight φ]
    have hsum : Summable (fun p : ℤ × ℤ ↦ intGraphWeight p.1 p.2 * (φ p.1 - φ p.2) ^ 2) :=
      (summable_prod_edge_diff isGraphWeight_intGraphWeight
        (inFormalDomain_finsupp intGraphWeight φ) φ).congr fun p ↦ by ring
    have hle := hsum.le_tsum (z + 1, z) fun p _ ↦
      mul_nonneg (isGraphWeight_intGraphWeight.nonneg p.1 p.2) (sq_nonneg _)
    have hw : intGraphWeight (z + 1) z = 1 / 2 := by
      rw [intGraphWeight_def]
      simp
    dsimp only at hle
    rw [hw] at hle
    linarith
  have hQ_nn : 0 ≤ schrodingerForm intGraphWeight 0 φ :=
    schrodingerForm_zero_pot_nonneg isGraphWeight_intGraphWeight φ
  have hpoint_sq : ∀ z ∈ U, (φ z) ^ 2 ≤
      16 * ((M : ℝ) + 1) ^ 2 * schrodingerForm intGraphWeight 0 φ := by
    intro z hzU
    have hz_le : z.natAbs ≤ M := Finset.le_sup' (fun w : ℤ ↦ w.natAbs) hzU
    let K : ℕ := (z + (M : ℤ) + 1).toNat
    have hK_eq : (-(M : ℤ) - 1) + (K : ℤ) = z := by omega
    have hstart0 : φ (-(M : ℤ) - 1) = 0 := hφ_out (-(M : ℤ) - 1) (by omega)
    have htele : φ z = ∑ i ∈ Finset.range K,
        (φ ((-(M : ℤ) - 1) + ((i : ℤ) + 1)) - φ ((-(M : ℤ) - 1) + (i : ℤ))) := by
      have ht := Finset.sum_range_sub (fun i : ℕ ↦ φ ((-(M : ℤ) - 1) + (i : ℤ))) K
      push_cast at ht
      rw [add_zero, hstart0, sub_zero, hK_eq] at ht
      exact ht.symm
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range K)
      (fun _ ↦ (1 : ℝ))
      (fun i ↦ φ ((-(M : ℤ) - 1) + ((i : ℤ) + 1)) - φ ((-(M : ℤ) - 1) + (i : ℤ)))
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at hcs
    rw [← htele] at hcs
    have hsum_steps : ∑ i ∈ Finset.range K,
        (φ ((-(M : ℤ) - 1) + ((i : ℤ) + 1)) - φ ((-(M : ℤ) - 1) + (i : ℤ))) ^ 2 ≤
        (K : ℝ) * (4 * schrodingerForm intGraphWeight 0 φ) := by
      calc ∑ i ∈ Finset.range K,
            (φ ((-(M : ℤ) - 1) + ((i : ℤ) + 1)) - φ ((-(M : ℤ) - 1) + (i : ℤ))) ^ 2
          ≤ ∑ _i ∈ Finset.range K, (4 * schrodingerForm intGraphWeight 0 φ) :=
            Finset.sum_le_sum fun i _ ↦ by
              simpa [add_assoc] using hstep_sq ((-(M : ℤ) - 1) + (i : ℤ))
        _ = (K : ℝ) * (4 * schrodingerForm intGraphWeight 0 φ) := by simp
    have hK_real : (K : ℝ) ≤ 2 * ((M : ℝ) + 1) := by
      have hk_nat : K ≤ 2 * (M + 1) := by omega
      exact_mod_cast hk_nat
    calc (φ z) ^ 2
        ≤ (K : ℝ) * ((K : ℝ) * (4 * schrodingerForm intGraphWeight 0 φ)) :=
          hcs.trans (mul_le_mul_of_nonneg_left hsum_steps (Nat.cast_nonneg K))
      _ ≤ (2 * ((M : ℝ) + 1)) * ((2 * ((M : ℝ) + 1)) *
            (4 * schrodingerForm intGraphWeight 0 φ)) :=
          mul_le_mul hK_real (mul_le_mul_of_nonneg_right hK_real (by positivity))
            (by positivity) (by positivity)
      _ = 16 * ((M : ℝ) + 1) ^ 2 * schrodingerForm intGraphWeight 0 φ := by ring
  have hnorm_le : weightedNormSq (fun _ : ℤ ↦ (1 : ℝ)) φ ≤
      (16 * (U.card : ℝ) * ((M : ℝ) + 1) ^ 2) * schrodingerForm intGraphWeight 0 φ := by
    rw [weightedNormSq_def]
    calc ∑ z ∈ φ.support, (1 : ℝ) * (φ z) ^ 2
        ≤ ∑ z ∈ U, (1 : ℝ) * (φ z) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hφ_supp_U fun _ _ _ ↦ by positivity
      _ ≤ ∑ _z ∈ U, 16 * ((M : ℝ) + 1) ^ 2 * schrodingerForm intGraphWeight 0 φ :=
          Finset.sum_le_sum fun z hz ↦ by simpa only [one_mul] using hpoint_sq z hz
      _ = (16 * (U.card : ℝ) * ((M : ℝ) + 1) ^ 2) * schrodingerForm intGraphWeight 0 φ := by
          simp; ring
  have hmul := mul_le_mul_of_nonneg_left hnorm_le hc_pos.le
  refine hmul.trans_eq ?_
  dsimp only [c]
  field_simp [hcard_pos.ne']

private lemma scaled_int_heatKernel_lower_bound {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    ((Real.exp (-t / 2) - Real.exp (-2 * t)) / 3) / lam ≤
      minimalHeatKernel (fun j k ↦ lam * intGraphWeight j k) (fun _ ↦ lam) t 0 1 := by
  let b_lam : ℤ → ℤ → ℝ := fun j k ↦ lam * intGraphWeight j k
  let m_lam : ℤ → ℝ := fun _ ↦ lam
  have hb_lam : IsGraphWeight b_lam := (scaled_int_isIntrinsicPathMetric hlam).1.hb
  have hm_lam : ∀ z : ℤ, 0 < m_lam z := fun _ ↦ hlam
  let U : Finset ℤ := {0, 1}
  have h0U : (0 : ℤ) ∈ U := by simp [U]
  have h1U : (1 : ℤ) ∈ U := by simp [U]
  let u : ℝ → ℤ → ℝ := fun s z ↦ dirichletHeatKernel b_lam m_lam U s 1 z
  let sub : ℝ → ℤ → ℝ := fun s z ↦
    if z = 0 then (Real.exp (-s / 2) - Real.exp (-2 * s)) / (3 * lam)
    else if z = 1 then (Real.exp (-s / 2) + 2 * Real.exp (-2 * s)) / (3 * lam)
    else 0
  let w : ℝ → ℤ → ℝ := fun s z ↦ u s z - sub s z
  have hlap_sub : ∀ s : ℝ,
      (m_lam 0)⁻¹ * formalLaplacian b_lam (sub s) 0 =
        sub s 0 - (1 / 2) * sub s 1 ∧
      (m_lam 1)⁻¹ * formalLaplacian b_lam (sub s) 1 =
        sub s 1 - (1 / 2) * sub s 0 := fun s ↦ by
    have hlap_z : ∀ j : ℤ, formalLaplacian b_lam (sub s) j =
        (lam / 2) * (sub s j - sub s (j - 1)) + (lam / 2) * (sub s j - sub s (j + 1)) := fun j ↦ by
      rw [formalLaplacian_def, tsum_eq_sum (s := ({j - 1, j + 1} : Finset ℤ))]
      · rw [Finset.sum_pair (by omega : j - 1 ≠ j + 1)]
        have h1 : |j - (j - 1)| = 1 := by rw [show j - (j - 1) = 1 by ring]; norm_num
        have h2 : |j - (j + 1)| = 1 := by rw [show j - (j + 1) = -1 by ring]; norm_num
        dsimp only [b_lam]
        simp only [intGraphWeight_def, h1, h2, ↓reduceIte]; ring
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        dsimp only [b_lam]
        simp [intGraphWeight_def, mt (abs_sub_int_eq_one_iff j k).mp (not_or.mpr hk)]
    refine ⟨?_, ?_⟩
    · rw [hlap_z 0]
      have hm1 : sub s (0 - 1) = 0 := by simp [sub]
      have hp1 : sub s (0 + 1) = sub s 1 := by simp
      rw [hm1, hp1]; dsimp only [m_lam]; field_simp [hlam.ne']; ring
    · rw [hlap_z 1]
      have hm1 : sub s (1 - 1) = sub s 0 := by simp
      have hp1 : sub s (1 + 1) = 0 := by simp [sub]
      rw [hm1, hp1]; dsimp only [m_lam]; field_simp [hlam.ne']; ring
  have hd_sub0 : ∀ s : ℝ, HasDerivAt (fun r ↦ sub r 0)
      ((-(1 / 2) * Real.exp (-s / 2) + 2 * Real.exp (-2 * s)) / (3 * lam)) s := fun s ↦ by
    have heq : (fun r ↦ sub r 0) =
        fun r ↦ (Real.exp (-r / 2) - Real.exp (-2 * r)) / (3 * lam) :=
      funext fun r ↦ by simp [sub]
    rw [heq]
    have hlin1 : HasDerivAt (fun r : ℝ ↦ -r / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    have hlin2 : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
    exact ((hlin1.exp.sub hlin2.exp).div_const (3 * lam)).congr_deriv (by ring)
  have hd_sub1 : ∀ s : ℝ, HasDerivAt (fun r ↦ sub r 1)
      ((-(1 / 2) * Real.exp (-s / 2) - 4 * Real.exp (-2 * s)) / (3 * lam)) s := fun s ↦ by
    have heq : (fun r ↦ sub r 1) =
        fun r ↦ (Real.exp (-r / 2) + 2 * Real.exp (-2 * r)) / (3 * lam) :=
      funext fun r ↦ by simp [sub]
    rw [heq]
    have hlin1 : HasDerivAt (fun r : ℝ ↦ -r / 2) (-1 / 2) s := by
      simpa using ((hasDerivAt_id s).neg).div_const 2
    have hlin2 : HasDerivAt (fun r : ℝ ↦ -2 * r) (-2) s := by
      simpa using (hasDerivAt_id s).const_mul (-2 : ℝ)
    exact ((hlin1.exp.add (hlin2.exp.const_mul 2)).div_const (3 * lam)).congr_deriv (by ring)
  let g : ℝ → ℤ → ℝ := fun s y ↦
    -((m_lam y)⁻¹ * formalLaplacian b_lam (u s) y) -
      (if y = 0 then (-(1 / 2) * Real.exp (-s / 2) + 2 * Real.exp (-2 * s)) / (3 * lam)
       else if y = 1 then (-(1 / 2) * Real.exp (-s / 2) - 4 * Real.exp (-2 * s)) / (3 * lam)
       else 0)
  have hw_cont : ∀ y ∈ U, ContinuousOn (fun s ↦ w s y) (Set.Icc 0 t) := by
    intro y hy
    have hu_c : ContinuousOn (fun s ↦ u s y) (Set.Icc 0 t) := fun s _ ↦
      (hasDerivAt_dirichletHeatKernel hb_lam hm_lam 1 hy s).continuousAt.continuousWithinAt
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · exact hu_c.sub (fun s _ ↦ (hd_sub0 s).continuousAt.continuousWithinAt)
    · rcases Finset.mem_singleton.mp hy1 with rfl
      exact hu_c.sub (fun s _ ↦ (hd_sub1 s).continuousAt.continuousWithinAt)
  have hw_dom : ∀ s ∈ Set.Ioo 0 t, InFormalDomain b_lam (w s) := fun s _ ↦
    inFormalDomain_of_locallyFinite (scaled_int_isIntrinsicPathMetric hlam).1.hfin (w s)
  have hw_bdry : ∀ s ∈ Set.Ioo 0 t, ∀ z, z ∉ U → 0 ≤ w s z := by
    intro s _ z hz
    have hz0 : z ≠ 0 := fun h ↦ hz (h ▸ h0U)
    have hz1 : z ≠ 1 := fun h ↦ hz (h ▸ h1U)
    dsimp only [w, u, sub]
    rw [dirichletHeatKernel_of_notMem_right b_lam m_lam s 1 hz,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz0),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hz1), sub_zero]
  have hw_init : ∀ y ∈ U, 0 ≤ w 0 y := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · dsimp only [w, u, sub]
      rw [dirichletHeatKernel_zero_of_ne b_lam m_lam U (by decide : (1 : ℤ) ≠ 0)]
      simp
    · rcases Finset.mem_singleton.mp hy1 with rfl
      dsimp only [w, u, sub]
      rw [dirichletHeatKernel_zero_self b_lam hm_lam h1U]
      dsimp only [m_lam]; simp; ring_nf; exact le_rfl
  have hw_deriv : ∀ s ∈ Set.Ioo 0 t, ∀ y ∈ U, HasDerivAt (fun r ↦ w r y) (g s y) s := by
    intro s _ y hy
    have hu_d := hasDerivAt_dirichletHeatKernel hb_lam hm_lam 1 hy s
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · dsimp only [w, g]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact hu_d.sub (hd_sub0 s)
    · rcases Finset.mem_singleton.mp hy1 with rfl
      dsimp only [w, g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
      exact hu_d.sub (hd_sub1 s)
  have hw_sub : ∀ s ∈ Set.Ioo 0 t, ∀ y ∈ U,
      0 ≤ g s y + (m_lam y)⁻¹ * formalLaplacian b_lam (w s) y := by
    intro s _ y hy
    have hlin_lap : formalLaplacian b_lam (w s) y =
        formalLaplacian b_lam (u s) y - formalLaplacian b_lam (sub s) y :=
      formalLaplacian_sub hb_lam
        (inFormalDomain_of_locallyFinite (scaled_int_isIntrinsicPathMetric hlam).1.hfin (u s))
        (inFormalDomain_of_locallyFinite (scaled_int_isIntrinsicPathMetric hlam).1.hfin (sub s)) y
    rcases Finset.mem_insert.mp hy with rfl | hy1
    · dsimp only [g]
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hlin_lap, mul_sub, (hlap_sub s).1]
      dsimp only [sub]; simp only [↓reduceIte, one_ne_zero]
      have hsimp : -((m_lam 0)⁻¹ * formalLaplacian b_lam (u s) 0) -
          ((-(1 / 2) * Real.exp (-s / 2) + 2 * Real.exp (-2 * s)) / (3 * lam)) +
          ((m_lam 0)⁻¹ * formalLaplacian b_lam (u s) 0 -
            ((Real.exp (-s / 2) - Real.exp (-2 * s)) / (3 * lam) -
              (1 / 2) * ((Real.exp (-s / 2) + 2 * Real.exp (-2 * s)) / (3 * lam)))) = 0 := by
        field_simp [hlam.ne']; ring
      rw [hsimp]
    · rcases Finset.mem_singleton.mp hy1 with rfl
      dsimp only [g]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h one_ne_zero),
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hlin_lap, mul_sub, (hlap_sub s).2]
      dsimp only [sub]; simp only [↓reduceIte, one_ne_zero]
      have hsimp : -((m_lam 1)⁻¹ * formalLaplacian b_lam (u s) 1) -
          ((-(1 / 2) * Real.exp (-s / 2) - 4 * Real.exp (-2 * s)) / (3 * lam)) +
          ((m_lam 1)⁻¹ * formalLaplacian b_lam (u s) 1 -
            ((Real.exp (-s / 2) + 2 * Real.exp (-2 * s)) / (3 * lam) -
              (1 / 2) * ((Real.exp (-s / 2) - Real.exp (-2 * s)) / (3 * lam)))) =
          Real.exp (-2 * s) / (2 * lam) := by
        field_simp [hlam.ne']; ring
      rw [hsimp]; positivity
  have hcomp := parabolic_comparison_finset hb_lam hm_lam U ht.le
    hw_cont hw_dom hw_bdry hw_init hw_deriv hw_sub t ⟨ht.le, le_rfl⟩ 0 h0U
  have hu_le_min : u t 0 ≤ minimalHeatKernel b_lam m_lam t 0 1 := by
    dsimp only [u]
    rw [dirichletHeatKernel_symm hb_lam m_lam U t 1 0]
    exact dirichletHeatKernel_le_minimalHeatKernel hb_lam hm_lam U ht.le 0 1
  have hsub_eq : sub t 0 = ((Real.exp (-t / 2) - Real.exp (-2 * t)) / 3) / lam := by
    dsimp only [sub]; simp only [↓reduceIte, div_div]
  dsimp only [w] at hcomp
  linarith

/-- **Counterexample on $\mathbb{Z}$ to Un-repaired Theorem 6.2 for $n_x \ne n_y$**: for any
proposed constants $C_1, C_3 > 0$, there exists a positive scaling $\lambda > 0$ on
$(\mathbb{Z}, \lambda \, b_{\mathbb{Z}}, \lambda, \rho_{\mathbb{Z}})$ (which satisfies
`IsIntrinsicPathMetric` with jump size $S = 1$) together with $x = 0$, $y = 1$, $n_x = 1$,
$n_y = 3$, $R_2 = 2 \cdot 288$, $t = 2 \cdot 288^2$, and valid ball Faber-Krahn constants
$a_x, a_y > 0$ on $B_x(\sqrt{t} \wedge R_2)$ and $B_y(\sqrt{t} \wedge R_2)$ such that the
un-repaired denominator $(\sqrt{a_x a_y} \, (t \wedge R_2^2))^{n_{xy} / 2}$ strictly underestimates
$p_t(0, 1)$. -/
theorem exists_counterexample_upperboundgeneral_unrepaired_int (C₁ C₃ : ℝ)
    (hC₁ : 0 < C₁) (hC₃ : 0 < C₃) :
    ∃ (lam ax ay : ℝ), 0 < lam ∧ 0 < ax ∧ 0 < ay ∧
      let b : ℤ → ℤ → ℝ := fun j k ↦ lam * intGraphWeight j k
      let m : ℤ → ℝ := fun _ ↦ lam
      let R₂ : ℝ := 2 * 288
      let t : ℝ := 2 * 288 ^ 2
      let nx : ℝ := 1
      let ny : ℝ := 3
      let S : ℝ := jumpSize b intDist
      let τ : ℝ := min t (R₂ ^ 2)
      let nxy : ℝ := (nx + ny) / 2
      let rρ : ℝ := Real.sqrt (tauRho S τ (intDist 0 1))
      IsIntrinsicPathMetric b m intDist ∧ S = 1 ∧
        (∀ U : Set ℤ, U.Nonempty → U ⊆ intrinsicBall intDist 0 (min (Real.sqrt t) R₂) →
          ax * (subsetMeasure m U) ^ (-(2 / nx)) ≤ dirichletEigenvalue b m U) ∧
        (∀ U : Set ℤ, U.Nonempty → U ⊆ intrinsicBall intDist 1 (min (Real.sqrt t) R₂) →
          ay * (subsetMeasure m U) ^ (-(2 / ny)) ≤ dirichletEigenvalue b m U) ∧
        (C₁ * (max 1 (ax ^ (nx / 2) / m 0)) ^ (theta S nx rρ / 2)) *
          (C₃ * (max 1 (ay ^ (ny / 2) / m 1)) ^ (theta S ny rρ / 2)) *
          ((max 1 ((t / S ^ 2) * (Real.arsinh (intDist 0 1 * S / t)) ^ 2)) /
            (Real.sqrt (ax * ay) * τ)) ^ (nxy / 2) *
          Real.exp (-spectralBottom b m * (t - τ) - zeta S (intDist 0 1) t) <
          minimalHeatKernel b m t 0 1 := by
  let R₂ : ℝ := 2 * 288
  let t : ℝ := 2 * 288 ^ 2
  have ht_pos : 0 < t := by dsimp [t]; positivity
  have ht_le_R₂ : t ≤ R₂ ^ 2 := by dsimp [t, R₂]; norm_num
  let r₀ : ℝ := min (Real.sqrt t) R₂
  have hr₀_nn : 0 ≤ r₀ := le_min (Real.sqrt_nonneg t) (by dsimp [R₂]; norm_num)
  let hG₁ := isIntrinsicPathMetric_int_counting
  let Bx : Finset ℤ := ballFinset hG₁ 0 r₀
  let By : Finset ℤ := ballFinset hG₁ 1 r₀
  have hBx_ne : Bx.Nonempty := ballFinset_nonempty hG₁ 0 hr₀_nn
  have hBy_ne : By.Nonempty := ballFinset_nonempty hG₁ 1 hr₀_nn
  let μx := dirichletEigenvalue intGraphWeight (fun _ ↦ 1) (Bx : Set ℤ)
  let μy := dirichletEigenvalue intGraphWeight (fun _ ↦ 1) (By : Set ℤ)
  have hμx_pos : 0 < μx := dirichletEigenvalue_pos_of_finite_int hBx_ne
  have hμy_pos : 0 < μy := dirichletEigenvalue_pos_of_finite_int hBy_ne
  let rρ₀ : ℝ := Real.sqrt (tauRho 1 t (intDist 0 1))
  let K : ℝ :=
    (C₁ * (max 1 (μx ^ ((1 : ℝ) / 2))) ^ (theta 1 1 rρ₀ / 2)) *
      (C₃ * (max 1 (μy ^ ((3 : ℝ) / 2))) ^ (theta 1 3 rρ₀ / 2)) *
      ((max 1 (t * (Real.arsinh (intDist 0 1 / t)) ^ 2)) /
        (Real.sqrt (μx * μy) * t)) *
      Real.exp (-zeta 1 (intDist 0 1) t)
  have hK_pos : 0 < K := by dsimp [K]; positivity
  let c₀ : ℝ := (Real.exp (-t / 2) - Real.exp (-2 * t)) / 3
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    have hlt : Real.exp (-2 * t) < Real.exp (-t / 2) := Real.exp_lt_exp.mpr (by linarith)
    linarith
  let lam : ℝ := (2 * K / c₀) ^ 3 + 1
  have hlam_gt1 : 1 < lam := by
    dsimp [lam]; linarith [pow_pos (div_pos (mul_pos two_pos hK_pos) hc₀_pos) 3]
  have hlam_pos : 0 < lam := zero_lt_one.trans hlam_gt1
  let ax : ℝ := μx * lam ^ (2 : ℝ)
  let ay : ℝ := μy * lam ^ (2 / (3 : ℝ))
  have hax_pos : 0 < ax := mul_pos hμx_pos (Real.rpow_pos_of_pos hlam_pos _)
  have hay_pos : 0 < ay := mul_pos hμy_pos (Real.rpow_pos_of_pos hlam_pos _)
  refine ⟨lam, ax, ay, hlam_pos, hax_pos, hay_pos, ?_⟩
  obtain ⟨hG_lam, hS_lam⟩ := scaled_int_isIntrinsicPathMetric hlam_pos
  have hFK_ball : ∀ (z : ℤ) (nz μz az_val : ℝ) (Bz : Finset ℤ),
      0 < nz → (Bz : Set ℤ) = intrinsicBall intDist z r₀ →
      μz = dirichletEigenvalue intGraphWeight (fun _ ↦ 1) (Bz : Set ℤ) →
      az_val = μz * lam ^ (2 / nz) →
      ∀ U : Set ℤ, U.Nonempty → U ⊆ intrinsicBall intDist z r₀ →
        az_val * (subsetMeasure (fun _ ↦ lam) U) ^ (-(2 / nz)) ≤
          dirichletEigenvalue (fun j k ↦ lam * intGraphWeight j k) (fun _ ↦ lam) U := by
    intro z nz μz az_val Bz hnz hBz hμz haz_val U hU hUsub
    rw [scaled_int_dirichletEigenvalue_eq hlam_pos U]
    have hU_fin : U.Finite := (hG₁.hballs z r₀).subset hUsub
    have hU_coe : (hU_fin.toFinset : Set ℤ) = U := hU_fin.coe_toFinset
    have hU_fin_ne : hU_fin.toFinset.Nonempty := Finset.coe_nonempty.mp (hU_coe.symm ▸ hU)
    have hmU_scale : subsetMeasure (fun _ ↦ lam) U =
        lam * subsetMeasure (fun _ : ℤ ↦ (1 : ℝ)) U := by
      rw [← hU_coe, subsetMeasure_coe_finset, subsetMeasure_coe_finset, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ (mul_one lam).symm
    have hmU1_ge1 : 1 ≤ subsetMeasure (fun _ : ℤ ↦ (1 : ℝ)) U := by
      rw [← hU_coe, subsetMeasure_coe_finset]
      obtain ⟨w, hw⟩ := hU_fin_ne
      exact Finset.single_le_sum (f := fun _ : ℤ ↦ (1 : ℝ)) (fun _ _ ↦ zero_le_one) hw
    have hmU1_neg_le1 : (subsetMeasure (fun _ : ℤ ↦ (1 : ℝ)) U) ^ (-(2 / nz)) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hmU1_ge1 (by linarith [div_pos zero_lt_two hnz])
    have hlhs_eq : az_val * (subsetMeasure (fun _ ↦ lam) U) ^ (-(2 / nz)) =
        μz * (subsetMeasure (fun _ ↦ (1 : ℝ)) U) ^ (-(2 / nz)) := by
      rw [haz_val, hmU_scale, Real.mul_rpow hlam_pos.le (zero_le_one.trans hmU1_ge1),
        Real.rpow_neg hlam_pos.le, mul_assoc, ← mul_assoc (lam ^ (2 / nz)),
        mul_inv_cancel₀ (Real.rpow_pos_of_pos hlam_pos _).ne', one_mul]
    have hanti_dir : μz ≤ dirichletEigenvalue intGraphWeight (fun _ ↦ 1) U := by
      rw [hμz, hBz]
      exact dirichletEigenvalue_anti isGraphWeight_intGraphWeight (fun _ ↦ zero_lt_one) hU hUsub
    calc az_val * (subsetMeasure (fun _ ↦ lam) U) ^ (-(2 / nz))
        = μz * (subsetMeasure (fun _ : ℤ ↦ (1 : ℝ)) U) ^ (-(2 / nz)) := hlhs_eq
      _ ≤ μz * 1 := mul_le_mul_of_nonneg_left hmU1_neg_le1
          (hμz ▸ dirichletEigenvalue_nonneg isGraphWeight_intGraphWeight (fun _ ↦ zero_lt_one) _)
      _ = μz := mul_one _
      _ ≤ dirichletEigenvalue intGraphWeight (fun _ ↦ 1) U := hanti_dir
  refine ⟨hG_lam, hS_lam,
    hFK_ball 0 1 μx ax Bx one_pos (coe_ballFinset hG₁ 0 r₀) rfl (by rw [div_one]),
    hFK_ball 1 3 μy ay By (by norm_num) (coe_ballFinset hG₁ 1 r₀) rfl rfl, ?_⟩
  have hτ_eq : min t (R₂ ^ 2) = t := min_eq_left ht_le_R₂
  have hnxy_eq : ((1 : ℝ) + 3) / 2 / 2 = 1 := by norm_num
  have hax_pow : ax ^ ((1 : ℝ) / 2) / lam = μx ^ ((1 : ℝ) / 2) := by
    dsimp only [ax]
    rw [Real.mul_rpow hμx_pos.le (Real.rpow_nonneg hlam_pos.le _),
      ← Real.rpow_mul hlam_pos.le, show (2 : ℝ) * (1 / 2) = 1 by ring, Real.rpow_one,
      mul_div_cancel_right₀ _ hlam_pos.ne']
  have hay_pow : ay ^ ((3 : ℝ) / 2) / lam = μy ^ ((3 : ℝ) / 2) := by
    dsimp only [ay]
    rw [Real.mul_rpow hμy_pos.le (Real.rpow_nonneg hlam_pos.le _),
      ← Real.rpow_mul hlam_pos.le, show (2 / (3 : ℝ)) * (3 / 2) = 1 by ring, Real.rpow_one,
      mul_div_cancel_right₀ _ hlam_pos.ne']
  have hsqrt_ax_ay : Real.sqrt (ax * ay) = Real.sqrt (μx * μy) * lam ^ (4 / (3 : ℝ)) := by
    dsimp only [ax, ay]
    have hmul : μx * lam ^ (2 : ℝ) * (μy * lam ^ (2 / (3 : ℝ))) =
        (μx * μy) * lam ^ (8 / (3 : ℝ)) := by
      have hl : lam ^ (2 : ℝ) * lam ^ (2 / (3 : ℝ)) = lam ^ (8 / (3 : ℝ)) := by
        rw [← Real.rpow_add hlam_pos]; congr 1; norm_num
      calc μx * lam ^ (2 : ℝ) * (μy * lam ^ (2 / (3 : ℝ)))
          = (μx * μy) * (lam ^ (2 : ℝ) * lam ^ (2 / (3 : ℝ))) := by ring
        _ = (μx * μy) * lam ^ (8 / (3 : ℝ)) := by rw [hl]
    rw [hmul, Real.sqrt_mul (mul_pos hμx_pos hμy_pos).le,
      Real.sqrt_eq_rpow (lam ^ (8 / (3 : ℝ))), ← Real.rpow_mul hlam_pos.le,
      show (8 / (3 : ℝ)) * (1 / 2) = 4 / 3 by norm_num]
  have hRHS_eq :
      (C₁ * (max 1 (ax ^ ((1 : ℝ) / 2) / lam)) ^
          (theta 1 1 (Real.sqrt (tauRho 1 t (intDist 0 1))) / 2)) *
        (C₃ * (max 1 (ay ^ ((3 : ℝ) / 2) / lam)) ^
          (theta 1 3 (Real.sqrt (tauRho 1 t (intDist 0 1))) / 2)) *
        ((max 1 ((t / 1 ^ 2) * (Real.arsinh (intDist 0 1 * 1 / t)) ^ 2)) /
          (Real.sqrt (ax * ay) * t)) ^ (((1 : ℝ) + 3) / 2 / 2) *
        Real.exp (-spectralBottom (fun j k ↦ lam * intGraphWeight j k) (fun _ ↦ lam) * (t - t) -
          zeta 1 (intDist 0 1) t) = K / lam ^ (4 / (3 : ℝ)) := by
    rw [hax_pow, hay_pow, hnxy_eq, Real.rpow_one, hsqrt_ax_ay]
    simp only [one_pow, div_one, mul_one, sub_self, mul_zero, zero_sub]
    dsimp only [K, rρ₀]
    ring
  have hK_lt : K / lam ^ (4 / (3 : ℝ)) < c₀ / lam := by
    have hlam_13 : (2 * K / c₀) < lam ^ (1 / (3 : ℝ)) := by
      have hcube : (2 * K / c₀) ^ (3 : ℝ) < lam := by
        rw [show (2 * K / c₀) ^ (3 : ℝ) = (2 * K / c₀) ^ (3 : ℕ) by norm_cast]
        dsimp only [lam]; linarith
      have hr := Real.rpow_lt_rpow (by positivity) hcube (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [← Real.rpow_mul (by positivity), show (3 : ℝ) * (1 / 3) = 1 by norm_num,
        Real.rpow_one] at hr
    have hc₀_lt : 2 * K < c₀ * lam ^ (1 / (3 : ℝ)) := by
      rwa [div_lt_iff₀ hc₀_pos, mul_comm _ c₀] at hlam_13
    have hK_lt_c : K < c₀ * lam ^ (1 / (3 : ℝ)) := by linarith
    have hlam_43 : lam ^ (4 / (3 : ℝ)) = lam * lam ^ (1 / (3 : ℝ)) := by
      conv_rhs => lhs; rw [← Real.rpow_one lam]
      rw [← Real.rpow_add hlam_pos]; congr 1; norm_num
    rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos hlam_pos _) hlam_pos, hlam_43,
      show c₀ * (lam * lam ^ (1 / (3 : ℝ))) = (c₀ * lam ^ (1 / (3 : ℝ))) * lam by ring]
    exact mul_lt_mul_of_pos_right hK_lt_c hlam_pos
  have hLHS_ge : c₀ / lam ≤
      minimalHeatKernel (fun j k ↦ lam * intGraphWeight j k) (fun _ ↦ lam) t 0 1 :=
    scaled_int_heatKernel_lower_bound hlam_pos ht_pos
  dsimp only
  rw [hS_lam, hτ_eq]
  exact (hRHS_eq.symm ▸ hK_lt).trans_le hLHS_ge

/-- Specialization of `exists_counterexample_upperboundgeneral_unrepaired_int` to the concrete
constants `upperBoundGammaConst 1 1` and `upperBoundGammaConst 3 1`. -/
theorem exists_counterexample_upperboundgeneral_unrepaired_int_gamma :
    ∃ (lam ax ay : ℝ), 0 < lam ∧ 0 < ax ∧ 0 < ay ∧
      let b : ℤ → ℤ → ℝ := fun j k ↦ lam * intGraphWeight j k
      let m : ℤ → ℝ := fun _ ↦ lam
      let R₂ : ℝ := 2 * 288
      let t : ℝ := 2 * 288 ^ 2
      let nx : ℝ := 1
      let ny : ℝ := 3
      let S : ℝ := jumpSize b intDist
      let τ : ℝ := min t (R₂ ^ 2)
      let nxy : ℝ := (nx + ny) / 2
      let rρ : ℝ := Real.sqrt (tauRho S τ (intDist 0 1))
      IsIntrinsicPathMetric b m intDist ∧ S = 1 ∧
        (∀ U : Set ℤ, U.Nonempty → U ⊆ intrinsicBall intDist 0 (min (Real.sqrt t) R₂) →
          ax * (subsetMeasure m U) ^ (-(2 / nx)) ≤ dirichletEigenvalue b m U) ∧
        (∀ U : Set ℤ, U.Nonempty → U ⊆ intrinsicBall intDist 1 (min (Real.sqrt t) R₂) →
          ay * (subsetMeasure m U) ^ (-(2 / ny)) ≤ dirichletEigenvalue b m U) ∧
        (upperBoundGammaConst nx S *
            (max 1 (ax ^ (nx / 2) / m 0)) ^ (theta S nx rρ / 2)) *
          (upperBoundGammaConst ny S *
            (max 1 (ay ^ (ny / 2) / m 1)) ^ (theta S ny rρ / 2)) *
          ((max 1 ((t / S ^ 2) * (Real.arsinh (intDist 0 1 * S / t)) ^ 2)) /
            (Real.sqrt (ax * ay) * τ)) ^ (nxy / 2) *
          Real.exp (-spectralBottom b m * (t - τ) - zeta S (intDist 0 1) t) <
          minimalHeatKernel b m t 0 1 := by
  obtain ⟨lam, ax, ay, hlam, hax, hay, hG, hS, hFK0, hFK1, hlt⟩ :=
    exists_counterexample_upperboundgeneral_unrepaired_int
      (upperBoundGammaConst 1 1) (upperBoundGammaConst 3 1)
      (upperBoundGammaConst_pos 1 1) (upperBoundGammaConst_pos 3 1)
  refine ⟨lam, ax, ay, hlam, hax, hay, hG, hS, hFK0, hFK1, ?_⟩
  simpa only [hS] using hlt

end Papers.arxiv_2410_11715
