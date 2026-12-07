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
public import Papers.arxiv_2401_12844.LagrangeFormula
public import Papers.arxiv_2401_12844.ProgenySymmetry

import Papers.arxiv_2401_12844.BranchingSolution
import Papers.arxiv_2401_12844.GeneratingPDE
import Papers.arxiv_2401_12844.GeneratingPDEConverse
import Papers.arxiv_2401_12844.ProgenyClosedForm
import PaperLib.LinearAlgebra.Matrix.PerronSpectralBounds
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.Monoid

/-!
# Branching Trajectory, PDE Extension, and Real-Analytic Continuation

Construction of the candidate multitype branching trajectory `coagBranchingSol`, verification that
it solves the reduced multicomponent Smoluchowski equation globally in time when $T_c > 0$, and
real-analytic continuation of the identity
$n_i w_{\mathbf{n}}(t) = p_i \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n})$ to all $t \ge 0$.

## Main declarations

* `Papers.«arxiv-2401.12844».mul_reducedSmoluchowskiSol_monodisperse_eq_of_pos_tc`: branching
  total-progeny mass identity for `reducedSmoluchowskiSol` with monodisperse initial data for all
  $t \ge 0$ when $T_c = \rho(A P)^{-1} > 0$.

## Source correspondence

Corresponds to `multicomponent_smoluchowski_through_pde.tex`
(`arXiv:2401.12844v1`), Section 3.4 (proofs of Corollaries 2.4–2.6).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal Matrix Topology

namespace Papers.arxiv_2401_12844

section BranchingTrajectory

private def coagBranchingSol {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) (n : Fin m → ℕ) : ℝ :=
  if h : ∃ i : Fin m, 0 < n i then
    let i := Classical.choose h
    (p i / (n i : ℝ)) * coagProgenyClosedForm A p t i n
  else 0

private lemma coagBranchingSol_zero_time {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (n : Fin m → ℕ) :
    coagBranchingSol A p 0 n = monodisperseInit p n := by
  classical
  dsimp only [coagBranchingSol]
  split_ifs with h
  · set i₀ := Classical.choose h
    have hi₀ : 0 < n i₀ := Classical.choose_spec h
    rw [coagProgenyClosedForm_zero_time]
    by_cases hn : n = Pi.single i₀ 1
    · rw [hn]
      simp [monodisperseInit_single]
    · rw [ite_eq_right_iff.mpr (fun h' ↦ (hn h').elim), mul_zero]
      symm
      refine monodisperseInit_of_ne fun j hj ↦ ?_
      have hj_eq : j = i₀ := by
        by_contra hji
        have hval := congr_fun hj i₀
        simp only [Pi.single_eq_of_ne (Ne.symm hji)] at hval
        omega
      exact hn (hj_eq ▸ hj)
  · push Not at h
    have hn0 : n = 0 := funext fun i ↦ Nat.eq_zero_of_le_zero (h i)
    subst hn0
    simp

private lemma coagBranchingSol_zero_cluster {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ) (p : Fin m → ℝ)
    (t : ℝ) :
    coagBranchingSol A p t 0 = 0 := by
  dsimp only [coagBranchingSol]
  refine dite_eq_right fun ⟨i, hi⟩ ↦ ?_
  exact (Nat.not_lt_zero _ hi).elim

private lemma analyticOnNhd_coagBranchingSol {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (p : Fin m → ℝ) (n : Fin m → ℕ) :
    AnalyticOnNhd ℝ (fun t : ℝ ↦ coagBranchingSol A p t n) Set.univ := by
  dsimp only [coagBranchingSol]
  split_ifs with h
  · exact analyticOnNhd_const.mul (analyticOnNhd_coagProgenyClosedForm A p (Classical.choose h) n)
  · exact analyticOnNhd_const

private lemma mul_coagBranchingSol_eq_of_mem_Ioo {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p)) (i : Fin m) (n : Fin m → ℕ) :
    (n i : ℝ) * coagBranchingSol A p t n = p i * coagProgenyProb A p t i n := by
  by_cases hni : n i = 0
  · rw [hni, Nat.cast_zero, zero_mul,
      coagProgenyProb_eq_zero_of_coord_eq_zero ht.1.le hA_nn hp_nn hni, mul_zero]
  · have hni_pos : 0 < n i := Nat.pos_of_ne_zero hni
    have hex : ∃ j : Fin m, 0 < n j := ⟨i, hni_pos⟩
    set j₀ := Classical.choose hex
    have hj₀ : 0 < n j₀ := Classical.choose_spec hex
    have hsol : coagBranchingSol A p t n =
        (p j₀ / (n j₀ : ℝ)) * coagProgenyClosedForm A p t j₀ n := by
      dsimp only [coagBranchingSol]
      exact dite_eq_left hex
    rw [hsol, ← coagProgenyProb_eq_closedForm ht.1.le hA_nn hp_nn]
    have hsymm := coagProgenyProb_symm_coord hA_symm hA_nn hp_nn ht i j₀ n
    have hj₀_ne : (n j₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hj₀.ne'
    calc
      (n i : ℝ) * ((p j₀ / (n j₀ : ℝ)) * coagProgenyProb A p t j₀ n)
        = ((n i : ℝ) * p j₀ * coagProgenyProb A p t j₀ n) / (n j₀ : ℝ) := by ring
      _ = ((n j₀ : ℝ) * p i * coagProgenyProb A p t i n) / (n j₀ : ℝ) := by rw [hsymm]
      _ = p i * coagProgenyProb A p t i n := by field_simp [hj₀_ne]

private lemma coagGFVec_coagBranchingSol_eq {m : ℕ} {A : Matrix (Fin m) (Fin m) ℝ}
    {p : Fin m → ℝ} (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 (criticalGelationTime A p)) (x : Fin m → ℝ) (i : Fin m) :
    coagGFVec (coagBranchingSol A p) t x i = coagBranchingGF A p t x i := by
  rw [coagGFVec_apply, coagBranchingGF_apply, coagProgenyPGF_def, multitypeProgenyPGF_def,
    ← tsum_mul_left]
  refine tsum_congr fun n ↦ ?_
  have hexp : Real.exp (-dotProduct x fun j ↦ (n j : ℝ)) =
      ∏ j : Fin m, (Real.exp (-x j)) ^ (n j) := by
    rw [dotProduct, ← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [mul_coagBranchingSol_eq_of_mem_Ioo hA_symm hA_nn hp_nn ht i n, hexp, coagProgenyProb_def,
    mul_assoc]

private lemma isReducedSmoluchowskiSolution_coagBranchingSol {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i) :
    IsReducedSmoluchowskiSolution A (monodisperseInit p) (coagBranchingSol A p)
      (criticalGelationTime A p) := by
  let T_c := criticalGelationTime A p
  by_cases hTc : 0 < T_c
  · let w := coagBranchingSol A p
    let w' : ℝ → (Fin m → ℕ) → ℝ := fun t n ↦ deriv (fun s ↦ w s n) t
    have hw_diff : ∀ n : Fin m → ℕ, Differentiable ℝ (fun s ↦ w s n) := fun n s ↦
      (analyticOnNhd_coagBranchingSol A p n s (Set.mem_univ s)).differentiableAt
    have hpde : SolvesCoagulationPDE A (fun _ ↦ totalMassVec (monodisperseInit p)) (coagGFVec w)
        {q : ℝ × (Fin m → ℝ) | q.1 ∈ Set.Ioo 0 T_c ∧ ∀ j : Fin m, 0 < q.2 j} := by
      have hpde_br := solvesCoagulationPDE_coagBranchingGF hA_nn hp_nn
      rw [solvesCoagulationPDE_iff] at hpde_br ⊢
      rintro ⟨t, x⟩ ⟨ht, hx⟩
      obtain ⟨du_dt, du_dx, hdu_dt, hdu_dx, hpde_eq⟩ :=
        hpde_br (t, x) ⟨ht, fun j _ ↦ (hx j).le⟩
      have hm : totalMassVec (monodisperseInit p) = p :=
        funext (totalMassVec_monodisperseInit p)
      refine ⟨du_dt, du_dx, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
      · have hev : (fun s ↦ coagGFVec w s x i) =ᶠ[𝓝 t]
            fun s ↦ coagBranchingGF A p s x i := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
          exact coagGFVec_coagBranchingSol_eq hA_symm hA_nn hp_nn hs x i
        exact (hdu_dt i).congr_of_eventuallyEq hev
      · have hfn : (fun y ↦ coagGFVec w t y i) = fun y ↦ coagBranchingGF A p t y i :=
          funext fun y ↦ coagGFVec_coagBranchingSol_eq hA_symm hA_nn hp_nn ht y i
        rw [hfn]
        exact hdu_dx i
      · dsimp only
        rw [hm]
        have hu_eq : coagGFVec w t x = coagBranchingGF A p t x :=
          funext fun l ↦ coagGFVec_coagBranchingSol_eq hA_symm hA_nn hp_nn ht x l
        rw [hu_eq]
        exact hpde_eq i
    have hmaj : ∀ t ∈ Set.Ioo 0 T_c, ∀ x : Fin m → ℝ, (∀ j : Fin m, 0 < x j) →
        ∃ (I : Set ℝ) (U : Set (Fin m → ℝ)) (M : (Fin m → ℕ) → ℝ),
          IsOpen I ∧ IsOpen U ∧ t ∈ I ∧ x ∈ U ∧ I ⊆ Set.Ioo 0 T_c ∧ Summable M ∧
          (∀ n, ∀ s ∈ I, ∀ y ∈ U,
            |w' s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n) ∧
          (∀ n, ∀ s ∈ I, ∀ y ∈ U,
            |w s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ M n) := by
      intro t ht x hx
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · refine ⟨Set.Ioo 0 T_c, Set.univ, fun _ ↦ 0, isOpen_Ioo, isOpen_univ, ht,
          Set.mem_univ x, Set.Subset.rfl, summable_zero, fun n s _ _ _ ↦ ?_,
          fun n s _ _ _ ↦ ?_⟩
        · have hconst0 : (fun τ : ℝ ↦ w τ n) = fun _ ↦ 0 := by
            ext τ
            simp [w, coagBranchingSol]
          simp [w', hconst0]
        · simp [w, coagBranchingSol]
      · have : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
        let t₁ : ℝ := (t + T_c) / 2
        let I : Set ℝ := Set.Ioo 0 t₁
        have ht₁_gt : t < t₁ := by dsimp only [t₁]; linarith [ht.2]
        have ht₁_lt : t₁ < T_c := by dsimp only [t₁]; linarith [ht.2]
        have ht₁_nn : 0 ≤ t₁ := by linarith [ht.1]
        let xmin : ℝ := Finset.univ.inf' Finset.univ_nonempty x
        have hxmin_pos : 0 < xmin := by
          obtain ⟨j₀, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty x
          dsimp only [xmin]
          rw [hj₀.2]
          exact hx j₀
        let ε : ℝ := xmin / 2
        have hε_pos : 0 < ε := half_pos hxmin_pos
        let U : Set (Fin m → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioi ε
        have hU_open : IsOpen U := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioi
        have hxU : x ∈ U := fun j _ ↦ lt_of_lt_of_le (half_lt_self hxmin_pos)
          (Finset.inf'_le x (Finset.mem_univ j))
        let pmax : ℝ := Finset.univ.sup' Finset.univ_nonempty p
        have hpmax_nn : 0 ≤ pmax := by
          obtain ⟨j₀⟩ := ‹Nonempty (Fin m)›
          exact (hp_nn j₀).trans (Finset.le_sup' p (Finset.mem_univ j₀))
        obtain ⟨C, hC_nn, hC⟩ := abs_deriv_coagProgenyClosedForm_le hA_nn hp_nn ht₁_nn
        let M : (Fin m → ℕ) → ℝ := fun n ↦
          (pmax * C + pmax) * (clusterSize n : ℝ) * Real.exp (-ε * (clusterSize n : ℝ))
        have hM : Summable M :=
          ((summable_clusterSize_pow_mul_exp_neg (m := m) 1 hε_pos).mul_left
            (pmax * C + pmax)).congr fun n ↦ by dsimp only [M]; ring
        have hexp_le : ∀ y ∈ U, ∀ n : Fin m → ℕ,
            Real.exp (-dotProduct y fun j ↦ (n j : ℝ)) ≤ Real.exp (-ε * (clusterSize n : ℝ)) := by
          intro y hy n
          refine Real.exp_le_exp.mpr ?_
          rw [neg_mul, neg_le_neg_iff, dotProduct, clusterSize_apply, Nat.cast_sum, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          exact mul_le_mul_of_nonneg_right (hy j (Set.mem_univ j)).le (Nat.cast_nonneg _)
        refine ⟨I, U, M, isOpen_Ioo, hU_open, ⟨ht.1, ht₁_gt⟩, hxU,
          fun s hs ↦ ⟨hs.1, hs.2.trans ht₁_lt⟩, hM, fun n s hs y hy ↦ ?_,
          fun n s hs y hy ↦ ?_⟩
        · have hw'_le : |w' s n| ≤ pmax * C * (clusterSize n : ℝ) := by
            dsimp only [w', w, coagBranchingSol]
            split_ifs with h
            · set i₀ := Classical.choose h
              have hi₀ : (1 : ℝ) ≤ (n i₀ : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt (Classical.choose_spec h)
              have hderiv_eq : deriv (fun τ ↦ (p i₀ / (n i₀ : ℝ)) *
                  coagProgenyClosedForm A p τ i₀ n) s =
                  (p i₀ / (n i₀ : ℝ)) *
                    deriv (fun τ ↦ coagProgenyClosedForm A p τ i₀ n) s :=
                deriv_const_mul _
                  ((analyticOnNhd_coagProgenyClosedForm A p i₀ n s
                    (Set.mem_univ s)).differentiableAt)
              rw [hderiv_eq, abs_mul, abs_div, abs_of_nonneg (hp_nn i₀),
                abs_of_nonneg (Nat.cast_nonneg _)]
              have hp_le : p i₀ / (n i₀ : ℝ) ≤ pmax := by
                calc
                  p i₀ / (n i₀ : ℝ) ≤ p i₀ / 1 :=
                    div_le_div_of_nonneg_left (hp_nn i₀) zero_lt_one hi₀
                  _ = p i₀ := div_one _
                  _ ≤ pmax := Finset.le_sup' p (Finset.mem_univ i₀)
              exact (mul_le_mul hp_le (hC i₀ n s ⟨hs.1.le, hs.2.le⟩) (abs_nonneg _)
                hpmax_nn).trans_eq (mul_assoc _ _ _).symm
            · rw [deriv_const', abs_zero]
              positivity
          calc
            |w' s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ))
              ≤ (pmax * C * (clusterSize n : ℝ)) * Real.exp (-ε * (clusterSize n : ℝ)) :=
                mul_le_mul hw'_le (hexp_le y hy n) (Real.exp_pos _).le (by positivity)
            _ = (pmax * C) * (clusterSize n : ℝ) * Real.exp (-ε * (clusterSize n : ℝ)) := by
                ring
            _ ≤ M n := by
                dsimp only [M]
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
                  (Nat.cast_nonneg _)) (Real.exp_pos _).le
                linarith
        · have hw_le : |w s n| ≤ pmax * (clusterSize n : ℝ) := by
            dsimp only [w, coagBranchingSol]
            split_ifs with h
            · set i₀ := Classical.choose h
              have hi₀ : (1 : ℝ) ≤ (n i₀ : ℝ) := by
                exact_mod_cast Nat.succ_le_of_lt (Classical.choose_spec h)
              have hcs_ge1 : (1 : ℝ) ≤ (clusterSize n : ℝ) := by
                have hle : (n i₀ : ℝ) ≤ (clusterSize n : ℝ) := by
                  rw [clusterSize_apply, Nat.cast_sum]
                  exact Finset.single_le_sum (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ i₀)
                exact hi₀.trans hle
              rw [← coagProgenyProb_eq_closedForm hs.1.le hA_nn hp_nn, abs_mul, abs_div,
                abs_of_nonneg (hp_nn i₀), abs_of_nonneg (Nat.cast_nonneg _),
                abs_of_nonneg (coagProgenyProb_nonneg A p s i₀ n)]
              calc
                p i₀ / (n i₀ : ℝ) * coagProgenyProb A p s i₀ n
                  ≤ pmax * 1 :=
                    mul_le_mul
                      ((div_le_div_of_nonneg_left (hp_nn i₀) zero_lt_one hi₀).trans
                        (by rw [div_one]; exact Finset.le_sup' p (Finset.mem_univ i₀)))
                      (coagProgenyProb_le_one A p s i₀ n)
                      (coagProgenyProb_nonneg A p s i₀ n) hpmax_nn
                _ ≤ pmax * (clusterSize n : ℝ) :=
                    mul_le_mul_of_nonneg_left hcs_ge1 hpmax_nn
            · rw [abs_zero]
              positivity
          calc
            |w s n| * Real.exp (-dotProduct y fun j ↦ (n j : ℝ))
              ≤ (pmax * (clusterSize n : ℝ)) * Real.exp (-ε * (clusterSize n : ℝ)) :=
                mul_le_mul hw_le (hexp_le y hy n) (Real.exp_pos _).le (by positivity)
            _ = pmax * (clusterSize n : ℝ) * Real.exp (-ε * (clusterSize n : ℝ)) := by ring
            _ ≤ M n := by
                dsimp only [M]
                refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
                  (Nat.cast_nonneg _)) (Real.exp_pos _).le
                have h1 : 0 ≤ pmax * C := mul_nonneg hpmax_nn hC_nn
                linarith
    exact isReducedSmoluchowskiSolution_of_coagGFVec_solvesCoagulationPDE hA_symm
      (coagBranchingSol_zero_time A p)
      (fun t _ ↦ (coagBranchingSol_zero_cluster A p t).trans (monodisperseInit_zero p).symm)
      (fun n t _ ↦ (hw_diff n t).hasDerivAt.hasDerivWithinAt)
      hpde hmaj
  · refine (isReducedSmoluchowskiSolution_iff _ _ _ _).mpr
      ⟨coagBranchingSol_zero_time A p, fun n t ht ↦ ?_⟩
    exfalso
    exact hTc (ht.1.trans_lt ht.2)

private lemma isGlobalReducedSmoluchowskiSolution_coagBranchingSol_of_pos_tc {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    (hTc : 0 < criticalGelationTime A p) :
    IsGlobalReducedSmoluchowskiSolution A (monodisperseInit p) (coagBranchingSol A p) := by
  have hred := isReducedSmoluchowskiSolution_coagBranchingSol hA_symm hA_nn hp_nn
  obtain ⟨hw0, hderiv_ico⟩ := (isReducedSmoluchowskiSolution_iff _ _ _ _).mp hred
  refine (isGlobalReducedSmoluchowskiSolution_def _ _ _).mpr ⟨hw0, fun n t _ ↦ ?_⟩
  let R : ℝ → ℝ := fun s ↦
    deriv (fun τ ↦ coagBranchingSol A p τ n) s -
      ((1 / 2 : ℝ) * (∑ k ∈ clusterBox n,
        coagKernel A k (n - k) * coagBranchingSol A p s k * coagBranchingSol A p s (n - k)) -
        dotProduct (fun i ↦ (n i : ℝ)) (A *ᵥ totalMassVec (monodisperseInit p)) *
          coagBranchingSol A p s n)
  have hR_an : AnalyticOnNhd ℝ R Set.univ := by
    refine (analyticOnNhd_coagBranchingSol A p n).deriv.sub (AnalyticOnNhd.sub ?_ ?_)
    · refine analyticOnNhd_const.mul ?_
      refine Finset.analyticOnNhd_fun_sum (clusterBox n) fun k _ ↦ ?_
      exact (analyticOnNhd_const.mul (analyticOnNhd_coagBranchingSol A p k)).mul
        (analyticOnNhd_coagBranchingSol A p (n - k))
    · exact analyticOnNhd_const.mul (analyticOnNhd_coagBranchingSol A p n)
  have hR_ev : R =ᶠ[𝓝 (criticalGelationTime A p / 2)] 0 := by
    filter_upwards [Ioo_mem_nhds (half_pos hTc) (half_lt_self hTc)] with s hs
    have hd := (hderiv_ico n s (Set.Ioo_subset_Ico_self hs)).hasDerivAt
      (Ico_mem_nhds hs.1 hs.2)
    rw [Pi.zero_apply]
    dsimp only [R]
    rw [hd.deriv, sub_self]
  have hR_zero := hR_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ _) hR_ev (Set.mem_univ t)
  dsimp only [R] at hR_zero
  have hd_t : HasDerivAt (fun τ ↦ coagBranchingSol A p τ n)
      (deriv (fun τ ↦ coagBranchingSol A p τ n) t) t :=
    (analyticOnNhd_coagBranchingSol A p n t (Set.mem_univ t)).differentiableAt.hasDerivAt
  rw [sub_eq_zero.mp hR_zero] at hd_t
  exact hd_t.hasDerivWithinAt

/-- Branching total-progeny mass identity for `reducedSmoluchowskiSol` with monodisperse initial
data when $T_c = \rho(A P)^{-1} > 0$, holding for all $t \ge 0$, $i \in \{0, \ldots, m-1\}$, and
$\mathbf{n} \in \mathbb{N}_0^m$:
$$n_i w_{\mathbf{n}}(t) = p_i \mathbb{P}_t(\mathbf{T}^{(i)} = \mathbf{n}).$$ -/
theorem mul_reducedSmoluchowskiSol_monodisperse_eq_of_pos_tc {m : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {p : Fin m → ℝ}
    (hA_symm : A.IsSymm) (hA_nn : ∀ i j, 0 ≤ A i j) (hp_nn : ∀ i, 0 ≤ p i)
    (hTc : 0 < criticalGelationTime A p) {t : ℝ} (ht : 0 ≤ t) (i : Fin m) (n : Fin m → ℕ) :
    (n i : ℝ) * reducedSmoluchowskiSol A (monodisperseInit p) t n =
      p i * coagProgenyProb A p t i n := by
  have hsol_eq := eq_reducedSmoluchowskiSol
    (isGlobalReducedSmoluchowskiSolution_coagBranchingSol_of_pos_tc hA_symm hA_nn hp_nn hTc)
    ht n
  rw [← hsol_eq, coagProgenyProb_eq_closedForm ht hA_nn hp_nn]
  let F : ℝ → ℝ := fun s ↦
    (n i : ℝ) * coagBranchingSol A p s n - p i * coagProgenyClosedForm A p s i n
  have hF_an : AnalyticOnNhd ℝ F Set.univ :=
    (analyticOnNhd_const.mul (analyticOnNhd_coagBranchingSol A p n)).sub
      (analyticOnNhd_const.mul (analyticOnNhd_coagProgenyClosedForm A p i n))
  have hF_ev : F =ᶠ[𝓝 (criticalGelationTime A p / 2)] 0 := by
    filter_upwards [Ioo_mem_nhds (half_pos hTc) (half_lt_self hTc)] with s hs
    rw [Pi.zero_apply]
    dsimp only [F]
    rw [mul_coagBranchingSol_eq_of_mem_Ioo hA_symm hA_nn hp_nn hs i n,
      coagProgenyProb_eq_closedForm hs.1.le hA_nn hp_nn, sub_self]
  exact sub_eq_zero.mp (hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    isPreconnected_univ (Set.mem_univ _) hF_ev (Set.mem_univ t))

end BranchingTrajectory

end Papers.arxiv_2401_12844
