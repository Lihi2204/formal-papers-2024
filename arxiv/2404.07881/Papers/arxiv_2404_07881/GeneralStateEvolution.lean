module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.GFOMStateEvolution
public import Papers.arxiv_2404_07881.MethodOfMoments

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
import Mathlib.MeasureTheory.Integral.Pi

/-!
# General State Evolution (`thm:general-state-evolution`)

Formalizes Theorem `thm:general-state-evolution` (Section 3.3, `results-statement.tex`, and
Appendix C, `app-state-evolution.tex`) of Jones and Pesenti, *"Fourier Analysis of Iterative
Algorithms"* (`arXiv:2404.07881`):

- `hasAsymptoticState_joint_moments_bound`: uniform $O(n^{-1/2})$ convergence of arbitrary joint
  moments of vector diagram expressions having asymptotic states.
- `hasAsymptoticState_asymptoticallyIndependentTraj`: asymptotic independence of coordinate
  trajectories (`AsymptoticallyIndependentTraj`).
- `hasAsymptoticState_tendstoInDistribution`: unconditional convergence in distribution
  $(x_{0, i_n}, \dots, x_{t, i_n}) \overset{d}{\to} (X_0, \dots, X_t)$ for polynomials of
  arbitrary degree (via Gaussian-generator method of moments + Continuous Mapping Theorem +
  Slutsky's theorem).
- `general_state_evolution` (`thm:general-state-evolution`): complete state evolution theorem
  for general first-order methods (GFOMs).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Filter Polynomial
open scoped ENNReal NNReal Topology BigOperators Matrix

namespace Papers.arxiv_2404_07881

/-! ### Section 5: General State Evolution (`thm:general-state-evolution`) -/

private theorem hasAsymptoticState_treeEval_joint_moments_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {q : ℕ} (X : Fin q → OmegaSpace) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin q → Fin n,
      |∫ ω, (∏ r : Fin q, treeEval (X r) n (A n ω) (i r)) ∂P -
        gaussianExpect
          (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (X r))| ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := (hA 1).1
  let supp : Fin q → Finset RootedTree := fun r ↦ (omegaExpand (X r)).support
  let ProdIdx := ∀ r : Fin q, RootedTree
  let BigS : Finset ProdIdx := Fintype.piFinset supp
  have hterm : ∀ τs : ProdIdx,
      ∃ Ct : ℝ, 0 ≤ Ct ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin q → Fin n,
        |∫ ω, (∏ r : Fin q, (τs r).1.evalVector (A n ω) (i r)) ∂P -
          gaussianExpect (∏ r : Fin q, ZInfVectorPoly (τs r).1 (i r))| ≤
          Ct * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro τs
    obtain ⟨Ct, hCt_nn, hCt⟩ := all_diagrams_joint_moments_bound hA
      (k := q) (l := 0) (fun r ↦ (τs r).1) Fin.elim0
    refine ⟨Ct, hCt_nn, fun n hn i ↦ ?_⟩
    have hb := hCt n hn i
    have hfl : ∀ r : Fin q, (τs r).1.numFloatingComponents = 0 := fun r ↦
      (τs r).numFloatingComponents_eq_zero
    have hiso : ∀ r : Fin q, (τs r).1.numFloatingIsolatedComponents = 0 := fun r ↦
      (τs r).numFloatingIsolatedComponents_eq_zero
    simpa only [hfl, hiso, add_zero, Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero,
      one_mul, Fin.prod_univ_zero, mul_one] using hb
  choose Ct hCt_nn hCt using hterm
  refine ⟨∑ τs ∈ BigS, |∏ r : Fin q, omegaExpand (X r) (τs r)| * Ct τs,
    Finset.sum_nonneg fun τs _ ↦ mul_nonneg (abs_nonneg _) (hCt_nn τs), fun n hn i ↦ ?_⟩
  have hLHS_exp : ∀ ω : Ω,
      ∏ r : Fin q, treeEval (X r) n (A n ω) (i r) =
        ∑ τs ∈ BigS, (∏ r : Fin q, omegaExpand (X r) (τs r)) *
          ∏ r : Fin q, (τs r).1.evalVector (A n ω) (i r) := by
    intro ω
    simp only [treeEval_eq, Finsupp.sum]
    rw [Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun τs _ ↦ ?_
    rw [Finset.prod_mul_distrib]
  have hRHS_exp :
      gaussianExpect (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (X r)) =
        ∑ τs ∈ BigS, (∏ r : Fin q, omegaExpand (X r) (τs r)) *
          gaussianExpect (∏ r : Fin q, ZInfVectorPoly (τs r).1 (i r)) := by
    have hX_eq : ∀ r : Fin q,
        MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (X r) =
          ∑ τ ∈ supp r, omegaExpand (X r) τ • ZInfVectorPoly τ.1 (i r) := by
      intro r
      conv_lhs => rw [← sum_omegaExpand_smul_ZInf (X r)]
      rw [Finsupp.sum, map_sum]
      refine Finset.sum_congr rfl fun τ _ ↦ ?_
      rw [map_smul]
      congr 1
      rw [ZInfVectorPoly_rootedTree]
      simp only [ZInf_eq, ZInfRootedTreePoly_eq, map_prod]
      refine Finset.prod_congr rfl fun σ _ ↦ ?_
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.rename_X]
    simp_rw [hX_eq]
    rw [Finset.prod_univ_sum, gaussianExpect_sum]
    refine Finset.sum_congr rfl fun τs _ ↦ ?_
    have hsm : ∏ r : Fin q, omegaExpand (X r) (τs r) • ZInfVectorPoly (τs r).1 (i r) =
        (∏ r : Fin q, omegaExpand (X r) (τs r)) •
          ∏ r : Fin q, ZInfVectorPoly (τs r).1 (i r) := by
      simp_rw [Algebra.smul_def, Finset.prod_mul_distrib, map_prod]
    rw [hsm, gaussianExpect_smul]
  have hint_term : ∀ τs : ProdIdx,
      Integrable (fun ω ↦ (∏ r : Fin q, omegaExpand (X r) (τs r)) *
        ∏ r : Fin q, (τs r).1.evalVector (A n ω) (i r)) P := by
    intro τs
    have hrep : ∀ r : Fin q, ∃ a : VectorDiagram, FourierDiagram.mk a = (τs r).1 :=
      fun r ↦ Quotient.exists_rep (τs r).1
    choose af haf using hrep
    have hfun : (fun ω ↦ ∏ r : Fin q, (τs r).1.evalVector (A n ω) (i r)) =
        fun ω ↦ (∏ r : Fin q, (af r).evalVector (A n ω) (i r)) *
          (∏ r : Fin 0, (Fin.elim0 r : ScalarDiagram).evalScalar (A n ω)) := by
      funext ω; simp only [Fin.prod_univ_zero, mul_one]
      refine Finset.prod_congr rfl fun r _ ↦ ?_; rw [← haf r]; rfl
    have hint0 := wigner_integrable_prod_mixed (hn := hn) (hA n) af i Fin.elim0
    rw [← hfun] at hint0
    exact hint0.const_mul _
  simp_rw [hLHS_exp]
  rw [integral_finsetSum BigS (fun τs _ ↦ hint_term τs), hRHS_exp, ← Finset.sum_sub_distrib,
    Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun τs _ ↦ ?_)
  rw [integral_const_mul, ← mul_sub, abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hCt τs n hn i) (abs_nonneg _)

/-- Uniform $O(n^{-1/2})$ joint-moment convergence for any finite tuple of vector diagram
expressions having asymptotic states (`thm:general-state-evolution` (i) moment engine). -/
theorem hasAsymptoticState_joint_moments_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {q : ℕ} {x : Fin q → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {X : Fin q → OmegaSpace} (hx : ∀ r : Fin q, HasAsymptoticState (x r) (X r)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin q → Fin n,
      |∫ ω, (∏ r : Fin q, x r n (A n ω) (i r)) ∂P -
        gaussianExpect
          (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (X r))| ≤
        C * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := (hA 1).1
  obtain ⟨C₀, hC₀_nn, hC₀⟩ := hasAsymptoticState_treeEval_joint_moments_bound hA X
  have hord_x : ∀ r : Fin q, IsOrderAtMostOneVectorExpr (x r) := fun r ↦
    IsOrderAtMostOneVectorExpr.of_hasAsymptoticState (hx r)
  have hord_t : ∀ r : Fin q, IsOrderAtMostOneVectorExpr (treeEval (X r)) := fun r ↦
    isOrderAtMostOneVectorExpr_treeEval (X r)
  -- For each r : Fin q, represent x r, treeEval (X r), and x r - treeEval (X r) as diagram sums
  have hx_list : ∀ r : Fin q, ∃ L : List ((ℕ → ℝ) × VectorDiagram),
      ∀ (n : ℕ), 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ u v, A u v = A v u) → ∀ i : Fin n,
        x r n A i = (L.map fun t ↦ t.1 n * t.2.evalVector A i).sum :=
    fun r ↦ let ⟨L, _, heq⟩ := hord_x r; ⟨L, heq⟩
  have ht_list : ∀ r : Fin q, ∃ L : List ((ℕ → ℝ) × VectorDiagram),
      ∀ (n : ℕ), 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ u v, A u v = A v u) → ∀ i : Fin n,
        treeEval (X r) n A i = (L.map fun t ↦ t.1 n * t.2.evalVector A i).sum :=
    fun r ↦ let ⟨L, _, heq⟩ := hord_t r; ⟨L, heq⟩
  have hd_list : ∀ r : Fin q, ∃ L : List ((ℕ → ℝ) × VectorDiagram),
      ∀ (n : ℕ), 1 ≤ n → ∀ A : Matrix (Fin n) (Fin n) ℝ, (∀ u v, A u v = A v u) → ∀ i : Fin n,
        x r n A i - treeEval (X r) n A i = (L.map fun t ↦ t.1 n * t.2.evalVector A i).sum :=
    fun r ↦ let ⟨L, _, heq⟩ := hx r; ⟨L, heq⟩
  choose Lx hLx using hx_list
  choose Lt hLt using ht_list
  choose Ld hLd using hd_list
  have hint_prod_expr : ∀ (n : ℕ) (hn : 1 ≤ n) (m : ℕ)
      (fs : Fin m → Ω → ℝ) (i_idx : Fin m → Fin n)
      (Ls : Fin m → List ((ℕ → ℝ) × VectorDiagram)),
      (∀ j ω, fs j ω = ((Ls j).map fun t ↦ t.1 n * t.2.evalVector (A n ω) (i_idx j)).sum) →
      Integrable (fun ω ↦ ∏ j : Fin m, fs j ω) P := by
    intro n hn m fs i_idx Ls hLs
    have hfun : (fun ω ↦ ∏ j : Fin m, fs j ω) =
        fun ω ↦ ∏ j : Fin m,
          ((Ls j).map fun t ↦ t.1 n * t.2.evalVector (A n ω) (i_idx j)).sum := by
      funext ω; exact Finset.prod_congr rfl fun j _ ↦ hLs j ω
    rw [hfun]
    simpa [List.map_map, Function.comp_def] using wigner_integrable_prod_linearComb hn (hA n)
      (fun j ↦ (Ls j).map fun t ↦ (t.1 n, Sum.inl (t.2, i_idx j)))
  -- Bound each telescoping term k : Fin q using multilinear_holder_pow_two
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · refine ⟨C₀, hC₀_nn, fun n hn i ↦ ?_⟩
    simpa using hC₀ n hn i
  have h2q_half : 1 ≤ 2 ^ (q - 1) := Nat.one_le_pow _ _ (by omega)
  have h2q_eq : 2 * 2 ^ (q - 1) = 2 ^ q := by
    conv_rhs => rw [show q = (q - 1) + 1 by omega, pow_succ']
  have hmom_x : ∀ r : Fin q, ∃ Bx : ℝ, 0 ≤ Bx ∧ ∀ (n : ℕ), 1 ≤ n → ∀ j : Fin n,
      ∫ ω, x r n (A n ω) j ^ (2 ^ q) ∂P ≤ Bx := by
    intro r
    obtain ⟨B, hB, hb⟩ := isOrderAtMostOneVectorExpr_even_moment_bound hA (hord_x r)
      (2 ^ (q - 1)) h2q_half
    exact ⟨B, hB, fun n hn j ↦ by simpa [h2q_eq] using hb n hn j⟩
  have hmom_t : ∀ r : Fin q, ∃ Bt : ℝ, 0 ≤ Bt ∧ ∀ (n : ℕ), 1 ≤ n → ∀ j : Fin n,
      ∫ ω, treeEval (X r) n (A n ω) j ^ (2 ^ q) ∂P ≤ Bt := by
    intro r
    obtain ⟨B, hB, hb⟩ := isOrderAtMostOneVectorExpr_even_moment_bound hA (hord_t r)
      (2 ^ (q - 1)) h2q_half
    exact ⟨B, hB, fun n hn j ↦ by simpa [h2q_eq] using hb n hn j⟩
  have hmom_d : ∀ r : Fin q, ∃ Bd : ℝ, 0 ≤ Bd ∧ ∀ (n : ℕ), 1 ≤ n → ∀ j : Fin n,
      ∫ ω, (x r n (A n ω) j - treeEval (X r) n (A n ω) j) ^ (2 ^ q) ∂P ≤
        Bd * (n : ℝ) ^ (-((2 ^ (q - 1) : ℕ) : ℝ)) := by
    intro r
    obtain ⟨B, hB, hb⟩ := vectorDiagramEqInf_even_moment_bound hA (hx r)
      (2 ^ (q - 1)) h2q_half
    exact ⟨B, hB, fun n hn j ↦ by simpa [h2q_eq] using hb n hn j⟩
  choose Bx hBx_nn hBx using hmom_x
  choose Bt hBt_nn hBt using hmom_t
  choose Bd hBd_nn hBd using hmom_d
  let p_exp : ℝ := (1 : ℝ) / (2 ^ q : ℕ)
  let C_tele : ℝ := ∑ k : Fin q,
    ∏ r : Fin q,
      (if r.1 < k.1 then Bt r else if r = k then Bd r else Bx r) ^ p_exp
  have hC_tele_nn : 0 ≤ C_tele := Finset.sum_nonneg fun k _ ↦
    Finset.prod_nonneg fun r _ ↦ Real.rpow_nonneg (by
      split_ifs
      · exact hBt_nn r
      · exact hBd_nn r
      · exact hBx_nn r) _
  refine ⟨C₀ + C_tele, add_nonneg hC₀_nn hC_tele_nn, fun n hn i ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hsym_n : ∀ ω, ∀ u v, A n ω u v = A n ω v u := (hA n).2.2.2.2.2.1
  -- Telescoping difference identity
  have htele : ∀ ω : Ω,
      ∏ r : Fin q, x r n (A n ω) (i r) - ∏ r : Fin q, treeEval (X r) n (A n ω) (i r) =
        ∑ k : Fin q, ∏ r : Fin q,
          if r.1 < k.1 then treeEval (X r) n (A n ω) (i r)
          else if r = k then x r n (A n ω) (i r) - treeEval (X r) n (A n ω) (i r)
          else x r n (A n ω) (i r) := by
    intro ω
    let u : ℕ → ℝ := fun r ↦ if hr : r < q then x ⟨r, hr⟩ n (A n ω) (i ⟨r, hr⟩) else 1
    let v : ℕ → ℝ := fun r ↦ if hr : r < q then treeEval (X ⟨r, hr⟩) n (A n ω) (i ⟨r, hr⟩) else 1
    have haux : ∀ m : ℕ, m ≤ q →
        ∏ r ∈ Finset.range m, u r - ∏ r ∈ Finset.range m, v r =
          ∑ k ∈ Finset.range m,
            (∏ r ∈ Finset.range k, v r) * (u k - v k) *
              (∏ r ∈ Finset.Ico (k + 1) m, u r) := by
      intro m hm
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ, Finset.prod_range_succ, Finset.sum_range_succ]
        have hstep : (∏ r ∈ Finset.range m, u r) * u m - (∏ r ∈ Finset.range m, v r) * v m =
            (∏ r ∈ Finset.range m, u r - ∏ r ∈ Finset.range m, v r) * u m +
              (∏ r ∈ Finset.range m, v r) * (u m - v m) := by ring
        rw [hstep, ih (Nat.le_of_succ_le hm), Finset.sum_mul]
        simp only [Finset.Ico_self, Finset.prod_empty, mul_one]
        congr 1
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k + 1 ≤ m := Finset.mem_range.mp hk
        rw [Finset.prod_Ico_succ_top hkm]; ring
    have hfin_eq : ∀ (f : Fin q → ℝ),
        ∏ r : Fin q, f r = ∏ r ∈ Finset.range q, (if hr : r < q then f ⟨r, hr⟩ else 1) := by
      intro f
      rw [← Fin.prod_univ_eq_prod_range (fun r ↦ if hr : r < q then f ⟨r, hr⟩ else 1) q]
      refine Finset.prod_congr rfl fun r _ ↦ by simp [r.2]
    rw [hfin_eq, hfin_eq, haux q le_rfl]
    rw [← Fin.sum_univ_eq_sum_range _ q]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [hfin_eq]
    have hpart : Finset.range q =
        Finset.range k.1 ∪ ({k.1} ∪ Finset.Ico (k.1 + 1) q) := by
      ext r; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
      omega
    have hd1 : Disjoint (Finset.range k.1) ({k.1} ∪ Finset.Ico (k.1 + 1) q) := by
      rw [Finset.disjoint_left]
      intro r hr hr2
      simp only [Finset.mem_range] at hr
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico] at hr2
      omega
    have hd2 : Disjoint ({k.1} : Finset ℕ) (Finset.Ico (k.1 + 1) q) := by
      rw [Finset.disjoint_left]
      intro r hr hr2
      simp only [Finset.mem_singleton] at hr
      simp only [Finset.mem_Ico] at hr2
      omega
    rw [hpart, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_singleton]
    have hp1 : ∏ r ∈ Finset.range k.1, v r =
        ∏ r ∈ Finset.range k.1,
          if hr : r < q then
            if r < k.1 then treeEval (X ⟨r, hr⟩) n (A n ω) (i ⟨r, hr⟩)
            else if (⟨r, hr⟩ : Fin q) = k then
              x ⟨r, hr⟩ n (A n ω) (i ⟨r, hr⟩) - treeEval (X ⟨r, hr⟩) n (A n ω) (i ⟨r, hr⟩)
            else x ⟨r, hr⟩ n (A n ω) (i ⟨r, hr⟩)
          else 1 := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hrk : r < k.1 := Finset.mem_range.mp hr
      have hrq : r < q := lt_trans hrk k.2
      simp [v, hrq, hrk]
    have hp2 : u k.1 - v k.1 =
        if hr : k.1 < q then
          if k.1 < k.1 then treeEval (X ⟨k.1, hr⟩) n (A n ω) (i ⟨k.1, hr⟩)
          else if (⟨k.1, hr⟩ : Fin q) = k then
            x ⟨k.1, hr⟩ n (A n ω) (i ⟨k.1, hr⟩) - treeEval (X ⟨k.1, hr⟩) n (A n ω) (i ⟨k.1, hr⟩)
          else x ⟨k.1, hr⟩ n (A n ω) (i ⟨k.1, hr⟩)
        else 1 := by
      simp [u, v, k.2]
    have hp3 : ∏ r ∈ Finset.Ico (k.1 + 1) q, u r =
        ∏ r ∈ Finset.Ico (k.1 + 1) q,
          if hr : r < q then
            if r < k.1 then treeEval (X ⟨r, hr⟩) n (A n ω) (i ⟨r, hr⟩)
            else if (⟨r, hr⟩ : Fin q) = k then
              x ⟨r, hr⟩ n (A n ω) (i ⟨r, hr⟩) - treeEval (X ⟨r, hr⟩) n (A n ω) (i ⟨r, hr⟩)
            else x ⟨r, hr⟩ n (A n ω) (i ⟨r, hr⟩)
          else 1 := by
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      obtain ⟨hr1, hrq⟩ := Finset.mem_Ico.mp hr
      have hnotlt : ¬r < k.1 := by omega
      have hne : (⟨r, hrq⟩ : Fin q) ≠ k := fun h ↦ by
        have := congrArg Fin.val h; dsimp only at this; omega
      simp [u, hrq, hnotlt, hne]
    rw [hp1, hp2, hp3]; ring
  have hint_x : Integrable (fun ω ↦ ∏ r : Fin q, x r n (A n ω) (i r)) P :=
    hint_prod_expr n hn q (fun r ω ↦ x r n (A n ω) (i r)) i Lx
      (fun r ω ↦ hLx r n hn (A n ω) (hsym_n ω) (i r))
  have hint_t : Integrable (fun ω ↦ ∏ r : Fin q, treeEval (X r) n (A n ω) (i r)) P :=
    hint_prod_expr n hn q (fun r ω ↦ treeEval (X r) n (A n ω) (i r)) i Lt
      (fun r ω ↦ hLt r n hn (A n ω) (hsym_n ω) (i r))
  have hdiff_bound : |∫ ω, (∏ r : Fin q, x r n (A n ω) (i r)) ∂P -
      ∫ ω, (∏ r : Fin q, treeEval (X r) n (A n ω) (i r)) ∂P| ≤
      C_tele * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [← integral_sub hint_x hint_t]
    simp_rw [htele]
    have hint_k : ∀ k : Fin q, Integrable (fun ω ↦ ∏ r : Fin q,
        if r.1 < k.1 then treeEval (X r) n (A n ω) (i r)
        else if r = k then x r n (A n ω) (i r) - treeEval (X r) n (A n ω) (i r)
        else x r n (A n ω) (i r)) P := by
      intro k
      refine hint_prod_expr n hn q _ i
        (fun r ↦ if r.1 < k.1 then Lt r else if r = k then Ld r else Lx r) (fun r ω ↦ ?_)
      split_ifs
      · exact hLt r n hn (A n ω) (hsym_n ω) (i r)
      · exact hLd r n hn (A n ω) (hsym_n ω) (i r)
      · exact hLx r n hn (A n ω) (hsym_n ω) (i r)
    rw [integral_finsetSum Finset.univ (fun k _ ↦ hint_k k)]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k _ ↦ ?_
    let fs : Fin q → Ω → ℝ := fun r ω ↦
      if r.1 < k.1 then treeEval (X r) n (A n ω) (i r)
      else if r = k then x r n (A n ω) (i r) - treeEval (X r) n (A n ω) (i r)
      else x r n (A n ω) (i r)
    let Lfs : Fin q → List ((ℕ → ℝ) × VectorDiagram) := fun r ↦
      if r.1 < k.1 then Lt r else if r = k then Ld r else Lx r
    have hLfs : ∀ r ω, fs r ω = ((Lfs r).map fun t ↦ t.1 n * t.2.evalVector (A n ω) (i r)).sum := by
      intro r ω; dsimp only [fs, Lfs]
      split_ifs
      · exact hLt r n hn (A n ω) (hsym_n ω) (i r)
      · exact hLd r n hn (A n ω) (hsym_n ω) (i r)
      · exact hLx r n hn (A n ω) (hsym_n ω) (i r)
    have hpow_int : ∀ (m : ℕ) (idx : Fin m → Fin q) (p : ℕ),
        Integrable (fun ω ↦ (∏ a : Fin m, fs (idx a) ω) ^ p) P := by
      intro m idx p
      have hfun : (fun ω ↦ (∏ a : Fin m, fs (idx a) ω) ^ p) =
          fun ω ↦ ∏ b : Fin (m * p),
            fs (idx ⟨b.1 % m, Nat.mod_lt _ (by
              by_contra hm0
              have : m = 0 := by omega
              subst this; exact Fin.elim0 (b.cast (by simp)))⟩) ω := by
        funext ω
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · simp
        · rw [← Finset.prod_pow]
          have heq : (∏ a : Fin m, fs (idx a) ω ^ p) =
              ∏ a : Fin m, ∏ _ : Fin p, fs (idx a) ω :=
            Finset.prod_congr rfl fun a _ ↦ by simp
          rw [heq, ← Fintype.prod_prod_type']
          let e : Fin m × Fin p ≃ Fin (m * p) :=
            (Equiv.prodComm (Fin m) (Fin p)).trans
              ((finProdFinEquiv (m := p) (n := m)).trans (finCongr (Nat.mul_comm p m)))
          refine Fintype.prod_equiv e _ _ ?_
          intro ⟨a, b⟩
          simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
            finCongr_apply, Fin.val_cast]
          congr 2; ext
          change a.1 = (finProdFinEquiv (b, a)).1 % m
          simp only [finProdFinEquiv, Equiv.coe_fn_mk]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt a.2]
      rw [hfun]
      refine hint_prod_expr n hn (m * p) _ _ _ (fun b ω ↦ hLfs _ ω)
    have hhold := multilinear_holder_pow_two (P := P) q fs
      (fun r j _ ↦ by
        have h := hpow_int 1 (fun _ ↦ r) (2 ^ j)
        simpa using h)
      (fun l g j hg _ _ ↦ by
        choose idx hidx using hg
        have h := hpow_int l idx (2 ^ j)
        have hfun : (fun ω ↦ (∏ a : Fin l, g a ω) ^ (2 ^ j)) =
            fun ω ↦ (∏ a : Fin l, fs (idx a) ω) ^ (2 ^ j) := by
          funext ω; congr 1; exact Finset.prod_congr rfl fun a _ ↦ congrFun (hidx a) ω
        rwa [hfun])
    refine hhold.trans ?_
    have hfactor : ∀ r : Fin q,
        (∫ ω, fs r ω ^ (2 ^ q) ∂P) ^ p_exp ≤
          (if r.1 < k.1 then Bt r else if r = k then Bd r else Bx r) ^ p_exp *
            (if r = k then (n : ℝ) ^ (-(1 / 2 : ℝ)) else 1) := by
      intro r
      have hnn : 0 ≤ ∫ ω, fs r ω ^ (2 ^ q) ∂P :=
        integral_nonneg fun ω ↦ (Even.pow_of_ne_zero even_two (by omega)).pow_nonneg (fs r ω)
      by_cases hlt : r.1 < k.1
      · have hne : r ≠ k := fun h ↦ by subst h; omega
        rw [ite_eq_left hlt, ite_eq_right hne, mul_one]
        refine Real.rpow_le_rpow hnn ?_ (by positivity)
        have hfun : (fun ω ↦ fs r ω ^ (2 ^ q)) =
            fun ω ↦ treeEval (X r) n (A n ω) (i r) ^ (2 ^ q) := by
          funext ω; dsimp only [fs]; rw [ite_eq_left hlt]
        rw [hfun]
        exact hBt r n hn (i r)
      · by_cases heq : r = k
        · rw [ite_eq_right hlt, ite_eq_left heq, ite_eq_left heq]
          have hb : ∫ ω, fs r ω ^ (2 ^ q) ∂P ≤
              Bd r * (n : ℝ) ^ (-((2 ^ (q - 1) : ℕ) : ℝ)) := by
            have hfun : (fun ω ↦ fs r ω ^ (2 ^ q)) =
                fun ω ↦ (x r n (A n ω) (i r) - treeEval (X r) n (A n ω) (i r)) ^ (2 ^ q) := by
              funext ω; dsimp only [fs]; rw [ite_eq_right hlt, ite_eq_left heq]
            rw [hfun]
            exact hBd r n hn (i r)
          calc (∫ ω, fs r ω ^ (2 ^ q) ∂P) ^ p_exp
              ≤ (Bd r * (n : ℝ) ^ (-((2 ^ (q - 1) : ℕ) : ℝ))) ^ p_exp :=
                Real.rpow_le_rpow hnn hb (by positivity)
            _ = (Bd r) ^ p_exp * ((n : ℝ) ^ (-((2 ^ (q - 1) : ℕ) : ℝ))) ^ p_exp :=
                Real.mul_rpow (hBd_nn r) (Real.rpow_nonneg hn_pos.le _)
            _ = (Bd r) ^ p_exp * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
                congr 1
                rw [← Real.rpow_mul hn_pos.le]
                congr 1
                dsimp only [p_exp]
                have h2q : ((2 ^ q : ℕ) : ℝ) = 2 * ((2 ^ (q - 1) : ℕ) : ℝ) := by
                  exact_mod_cast h2q_eq.symm
                have h2p : ((2 ^ (q - 1) : ℕ) : ℝ) ≠ 0 := by positivity
                rw [h2q]; field_simp [h2p]
        · rw [ite_eq_right hlt, ite_eq_right heq, ite_eq_right heq, mul_one]
          refine Real.rpow_le_rpow hnn ?_ (by positivity)
          have hfun : (fun ω ↦ fs r ω ^ (2 ^ q)) = fun ω ↦ x r n (A n ω) (i r) ^ (2 ^ q) := by
            funext ω; dsimp only [fs]; rw [ite_eq_right hlt, ite_eq_right heq]
          rw [hfun]
          exact hBx r n hn (i r)
    have hprod_le : ∏ r : Fin q, (∫ ω, fs r ω ^ (2 ^ q) ∂P) ^ p_exp ≤
        ∏ r : Fin q,
          ((if r.1 < k.1 then Bt r else if r = k then Bd r else Bx r) ^ p_exp *
            (if r = k then (n : ℝ) ^ (-(1 / 2 : ℝ)) else 1)) :=
      Finset.prod_le_prod₀
        (fun r _ ↦ Real.rpow_nonneg (integral_nonneg fun ω ↦
          (Even.pow_of_ne_zero even_two (by omega)).pow_nonneg (fs r ω)) _)
        (fun r _ ↦ hfactor r)
    refine hprod_le.trans_eq ?_
    rw [Finset.prod_mul_distrib, Finset.prod_ite_eq']
    simp
  have htri : |∫ ω, (∏ r : Fin q, x r n (A n ω) (i r)) ∂P -
      gaussianExpect (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (X r))| ≤
      |∫ ω, (∏ r : Fin q, x r n (A n ω) (i r)) ∂P -
        ∫ ω, (∏ r : Fin q, treeEval (X r) n (A n ω) (i r)) ∂P| +
      |∫ ω, (∏ r : Fin q, treeEval (X r) n (A n ω) (i r)) ∂P -
        gaussianExpect (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (X r))| :=
    abs_sub_le _ _ _
  have hmain := hC₀ n hn i
  linarith [add_mul C₀ C_tele ((n : ℝ) ^ (-(1 / 2 : ℝ)))]

private theorem gaussianExpect_rename_inl {n : ℕ} (idx : Fin n) (P : OmegaSpace) :
    gaussianExpect (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, idx)) P) = E_Omega P := by
  classical
  let ψ : ((OneBranchTree × Unit) ⊕ UnlabeledTree) →
      ((OneBranchTree × Fin n) ⊕ UnlabeledTree) :=
    Sum.map (Prod.map id (fun _ : Unit ↦ idx)) id
  have hψ_inj : Function.Injective ψ := by
    intro u v huv
    cases u with
    | inl p =>
      cases v with
      | inl q' =>
        exact congrArg Sum.inl (Prod.ext (Prod.mk.inj (Sum.inl.inj huv)).1
          (Subsingleton.elim _ _))
      | inr _ => simp [ψ] at huv
    | inr a =>
      cases v with
      | inl _ => simp [ψ] at huv
      | inr b => exact congrArg Sum.inr (Sum.inr.inj huv)
  have hren : MvPolynomial.rename (fun σ ↦ Sum.inl (σ, idx)) P =
      MvPolynomial.rename ψ (embedOmega P) := by
    rw [embedOmega_eq, MvPolynomial.rename_rename]; rfl
  rw [hren, E_Omega_eq]
  induction (embedOmega P) using MvPolynomial.induction_on' with
  | add p₁ p₂ h₁ h₂ => rw [map_add, gaussianExpect_add, gaussianExpect_add, h₁, h₂]
  | monomial d' c =>
    rw [MvPolynomial.rename_monomial, gaussianExpect_monomial, gaussianExpect_monomial]
    congr 1
    have hsupp : (Finsupp.mapDomain ψ d').support = d'.support.image ψ := by
      ext y
      simp only [Finsupp.mem_support_iff, Finset.mem_image]
      constructor
      · intro hne; by_contra hnot; push Not at hnot
        apply hne
        rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum]
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        rw [Finsupp.single_apply, ite_eq_right (hnot v (Finsupp.mem_support_iff.mp hv))]
      · rintro ⟨v, hv, rfl⟩
        have happ : Finsupp.mapDomain ψ d' (ψ v) = d' v := by
          rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v]
          · simp
          · intro w _ hne; rw [Finsupp.single_apply, ite_eq_right fun h ↦ hne (hψ_inj h)]
          · intro h; exact absurd (Finsupp.mem_support_iff.mpr hv) h
        rw [happ]; exact hv
    rw [hsupp, Finset.prod_image (fun _ _ _ _ h ↦ hψ_inj h)]
    refine Finset.prod_congr rfl fun v hv ↦ ?_
    have happ : Finsupp.mapDomain ψ d' (ψ v) = d' v := by
      rw [Finsupp.mapDomain, Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single v]
      · simp
      · intro w _ hne; rw [Finsupp.single_apply, ite_eq_right fun h ↦ hne (hψ_inj h)]
      · intro h; exact absurd hv h
    rw [happ]; cases v <;> rfl

private theorem finset_prod_pow_eq_flatMap_prod {α M : Type*} [CommMonoid M]
    (s : Finset α) (q : α → ℕ) (f : α → M) :
    let L : List α := s.toList.flatMap fun r ↦ List.replicate (q r) r
    ∏ j : Fin L.length, f (L.get j) = ∏ r ∈ s, f r ^ q r := by
  intro L
  have hprod_flatMap : ∀ (l : List α) (g : α → List M),
      (l.flatMap g).prod = (l.map fun x ↦ (g x).prod).prod := by
    intro l g
    induction l with
    | nil => simp
    | cons a l ih => simp [List.flatMap_cons, List.prod_append, ih]
  have hlp : (L.map f).prod = ∏ r ∈ s, f r ^ q r := by
    dsimp only [L]
    rw [List.map_flatMap, hprod_flatMap]
    have hrep : (s.toList.map fun r ↦ ((List.replicate (q r) r).map f).prod) =
        s.toList.map fun r ↦ f r ^ q r := by
      refine List.map_congr_left fun r _ ↦ ?_
      rw [List.map_replicate, List.prod_replicate]
    rw [hrep, ← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
  rw [← hlp, ← List.prod_ofFn]
  congr 1
  refine List.ext_get (by simp) fun j hj _ ↦ by simp

/-- **Theorem `thm:general-state-evolution` (part (i), asymptotic independence of trajectories)**:
for any finite tuple of vector diagram expressions $(x_0, \dots, x_t)$ having asymptotic states
$(X_0, \dots, X_t)$, the coordinate trajectories $\{(x_{0, i}, \dots, x_{t, i}) : i \in [n]\}$
are asymptotically independent (`AsymptoticallyIndependentTraj`). -/
theorem hasAsymptoticState_asymptoticallyIndependentTraj
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {t : ℕ} {x : Fin (t + 1) → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {X : Fin (t + 1) → OmegaSpace} (hx : ∀ s : Fin (t + 1), HasAsymptoticState (x s) (X s)) :
    AsymptoticallyIndependentTraj P t (fun n ↦ Fin n)
      (fun n i ω s ↦ x s n (A n ω) i) := by
  classical
  have : IsProbabilityMeasure P := (hA 1).1
  intro q
  have hseq_bound : ∀ s : Fin q → Fin (t + 1),
      ∃ Cs : ℝ, 0 ≤ Cs ∧ ∀ (n : ℕ), 1 ≤ n → ∀ i : Fin q → Fin n,
        |∫ ω, (∏ r : Fin q, x (s r) n (A n ω) (i r)) ∂P -
          gaussianExpect
            (∏ r : Fin q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i r)) (X (s r)))| ≤
          Cs * (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun s ↦
    hasAsymptoticState_joint_moments_bound hA (fun r ↦ hx (s r))
  choose Cs hCs_nn hCs using hseq_bound
  have hsingle_bound : ∀ (d : ℕ) (hd : d ≤ q) (s : Fin d → Fin (t + 1)),
      ∃ Cd : ℝ, 0 ≤ Cd ∧ ∀ (n : ℕ), 1 ≤ n → ∀ idx : Fin n,
        |∫ ω, (∏ r : Fin d, x (s r) n (A n ω) idx) ∂P -
          E_Omega (∏ r : Fin d, X (s r))| ≤
          Cd * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    intro d _ s
    obtain ⟨Cd, hCd_nn, hCd⟩ := hasAsymptoticState_joint_moments_bound hA (fun r ↦ hx (s r))
    refine ⟨Cd, hCd_nn, fun n hn idx ↦ ?_⟩
    have hb := hCd n hn (fun _ ↦ idx)
    rw [← map_prod, gaussianExpect_rename_inl] at hb
    exact hb
  -- Take uniform maxima over all finite tuples
  let C_joint : ℝ := ∑ s : Fin q → Fin (t + 1), Cs s
  have hC_joint_nn : 0 ≤ C_joint := Finset.sum_nonneg fun s _ ↦ hCs_nn s
  let C_1 : ℝ := ∑ d : Fin (q + 1), ∑ s : Fin d.1 → Fin (t + 1),
    (Classical.choose (hsingle_bound d.1 (Nat.le_of_lt_succ d.2) s))
  let M_E : ℝ := 1 + ∑ d : Fin (q + 1), ∑ s : Fin d.1 → Fin (t + 1),
    |E_Omega (∏ r : Fin d.1, X (s r))|
  have hC1_nn : 0 ≤ C_1 := Finset.sum_nonneg fun d _ ↦ Finset.sum_nonneg fun s _ ↦
    (Classical.choose_spec (hsingle_bound d.1 (Nat.le_of_lt_succ d.2) s)).1
  have hME_ge1 : 1 ≤ M_E := by
    have : 0 ≤ ∑ d : Fin (q + 1), ∑ s : Fin d.1 → Fin (t + 1),
        |E_Omega (∏ r : Fin d.1, X (s r))| :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    linarith
  let C_tot : ℝ := C_joint + (q : ℝ) * (M_E + C_1) ^ q * C_1
  have hC_tot_nn : 0 ≤ C_tot := by positivity
  refine ⟨fun n ↦ if n = 0 then 0 else C_tot * (n : ℝ) ^ (-(1 / 2 : ℝ)), ?_, ?_⟩
  · have hzero : Tendsto (fun n : ℕ ↦ C_tot * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := C_tot)).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop)
    refine hzero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    simp [Nat.ne_of_gt hn]
  · intro n k hksum
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp only [ite_true]
      have hk0 : k = 0 := by
        ext ⟨i, _⟩; exact Fin.elim0 i
      subst hk0; simp
    · dsimp only
      rw [ite_eq_right (Nat.ne_of_gt hn)]
      -- Expand `k` as a list of length `q` of `(i, s)` pairs
      let pairs : List (Fin n × Fin (t + 1)) :=
        k.support.toList.flatMap fun p ↦ List.replicate (k p) p
      have hlen : pairs.length = q := by
        have h1 : pairs.length = ∑ p ∈ k.support, k p := by
          dsimp only [pairs]
          rw [List.length_flatMap]
          have : (k.support.toList.map (fun p ↦ (List.replicate (k p) p).length)).sum =
              (k.support.toList.map k).sum := by
            congr 1; exact List.map_congr_left fun p _ ↦ List.length_replicate
          rw [this, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [h1]; exact hksum
      let seq : Fin q → Fin n × Fin (t + 1) := fun r ↦ pairs.get (r.cast hlen.symm)
      have hprod_eq : ∀ ω : Ω,
          (k.prod fun p m ↦ x p.2 n (A n ω) p.1 ^ m) =
            ∏ r : Fin q, x (seq r).2 n (A n ω) (seq r).1 := by
        intro ω
        have h1 := finset_prod_pow_eq_flatMap_prod k.support k
          (fun p ↦ x p.2 n (A n ω) p.1)
        dsimp only at h1
        rw [Finsupp.prod, ← h1]
        exact (Fintype.prod_equiv (finCongr hlen.symm) _ _ (fun _ ↦ rfl)).symm
      -- Exact independence factorization of `gaussianExpect` across distinct coordinates
      let S_coord : Finset (Fin n) := k.support.image Prod.fst
      have hge_factor :
          gaussianExpect (∏ r : Fin q,
            MvPolynomial.rename (fun σ ↦ Sum.inl (σ, (seq r).1)) (X (seq r).2)) =
          ∏ i ∈ S_coord, E_Omega (∏ s : Fin (t + 1), X s ^ k (i, s)) := by
        -- Group product over `Fin q` by coordinate `i ∈ S_coord`
        let emb (i : Fin n) : OneBranchTree → (OneBranchTree × Fin n) ⊕ UnlabeledTree :=
          fun σ ↦ Sum.inl (σ, i)
        have hpoly_eq : (∏ r : Fin q, MvPolynomial.rename (emb (seq r).1) (X (seq r).2)) =
            ∏ i ∈ S_coord, MvPolynomial.rename (emb i) (∏ s : Fin (t + 1), X s ^ k (i, s)) := by
          have h1 : (∏ r : Fin q, MvPolynomial.rename (emb (seq r).1) (X (seq r).2)) =
              k.prod fun p m ↦ MvPolynomial.rename (emb p.1) (X p.2) ^ m := by
            have hf := finset_prod_pow_eq_flatMap_prod k.support k
              (fun p ↦ MvPolynomial.rename (emb p.1) (X p.2))
            dsimp only at hf
            rw [Finsupp.prod, ← hf]
            exact Fintype.prod_equiv (finCongr hlen.symm) _ _ (fun _ ↦ rfl)
          rw [h1, Finsupp.prod]
          rw [← Finset.prod_fiberwise_of_maps_to (g := Prod.fst) (t := S_coord)
            (fun p hp ↦ Finset.mem_image_of_mem Prod.fst hp)]
          refine Finset.prod_congr rfl fun i _ ↦ ?_
          rw [map_prod]
          symm
          calc ∏ s : Fin (t + 1), MvPolynomial.rename (emb i) (X s ^ k (i, s))
              = ∏ s ∈ Finset.univ.filter (fun s : Fin (t + 1) ↦ (i, s) ∈ k.support),
                  MvPolynomial.rename (emb i) (X s ^ k (i, s)) := by
                symm
                refine Finset.prod_subset (Finset.filter_subset _ _) fun s _ hnot ↦ ?_
                have hk0 : k (i, s) = 0 := Finsupp.notMem_support_iff.mp (by simpa using hnot)
                simp [hk0]
            _ = ∏ p ∈ k.support.filter (fun p ↦ p.1 = i),
                  MvPolynomial.rename (emb p.1) (X p.2) ^ k p := by
                refine Finset.prod_bij (fun s _ ↦ (i, s)) ?_ ?_ ?_ ?_
                · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
                  exact ⟨hs, trivial⟩
                · intro s₁ _ s₂ _ h; exact (Prod.mk.inj h).2
                · rintro ⟨i', s⟩ hp
                  simp only [Finset.mem_filter] at hp
                  rcases hp with ⟨hsupp, rfl⟩
                  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp⟩, rfl⟩
                · intro s _; simp [map_pow]
        rw [hpoly_eq]
        -- Disjoint variable sets across distinct coordinates `i ∈ S_coord` ⇒ gaussianExpect factors
        have hvars_disj : ∀ (i : Fin n) (T : Finset (Fin n)), i ∉ T →
            ∀ (p : MvPolynomial ((OneBranchTree × Fin n) ⊕ UnlabeledTree) ℝ)
              (q' : MvPolynomial ((OneBranchTree × Fin n) ⊕ UnlabeledTree) ℝ),
              (∀ v ∈ p.vars, ∃ σ, v = Sum.inl (σ, i)) →
              (∀ v ∈ q'.vars, ∃ σ, ∃ j ∈ T, v = Sum.inl (σ, j)) →
              gaussianExpect (p * q') = gaussianExpect p * gaussianExpect q' := by
          intro i T hiT p q' hp hq'
          have hdisj : Disjoint p.vars q'.vars := by
            rw [Finset.disjoint_left]
            intro v hvp hvq
            obtain ⟨σ₁, rfl⟩ := hp v hvp
            obtain ⟨σ₂, j, hjT, hEq⟩ := hq' _ hvq
            have hij : i = j := (Prod.mk.inj (Sum.inl.inj hEq)).2
            exact hiT (hij ▸ hjT)
          conv_lhs => rw [p.as_sum, q'.as_sum]
          rw [Finset.sum_mul]
          simp_rw [Finset.mul_sum, MvPolynomial.monomial_mul_monomial, gaussianExpect_sum]
          conv_rhs =>
            rw [p.as_sum, q'.as_sum, gaussianExpect_sum, gaussianExpect_sum, Finset.sum_mul]
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun d₁ hd₁ ↦ Finset.sum_congr rfl fun d₂ hd₂ ↦ ?_
          rw [gaussianExpect_monomial, gaussianExpect_monomial, gaussianExpect_monomial]
          have hd_disj : Disjoint d₁.support d₂.support := by
            rw [Finset.disjoint_left]
            intro v hv1 hv2
            exact Finset.disjoint_left.mp hdisj
              ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d₁, hd₁, hv1⟩)
              ((MvPolynomial.mem_vars_iff_mem_support v).mpr ⟨d₂, hd₂, hv2⟩)
          have hsupp : (d₁ + d₂).support = d₁.support ∪ d₂.support := by
            ext v
            simp only [Finsupp.mem_support_iff, Finsupp.add_apply, Finset.mem_union]
            omega
          rw [hsupp, Finset.prod_union hd_disj]
          have hp1 : ∏ v ∈ d₁.support, ∫ z, z ^ ((d₁ + d₂) v) ∂gaussianReal 0 (gaussVarOf v) =
              ∏ v ∈ d₁.support, ∫ z, z ^ (d₁ v) ∂gaussianReal 0 (gaussVarOf v) := by
            refine Finset.prod_congr rfl fun v hv ↦ ?_
            have h0 : d₂ v = 0 :=
              Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp hd_disj hv)
            simp [Finsupp.add_apply, h0]
          have hp2 : ∏ v ∈ d₂.support, ∫ z, z ^ ((d₁ + d₂) v) ∂gaussianReal 0 (gaussVarOf v) =
              ∏ v ∈ d₂.support, ∫ z, z ^ (d₂ v) ∂gaussianReal 0 (gaussVarOf v) := by
            refine Finset.prod_congr rfl fun v hv ↦ ?_
            have h0 : d₁ v = 0 :=
              Finsupp.notMem_support_iff.mp (Finset.disjoint_right.mp hd_disj hv)
            simp [Finsupp.add_apply, h0]
          rw [hp1, hp2]; ring
        have hfactor_finset : ∀ T : Finset (Fin n),
            gaussianExpect (∏ i ∈ T,
              MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i))
                (∏ s : Fin (t + 1), X s ^ k (i, s))) =
            ∏ i ∈ T, gaussianExpect
              (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i))
                (∏ s : Fin (t + 1), X s ^ k (i, s))) := by
          intro T
          induction T using Finset.induction_on with
          | empty =>
            simp only [Finset.prod_empty]
            have h1 : (1 : MvPolynomial ((OneBranchTree × Fin n) ⊕ UnlabeledTree) ℝ) =
                MvPolynomial.C 1 := (map_one MvPolynomial.C).symm
            rw [h1, gaussianExpect_C]
          | insert i T hiT ih =>
            rw [Finset.prod_insert hiT, Finset.prod_insert hiT, ← ih]
            refine hvars_disj i T hiT _ _ ?_ ?_
            · intro v hv
              obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hv)
              exact ⟨σ, rfl⟩
            · intro v hv
              have hsub : (∏ j ∈ T, MvPolynomial.rename
                    (fun σ ↦ (Sum.inl (σ, j) : (OneBranchTree × Fin n) ⊕ UnlabeledTree))
                    (∏ s : Fin (t + 1), X s ^ k (j, s))).vars ⊆
                  T.biUnion (fun j ↦ (MvPolynomial.rename
                    (fun σ ↦ (Sum.inl (σ, j) : (OneBranchTree × Fin n) ⊕ UnlabeledTree))
                    (∏ s : Fin (t + 1), X s ^ k (j, s))).vars) := by
                clear ih hiT hv
                induction T using Finset.induction_on with
                | empty => simp
                | insert a s ha ihs =>
                  rw [Finset.prod_insert ha, Finset.biUnion_insert]
                  exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union_right ihs)
              obtain ⟨j, hjT, hvj⟩ := Finset.mem_biUnion.mp (hsub hv)
              obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp (MvPolynomial.vars_rename _ _ hvj)
              exact ⟨σ, j, hjT, rfl⟩
        rw [hfactor_finset S_coord]
        refine Finset.prod_congr rfl fun i _ ↦ gaussianExpect_rename_inl i _
      -- Now combine joint-moment bound with per-coordinate product-difference bound!
      have h1 : |∫ ω, (k.prod fun p m ↦ x p.2 n (A n ω) p.1 ^ m) ∂P -
          ∏ i ∈ S_coord, E_Omega (∏ s : Fin (t + 1), X s ^ k (i, s))| ≤
          C_joint * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        simp_rw [hprod_eq]
        rw [← hge_factor]
        refine (hCs (fun r ↦ (seq r).2) n hn (fun r ↦ (seq r).1)).trans ?_
        refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _)
        exact Finset.single_le_sum (fun s _ ↦ hCs_nn s) (Finset.mem_univ _)
      have h2_each : ∀ i ∈ S_coord,
          |∫ ω, (∏ s : Fin (t + 1), x s n (A n ω) i ^ k (i, s)) ∂P -
            E_Omega (∏ s : Fin (t + 1), X s ^ k (i, s))| ≤
            C_1 * (n : ℝ) ^ (-(1 / 2 : ℝ)) ∧
          |E_Omega (∏ s : Fin (t + 1), X s ^ k (i, s))| ≤ M_E := by
        intro i hi
        let d_i : ℕ := ∑ s : Fin (t + 1), k (i, s)
        have hdi_le : d_i ≤ q := by
          rw [← hksum, Finsupp.sum]
          have hsub : (Finset.univ.image fun s : Fin (t + 1) ↦ (i, s)) ∩ k.support ⊆ k.support :=
            Finset.inter_subset_right
          calc d_i = ∑ s ∈ Finset.univ.filter (fun s : Fin (t + 1) ↦ (i, s) ∈ k.support),
                  k (i, s) := by
                symm
                refine Finset.sum_subset (Finset.filter_subset _ _) fun s _ hnot ↦ ?_
                exact Finsupp.notMem_support_iff.mp (by simpa using hnot)
            _ = ∑ p ∈ k.support.filter (fun p ↦ p.1 = i), k p := by
                refine Finset.sum_bij (fun s _ ↦ (i, s)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
                · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
                  exact ⟨hs, trivial⟩
                · intro s₁ _ s₂ _ h; exact (Prod.mk.inj h).2
                · rintro ⟨i', s⟩ hp; simp only [Finset.mem_filter] at hp
                  rcases hp with ⟨hsupp, rfl⟩
                  exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupp⟩, rfl⟩
            _ ≤ ∑ p ∈ k.support, k p := Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
        let list_i : List (Fin (t + 1)) :=
          (Finset.univ : Finset (Fin (t + 1))).toList.flatMap fun s ↦ List.replicate (k (i, s)) s
        have hlen_i : list_i.length = d_i := by
          dsimp only [list_i, d_i]
          rw [List.length_flatMap]
          have : ((Finset.univ : Finset (Fin (t + 1))).toList.map
              (fun s ↦ (List.replicate (k (i, s)) s).length)).sum =
              ((Finset.univ : Finset (Fin (t + 1))).toList.map fun s ↦ k (i, s)).sum := by
            congr 1; exact List.map_congr_left fun s _ ↦ List.length_replicate
          rw [this, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        let si : Fin d_i → Fin (t + 1) := fun r ↦ list_i.get (r.cast hlen_i.symm)
        have hprod_si : ∀ (f : Fin (t + 1) → ℝ),
            (∏ s : Fin (t + 1), f s ^ k (i, s)) = ∏ r : Fin d_i, f (si r) := by
          intro f
          rw [← finset_prod_pow_eq_flatMap_prod Finset.univ (fun s ↦ k (i, s)) f]
          exact (Fintype.prod_equiv (finCongr hlen_i.symm) _ _ fun _ ↦ rfl).symm
        have hprod_si_X : (∏ s : Fin (t + 1), X s ^ k (i, s)) = ∏ r : Fin d_i, X (si r) := by
          rw [← finset_prod_pow_eq_flatMap_prod Finset.univ (fun s ↦ k (i, s)) X]
          exact (Fintype.prod_equiv (finCongr hlen_i.symm) _ _ fun _ ↦ rfl).symm
        constructor
        · simp_rw [hprod_si]
          rw [hprod_si_X]
          have hb := (Classical.choose_spec (hsingle_bound d_i hdi_le si)).2 n hn i
          refine hb.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (Nat.cast_nonneg n) _))
          have h1 : Classical.choose (hsingle_bound d_i hdi_le si) ≤
              ∑ s : Fin d_i → Fin (t + 1), Classical.choose (hsingle_bound d_i hdi_le s) :=
            Finset.single_le_sum (f := fun s : Fin d_i → Fin (t + 1) ↦
                Classical.choose (hsingle_bound d_i hdi_le s))
              (fun s _ ↦ (Classical.choose_spec (hsingle_bound d_i hdi_le s)).1)
              (Finset.mem_univ si)
          have h2 : (∑ s : Fin d_i → Fin (t + 1), Classical.choose (hsingle_bound d_i hdi_le s)) ≤
              C_1 :=
            Finset.single_le_sum (f := fun (d : Fin (q + 1)) ↦
                ∑ s : Fin d.1 → Fin (t + 1),
                  Classical.choose (hsingle_bound d.1 (Nat.le_of_lt_succ d.2) s))
              (fun (d : Fin (q + 1)) _ ↦ Finset.sum_nonneg fun s _ ↦
                (Classical.choose_spec (hsingle_bound d.1 (Nat.le_of_lt_succ d.2) s)).1)
              (Finset.mem_univ (⟨d_i, Nat.lt_succ_of_le hdi_le⟩ : Fin (q + 1)))
          exact h1.trans h2
        · rw [hprod_si_X]
          have h1 : |E_Omega (∏ r : Fin d_i, X (si r))| ≤
              ∑ s : Fin d_i → Fin (t + 1), |E_Omega (∏ r : Fin d_i, X (s r))| :=
            Finset.single_le_sum
              (f := fun s : Fin d_i → Fin (t + 1) ↦ |E_Omega (∏ r : Fin d_i, X (s r))|)
              (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ si)
          let g : Fin (q + 1) → ℝ := fun d ↦
            ∑ s : Fin d.1 → Fin (t + 1), |E_Omega (∏ r : Fin d.1, X (s r))|
          have h2 : g ⟨d_i, Nat.lt_succ_of_le hdi_le⟩ ≤ ∑ d : Fin (q + 1), g d :=
            Finset.single_le_sum (f := g) (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
              (Finset.mem_univ (⟨d_i, Nat.lt_succ_of_le hdi_le⟩ : Fin (q + 1)))
          dsimp only [M_E, g] at h2 ⊢; linarith
      have hScard_le : S_coord.card ≤ q := by
        calc S_coord.card ≤ k.support.card := Finset.card_image_le
          _ = ∑ _ ∈ k.support, 1 := by simp
          _ ≤ ∑ p ∈ k.support, k p := Finset.sum_le_sum fun p hp ↦
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hp)
          _ = q := hksum
      have hprod_diff : ∀ (T : Finset (Fin n)) (u v : Fin n → ℝ) (B δ : ℝ),
          0 ≤ B → 0 ≤ δ →
          (∀ i ∈ T, |u i| ≤ B ∧ |v i| ≤ B ∧ |u i - v i| ≤ δ) →
          |∏ i ∈ T, u i - ∏ i ∈ T, v i| ≤ (T.card : ℝ) * B ^ (T.card - 1) * δ := by
        intro T u v B δ hB hδ hT
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
          have hstep : u a * ∏ i ∈ s, u i - v a * ∏ i ∈ s, v i =
              (u a - v a) * ∏ i ∈ s, u i + v a * (∏ i ∈ s, u i - ∏ i ∈ s, v i) := by ring
          rw [hstep]
          have ha_bd := hT a (Finset.mem_insert_self a s)
          have hs_bd : ∀ i ∈ s, |u i| ≤ B ∧ |v i| ≤ B ∧ |u i - v i| ≤ δ :=
            fun i hi ↦ hT i (Finset.mem_insert_of_mem hi)
          have hprod_u : |∏ i ∈ s, u i| ≤ B ^ s.card := by
            rw [Finset.abs_prod]
            calc ∏ i ∈ s, |u i| ≤ ∏ _ ∈ s, B :=
                  Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) (fun i hi ↦ (hs_bd i hi).1)
              _ = B ^ s.card := by simp
          have hih := ih hs_bd
          refine (abs_add_le _ _).trans ?_
          rw [abs_mul, abs_mul]
          have ht1 : |u a - v a| * |∏ i ∈ s, u i| ≤ δ * B ^ s.card :=
            mul_le_mul ha_bd.2.2 hprod_u (abs_nonneg _) hδ
          have ht2 : |v a| * |∏ i ∈ s, u i - ∏ i ∈ s, v i| ≤
              B * ((s.card : ℝ) * B ^ (s.card - 1) * δ) :=
            mul_le_mul ha_bd.2.1 hih (abs_nonneg _) hB
          have hpow_s : B * ((s.card : ℝ) * B ^ (s.card - 1) * δ) =
              (s.card : ℝ) * B ^ s.card * δ := by
            rcases Nat.eq_zero_or_pos s.card with hsc0 | hsc_pos
            · simp [hsc0]
            · have h1 : B * B ^ (s.card - 1) = B ^ s.card := by
                rw [← pow_succ', Nat.sub_add_cancel hsc_pos]
              calc B * ((s.card : ℝ) * B ^ (s.card - 1) * δ)
                  = (s.card : ℝ) * (B * B ^ (s.card - 1)) * δ := by ring
                _ = (s.card : ℝ) * B ^ s.card * δ := by rw [h1]
          rw [hpow_s] at ht2
          rw [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
          linarith
      have hnr_le1 : (n : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 := by
        have h1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
        exact Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      have h2 := hprod_diff S_coord
        (fun i ↦ E_Omega (∏ s : Fin (t + 1), X s ^ k (i, s)))
        (fun i ↦ ∫ ω, (∏ s : Fin (t + 1), x s n (A n ω) i ^ k (i, s)) ∂P)
        (M_E + C_1) (C_1 * (n : ℝ) ^ (-(1 / 2 : ℝ))) (by positivity)
        (mul_nonneg hC1_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _))
        (fun i hi ↦ by
          obtain ⟨hdiff_i, hE_i⟩ := h2_each i hi
          have hdiff_i1 : |∫ ω, (∏ s : Fin (t + 1), x s n (A n ω) i ^ k (i, s)) ∂P -
              E_Omega (∏ s : Fin (t + 1), X s ^ k (i, s))| ≤ C_1 :=
            hdiff_i.trans (by nlinarith)
          refine ⟨by linarith, ?_, by rwa [abs_sub_comm]⟩
          have htri := abs_sub_abs_le_abs_sub
            (∫ ω, (∏ s : Fin (t + 1), x s n (A n ω) i ^ k (i, s)) ∂P)
            (E_Omega (∏ s : Fin (t + 1), X s ^ k (i, s)))
          linarith)
      have hB_ge1 : 1 ≤ M_E + C_1 := by linarith
      have h2' : |∏ i ∈ S_coord, E_Omega (∏ s : Fin (t + 1), X s ^ k (i, s)) -
          ∏ i ∈ S_coord, ∫ ω, (∏ s : Fin (t + 1), x s n (A n ω) i ^ k (i, s)) ∂P| ≤
          ((q : ℝ) * (M_E + C_1) ^ q * C_1) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        refine h2.trans ?_
        have hpow_le : (M_E + C_1) ^ (S_coord.card - 1) ≤ (M_E + C_1) ^ q :=
          pow_le_pow_right₀ hB_ge1 (by omega)
        have hcard_le : (S_coord.card : ℝ) ≤ (q : ℝ) := Nat.cast_le.mpr hScard_le
        have hmul1 : (S_coord.card : ℝ) * (M_E + C_1) ^ (S_coord.card - 1) ≤
            (q : ℝ) * (M_E + C_1) ^ q :=
          mul_le_mul hcard_le hpow_le (by positivity) (Nat.cast_nonneg q)
        have hmul2 := mul_le_mul_of_nonneg_right hmul1
          (mul_nonneg hC1_nn (Real.rpow_nonneg (Nat.cast_nonneg n) (-(1 / 2 : ℝ))))
        linarith
      have htri := abs_sub_le
        (∫ ω, (k.prod fun p m ↦ x p.2 n (A n ω) p.1 ^ m) ∂P)
        (∏ i ∈ S_coord, E_Omega (∏ s : Fin (t + 1), X s ^ k (i, s)))
        (∏ i ∈ S_coord, ∫ ω, (∏ s : Fin (t + 1), x s n (A n ω) i ^ k (i, s)) ∂P)
      have hprod_S : (∏ i ∈ S_coord, ∫ ω, (∏ s : Fin (t + 1), x s n (A n ω) i ^ k (i, s)) ∂P) =
          ∏ i ∈ @Finset.image _ _ (Classical.decEq ((fun n ↦ Fin n) n)) Prod.fst k.support,
            ∫ ω, (∏ s : Fin (t + 1), x s n (A n ω) i ^ k (i, s)) ∂P :=
        Finset.prod_congr (by ext i; simp [S_coord]) (fun _ _ ↦ rfl)
      rw [hprod_S] at htri h2'
      refine htri.trans ?_
      dsimp only [C_tot]
      linarith [add_mul C_joint ((q : ℝ) * (M_E + C_1) ^ q * C_1) ((n : ℝ) ^ (-(1 / 2 : ℝ)))]

private theorem multiset_prod_measurable {α Ω : Type*} [MeasurableSpace Ω]
    (M : Multiset α) (f : α → Ω → ℝ) (hf : ∀ a ∈ M, Measurable (f a)) :
    Measurable (fun ω ↦ (M.map fun a ↦ f a ω).prod) := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hf a (Multiset.mem_cons_self a s)).mul
      (ih fun b hb ↦ hf b (Multiset.mem_cons_of_mem hb))

private theorem vectorDiagram_evalVector_measurable {Ω : Type*} [MeasurableSpace Ω]
    {n : ℕ} {A : Ω → Matrix (Fin n) (Fin n) ℝ} (hA : ∀ i j, Measurable (fun ω ↦ A ω i j))
    (a : VectorDiagram) (i : Fin n) :
    Measurable (fun ω ↦ a.evalVector (A ω) i) := by
  classical
  simp only [VectorDiagram.evalVector_eq]
  refine Finset.measurable_sum _ fun f _ ↦ Measurable.mul ?_ ?_
  · refine multiset_prod_measurable a.edges1 (fun e ω ↦ sym2Entry (A ω) (e.map f)) fun e _ ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.map_mk, sym2Entry_mk]
    exact ((hA (f x) (f y)).add (hA (f y) (f x))).div_const 2
  · refine multiset_prod_measurable a.edges2
      (fun e ω ↦ sym2Entry (A ω) (e.map f) ^ 2 - (n : ℝ)⁻¹) fun e _ ↦ ?_
    induction e using Sym2.ind with | _ x y =>
    simp only [Sym2.map_mk, sym2Entry_mk]
    exact ((((hA (f x) (f y)).add (hA (f y) (f x))).div_const 2).pow_const 2).sub measurable_const

private theorem log_rpow_mul_inv_sqrt_tendsto_zero (C : ℝ) (hC : 0 < C) :
    Tendsto (fun n : ℕ ↦ (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ)))
      atTop (𝓝 0) := by
  let k : ℕ := Nat.ceil C
  have hCk : C ≤ (k : ℝ) := Nat.le_ceil C
  let B : ℝ := ((4 * k + 4 : ℕ) : ℝ) ^ k * (2 : ℝ) ^ (1 / 4 : ℝ)
  have hupper : Tendsto (fun n : ℕ ↦ B * (n : ℝ) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := B)).mul
      ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 4)).comp tendsto_natCast_atTop_atTop)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 2) :=
      Real.log_nonneg (by linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn])
    exact mul_nonneg (Real.rpow_nonneg hlog_nn C) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
    have hn2_pos : (0 : ℝ) < (n : ℝ) + 2 := by linarith
    have hlog_ge1 : 1 ≤ Real.log ((n : ℝ) + 2) := by
      have hexp : Real.exp 1 ≤ (n : ℝ) + 2 := by linarith [Real.exp_one_lt_d9]
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log ((n : ℝ) + 2) := Real.log_le_log (Real.exp_pos 1) hexp
    have hlog_C : (Real.log ((n : ℝ) + 2)) ^ C ≤ (Real.log ((n : ℝ) + 2)) ^ k := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hlog_ge1 hCk
    let a : ℝ := (((4 * k + 4 : ℕ) : ℝ))⁻¹
    have ha_pos : 0 < a := inv_pos.mpr (by positivity)
    have hlog_le : Real.log ((n : ℝ) + 2) ≤ ((4 * k + 4 : ℕ) : ℝ) * ((n : ℝ) + 2) ^ a := by
      have hx_pos : 0 < ((n : ℝ) + 2) ^ a := Real.rpow_pos_of_pos hn2_pos a
      have h1 : Real.log (((n : ℝ) + 2) ^ a) ≤ ((n : ℝ) + 2) ^ a := by
        linarith [Real.log_le_sub_one_of_pos hx_pos]
      rw [Real.log_rpow hn2_pos] at h1
      have hpos4 : (0 : ℝ) < ((4 * k + 4 : ℕ) : ℝ) := by positivity
      have h2 := mul_le_mul_of_nonneg_left h1 hpos4.le
      have hmul : ((4 * k + 4 : ℕ) : ℝ) * (a * Real.log ((n : ℝ) + 2)) =
          Real.log ((n : ℝ) + 2) := by
        dsimp only [a]; field_simp [hpos4.ne']
      linarith
    have hpow_le : (Real.log ((n : ℝ) + 2)) ^ k ≤
        ((4 * k + 4 : ℕ) : ℝ) ^ k * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
      calc (Real.log ((n : ℝ) + 2)) ^ k
          ≤ (((4 * k + 4 : ℕ) : ℝ) * ((n : ℝ) + 2) ^ a) ^ k :=
            pow_le_pow_left₀ (by linarith) hlog_le k
        _ = ((4 * k + 4 : ℕ) : ℝ) ^ k * (((n : ℝ) + 2) ^ a) ^ k := mul_pow _ _ k
        _ = ((4 * k + 4 : ℕ) : ℝ) ^ k * ((n : ℝ) + 2) ^ (a * (k : ℝ)) := by
            rw [← Real.rpow_natCast (((n : ℝ) + 2) ^ a), ← Real.rpow_mul hn2_pos.le]
        _ ≤ ((4 * k + 4 : ℕ) : ℝ) ^ k * ((n : ℝ) + 2) ^ (1 / 4 : ℝ) := by
            refine mul_le_mul_of_nonneg_left
              (Real.rpow_le_rpow_of_exponent_le (by linarith) ?_) (by positivity)
            dsimp only [a]
            have hpos4 : (0 : ℝ) < ((4 * k + 4 : ℕ) : ℝ) := by positivity
            rw [inv_mul_le_iff₀ hpos4]
            push_cast; linarith
    have hn2_rpow :
        ((n : ℝ) + 2) ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) := by
      rw [← Real.mul_rpow (by norm_num) hn_pos.le]
      exact Real.rpow_le_rpow hn2_pos.le (by linarith) (by norm_num)
    calc (Real.log ((n : ℝ) + 2)) ^ C * (n : ℝ) ^ (-(1 / 2 : ℝ))
        ≤ (Real.log ((n : ℝ) + 2)) ^ k * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hlog_C (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (((4 * k + 4 : ℕ) : ℝ) ^ k * ((n : ℝ) + 2) ^ (1 / 4 : ℝ)) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right hpow_le (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (((4 * k + 4 : ℕ) : ℝ) ^ k * ((2 : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ))) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hn2_rpow (by positivity))
            (Real.rpow_nonneg hn_pos.le _)
      _ = B * ((n : ℝ) ^ (1 / 4 : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) := by dsimp only [B]; ring
      _ = B * (n : ℝ) ^ (-(1 / 4 : ℝ)) := by
          rw [← Real.rpow_add hn_pos]; norm_num

/-- **Theorem `thm:general-state-evolution` (part (i), unconditional convergence in distribution)**:
for any finite tuple of vector diagram expressions $(x_0, \dots, x_t)$ having asymptotic states
$(X_0, \dots, X_t)$ (of arbitrary polynomial degree!), and any sequence of coordinate indices
$i_n \in [n]$, the finite-dimensional trajectory $(x_{0, i_n}, \dots, x_{t, i_n})$ converges in
distribution to the law of $(X_0, \dots, X_t)$ on the asymptotic Gaussian probability space.

Note: unlike a naive application of the method of moments directly to higher-degree polynomials
in Gaussians (which can fail determinacy, see `exists_not_tendstoInDistribution_gaussian_pow_nine`),
this holds **unconditionally** by applying the method of moments to the finitely many underlying
Gaussian generators $(Z_{\sigma, i_n})_{\sigma \in S}$, followed by the Continuous Mapping Theorem
and Slutsky's theorem. -/
theorem hasAsymptoticState_tendstoInDistribution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    {t : ℕ} {x : Fin (t + 1) → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ}
    {X : Fin (t + 1) → OmegaSpace} (hx : ∀ s : Fin (t + 1), HasAsymptoticState (x s) (X s))
    (hx_meas : ∀ (n : ℕ), 0 < n → ∀ (i : Fin n) (s : Fin (t + 1)),
      Measurable (fun ω ↦ x s n (A n ω) i))
    (idx : ∀ n : ℕ, 0 < n → Fin n) :
    let S : Finset OneBranchTree := Finset.univ.biUnion fun s : Fin (t + 1) ↦ (X s).vars
    let μS : Measure (S → ℝ) := Measure.pi fun σ : S ↦ gaussianReal 0 (σ.1.1.autCard : ℝ≥0)
    let Z_lim : (S → ℝ) → Fin (t + 1) → ℝ := fun z s ↦
      MvPolynomial.aeval (fun σ ↦ if h : σ ∈ S then z ⟨σ, h⟩ else 0) (X s)
    TendstoInDistribution
      (fun n ω s ↦ if hn : 0 < n then x s n (A n ω) (idx n hn) else 0)
      atTop Z_lim (fun _ ↦ P) μS := by
  intro S μS Z_lim
  let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let μG : Measure (Fin S.card → ℝ) :=
    Measure.pi fun r : Fin S.card ↦ gaussianReal 0 ((eS r).1.1.autCard : ℝ≥0)
  let G : ℕ → Ω → Fin S.card → ℝ := fun n ω r ↦
    if hn : 0 < n then (eS r).1.1.evalVector (A n ω) (idx n hn) else 0
  have hG_meas : ∀ n : ℕ, Measurable (G n) := by
    intro n
    refine measurable_pi_iff.mpr fun r ↦ ?_
    by_cases hn : 0 < n
    · simp only [G, dite_eq_left hn]
      obtain ⟨a, ha⟩ := Quotient.exists_rep (eS r).1.1
      have hfun : (fun ω ↦ (eS r).1.1.evalVector (A n ω) (idx n hn)) =
          fun ω ↦ a.evalVector (A n ω) (idx n hn) := by funext ω; rw [← ha]; rfl
      rw [hfun]
      exact vectorDiagram_evalVector_measurable (hA n).2.2.2.2.2.2.1 a (idx n hn)
    · simp only [G, dite_eq_right hn]; exact measurable_const
  -- Step 1: G_n →ᵈ μG via Gaussian method of moments (degree 1)
  have hG_dist : TendstoInDistribution G atTop id (fun _ ↦ P) μG := by
    refine tendstoInDistribution_of_tendsto_moments_of_deg_le_two_gaussian hG_meas measurable_id
      ?_ ?_ ?_ ?_
    · intro n q
      by_cases hn : 0 < n
      · let list_q : List (Fin S.card) :=
          (Finset.univ : Finset (Fin S.card)).toList.flatMap fun r ↦ List.replicate (q r) r
        let Q : ℕ := list_q.length
        have hrep : ∀ j : Fin Q, ∃ a : VectorDiagram,
            FourierDiagram.mk a = (eS (list_q.get j)).1.1 :=
          fun j ↦ Quotient.exists_rep (eS (list_q.get j)).1.1
        choose af haf using hrep
        have hfun : (fun ω ↦ ∏ r : Fin S.card, G n ω r ^ q r) =
            fun ω ↦ (∏ j : Fin Q, (af j).evalVector (A n ω) (idx n hn)) *
              (∏ r : Fin 0, (Fin.elim0 r : ScalarDiagram).evalScalar (A n ω)) := by
          funext ω
          simp only [Fin.prod_univ_zero, mul_one, G, dite_eq_left hn]
          rw [← finset_prod_pow_eq_flatMap_prod Finset.univ q
            (fun r ↦ (eS r).1.1.evalVector (A n ω) (idx n hn))]
          refine Finset.prod_congr rfl fun j _ ↦ ?_; rw [← haf j]; rfl
        rw [hfun]
        exact wigner_integrable_prod_mixed (hn := hn) (hA n) af (fun _ ↦ idx n hn) Fin.elim0
      · have hconst : (fun ω ↦ ∏ r : Fin S.card, G n ω r ^ q r) =
            fun _ ↦ ∏ r : Fin S.card, (0 : ℝ) ^ q r := by
          funext ω; simp [G, dite_eq_right hn]
        rw [hconst]; exact integrable_const _
    · intro q
      exact MeasureTheory.Integrable.fintype_prod (f := fun r (z : ℝ) ↦ z ^ q r) fun r ↦
        integrable_pow_gaussianReal_var (q r) ((eS r).1.1.autCard : ℝ≥0)
    · intro q
      let list_q : List (Fin S.card) :=
        (Finset.univ : Finset (Fin S.card)).toList.flatMap fun r ↦ List.replicate (q r) r
      let Q : ℕ := list_q.length
      let Xseq : Fin Q → OmegaSpace := fun j ↦ MvPolynomial.X (eS (list_q.get j)).1
      obtain ⟨C, hC_nn, hC⟩ := hasAsymptoticState_treeEval_joint_moments_bound hA Xseq
      have hlim_eq : ∫ z : Fin S.card → ℝ, (∏ r : Fin S.card, z r ^ q r) ∂μG =
          E_Omega (∏ r : Fin S.card, (MvPolynomial.X (eS r).1 : OmegaSpace) ^ q r) := by
        let Pq : OmegaSpace := ∏ r : Fin S.card, (MvPolynomial.X (eS r).1 : OmegaSpace) ^ q r
        have hvars : Pq.vars ⊆ S := by
          have hsub : Pq.vars ⊆ Finset.univ.biUnion fun r : Fin S.card ↦
              ((MvPolynomial.X (eS r).1 : OmegaSpace) ^ q r).vars := by
            have hgen : ∀ (T : Finset (Fin S.card)),
                (∏ r ∈ T, (MvPolynomial.X (eS r).1 : OmegaSpace) ^ q r).vars ⊆
                  T.biUnion fun r ↦ ((MvPolynomial.X (eS r).1 : OmegaSpace) ^ q r).vars := by
              intro T
              induction T using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.biUnion_insert]
                exact (MvPolynomial.vars_mul _ _).trans (Finset.union_subset_union_right ih)
            exact hgen Finset.univ
          refine hsub.trans ?_
          intro σ hσ
          obtain ⟨r, _, hσr⟩ := Finset.mem_biUnion.mp hσ
          have hmem : σ ∈ (MvPolynomial.X (eS r).1 : OmegaSpace).vars :=
            MvPolynomial.vars_pow _ _ hσr
          rw [MvPolynomial.vars_X, Finset.mem_singleton] at hmem
          exact hmem ▸ (eS r).2
        rw [E_Omega_eq_integral_pi Pq S hvars]
        let ePi : (Fin S.card → ℝ) ≃ᵐ (S → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : S ↦ ℝ) eS
        have hmp : MeasurePreserving ePi μG μS := by
          have h1 := MeasureTheory.measurePreserving_piCongrLeft
            (fun σ : S ↦ gaussianReal 0 (σ.1.1.autCard : ℝ≥0)) eS
          simpa [μG, μS, ePi] using h1
        rw [← hmp.integral_comp']
        refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
        dsimp only [Pq]
        rw [map_prod]
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [map_pow, MvPolynomial.aeval_X, dite_eq_left (eS r).2]
        congr 1
        exact (Equiv.piCongrLeft_apply_apply (fun _ : S ↦ ℝ) eS z r).symm
      have htarget : Tendsto (fun n : ℕ ↦ C * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        simpa using (tendsto_const_nhds (x := C)).mul
          ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
            tendsto_natCast_atTop_atTop)
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htarget) ε hε
      refine ⟨max N 1, fun n hn ↦ ?_⟩
      have hn1 : 1 ≤ n := le_trans (le_max_right N 1) hn
      have hnN : N ≤ n := le_trans (le_max_left N 1) hn
      have hCn := hC n hn1 (fun _ ↦ idx n hn1)
      have hLHS : (fun ω ↦ ∏ r : Fin S.card, G n ω r ^ q r) =
          fun ω ↦ ∏ j : Fin Q, treeEval (Xseq j) n (A n ω) (idx n hn1) := by
        funext ω
        have hn0 : 0 < n := by omega
        simp only [G, dite_eq_left hn0]
        rw [← finset_prod_pow_eq_flatMap_prod Finset.univ q
          (fun r ↦ (eS r).1.1.evalVector (A n ω) (idx n hn0))]
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        dsimp only [Xseq]
        rw [← ZInf_oneBranch, treeEval_ZInf]; rfl
      have hRHS : gaussianExpect
          (∏ j : Fin Q, MvPolynomial.rename (fun σ ↦ Sum.inl (σ, idx n hn1)) (Xseq j)) =
          E_Omega (∏ r : Fin S.card, (MvPolynomial.X (eS r).1 : OmegaSpace) ^ q r) := by
        have hprod_X : (∏ j : Fin Q, Xseq j) =
            ∏ r : Fin S.card, (MvPolynomial.X (eS r).1 : OmegaSpace) ^ q r :=
          finset_prod_pow_eq_flatMap_prod Finset.univ q
            (fun r ↦ (MvPolynomial.X (eS r).1 : OmegaSpace))
        rw [← map_prod, hprod_X, gaussianExpect_rename_inl]
      simp only [id_eq]
      rw [Real.dist_eq, hlim_eq, hLHS, ← hRHS]
      have hdist := hN n hnN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg
        (mul_nonneg hC_nn (Real.rpow_nonneg (Nat.cast_nonneg n) _))] at hdist
      exact hCn.trans_lt hdist
    · intro r
      refine ⟨0, ((eS r).1.1.autCard : ℝ≥0), Polynomial.X, by simp, ?_⟩
      have heval : Measure.map (fun z : Fin S.card → ℝ ↦ z r) μG =
          gaussianReal 0 ((eS r).1.1.autCard : ℝ≥0) :=
        (MeasureTheory.measurePreserving_eval
          (fun j : Fin S.card ↦ gaussianReal 0 ((eS j).1.1.autCard : ℝ≥0)) r).map_eq
      change Measure.map (fun z : Fin S.card → ℝ ↦ z r) μG = _
      rw [heval]
      simp [Polynomial.eval_X]
  -- Step 2: Continuous Mapping Theorem via Φ : (Fin S.card → ℝ) → (Fin (t + 1) → ℝ)
  let ePi : (Fin S.card → ℝ) ≃ᵐ (S → ℝ) := MeasurableEquiv.piCongrLeft (fun _ : S ↦ ℝ) eS
  have hePi_apply : ∀ (z : Fin S.card → ℝ) (y : S), ePi z y = z (eS.symm y) := by
    intro z y
    have hy : y = eS (eS.symm y) := (eS.apply_symm_apply y).symm
    conv_lhs => rw [hy]
    exact Equiv.piCongrLeft_apply_apply (fun _ : S ↦ ℝ) eS z (eS.symm y)
  let Φ : (Fin S.card → ℝ) → Fin (t + 1) → ℝ := fun z ↦ Z_lim (ePi z)
  have hΦ_cont : Continuous Φ := by
    refine continuous_pi fun s ↦ ?_
    have hpoly : ∀ p : OmegaSpace, Continuous (fun z : Fin S.card → ℝ ↦
        MvPolynomial.aeval (fun σ ↦ if h : σ ∈ S then ePi z ⟨σ, h⟩ else 0) p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.aeval_C]; exact continuous_const
      | add p₁ p₂ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
      | mul_X p₁ σ h₁ =>
        simp only [map_mul, MvPolynomial.aeval_X]
        refine h₁.mul ?_
        by_cases hσ : σ ∈ S
        · simp only [dite_eq_left hσ]
          have hval : (fun z : Fin S.card → ℝ ↦ ePi z ⟨σ, hσ⟩) =
              fun z ↦ z (eS.symm ⟨σ, hσ⟩) := funext fun z ↦ hePi_apply z ⟨σ, hσ⟩
          rw [hval]; exact continuous_apply _
        · simp only [dite_eq_right hσ]; exact continuous_const
    exact hpoly (X s)
  have hΦG_dist_G : TendstoInDistribution (fun n ↦ Φ ∘ G n) atTop Φ (fun _ ↦ P) μG :=
    hG_dist.continuous_comp hΦ_cont
  have hmp : MeasurePreserving ePi μG μS := by
    have h1 := MeasureTheory.measurePreserving_piCongrLeft
      (fun σ : S ↦ gaussianReal 0 (σ.1.1.autCard : ℝ≥0)) eS
    simpa [μG, μS, ePi] using h1
  have hZ_cont : Continuous Z_lim := by
    refine continuous_pi fun s ↦ ?_
    have hpoly : ∀ p : OmegaSpace, Continuous (fun z : S → ℝ ↦
        MvPolynomial.aeval (fun σ ↦ if h : σ ∈ S then z ⟨σ, h⟩ else 0) p) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c => simp only [MvPolynomial.aeval_C]; exact continuous_const
      | add p₁ p₂ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
      | mul_X p₁ σ h₁ =>
        simp only [map_mul, MvPolynomial.aeval_X]
        refine h₁.mul ?_
        by_cases hσ : σ ∈ S
        · simp only [dite_eq_left hσ]; exact continuous_apply _
        · simp only [dite_eq_right hσ]; exact continuous_const
    exact hpoly (X s)
  have hΦG_dist : TendstoInDistribution (fun n ↦ Φ ∘ G n) atTop Z_lim (fun _ ↦ P) μS := by
    refine ⟨hΦG_dist_G.forall_aemeasurable, hZ_cont.measurable.aemeasurable, ?_⟩
    have hmap_eq : μS.map Z_lim = μG.map Φ := by
      rw [← hmp.map_eq, Measure.map_map hZ_cont.measurable ePi.measurable]; rfl
    have hprob_eq : (⟨μS.map Z_lim, inferInstance⟩ : ProbabilityMeasure (Fin (t + 1) → ℝ)) =
        ⟨μG.map Φ, inferInstance⟩ := Subtype.ext hmap_eq
    rw [hprob_eq]
    exact hΦG_dist_G.tendsto
  -- Step 3: Slutsky's theorem via ApproxOTildeHalf
  let Y : ℕ → Ω → Fin (t + 1) → ℝ :=
    fun n ω s ↦ if hn : 0 < n then x s n (A n ω) (idx n hn) else 0
  have hY_meas : ∀ n : ℕ, Measurable (Y n) := by
    intro n
    refine measurable_pi_iff.mpr fun s ↦ ?_
    by_cases hn : 0 < n
    · simp only [Y, dite_eq_left hn]; exact hx_meas n hn (idx n hn) s
    · simp only [Y, dite_eq_right hn]; exact measurable_const
  have hΦG_eq_eval : ∀ (n : ℕ) (hn : 0 < n) (ω : Ω) (s : Fin (t + 1)),
      Φ (G n ω) s = evalDiagPoly n (A n ω)
        (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, idx n hn)) (X s)) := by
    intro n hn ω s
    have hvars : (X s).vars ⊆ S := fun σ hσ ↦
      Finset.mem_biUnion.mpr ⟨s, Finset.mem_univ s, hσ⟩
    dsimp only [Φ, Z_lim]
    have h2 : evalDiagPoly n (A n ω)
        (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, idx n hn)) (X s)) =
        MvPolynomial.aeval (fun σ : OneBranchTree ↦ σ.1.evalVector (A n ω) (idx n hn)) (X s) := by
      rw [evalDiagPoly_eq, MvPolynomial.aeval_rename]
      rfl
    rw [h2]
    rw [(X s).as_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial]
    congr 1
    refine Finset.prod_congr rfl fun σ hσ ↦ ?_
    have hσS : σ ∈ S := hvars ((MvPolynomial.mem_vars_iff_mem_support σ).mpr ⟨d, hd, hσ⟩)
    dsimp only
    rw [dite_eq_left hσS]
    have heval : ePi (G n ω) ⟨σ, hσS⟩ = σ.1.evalVector (A n ω) (idx n hn) := by
      rw [hePi_apply]
      simp only [G, dite_eq_left hn, Equiv.apply_symm_apply]
    rw [heval]
  have hsub_meas : TendstoInMeasure P (Y - fun n ↦ Φ ∘ G n) atTop 0 := by
    rw [tendstoInMeasure_iff_measureReal_eNorm]
    intro ε hε hε_top
    have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_top
    have happrox : ∀ s : Fin (t + 1),
        ∃ Cs : ℝ, 0 < Cs ∧ WithHighProb P (fun n ↦ { ω | ∀ i : Fin n,
          |x s n (A n ω) i -
            evalDiagPoly n (A n ω) (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (X s))| ≤
            (Real.log ((n : ℝ) + 2)) ^ Cs * (n : ℝ) ^ (-(1 / 2 : ℝ)) }) := fun s ↦
      @vectorDiagramEqInf_approxOTildeHalf Ω _ P μ μ₀ A hA (x s)
        (fun n M i ↦ evalDiagPoly n M (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (X s)))
        (hasAsymptoticState_iff_evalDiagPoly.mp (hx s))
    choose Cs hCs_pos hCs_whp using happrox
    have hwhp_all : WithHighProb P (fun n ↦ ⋂ s ∈ (Finset.univ : Finset (Fin (t + 1))),
        { ω | ∀ i : Fin n,
          |x s n (A n ω) i -
            evalDiagPoly n (A n ω) (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (X s))| ≤
            (Real.log ((n : ℝ) + 2)) ^ (Cs s) * (n : ℝ) ^ (-(1 / 2 : ℝ)) }) :=
      WithHighProb.iInter_finset Finset.univ (fun s _ ↦ hCs_whp s)
    obtain ⟨M, hM_pos, hM_bound⟩ := hwhp_all 1
    have hsum_tendsto : Tendsto
        (fun n : ℕ ↦ ∑ s : Fin (t + 1),
          (Real.log ((n : ℝ) + 2)) ^ (Cs s) * (n : ℝ) ^ (-(1 / 2 : ℝ)))
        atTop (𝓝 0) := by
      have hgen : ∀ T : Finset (Fin (t + 1)),
          Tendsto (fun n : ℕ ↦ ∑ s ∈ T,
            (Real.log ((n : ℝ) + 2)) ^ (Cs s) * (n : ℝ) ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) := by
        intro T
        induction T using Finset.induction_on with
        | empty => simp
        | insert a s ha ih =>
          simp_rw [Finset.sum_insert ha]
          simpa using (log_rpow_mul_inv_sqrt_tendsto_zero (Cs a) (hCs_pos a)).add ih
      exact hgen Finset.univ
    have hterm_nn : ∀ (n : ℕ) (hn1 : 1 ≤ n) (s : Fin (t + 1)),
        0 ≤ (Real.log ((n : ℝ) + 2)) ^ (Cs s) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := fun n hn1 s ↦
      mul_nonneg
        (Real.rpow_nonneg
          (Real.log_nonneg (by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn1])) _)
        (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    have hev_lt : ∀ᶠ n : ℕ in atTop,
        (∑ s : Fin (t + 1), (Real.log ((n : ℝ) + 2)) ^ (Cs s) * (n : ℝ) ^ (-(1 / 2 : ℝ))) <
          ε.toReal := by
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum_tendsto) ε.toReal hε_pos
      filter_upwards [eventually_ge_atTop (max N 1)] with n hn
      have hdist := hN n (le_trans (le_max_left N 1) hn)
      rw [Real.dist_eq, sub_zero] at hdist
      rwa [abs_of_nonneg (Finset.sum_nonneg fun s _ ↦
        hterm_nn n (le_trans (le_max_right N 1) hn) s)] at hdist
    have hupper : Tendsto (fun n : ℕ ↦ M * (n : ℝ) ^ (-(1 : ℝ))) atTop (𝓝 0) := by
      simpa using (tendsto_const_nhds (x := M)).mul
        ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1)).comp tendsto_natCast_atTop_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
      (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_
    filter_upwards [hev_lt, eventually_ge_atTop 1] with n hn_lt hn1
    have hsub_set : { ω | ε ≤ ‖(Y - fun m ↦ Φ ∘ G m) n ω - 0‖ₑ } ⊆
        (⋂ s ∈ (Finset.univ : Finset (Fin (t + 1))),
          { ω | ∀ i : Fin n,
            |x s n (A n ω) i -
              evalDiagPoly n (A n ω) (MvPolynomial.rename (fun σ ↦ Sum.inl (σ, i)) (X s))| ≤
              (Real.log ((n : ℝ) + 2)) ^ (Cs s) * (n : ℝ) ^ (-(1 / 2 : ℝ)) })ᶜ := by
      intro ω hω hmem
      simp only [Set.mem_ofPred_eq, Pi.sub_apply, sub_zero, Function.comp_apply] at hω
      have hn0 : 0 < n := by omega
      have hnorm_lt : ‖Y n ω - Φ (G n ω)‖ < ε.toReal := by
        refine (pi_norm_le_iff_of_nonneg
          (Finset.sum_nonneg fun s _ ↦ hterm_nn n hn1 s)).mpr (fun s ↦ ?_) |>.trans_lt hn_lt
        have hs := (Set.mem_iInter₂.mp hmem s (Finset.mem_univ s)) (idx n hn0)
        simp only [Pi.sub_apply, Y, dite_eq_left hn0, hΦG_eq_eval n hn0 ω s, Real.norm_eq_abs]
        exact hs.trans (Finset.single_le_sum (fun r _ ↦ hterm_nn n hn1 r) (Finset.mem_univ s))
      have hle : ε.toReal ≤ ‖Y n ω - Φ (G n ω)‖ := by
        simpa [toReal_eNorm] using ENNReal.toReal_mono (by simp) hω
      linarith
    exact (measureReal_mono hsub_set (measure_ne_top P _)).trans (hM_bound n hn1)
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y Z_lim hΦG_dist hsub_meas
    (fun n ↦ (hY_meas n).aemeasurable)

/-- Every GFOM iterate $x_{t, i}(A_n)$ is measurable on the Wigner sample space. -/
theorem gfomIter_measurable
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (prog : ∀ t : ℕ, GFOMStep t) :
    ∀ (t n : ℕ) (i : Fin n), Measurable (fun ω ↦ gfomIter prog t n (A n ω) i) := by
  intro t
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    intro n i
    cases t with
    | zero =>
      simp only [gfomIter_zero]
      exact measurable_const
    | succ t =>
      simp only [gfomIter_succ]
      cases hstep : prog t with
      | matMul =>
        refine Finset.measurable_sum _ fun j _ ↦
          ((hA n).2.2.2.2.2.2.1 i j).mul (ih t (Nat.lt_succ_self t) n j)
      | poly f =>
        have hmeas_poly : ∀ p : MvPolynomial (Fin (t + 1)) ℝ,
            Measurable (fun ω ↦
              MvPolynomial.aeval (fun s : Fin (t + 1) ↦ gfomIter prog s.1 n (A n ω) i) p) := by
          intro p
          induction p using MvPolynomial.induction_on with
          | C c => simp only [MvPolynomial.aeval_C]; exact measurable_const
          | add p₁ p₂ h₁ h₂ => simp only [map_add]; exact h₁.add h₂
          | mul_X p₁ s h₁ =>
            simp only [map_mul, MvPolynomial.aeval_X]
            exact h₁.mul (ih s.1 s.2 n i)
        exact hmeas_poly f

private theorem gfom_empiricalExpectation_approxOTildeHalf
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (prog : ∀ t : ℕ, GFOMStep t) (t : ℕ) (f : MvPolynomial (Fin (t + 1)) ℝ) :
    ScalarApproxOTildeHalf P
      (fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
        MvPolynomial.aeval (fun s : Fin (t + 1) ↦ gfomIter prog s.1 n (A n ω) i) f)
      (fun _ _ ↦
        E_Omega (MvPolynomial.aeval (fun s : Fin (t + 1) ↦ gfomAsymptoticState prog s.1) f)) :=
  @empiricalExpectation_approxOTildeHalf Ω _ P μ μ₀ A hA
    (fun n M i ↦ MvPolynomial.aeval (fun s : Fin (t + 1) ↦ gfomIter prog s.1 n M i) f)
    (MvPolynomial.aeval (fun s : Fin (t + 1) ↦ gfomAsymptoticState prog s.1) f)
    (hasAsymptoticState_mvPolynomial (x := fun s : Fin (t + 1) ↦ gfomIter prog s.1)
      (X := fun s : Fin (t + 1) ↦ gfomAsymptoticState prog s.1)
      (fun s ↦ gfom_hasAsymptoticState prog s.1) f)

/-- **Theorem `thm:general-state-evolution`** (`results-statement.tex`, `app-state-evolution.tex`):
complete state evolution theorem for an arbitrary polynomial GFOM program `prog`:
1. **Unconditional distributional convergence & asymptotic independence**: for any $t \ge 0$ and
   any coordinate sequence $i_n \in [n]$, $(x_{0, i_n}, \dots, x_{t, i_n}) \overset{d}{\to}
   (X_0, \dots, X_t)$ on the Gaussian tree-polynomial probability space, and the coordinate
   trajectories are asymptotically independent (`AsymptoticallyIndependentTraj`).
2. **Empirical expectation concentration**: for every multivariate polynomial $f$ in $t + 1$
   variables, $\frac{1}{n} \sum_{i=1}^n f(x_{0, i}, \dots, x_{t, i}) =
   \mathbb{E}_\Omega[f(X_0, \dots, X_t)] + \widetilde{O}(n^{-1/2})$ with high probability.
3. **Diagrammatic tree approximation**: for every $s \le t$, $x_s$ has asymptotic state $X_s$
   given by the $+ / -$ recurrence `gfomAsymptoticState`. -/
theorem general_state_evolution
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {μ μ₀ : Measure ℝ}
    {A : ∀ n : ℕ, Ω → Matrix (Fin n) (Fin n) ℝ} (hA : IsWignerSequence P μ μ₀ A)
    (prog : ∀ t : ℕ, GFOMStep t) (t : ℕ) (idx : ∀ n : ℕ, 0 < n → Fin n) :
    let X : Fin (t + 1) → OmegaSpace := fun s ↦ gfomAsymptoticState prog s.1
    let S : Finset OneBranchTree := Finset.univ.biUnion fun s : Fin (t + 1) ↦ (X s).vars
    let μS : Measure (S → ℝ) := Measure.pi fun σ : S ↦ gaussianReal 0 (σ.1.1.autCard : ℝ≥0)
    let Z_lim : (S → ℝ) → Fin (t + 1) → ℝ := fun z s ↦
      MvPolynomial.aeval (fun σ ↦ if h : σ ∈ S then z ⟨σ, h⟩ else 0) (X s)
    TendstoInDistribution
      (fun n ω s ↦ if hn : 0 < n then gfomIter prog s.1 n (A n ω) (idx n hn) else 0)
      atTop Z_lim (fun _ ↦ P) μS ∧
    AsymptoticallyIndependentTraj P t (fun n ↦ Fin n)
      (fun n i ω s ↦ gfomIter prog s.1 n (A n ω) i) ∧
    (∀ f : MvPolynomial (Fin (t + 1)) ℝ,
      ScalarApproxOTildeHalf P
        (fun n ω ↦ (n : ℝ)⁻¹ * ∑ i : Fin n,
          MvPolynomial.aeval (fun s : Fin (t + 1) ↦ gfomIter prog s.1 n (A n ω) i) f)
        (fun _ _ ↦ E_Omega (MvPolynomial.aeval X f))) ∧
    (∀ s : Fin (t + 1), HasAsymptoticState (gfomIter prog s.1) (X s)) := by
  intro X S μS Z_lim
  let x : Fin (t + 1) → ∀ n : ℕ, Matrix (Fin n) (Fin n) ℝ → Fin n → ℝ :=
    fun s ↦ gfomIter prog s.1
  have hx : ∀ s : Fin (t + 1), HasAsymptoticState (x s) (X s) := fun s ↦
    gfom_hasAsymptoticState prog s.1
  refine ⟨?_, ?_, ?_, hx⟩
  · exact hasAsymptoticState_tendstoInDistribution hA hx
      (fun n _ i s ↦ gfomIter_measurable hA prog s.1 n i) idx
  · exact hasAsymptoticState_asymptoticallyIndependentTraj hA hx
  · intro f
    exact gfom_empiricalExpectation_approxOTildeHalf hA prog t f

end Papers.arxiv_2404_07881
