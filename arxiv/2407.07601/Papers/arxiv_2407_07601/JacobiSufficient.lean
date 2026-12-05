module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siva Prasad Chakri Dhanakoti, "Stability of
   Cantilever-like Structures with Applications to Soft Robot Arms", arXiv:2407.07601 (v1),
   https://arxiv.org/abs/2407.07601, DOI: https://doi.org/10.1098/rspa.2024.0561. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Papers.arxiv_2407_07601.Defs

import PaperLib.Analysis.ODE.MatrixRiccati
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.Topology.Instances.Matrix

/-!
# Jacobi Sufficient Condition for Fixed-Free Variational Instability

Formalization of the sufficient conjugate-point instability theorem for fixed-free variational
problems in S. P. C. Dhanakoti, *Stability of Cantilever-like Structures with Applications to Soft
Robot Arms*, `arXiv:2407.07601v1` (*Proc. R. Soc. A* **481**, 20240561, 2025).

## Main declarations

* Broken accessory extremals and corner momentum jump:
  `brokenExtremal_zero`, `brokenExtremal_right`, `continuousOn_brokenExtremal`,
  `tail_secondVariation_eq_zero_of_conjugate_witness`, `secondVariation_brokenExtremal_eq_zero`,
  `derivWithin_ne_zero_of_conjugate_witness`, `lt_of_conjugate_witness`,
  `corner_momentum_jump_ne_zero`.
* Interior conjugate-point strict negativity and closed-interval instability:
  `exists_secondVariation_neg_of_hasInteriorConjugatePoint`,
  `exists_secondVariation_neg_of_hasConjugatePoint_Ioc`,
  `exists_secondVariationFixed_neg_of_hasInteriorFixedConjugatePoint`,
  `exists_secondVariation_nonpos_of_hasConjugatePoint`,
  `not_forall_secondVariation_pos_of_hasConjugatePoint`,
  `not_forall_secondVariation_pos_of_hasConjugatePoint_contDiffOne`.
* Concrete harmonic and multi-dimensional witnesses:
  `harmonicOne_isConjugateToFreeEnd_pi_div_two`, `harmonicOne_secondVariation_pi_div_two`,
  `harmonicOne_hasInteriorConjugatePoint_three_pi_div_four`,
  `harmonicOne_secondVariation_neg_three_pi_div_four`,
  `harmonicThreeP`, `harmonicThreeP_def`, `harmonicThreeC`, `harmonicThreeC_def`,
  `harmonicThreeQ`, `harmonicThreeQ_def`, `harmonicThreeB`, `harmonicThreeB_def`,
  `harmonicThreeP_posDef`, `harmonicThree_matrices_nondegenerate`,
  `harmonicThree_hasInteriorConjugatePoint`, `harmonicThree_secondVariation_neg`.

## Source correspondence

Read against `Arxiv.tex` (`arXiv:2407.07601v1`, Section 2.1.2,
lines 248–281):
* `\label{fig:Broken_Extremal}` (lines 255–278): `continuousOn_brokenExtremal`,
  `tail_secondVariation_eq_zero_of_conjugate_witness`, `secondVariation_brokenExtremal_eq_zero`,
  `derivWithin_ne_zero_of_conjugate_witness`, `lt_of_conjugate_witness`,
  `corner_momentum_jump_ne_zero`, and the explicit `C²` quintic Hermite corner-rounding
  construction in `exists_secondVariation_neg_of_hasInteriorConjugatePoint`.
* Theorem 2 (`\subsubsection{Sufficient condition}`, lines 249–251):
  `exists_secondVariation_nonpos_of_hasConjugatePoint`,
  `not_forall_secondVariation_pos_of_hasConjugatePoint`, and
  `not_forall_secondVariation_pos_of_hasConjugatePoint_contDiffOne`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Matrix MeasureTheory Set Topology
open scoped ContDiff Interval Matrix.Norms.Elementwise

namespace Papers.arxiv_2407_07601

/-! ### 0. Entrywise Matrix and Vector Calculus Helpers -/

section CalculusHelpers

private lemma hasDerivWithinAt_matrix_iff {m n : Type*} [Finite m] [Finite n]
    {X : ℝ → Matrix m n ℝ} {X' : Matrix m n ℝ} {S : Set ℝ} {t : ℝ} :
    HasDerivWithinAt X X' S t ↔ ∀ i j, HasDerivWithinAt (fun s ↦ X s i j) (X' i j) S t := by
  have : Fintype m := Fintype.ofFinite m; have : Fintype n := Fintype.ofFinite n; classical
  let ev : m → n → Matrix m n ℝ →L[ℝ] ℝ := fun i j ↦ LinearMap.mkContinuous
    { toFun := fun A ↦ A i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } 1
    fun A ↦ by
      change |A i j| ≤ 1 * ‖A‖; rw [one_mul, ← Real.norm_eq_abs]
      exact (norm_le_pi_norm (A i) j).trans (norm_le_pi_norm A i)
  refine ⟨fun h i j ↦ (ev i j).hasFDerivAt.comp_hasDerivWithinAt t h, fun h ↦ ?_⟩
  have hsum : ∀ M : Matrix m n ℝ, (∑ i, ∑ j, M i j • Matrix.single i j (1 : ℝ)) = M := fun M ↦ by
    simpa only [Matrix.smul_single, smul_eq_mul, mul_one] using (Matrix.matrix_eq_sum_single M).symm
  have hd : HasDerivWithinAt (fun s ↦ ∑ i, ∑ j, X s i j • Matrix.single i j (1 : ℝ))
      (∑ i, ∑ j, X' i j • Matrix.single i j (1 : ℝ)) S t :=
    HasDerivWithinAt.fun_sum fun i _ ↦ HasDerivWithinAt.fun_sum fun j _ ↦
      (h i j).smul_const (Matrix.single i j (1 : ℝ))
  simpa only [hsum] using hd

private lemma continuousOn_mulVec {X : Type*} [TopologicalSpace X] {m n : Type*}
    [Fintype n] {A : X → Matrix m n ℝ} {x : X → n → ℝ} {S : Set X}
    (hA : ContinuousOn A S) (hx : ContinuousOn x S) : ContinuousOn (fun τ ↦ A τ *ᵥ x τ) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_finsetSum Finset.univ fun j _ ↦
    ((continuousOn_pi.mp ((continuousOn_pi.mp hA) i)) j).mul ((continuousOn_pi.mp hx) j)

private lemma continuousOn_matrix_mul {k m n : Type*} [Fintype m]
    {A : ℝ → Matrix k m ℝ} {B : ℝ → Matrix m n ℝ} {S : Set ℝ}
    (hA : ContinuousOn A S) (hB : ContinuousOn B S) : ContinuousOn (fun t ↦ A t * B t) S :=
  continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ continuousOn_finsetSum Finset.univ
    fun r _ ↦ ((continuousOn_pi.mp ((continuousOn_pi.mp hA) i)) r).mul
      ((continuousOn_pi.mp ((continuousOn_pi.mp hB) r)) j)

private lemma continuousOn_dotProduct {X : Type*} [TopologicalSpace X] {E : Type*} [Fintype E]
    {f g : X → E → ℝ} {S : Set X} (hf : ContinuousOn f S) (hg : ContinuousOn g S) :
    ContinuousOn (fun s ↦ f s ⬝ᵥ g s) S :=
  continuousOn_finsetSum Finset.univ fun i _ ↦
    ((continuousOn_pi.mp hf) i).mul ((continuousOn_pi.mp hg) i)

private lemma hasDerivWithinAt_mulVec {m n : Type*} [Finite m] [Fintype n]
    {A A' : ℝ → Matrix m n ℝ} {x x' : ℝ → n → ℝ} {S : Set ℝ} {s : ℝ}
    (hA : HasDerivWithinAt A (A' s) S s) (hx : HasDerivWithinAt x (x' s) S s) :
    HasDerivWithinAt (fun τ ↦ A τ *ᵥ x τ) (A' s *ᵥ x s + A s *ᵥ x' s) S s := by
  have : Fintype m := Fintype.ofFinite m
  refine hasDerivWithinAt_pi.2 fun i ↦ ?_
  simpa only [mulVec, dotProduct, Pi.add_apply, Finset.sum_add_distrib] using
    (HasDerivWithinAt.fun_sum fun j _ ↦ (hasDerivWithinAt_matrix_iff.1 hA i j).mul
      ((hasDerivWithinAt_pi.1 hx) j) :
      HasDerivWithinAt (fun τ ↦ ∑ j : n, A τ i j * x τ j)
        (∑ j : n, (A' s i j * x s j + A s i j * x' s j)) S s)

private lemma hasDerivWithinAt_dotProduct {E : Type*} [Fintype E]
    {f f' g g' : ℝ → E → ℝ} {S : Set ℝ} {s : ℝ}
    (hf : HasDerivWithinAt f (f' s) S s) (hg : HasDerivWithinAt g (g' s) S s) :
    HasDerivWithinAt (fun τ ↦ f τ ⬝ᵥ g τ) (f' s ⬝ᵥ g s + f s ⬝ᵥ g' s) S s := by
  simpa only [dotProduct, Finset.sum_add_distrib] using
    (HasDerivWithinAt.fun_sum fun i _ ↦ ((hasDerivWithinAt_pi.1 hf) i).mul
      ((hasDerivWithinAt_pi.1 hg) i) :
      HasDerivWithinAt (fun τ ↦ ∑ i : E, f τ i * g τ i)
        (∑ i : E, (f' s i * g s i + f s i * g' s i)) S s)

end CalculusHelpers

/-! ### 1. Broken Accessory Extremals and Weierstrass–Erdmann Corner Jump -/

section BrokenExtremal

variable {p : ℕ}

/-- Value of the broken accessory extremal at the fixed left endpoint `s = 0`. -/
theorem brokenExtremal_zero {lStar : ℝ} (h : ℝ → Fin p → ℝ) (h0 : 0 ≤ lStar) :
    brokenExtremal lStar h 0 = 0 := brokenExtremal_of_le h h0

/-- Value of the broken accessory extremal at `s = l` when `lStar < l`. -/
theorem brokenExtremal_right {lStar l : ℝ} (h : ℝ → Fin p → ℝ) (hl : lStar < l) :
    brokenExtremal lStar h l = h l := brokenExtremal_of_lt h hl

/-- Continuity of the broken accessory extremal `brokenExtremal lStar h` on `[0, l]` whenever
`0 ≤ lStar ≤ l`, `h` is continuous on `[0, l]`, and `h lStar = 0`. -/
theorem continuousOn_brokenExtremal {lStar l : ℝ} {h : ℝ → Fin p → ℝ}
    (h0 : 0 ≤ lStar) (hl : lStar ≤ l) (hh : ContinuousOn h (Icc 0 l)) (hz : h lStar = 0) :
    ContinuousOn (brokenExtremal lStar h) (Icc 0 l) := by
  rw [← Icc_union_Icc_eq_Icc h0 hl]
  refine ContinuousOn.union_of_isClosed ((continuousOn_const (c := (0 : Fin p → ℝ))).congr
    fun _ hs ↦ by simp [brokenExtremal_of_le h hs.2])
    ((hh.mono (Icc_subset_Icc_left h0)).congr fun s hs ↦ ?_) isClosed_Icc isClosed_Icc
  rcases eq_or_lt_of_le hs.1 with rfl | hlt <;> simp [*, brokenExtremal_of_lt]

private def secondVarBilinIntegrand (l : ℝ) (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ)
    (v w : ℝ → Fin p → ℝ) (s : ℝ) : ℝ :=
  let v' := derivWithin v (Icc 0 l) s; let w' := derivWithin w (Icc 0 l) s
  (v' ⬝ᵥ (P s *ᵥ w')) + (v s ⬝ᵥ (C s *ᵥ w')) + (v' ⬝ᵥ ((C s)ᵀ *ᵥ w s)) + (v s ⬝ᵥ (Q s *ᵥ w s))

private lemma continuousOn_secondVarBilin {l : ℝ} {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {v v' w w' : ℝ → Fin p → ℝ} (hP : ContinuousOn P (Icc 0 l)) (hC : ContinuousOn C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hv : ContinuousOn v (Icc 0 l))
    (hv' : ContinuousOn v' (Icc 0 l)) (hw : ContinuousOn w (Icc 0 l))
    (hw' : ContinuousOn w' (Icc 0 l)) :
    ContinuousOn (fun s ↦ (v' s ⬝ᵥ (P s *ᵥ w' s)) + (v s ⬝ᵥ (C s *ᵥ w' s)) +
      (v' s ⬝ᵥ ((C s)ᵀ *ᵥ w s)) + (v s ⬝ᵥ (Q s *ᵥ w s))) (Icc 0 l) :=
  (((continuousOn_dotProduct hv' (continuousOn_mulVec hP hw')).add
    (continuousOn_dotProduct hv (continuousOn_mulVec hC hw'))).add
    (continuousOn_dotProduct hv' (continuousOn_mulVec
      ((Continuous.matrix_transpose continuous_id).comp_continuousOn hC) hw))).add
    (continuousOn_dotProduct hv (continuousOn_mulVec hQ hw))

private lemma continuousOn_secondVariationIntegrand {l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {u : ℝ → Fin p → ℝ} (hl : 0 < l)
    (hP : ContinuousOn P (Icc 0 l)) (hC : ContinuousOn C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hu : ContDiffOn ℝ 2 u (Icc 0 l)) :
    ContinuousOn (secondVariationIntegrand l P C Q u) (Icc 0 l) :=
  let hc := (hu.derivWithin (m := 1) (uniqueDiffOn_Icc hl) (by norm_num)).continuousOn
  (continuousOn_secondVarBilin hP hC hQ hu.continuousOn hc hu.continuousOn hc).congr
    fun _ _ ↦ by simp only [secondVariationIntegrand_apply]

private lemma hasDerivWithinAt_jacobiMomentum {l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {u : ℝ → Fin p → ℝ}
    (hl : 0 < l) (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hu : IsAccessoryExtremalOn l P C Q u) :
    ∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt (jacobiMomentum l P C u)
      (C s *ᵥ derivWithin u (Icc 0 l) s + Q s *ᵥ u s) (Icc 0 l) s := fun s hs ↦ by
  obtain ⟨hu_cd, hu_eq⟩ := isAccessoryExtremalOn_iff.mp hu; have hud := uniqueDiffOn_Icc hl
  have hu'_cd := hu_cd.derivWithin hud (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)
  have hCT := hasDerivWithinAt_matrix_iff.mpr fun j i ↦
    hasDerivWithinAt_matrix_iff.mp (hC.differentiableOn one_ne_zero s hs).hasDerivWithinAt i j
  have h1 := ((hasDerivWithinAt_mulVec (hP.differentiableOn one_ne_zero s hs).hasDerivWithinAt
      (hu'_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt).add
    (hasDerivWithinAt_mulVec (A' := fun τ ↦ (derivWithin C (Icc 0 l) τ)ᵀ) hCT
      (hu_cd.of_succ.differentiableOn one_ne_zero s hs).hasDerivWithinAt)).congr
    (fun τ _ ↦ jacobiMomentum_apply l P C u τ) (jacobiMomentum_apply l P C u s)
  have heq := hu_eq s hs; rw [jacobiOp_def] at heq
  refine h1.congr_deriv ((h1.derivWithin (hud s hs)).symm.trans <| funext fun i ↦ ?_)
  have hi := congrFun heq i; simp only [Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at hi ⊢; linarith

private lemma integral_secondVarBilinIntegrand_eq_sub {l a b : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {u v : ℝ → Fin p → ℝ}
    (hl : 0 < l) (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 l)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hu : IsAccessoryExtremalOn l P C Q u)
    (hv : ContDiffOn ℝ 1 v (Icc 0 l)) :
    ∫ s in a..b, secondVarBilinIntegrand l P C Q v u s =
      (v b ⬝ᵥ jacobiMomentum l P C u b) - (v a ⬝ᵥ jacobiMomentum l P C u a) := by
  have hu_cd := (isAccessoryExtremalOn_iff.mp hu).1; have hud := uniqueDiffOn_Icc hl
  have hM_deriv := hasDerivWithinAt_jacobiMomentum hl hP hC hu
  have hprod : ∀ s ∈ Icc (0 : ℝ) l, HasDerivWithinAt (fun τ ↦ v τ ⬝ᵥ jacobiMomentum l P C u τ)
      (secondVarBilinIntegrand l P C Q v u s) (Icc 0 l) s := fun s hs ↦
    (hasDerivWithinAt_dotProduct (g' := fun τ ↦ C τ *ᵥ derivWithin u (Icc 0 l) τ + Q τ *ᵥ u τ)
      (hv.differentiableOn one_ne_zero s hs).hasDerivWithinAt (hM_deriv s hs)).congr_deriv <| by
        simp only [secondVarBilinIntegrand, jacobiMomentum_apply, dotProduct_add, dotProduct_comm]
        ring
  have hcont : ContinuousOn (secondVarBilinIntegrand l P C Q v u) (Icc 0 l) :=
    (continuousOn_secondVarBilin hP.continuousOn hC.continuousOn hQ hv.continuousOn
      (hv.derivWithin (m := 0) hud le_rfl).continuousOn hu_cd.continuousOn
      (hu_cd.derivWithin (m := 1) hud (by norm_num)).continuousOn).congr fun _ _ ↦ rfl
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
    (fun s hs ↦ (hprod s (hsub hs)).continuousWithinAt.mono hsub) (fun s hs ↦
      (hprod s (hsub (Ioo_subset_Icc_self hs))).hasDerivAt <|
        Icc_mem_nhds (lt_of_le_of_lt (hsub (left_mem_Icc.mpr hab)).1 hs.1)
          (lt_of_lt_of_le hs.2 (hsub (right_mem_Icc.mpr hab)).2))
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hab]; exact hcont.mono hsub))

/-- Along a conjugate-point accessory extremal `u` vanishing at `lStar` and satisfying the
terminal natural boundary condition at `l`, the tail second variation on `[lStar, l]` plus the
terminal quadratic form vanishes identically. -/
theorem tail_secondVariation_eq_zero_of_conjugate_witness {lStar l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    {h : ℝ → Fin p → ℝ} (hl : 0 < l) (hlStar : lStar ∈ Icc 0 l)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hh : IsAccessoryExtremalOn l P C Q h) (hz : h lStar = 0)
    (hbc : P l *ᵥ derivWithin h (Icc 0 l) l + (C l)ᵀ *ᵥ h l + B *ᵥ h l = 0) :
    (∫ s in lStar..l, secondVariationIntegrand l P C Q h s) + ((B *ᵥ h l) ⬝ᵥ h l) = 0 := by
  have hibp := integral_secondVarBilinIntegrand_eq_sub hl hlStar.2
    (Icc_subset_Icc_left hlStar.1) hP hC hQ hh (isAccessoryExtremalOn_iff.mp hh).1.of_succ
  have heq : (∫ s in lStar..l, secondVariationIntegrand l P C Q h s) =
      ∫ s in lStar..l, secondVarBilinIntegrand l P C Q h h s := intervalIntegral.integral_congr
    fun _ _ ↦ by simp [secondVariationIntegrand_apply, secondVarBilinIntegrand]
  have hmom : jacobiMomentum l P C h l = -(B *ᵥ h l) := by
    rw [jacobiMomentum_apply, eq_neg_iff_add_eq_zero]; exact hbc
  rw [heq, hibp, hz, zero_dotProduct, sub_zero, hmom, dotProduct_neg, dotProduct_comm]; ring

private lemma integral_secondVariationIntegrand_eq_of_Ioo (l : ℝ)
    (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ) {a b : ℝ} {u v : ℝ → Fin p → ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 l) (huv : ∀ s ∈ Ioo a b, u s = v s)
    (hintv : IntervalIntegrable (secondVariationIntegrand l P C Q v) volume a b) :
    IntervalIntegrable (secondVariationIntegrand l P C Q u) volume a b ∧
      ∫ s in a..b, secondVariationIntegrand l P C Q u s =
        ∫ s in a..b, secondVariationIntegrand l P C Q v s := by
  have hae : ∀ᵐ s : ℝ, s ∈ uIoc a b →
      secondVariationIntegrand l P C Q u s = secondVariationIntegrand l P C Q v s := by
    rw [uIoc_of_le hab]; have hne : ∀ᵐ s : ℝ, s ≠ b := compl_mem_ae_iff.mpr (measure_singleton b)
    refine hne.mono fun s hs_ne hs ↦ ?_
    have hs_oo : s ∈ Ioo a b := ⟨hs.1, lt_of_le_of_ne hs.2 hs_ne⟩
    have hIcc : Icc (0 : ℝ) l ∈ 𝓝 s := Icc_mem_nhds
      (lt_of_le_of_lt (hsub (left_mem_Icc.mpr hab)).1 hs_oo.1)
      (lt_of_lt_of_le hs_oo.2 (hsub (right_mem_Icc.mpr hab)).2)
    have hd : derivWithin u (Icc 0 l) s = derivWithin v (Icc 0 l) s := by
      rw [derivWithin_of_mem_nhds hIcc, derivWithin_of_mem_nhds hIcc,
        (Filter.eventuallyEq_of_mem (Ioo_mem_nhds hs_oo.1 hs_oo.2) huv).deriv_eq]
    simp [secondVariationIntegrand_apply, huv s hs_oo, hd]
  exact ⟨hintv.congr_ae ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).mpr
    (hae.mono fun _ h1 h2 ↦ (h1 h2).symm)), intervalIntegral.integral_congr_ae hae⟩

private lemma integral_secondVariationIntegrand_eq_zero_of_Ioo (l : ℝ)
    (P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ) {a b : ℝ} {u : ℝ → Fin p → ℝ}
    (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 l) (hu : ∀ s ∈ Ioo a b, u s = 0) :
    IntervalIntegrable (secondVariationIntegrand l P C Q u) volume a b ∧
      ∫ s in a..b, secondVariationIntegrand l P C Q u s = 0 := by
  have hz : secondVariationIntegrand l P C Q (fun _ ↦ 0) = 0 := by
    ext s; simp [secondVariationIntegrand_apply]
  obtain ⟨h1, h2⟩ := integral_secondVariationIntegrand_eq_of_Ioo l P C Q hab hsub hu
    (by rw [hz]; exact intervalIntegrable_const)
  exact ⟨h1, by rw [h2, hz]; simp⟩

/-- The total fixed-free second variation vanishes along the broken accessory extremal
`brokenExtremal lStar h`. -/
theorem secondVariation_brokenExtremal_eq_zero {lStar l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    {h : ℝ → Fin p → ℝ} (hl : 0 < l) (hlStar : lStar ∈ Icc 0 l)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hh : IsAccessoryExtremalOn l P C Q h) (hz : h lStar = 0)
    (hbc : P l *ᵥ derivWithin h (Icc 0 l) l + (C l)ᵀ *ᵥ h l + B *ᵥ h l = 0) :
    secondVariation l P C Q B (brokenExtremal lStar h) = 0 := by
  have hint_h := (continuousOn_secondVariationIntegrand hl hP.continuousOn hC.continuousOn hQ
    (isAccessoryExtremalOn_iff.mp hh).1).mono (Icc_subset_Icc_left hlStar.1)
  have ⟨hint1, h0_int⟩ := integral_secondVariationIntegrand_eq_zero_of_Ioo l P C Q hlStar.1
    (Icc_subset_Icc_right hlStar.2) fun _ hs ↦ brokenExtremal_of_le h hs.2.le
  have ⟨hint2, hr_int⟩ := integral_secondVariationIntegrand_eq_of_Ioo l P C Q hlStar.2
    (Icc_subset_Icc_left hlStar.1) (fun _ hs ↦ brokenExtremal_of_lt h hs.1)
    (by rw [← uIcc_of_le hlStar.2] at hint_h; exact hint_h.intervalIntegrable)
  have hbdy : (B *ᵥ brokenExtremal lStar h l) ⬝ᵥ brokenExtremal lStar h l = (B *ᵥ h l) ⬝ᵥ h l := by
    rcases eq_or_lt_of_le hlStar.2 with rfl | hlt <;> simp [*, brokenExtremal_of_lt]
  rw [secondVariation_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2,
    h0_int, hr_int, zero_add, hbdy, ← mul_add,
    tail_secondVariation_eq_zero_of_conjugate_witness hl hlStar hP hC hQ hh hz hbc, mul_zero]

/-- By linear ODE uniqueness for the Jacobi system on `[0, l]`, a non-trivial accessory extremal
vanishing at `lStar ∈ [0, l]` cannot have vanishing derivative at `lStar`. -/
theorem derivWithin_ne_zero_of_conjugate_witness {lStar l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {h : ℝ → Fin p → ℝ}
    (hl : 0 < l) (hlStar : lStar ∈ Icc 0 l) (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hh : IsAccessoryExtremalOn l P C Q h)
    (hnontriv : ∃ s ∈ Icc 0 l, h s ≠ 0) (hz : h lStar = 0) :
    derivWithin h (Icc 0 l) lStar ≠ 0 := by
  intro hdz; have hu_cd := (isAccessoryExtremalOn_iff.mp hh).1
  have hM_deriv := hasDerivWithinAt_jacobiMomentum hl hP hC hh
  have hP_det : ∀ s ∈ Icc (0 : ℝ) l, (P s).det ≠ 0 := fun s hs ↦ ne_of_gt (hP_pos s hs).det_pos
  have hP_inv_c : ContinuousOn (fun s ↦ (P s)⁻¹) (Icc 0 l) := fun s hs ↦ (continuousAt_matrix_inv
    (P s) (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ (hP_det s hs)))
    |>.comp_continuousWithinAt (hP.continuousOn s hs)
  let M₁₁ s := -(P s)⁻¹ * (C s)ᵀ; let M₁₂ s := (P s)⁻¹
  let M₂₁ s := Q s - C s * (P s)⁻¹ * (C s)ᵀ; let M₂₂ s := C s * (P s)⁻¹
  let qMat : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ Matrix.of fun i _ ↦ h s i
  let pMat : ℝ → Matrix (Fin p) (Fin p) ℝ := fun s ↦ Matrix.of fun i _ ↦ jacobiMomentum l P C h s i
  have hvel : ∀ s ∈ Icc (0 : ℝ) l,
      derivWithin h (Icc 0 l) s = M₁₁ s *ᵥ h s + M₁₂ s *ᵥ jacobiMomentum l P C h s := fun s hs ↦ by
    have h1 : (P s)⁻¹ *ᵥ jacobiMomentum l P C h s =
        derivWithin h (Icc 0 l) s + ((P s)⁻¹ * (C s)ᵀ) *ᵥ h s := by
      rw [jacobiMomentum_apply, mulVec_add, mulVec_mulVec,
        Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (hP_det s hs)), one_mulVec, mulVec_mulVec]
    simp only [M₁₁, M₁₂, neg_mul, neg_mulVec]; rw [h1]; abel
  have hradon : ODE.IsRadonLinearSolOn M₁₁ M₁₂ M₂₁ M₂₂ qMat pMat (Icc 0 l) :=
    ⟨fun s hs ↦ hasDerivWithinAt_matrix_iff.mpr fun i _ ↦ ((hasDerivWithinAt_pi.mp
      ((hu_cd.of_succ.differentiableOn one_ne_zero s hs).hasDerivWithinAt)) i).congr_deriv <| by
        simpa only [qMat, pMat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, mulVec,
          dotProduct, Pi.add_apply] using congrFun (hvel s hs) i,
     fun s hs ↦ hasDerivWithinAt_matrix_iff.mpr fun i _ ↦
      ((hasDerivWithinAt_pi.mp (hM_deriv s hs)) i).congr_deriv <| by
        have hlin : C s *ᵥ derivWithin h (Icc 0 l) s + Q s *ᵥ h s =
            M₂₁ s *ᵥ h s + M₂₂ s *ᵥ jacobiMomentum l P C h s := by
          rw [hvel s hs]; simp only [M₁₁, M₁₂, M₂₁, M₂₂, mulVec_add, mulVec_mulVec, sub_mulVec,
            neg_mul, neg_mulVec, mulVec_neg, Matrix.mul_assoc]; abel
        simpa only [qMat, pMat, Matrix.of_apply, Matrix.add_apply, Matrix.mul_apply, mulVec,
          dotProduct, Pi.add_apply] using congrFun hlin i⟩
  have hCT_c := (Continuous.matrix_transpose continuous_id).comp_continuousOn hC.continuousOn
  obtain ⟨hq_eq, _⟩ := ODE.eqOn_Icc_of_isRadonLinearSolOn
    (continuousOn_matrix_mul hP_inv_c.neg hCT_c) hP_inv_c
    (hQ.sub (continuousOn_matrix_mul (continuousOn_matrix_mul hC.continuousOn hP_inv_c) hCT_c))
    (continuousOn_matrix_mul hC.continuousOn hP_inv_c) hlStar hradon
    (ODE.isRadonLinearSolOn_zero M₁₁ M₁₂ M₂₁ M₂₂ (Icc 0 l))
    (by ext i j; simp [qMat, hz]) (by ext i j; simp [pMat, jacobiMomentum_apply, hz, hdz])
  obtain ⟨s, hs, hne⟩ := hnontriv
  exact hne (by ext i; simpa [qMat] using congrFun (congrFun (hq_eq hs) i) i)

/-- Every point `lStar ∈ [0, l]` conjugate to the free end `s = l` satisfies `lStar < l`. -/
theorem lt_of_conjugate_witness {lStar l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    {h : ℝ → Fin p → ℝ} (hl : 0 < l) (hlStar : lStar ∈ Icc 0 l)
    (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef) (hP : ContDiffOn ℝ 1 P (Icc 0 l))
    (hC : ContDiffOn ℝ 1 C (Icc 0 l)) (hQ : ContinuousOn Q (Icc 0 l))
    (hh : IsAccessoryExtremalOn l P C Q h) (hnontriv : ∃ s ∈ Icc 0 l, h s ≠ 0) (hz : h lStar = 0)
    (hbc : P l *ᵥ derivWithin h (Icc 0 l) l + (C l)ᵀ *ᵥ h l + B *ᵥ h l = 0) :
    lStar < l := by
  refine lt_of_le_of_ne hlStar.2 fun heq ↦ ?_
  have hdz := derivWithin_ne_zero_of_conjugate_witness hl hlStar hP_pos hP hC hQ hh hnontriv hz
  rw [heq] at hz hdz; have hpos := (hP_pos l ⟨hl.le, le_rfl⟩).dotProduct_mulVec_pos hdz
  simp [show P l *ᵥ derivWithin h (Icc 0 l) l = 0 by simpa [hz] using hbc] at hpos

/-- Non-vanishing Weierstrass–Erdmann corner momentum jump `P(lStar) h'(lStar) ≠ 0` of the
broken accessory extremal at `s = lStar`. -/
theorem corner_momentum_jump_ne_zero {lStar l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {h : ℝ → Fin p → ℝ}
    (hl : 0 < l) (hlStar : lStar ∈ Icc 0 l) (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hh : IsAccessoryExtremalOn l P C Q h)
    (hnontriv : ∃ s ∈ Icc 0 l, h s ≠ 0) (hz : h lStar = 0) :
    P lStar *ᵥ derivWithin h (Icc 0 l) lStar ≠ 0 := by
  have hdz := derivWithin_ne_zero_of_conjugate_witness hl hlStar hP_pos hP hC hQ hh hnontriv hz
  intro hmul; have hpos := (hP_pos lStar hlStar).dotProduct_mulVec_pos hdz; simp [hmul] at hpos

end BrokenExtremal

/-! ### 2. Quintic Hermite Corner-Rounding and Interior Conjugate Points -/

section SmoothingHelpers

variable {p : ℕ}

private lemma tendsto_dotProduct {E ι : Type*} [Fintype E] {L : Filter ι}
    {f g : ι → E → ℝ} {a b : E → ℝ} (hf : Tendsto f L (𝓝 a)) (hg : Tendsto g L (𝓝 b)) :
    Tendsto (fun x ↦ f x ⬝ᵥ g x) L (𝓝 (a ⬝ᵥ b)) := by
  simpa only [dotProduct] using tendsto_finsetSum Finset.univ fun i _ ↦
    ((tendsto_pi_nhds.mp hf) i).mul ((tendsto_pi_nhds.mp hg) i)

private lemma tendsto_mulVec {m n ι : Type*} [Finite m] [Fintype n] {L : Filter ι}
    {A : ι → Matrix m n ℝ} {x : ι → n → ℝ} {A₀ : Matrix m n ℝ} {x₀ : n → ℝ}
    (hA : Tendsto A L (𝓝 A₀)) (hx : Tendsto x L (𝓝 x₀)) :
    Tendsto (fun t ↦ A t *ᵥ x t) L (𝓝 (A₀ *ᵥ x₀)) := by
  have : Fintype m := Fintype.ofFinite m
  have hAij : ∀ i j, Tendsto (fun t ↦ A t i j) L (𝓝 (A₀ i j)) := fun i j ↦
    ((continuous_apply j).comp (continuous_apply i :
      Continuous fun M : Matrix m n ℝ ↦ M i)).continuousAt.tendsto.comp hA
  exact tendsto_pi_nhds.mpr fun i ↦ by
    simpa only [mulVec, dotProduct] using
      tendsto_finsetSum Finset.univ fun j _ ↦ (hAij i j).mul ((tendsto_pi_nhds.mp hx) j)

private lemma tendsto_slope_signed {h : ℝ → Fin p → ℝ} {w : Fin p → ℝ} {α sgn : ℝ}
    (hd : HasDerivAt h w α) (hz : h α = 0) (hsgn : sgn = 1 ∨ sgn = -1) :
    Tendsto (fun δ ↦ (sgn * δ)⁻¹ • h (α + sgn * δ)) (𝓝[>] 0) (𝓝 w) := by
  rcases hsgn with rfl | rfl
  · simpa only [one_mul, hz, sub_zero] using hd.tendsto_slope_zero_right
  · have hneg : Tendsto (fun δ : ℝ ↦ -δ) (𝓝[>] 0) (𝓝[<] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (tendsto_nhdsWithin_of_tendsto_nhds
        (by simpa using (continuous_neg.continuousAt (x := (0 : ℝ))).tendsto))
        (eventually_nhdsWithin_of_forall fun _ hδ ↦ neg_lt_zero.mpr hδ)
    simpa only [Function.comp_def, neg_one_mul, ← sub_eq_add_neg, hz, sub_zero] using
      hd.tendsto_slope_zero_left.comp hneg

private def qpoly (a₃ a₄ a₅ t : ℝ) : ℝ := a₃ * t ^ 3 + a₄ * t ^ 4 + a₅ * t ^ 5
private def qpoly' (a₃ a₄ a₅ t : ℝ) : ℝ := 3 * a₃ * t ^ 2 + 4 * a₄ * t ^ 3 + 5 * a₅ * t ^ 4
private def qpoly'' (a₃ a₄ a₅ t : ℝ) : ℝ := 6 * a₃ * t + 12 * a₄ * t ^ 2 + 20 * a₅ * t ^ 3

private lemma qpoly_derivs (a₃ a₄ a₅ t : ℝ) :
    HasDerivAt (qpoly a₃ a₄ a₅) (qpoly' a₃ a₄ a₅ t) t ∧
      HasDerivAt (qpoly' a₃ a₄ a₅) (qpoly'' a₃ a₄ a₅ t) t :=
  ⟨((((hasDerivAt_pow 3 t).const_mul a₃).add ((hasDerivAt_pow 4 t).const_mul a₄)).add
      ((hasDerivAt_pow 5 t).const_mul a₅)).congr_deriv (by simp only [qpoly']; ring),
   ((((hasDerivAt_pow 2 t).const_mul (3 * a₃)).add ((hasDerivAt_pow 3 t).const_mul (4 * a₄))).add
      ((hasDerivAt_pow 4 t).const_mul (5 * a₅))).congr_deriv (by simp only [qpoly'']; ring)⟩

private def hermiteBump (a b : ℝ) (v₀ v₁ v₂ : Fin p → ℝ) (s : ℝ) : Fin p → ℝ :=
  let t := (s - a) / (b - a)
  qpoly 10 (-15) 6 t • v₀ + qpoly (-4) 7 (-3) t • ((b - a) • v₁) +
    qpoly (1 / 2) (-1) (1 / 2) t • ((b - a) ^ 2 • v₂)

private def hermiteBump' (a b : ℝ) (v₀ v₁ v₂ : Fin p → ℝ) (s : ℝ) : Fin p → ℝ :=
  let t := (s - a) / (b - a)
  ((1 / (b - a)) * qpoly' 10 (-15) 6 t) • v₀ + qpoly' (-4) 7 (-3) t • v₁ +
    ((b - a) * qpoly' (1 / 2) (-1) (1 / 2) t) • v₂

private def hermiteBump'' (a b : ℝ) (v₀ v₁ v₂ : Fin p → ℝ) (s : ℝ) : Fin p → ℝ :=
  let t := (s - a) / (b - a)
  ((1 / (b - a) ^ 2) * qpoly'' 10 (-15) 6 t) • v₀ +
    ((1 / (b - a)) * qpoly'' (-4) 7 (-3) t) • v₁ + qpoly'' (1 / 2) (-1) (1 / 2) t • v₂

private lemma hasDerivAt_hermiteBump_both {a b : ℝ} (hab : b - a ≠ 0) (v₀ v₁ v₂ : Fin p → ℝ)
    (s : ℝ) : HasDerivAt (hermiteBump a b v₀ v₁ v₂) (hermiteBump' a b v₀ v₁ v₂ s) s ∧
      HasDerivAt (hermiteBump' a b v₀ v₁ v₂) (hermiteBump'' a b v₀ v₁ v₂ s) s := by
  have ht := ((hasDerivAt_id' s).sub_const a).div_const (b - a)
  refine ⟨((((qpoly_derivs 10 (-15) 6 _).1.comp s ht).smul_const v₀).add
      (((qpoly_derivs (-4) 7 (-3) _).1.comp s ht).smul_const ((b - a) • v₁))).add
      (((qpoly_derivs (1 / 2) (-1) (1 / 2) _).1.comp s ht).smul_const ((b - a) ^ 2 • v₂))
      |>.congr_deriv ?_,
    (((((qpoly_derivs 10 (-15) 6 _).2.comp s ht).const_mul (1 / (b - a))).smul_const v₀).add
      (((qpoly_derivs (-4) 7 (-3) _).2.comp s ht).smul_const v₁)).add
      ((((qpoly_derivs (1 / 2) (-1) (1 / 2) _).2.comp s ht).const_mul (b - a)).smul_const v₂)
      |>.congr_deriv ?_⟩ <;>
    · ext i; simp only [hermiteBump', hermiteBump'', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [hab]

private lemma hermiteBump_endpoints {a b : ℝ} (hab : b - a ≠ 0) (v₀ v₁ v₂ : Fin p → ℝ) :
    (hermiteBump a b v₀ v₁ v₂ a = 0 ∧ hermiteBump' a b v₀ v₁ v₂ a = 0 ∧
      hermiteBump'' a b v₀ v₁ v₂ a = 0) ∧
    (hermiteBump a b v₀ v₁ v₂ b = v₀ ∧ hermiteBump' a b v₀ v₁ v₂ b = v₁ ∧
      hermiteBump'' a b v₀ v₁ v₂ b = v₂) := by
  simp only [hermiteBump, hermiteBump', hermiteBump'', sub_self, zero_div, div_self hab, qpoly,
    qpoly', qpoly'']; refine ⟨by norm_num, ⟨?_, ?_, ?_⟩⟩ <;> norm_num

private def piecewise3 (a b : ℝ) (f₁ f₂ f₃ : ℝ → Fin p → ℝ) (s : ℝ) : Fin p → ℝ :=
  if s ≤ a then f₁ s else if s < b then f₂ s else f₃ s

private lemma piecewise3_eqOn_left (a b : ℝ) (f₁ f₂ f₃ : ℝ → Fin p → ℝ) :
    EqOn (piecewise3 a b f₁ f₂ f₃) f₁ (Iic a) := fun _ hs ↦ by simp [piecewise3, mem_Iic.mp hs]

private lemma piecewise3_eqOn_mid {a b : ℝ} (f₁ f₂ f₃ : ℝ → Fin p → ℝ)
    (ha : f₂ a = f₁ a) (hb : f₂ b = f₃ b) : EqOn (piecewise3 a b f₁ f₂ f₃) f₂ (Icc a b) :=
  fun _ hs ↦ by
    rcases eq_or_lt_of_le hs.1 with rfl | hsa; · simp [piecewise3, ha]
    rcases eq_or_lt_of_le hs.2 with rfl | hsb <;> simp [piecewise3, not_le.mpr hsa, *]

private lemma piecewise3_eqOn_right {a b : ℝ} (hab : a < b) (f₁ f₂ f₃ : ℝ → Fin p → ℝ) :
    EqOn (piecewise3 a b f₁ f₂ f₃) f₃ (Ici b) := fun _ hs ↦ by
  simp [piecewise3, not_le.mpr (lt_of_lt_of_le hab hs), not_lt.mpr hs]

private lemma hasDerivWithinAt_piecewise3 {l a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hbl : b < l)
    {f₁ f₂ f₃ f₁' f₂' f₃' : ℝ → Fin p → ℝ}
    (hf₁ : ∀ s ∈ Icc 0 l, HasDerivWithinAt f₁ (f₁' s) (Icc 0 l) s)
    (hf₂ : ∀ s ∈ Icc a b, HasDerivWithinAt f₂ (f₂' s) (Icc a b) s)
    (hf₃ : ∀ s ∈ Icc 0 l, HasDerivWithinAt f₃ (f₃' s) (Icc 0 l) s)
    (ha : f₂ a = f₁ a) (hb : f₂ b = f₃ b) (ha' : f₂' a = f₁' a) (hb' : f₂' b = f₃' b) :
    ∀ s ∈ Icc 0 l,
      HasDerivWithinAt (piecewise3 a b f₁ f₂ f₃) (piecewise3 a b f₁' f₂' f₃' s) (Icc 0 l) s := by
  intro s hs; rcases lt_trichotomy s a with hsa | rfl | has
  · simpa [piecewise3, hsa.le] using (hf₁ s hs).congr_of_eventuallyEq
      ((Filter.eventuallyEq_of_mem (Iio_mem_nhds hsa) fun _ hτ ↦
        by simp [piecewise3, hτ.le]).filter_mono nhdsWithin_le_nhds) (by simp [piecewise3, hsa.le])
  · have hU : HasDerivWithinAt (piecewise3 s b f₁ f₂ f₃) (f₁' s) (Icc 0 b) s := by
      rw [← Icc_union_Icc_eq_Icc ha0.le hab.le]
      have hL : HasDerivWithinAt (piecewise3 s b f₁ f₂ f₃) (f₁' s) (Icc 0 s) s :=
        ((hf₁ s ⟨ha0.le, (hab.trans hbl).le⟩).mono (Icc_subset_Icc_right (hab.trans hbl).le)).congr
          (fun _ hτ ↦ piecewise3_eqOn_left s b f₁ f₂ f₃ hτ.2)
          (piecewise3_eqOn_left s b f₁ f₂ f₃ le_rfl)
      have hM : HasDerivWithinAt (piecewise3 s b f₁ f₂ f₃) (f₁' s) (Icc s b) s := by
        simpa only [ha'] using (hf₂ s (left_mem_Icc.mpr hab.le)).congr
          (fun _ hτ ↦ piecewise3_eqOn_mid f₁ f₂ f₃ ha hb hτ)
          (piecewise3_eqOn_mid f₁ f₂ f₃ ha hb (left_mem_Icc.mpr hab.le))
      exact hL.union hM
    simpa [piecewise3] using (hU.hasDerivAt (Icc_mem_nhds ha0 hab)).hasDerivWithinAt
  · rcases lt_trichotomy s b with hsb | rfl | hbs
    · have hD : HasDerivWithinAt f₂ (f₂' s) (Icc 0 l) s :=
        ((hf₂ s ⟨has.le, hsb.le⟩).hasDerivAt (Icc_mem_nhds has hsb)).hasDerivWithinAt
      simpa [piecewise3, not_le.mpr has, hsb] using hD.congr_of_eventuallyEq
        ((Filter.eventuallyEq_of_mem (Ioo_mem_nhds has hsb) fun _ hτ ↦
          by simp [piecewise3, not_le.mpr hτ.1, hτ.2]).filter_mono nhdsWithin_le_nhds)
        (by simp [piecewise3, not_le.mpr has, hsb])
    · have hU : HasDerivWithinAt (piecewise3 a s f₁ f₂ f₃) (f₃' s) (Icc a l) s := by
        rw [← Icc_union_Icc_eq_Icc hab.le hbl.le]
        have hM : HasDerivWithinAt (piecewise3 a s f₁ f₂ f₃) (f₃' s) (Icc a s) s := by
          simpa only [hb'] using (hf₂ s (right_mem_Icc.mpr hab.le)).congr
            (fun _ hτ ↦ piecewise3_eqOn_mid f₁ f₂ f₃ ha hb hτ)
            (piecewise3_eqOn_mid f₁ f₂ f₃ ha hb (right_mem_Icc.mpr hab.le))
        exact hM.union (((hf₃ s ⟨(ha0.trans hab).le, hbl.le⟩).mono
          (Icc_subset_Icc_left (ha0.trans hab).le)).congr
          (fun _ hτ ↦ piecewise3_eqOn_right hab f₁ f₂ f₃ hτ.1)
          (piecewise3_eqOn_right hab f₁ f₂ f₃ le_rfl))
      simpa [piecewise3, not_le.mpr hab] using
        (hU.hasDerivAt (Icc_mem_nhds hab hbl)).hasDerivWithinAt
    · simpa [piecewise3, not_le.mpr (hab.trans hbs), not_lt.mpr hbs.le] using
        (hf₃ s hs).congr_of_eventuallyEq ((Filter.eventuallyEq_of_mem (Ioi_mem_nhds hbs) fun _ hτ ↦
          by simp [piecewise3, not_le.mpr (hab.trans hτ), not_lt.mpr hτ.le]).filter_mono
            nhdsWithin_le_nhds)
          (by simp [piecewise3, not_le.mpr (hab.trans hbs), not_lt.mpr hbs.le])

private lemma contDiffOn_two_piecewise3 {l a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hbl : b < l)
    {f₁ f₂ f₃ f₁' f₂' f₃' f₁'' f₂'' f₃'' : ℝ → Fin p → ℝ}
    (hf₁ : ∀ s ∈ Icc 0 l, HasDerivWithinAt f₁ (f₁' s) (Icc 0 l) s)
    (hf₁' : ∀ s ∈ Icc 0 l, HasDerivWithinAt f₁' (f₁'' s) (Icc 0 l) s)
    (hf₁'' : ContinuousOn f₁'' (Icc 0 l))
    (hf₂ : ∀ s ∈ Icc a b, HasDerivWithinAt f₂ (f₂' s) (Icc a b) s)
    (hf₂' : ∀ s ∈ Icc a b, HasDerivWithinAt f₂' (f₂'' s) (Icc a b) s)
    (hf₂'' : ContinuousOn f₂'' (Icc a b))
    (hf₃ : ∀ s ∈ Icc 0 l, HasDerivWithinAt f₃ (f₃' s) (Icc 0 l) s)
    (hf₃' : ∀ s ∈ Icc 0 l, HasDerivWithinAt f₃' (f₃'' s) (Icc 0 l) s)
    (hf₃'' : ContinuousOn f₃'' (Icc 0 l))
    (ha : f₂ a = f₁ a) (hb : f₂ b = f₃ b) (ha' : f₂' a = f₁' a) (hb' : f₂' b = f₃' b)
    (ha'' : f₂'' a = f₁'' a) (hb'' : f₂'' b = f₃'' b) :
    ContDiffOn ℝ 2 (piecewise3 a b f₁ f₂ f₃) (Icc 0 l) ∧ ∀ s ∈ Icc 0 l,
      derivWithin (piecewise3 a b f₁ f₂ f₃) (Icc 0 l) s = piecewise3 a b f₁' f₂' f₃' s := by
  have hud := uniqueDiffOn_Icc (ha0.trans (hab.trans hbl))
  have hd0 := hasDerivWithinAt_piecewise3 ha0 hab hbl hf₁ hf₂ hf₃ ha hb ha' hb'
  have hd1 := hasDerivWithinAt_piecewise3 ha0 hab hbl hf₁' hf₂' hf₃' ha' hb' ha'' hb''
  have hderiv0 : ∀ s ∈ Icc 0 l, derivWithin (piecewise3 a b f₁ f₂ f₃) (Icc 0 l) s =
      piecewise3 a b f₁' f₂' f₃' s := fun s hs ↦ (hd0 s hs).derivWithin (hud s hs)
  have hcont2 : ContinuousOn (piecewise3 a b f₁'' f₂'' f₃'') (Icc 0 l) := by
    rw [show Icc (0 : ℝ) l = Icc 0 a ∪ (Icc a b ∪ Icc b l) by
      rw [Icc_union_Icc_eq_Icc hab.le hbl.le, Icc_union_Icc_eq_Icc ha0.le (hab.trans hbl).le] ]
    exact ContinuousOn.union_of_isClosed
        ((hf₁''.mono (Icc_subset_Icc_right (hab.trans hbl).le)).congr
          fun _ hs ↦ piecewise3_eqOn_left a b f₁'' f₂'' f₃'' hs.2)
      (ContinuousOn.union_of_isClosed
        (hf₂''.congr fun _ hs ↦ piecewise3_eqOn_mid _ _ _ ha'' hb'' hs)
        ((hf₃''.mono (Icc_subset_Icc_left (ha0.trans hab).le)).congr
          fun _ hs ↦ piecewise3_eqOn_right hab _ _ _ hs.1) isClosed_Icc isClosed_Icc)
      isClosed_Icc (isClosed_Icc.union isClosed_Icc)
  have hcd1 : ContDiffOn ℝ 1 (piecewise3 a b f₁' f₂' f₃') (Icc 0 l) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_derivWithin hud]
    refine ⟨fun s hs ↦ (hd1 s hs).differentiableWithinAt, fun h ↦ by simp at h, ?_⟩
    exact (contDiffOn_zero.mpr hcont2).congr fun s hs ↦ (hd1 s hs).derivWithin (hud s hs)
  refine ⟨?_, hderiv0⟩
  rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 by rfl, contDiffOn_succ_iff_derivWithin hud]
  exact ⟨fun s hs ↦ (hd0 s hs).differentiableWithinAt, fun h ↦ by simp at h, hcd1.congr hderiv0⟩

private lemma intervalIntegral_split3 {l a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hbl : b ≤ l)
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 l)) :
    ∫ s in (0 : ℝ)..l, f s =
      (∫ s in (0 : ℝ)..a, f s) + (∫ s in a..b, f s) + (∫ s in b..l, f s) := by
  have h1 := (hf.mono (Icc_subset_Icc_right (hab.trans hbl))).intervalIntegrable_of_Icc
    (μ := volume) ha0
  have h2 := (hf.mono (Icc_subset_Icc ha0 hbl)).intervalIntegrable_of_Icc (μ := volume) hab
  have h3 := (hf.mono (Icc_subset_Icc_left (ha0.trans hab))).intervalIntegrable_of_Icc
    (μ := volume) hbl
  rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
    intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]

private lemma tail_integral_eq_mom {l a b : ℝ} {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
    {h η : ℝ → Fin p → ℝ} (hl : 0 < l) (hab : a ≤ b) (hsub : Icc a b ⊆ Icc 0 l)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hh_ext : IsAccessoryExtremalOn l P C Q h)
    (heq : ∀ s ∈ Ioo a b, η s = h s) :
    ∫ s in a..b, secondVariationIntegrand l P C Q η s =
      (h b ⬝ᵥ jacobiMomentum l P C h b) - (h a ⬝ᵥ jacobiMomentum l P C h a) := by
  have hh_cd := (isAccessoryExtremalOn_iff.mp hh_ext).1
  have hint := ((continuousOn_secondVariationIntegrand hl hP.continuousOn hC.continuousOn hQ
    hh_cd).mono hsub).intervalIntegrable_of_Icc (μ := volume) hab
  rw [(integral_secondVariationIntegrand_eq_of_Ioo l P C Q hab hsub heq hint).2,
    show (∫ s in a..b, secondVariationIntegrand l P C Q h s) =
      ∫ s in a..b, secondVarBilinIntegrand l P C Q h h s from intervalIntegral.integral_congr
        fun _ _ ↦ by simp [secondVariationIntegrand_apply, secondVarBilinIntegrand],
    integral_secondVarBilinIntegrand_eq_sub hl hab hsub hP hC hQ hh_ext hh_cd.of_succ]

private lemma exists_neg_of_hermiteSmoothing {l α sgn : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {h : ℝ → Fin p → ℝ}
    (hl : 0 < l) (hα : α ∈ Ioo 0 l) (hsgn : sgn = 1 ∨ sgn = -1)
    (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hh_cd : ContDiffOn ℝ 2 h (Icc 0 l))
    (hz : h α = 0) (hw_ne : derivWithin h (Icc 0 l) α ≠ 0) {η : ℝ → ℝ → Fin p → ℝ}
    (hη_eq : ∀ δ ∈ Ioo 0 (min α (l - α)), ∀ s ∈ Icc (α - δ) (α + δ),
      let a := α - sgn * δ; let b := α + sgn * δ
      let h' := derivWithin h (Icc 0 l); let h'' := derivWithin h' (Icc 0 l)
      η δ s = hermiteBump a b (h b) (h' b) (h'' b) s ∧
        derivWithin (η δ) (Icc 0 l) s = hermiteBump' a b (h b) (h' b) (h'' b) s) :
    ∃ δ ∈ Ioo 0 (min α (l - α)),
      (∫ s in (α - δ)..(α + δ), secondVariationIntegrand l P C Q (η δ) s) -
        sgn * (h (α + sgn * δ) ⬝ᵥ jacobiMomentum l P C h (α + sgn * δ)) < 0 := by
  have hud := uniqueDiffOn_Icc hl
  let h' := derivWithin h (Icc 0 l); let h'' := derivWithin h' (Icc 0 l); let w := h' α
  have hh'_cd : ContDiffOn ℝ 1 h' (Icc 0 l) := hh_cd.derivWithin hud (by norm_num)
  have hh''_cont := (hh'_cd.derivWithin (m := 0) hud le_rfl).continuousOn
  have hIcc : Icc (0 : ℝ) l ∈ 𝓝 α := Icc_mem_nhds hα.1 hα.2
  have hslope := tendsto_slope_signed ((hh_cd.of_succ.differentiableOn one_ne_zero α
    (Ioo_subset_Icc_self hα)).hasDerivWithinAt.hasDerivAt hIcc) hz hsgn
  have hsgn_sq : sgn ^ 2 = 1 := by rcases hsgn with rfl | rfl <;> norm_num
  have hsgn_ne : sgn ≠ 0 := by rcases hsgn with rfl | rfl <;> norm_num
  let δ₀ : ℝ := (1 / 2) * min α (l - α)
  have hδ₀_pos : 0 < δ₀ := mul_pos (by norm_num) (lt_min hα.1 (sub_pos.mpr hα.2))
  have hδ₀_lt : δ₀ < min α (l - α) := by
    have hm : 0 < min α (l - α) := lt_min hα.1 (sub_pos.mpr hα.2); dsimp [δ₀]; linarith
  have hmem_l : ∀ {δ : ℝ}, δ ∈ Icc 0 δ₀ → α + sgn * δ ∈ Icc (0 : ℝ) l := fun {δ} hδ ↦ by
    have h1 := le_trans hδ.2 hδ₀_lt.le
    rcases hsgn with rfl | rfl <;> constructor <;>
      linarith [min_le_left α (l - α), min_le_right α (l - α), hδ.1, h1]
  let slp : ℝ → Fin p → ℝ := fun δ ↦ if δ = 0 then w else (sgn * δ)⁻¹ • h (α + sgn * δ)
  have hslp_c : ContinuousOn slp (Icc 0 δ₀) := fun δ hδ ↦ by
    rcases eq_or_lt_of_le hδ.1 with rfl | hpos
    · rw [ContinuousWithinAt, show slp 0 = w by simp [slp], Metric.tendsto_nhdsWithin_nhds]
      intro ε hε; obtain ⟨r, hr0, hr⟩ := Metric.tendsto_nhdsWithin_nhds.mp hslope ε hε
      refine ⟨r, hr0, fun x hx hxr ↦ ?_⟩
      rcases eq_or_lt_of_le hx.1 with rfl | hxpos
      · simpa [slp] using hε
      · simpa [slp, ne_of_gt hxpos] using hr hxpos (by simpa using hxr)
    · have hc : ContinuousAt (fun x ↦ (sgn * x)⁻¹ • h (α + sgn * x)) δ :=
        ((continuous_const.mul continuous_id).continuousAt.inv₀
          (mul_ne_zero hsgn_ne (ne_of_gt hpos))).smul
          ((hh_cd.continuousOn.continuousWithinAt (hmem_l hδ)).tendsto.comp
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
              ((continuous_const.add (continuous_const.mul continuous_id)).continuousAt.tendsto)
              (Filter.eventually_of_mem (Ioo_mem_nhds hpos (lt_of_le_of_lt hδ.2 hδ₀_lt))
                fun x hx ↦ by rcases hsgn with rfl | rfl <;> constructor <;>
                  linarith [min_le_left α (l - α), min_le_right α (l - α), hx.1, hx.2])))
      exact hc.continuousWithinAt.congr_of_eventuallyEq (nhdsWithin_le_nhds
        (Filter.eventually_of_mem (Ioi_mem_nhds hpos) fun _ hx ↦ by simp [slp, ne_of_gt hx]))
        (by simp [slp, ne_of_gt hpos])
  let sδ : ℝ → ℝ → ℝ := fun δ t ↦ (sgn * (2 * δ)) * t + (α - sgn * δ)
  let U : ℝ → ℝ → Fin p → ℝ := fun δ t ↦ qpoly 10 (-15) 6 t • h (α + sgn * δ) +
    qpoly (-4) 7 (-3) t • ((sgn * (2 * δ)) • h' (α + sgn * δ)) +
    qpoly (1 / 2) (-1) (1 / 2) t • ((4 * δ ^ 2) • h'' (α + sgn * δ))
  let V : ℝ → ℝ → Fin p → ℝ := fun δ t ↦ ((1 / 2 : ℝ) * qpoly' 10 (-15) 6 t) • slp δ +
    qpoly' (-4) 7 (-3) t • h' (α + sgn * δ) +
    ((sgn * (2 * δ)) * qpoly' (1 / 2) (-1) (1 / 2) t) • h'' (α + sgn * δ)
  let G : ℝ × ℝ → ℝ := fun q ↦ (V q.1 q.2 ⬝ᵥ (P (sδ q.1 q.2) *ᵥ V q.1 q.2)) +
    (U q.1 q.2 ⬝ᵥ (C (sδ q.1 q.2) *ᵥ V q.1 q.2)) +
    (V q.1 q.2 ⬝ᵥ ((C (sδ q.1 q.2))ᵀ *ᵥ U q.1 q.2)) +
    (U q.1 q.2 ⬝ᵥ (Q (sδ q.1 q.2) *ᵥ U q.1 q.2))
  let K : Set (ℝ × ℝ) := Icc 0 δ₀ ×ˢ Icc 0 1
  have hsub_mem : ∀ {δ t : ℝ}, δ ∈ Ioo 0 (min α (l - α)) → t ∈ Icc (0 : ℝ) 1 →
      sδ δ t ∈ Icc (α - δ) (α + δ) := fun {δ t} hδ ht ↦ by
    rcases hsgn with rfl | rfl <;> constructor <;> simp only [sδ] <;> nlinarith [hδ.1, ht.1, ht.2]
  have hK_maps : MapsTo (fun q : ℝ × ℝ ↦ sδ q.1 q.2) K (Icc 0 l) := fun q ⟨hq1, hq2⟩ ↦ by
    have h1 := le_trans hq1.2 hδ₀_lt.le; rcases hsgn with rfl | rfl <;> constructor <;>
      simp only [sδ] <;>
      nlinarith [min_le_left α (l - α), min_le_right α (l - α), hq1.1, h1, hq2.1, hq2.2]
  have hsh_c : ContinuousOn (fun q : ℝ × ℝ ↦ α + sgn * q.1) K :=
    (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn
  have hα_m : MapsTo (fun q : ℝ × ℝ ↦ α + sgn * q.1) K (Icc 0 l) := fun _ ⟨hq1, _⟩ ↦ hmem_l hq1
  have h0c := hh_cd.continuousOn.comp hsh_c hα_m; have h1c := hh'_cd.continuousOn.comp hsh_c hα_m
  have h2c := hh''_cont.comp hsh_c hα_m
  have hqp : ∀ a₃ a₄ a₅, Continuous fun q : ℝ × ℝ ↦ qpoly a₃ a₄ a₅ q.2 :=
    fun _ _ _ ↦ by unfold qpoly; fun_prop
  have hqp' : ∀ a₃ a₄ a₅, Continuous fun q : ℝ × ℝ ↦ qpoly' a₃ a₄ a₅ q.2 :=
    fun _ _ _ ↦ by unfold qpoly'; fun_prop
  have hU_c : ContinuousOn (fun q : ℝ × ℝ ↦ U q.1 q.2) K :=
    (((hqp 10 (-15) 6).continuousOn.smul h0c).add ((hqp (-4) 7 (-3)).continuousOn.smul
      ((continuous_const.mul (continuous_const.mul continuous_fst)).continuousOn.smul h1c))).add
      ((hqp (1 / 2) (-1) (1 / 2)).continuousOn.smul
        ((continuous_const.mul (continuous_fst.pow 2)).continuousOn.smul h2c))
  have hsl_c : ContinuousOn (fun q : ℝ × ℝ ↦ slp q.1) K :=
    hslp_c.comp continuous_fst.continuousOn fun (_ : ℝ × ℝ) (hq : _ ∈ K) ↦ hq.1
  have hV_c : ContinuousOn (fun q : ℝ × ℝ ↦ V q.1 q.2) K :=
    (((continuous_const.mul (hqp' 10 (-15) 6)).continuousOn.smul hsl_c).add
      ((hqp' (-4) 7 (-3)).continuousOn.smul h1c)).add (((continuous_const.mul
        (continuous_const.mul continuous_fst)).continuousOn.mul
          (hqp' (1 / 2) (-1) (1 / 2)).continuousOn).smul h2c)
  have hs_c : ContinuousOn (fun q : ℝ × ℝ ↦ sδ q.1 q.2) K := by unfold sδ; fun_prop
  have hCc := hC.continuousOn.comp hs_c hK_maps
  have hG_c : ContinuousOn G K := (((continuousOn_dotProduct hV_c (continuousOn_mulVec
      (hP.continuousOn.comp hs_c hK_maps) hV_c)).add (continuousOn_dotProduct hU_c
        (continuousOn_mulVec hCc hV_c))).add (continuousOn_dotProduct hV_c (continuousOn_mulVec
      ((Continuous.matrix_transpose continuous_id).comp_continuousOn hCc) hU_c))).add
      (continuousOn_dotProduct hU_c (continuousOn_mulVec (hQ.comp hs_c hK_maps) hU_c))
  obtain ⟨B₀, hB₀⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hG_c
  have hIoo_mem : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 δ₀ := Ioo_mem_nhdsGT hδ₀_pos
  have hlim : ∀ᵐ t : ℝ, t ∈ Ι (0 : ℝ) 1 → Tendsto (fun δ ↦ G (δ, t)) (𝓝[>] 0)
      (𝓝 ((3 * t ^ 2 - 2 * t ^ 3) ^ 2 * (w ⬝ᵥ (P α *ᵥ w)))) :=
    Filter.Eventually.of_forall fun t ht ↦ by
      rw [uIoc_of_le zero_le_one] at ht
      have hG0 : G (0, t) = (3 * t ^ 2 - 2 * t ^ 3) ^ 2 * (w ⬝ᵥ (P α *ᵥ w)) := by
        have hV0 : V 0 t = (3 * t ^ 2 - 2 * t ^ 3) • w := by
          have hs : (1 / 2 : ℝ) * qpoly' 10 (-15) 6 t + qpoly' (-4) 7 (-3) t =
              3 * t ^ 2 - 2 * t ^ 3 := by simp only [qpoly']; ring
          simp only [V, slp, ↓reduceIte, mul_zero, zero_mul, zero_smul, add_zero]
          change _ • w + _ • w = _; rw [← add_smul, hs]
        have hU0 : U 0 t = 0 := by simp [U, mul_zero, zero_smul, hz, zero_pow (by norm_num : 2 ≠ 0)]
        simp only [G, sδ, hV0, hU0, mul_zero, zero_mul, sub_zero, zero_add, zero_dotProduct,
          mulVec_zero, dotProduct_zero, add_zero, mulVec_smul, dotProduct_smul, smul_dotProduct,
          smul_eq_mul]; ring
      rw [← hG0]; exact (hG_c (0, t) ⟨⟨le_rfl, hδ₀_pos.le⟩, Ioc_subset_Icc_self ht⟩).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨tendsto_nhdsWithin_of_tendsto_nhds <| by
          simpa using ((continuous_id (X := ℝ)).prodMk (continuous_const (y := t))).continuousAt
            (x := 0) |>.tendsto,
          hIoo_mem.mono fun _ hδ ↦ ⟨Ioo_subset_Icc_self hδ, Ioc_subset_Icc_self ht⟩⟩)
  have hint_sq : ∫ t in (0 : ℝ)..1, (3 * t ^ 2 - 2 * t ^ 3) ^ 2 * (w ⬝ᵥ (P α *ᵥ w)) =
      (13 / 35 : ℝ) * (w ⬝ᵥ (P α *ᵥ w)) := by
    have hd : ∀ t ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun x : ℝ ↦ ((9 / 5 : ℝ) * x ^ 5 - 2 * x ^ 6 +
        (4 / 7 : ℝ) * x ^ 7) * (w ⬝ᵥ (P α *ᵥ w)))
        ((3 * t ^ 2 - 2 * t ^ 3) ^ 2 * (w ⬝ᵥ (P α *ᵥ w))) t := fun t _ ↦
      ((((((hasDerivAt_pow 5 t).const_mul (9 / 5 : ℝ)).sub ((hasDerivAt_pow 6 t).const_mul 2)).add
        ((hasDerivAt_pow 7 t).const_mul (4 / 7 : ℝ))).mul_const _)).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd ((by fun_prop : Continuous fun t : ℝ ↦
      (3 * t ^ 2 - 2 * t ^ 3) ^ 2 * (w ⬝ᵥ (P α *ᵥ w))).intervalIntegrable 0 1)]; ring
  have hint_tend : Tendsto (fun δ ↦ ∫ t in (0 : ℝ)..1, G (δ, t)) (𝓝[>] 0)
      (𝓝 ((13 / 35 : ℝ) * (w ⬝ᵥ (P α *ᵥ w)))) := by
    rw [← hint_sq]; exact intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ B₀) (hIoo_mem.mono fun δ hδ ↦ ContinuousOn.aestronglyMeasurable ((hG_c.comp
        (continuous_const.prodMk continuous_id).continuousOn fun _ ht ↦
          ⟨Ioo_subset_Icc_self hδ, ht⟩).mono (by
          rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self)) measurableSet_uIoc)
      (hIoo_mem.mono fun δ hδ ↦ Filter.Eventually.of_forall fun t ht ↦ by
        rw [uIoc_of_le zero_le_one] at ht
        exact hB₀ (δ, t) ⟨Ioo_subset_Icc_self hδ, Ioc_subset_Icc_self ht⟩)
      intervalIntegrable_const hlim
  have hev_eq : (fun δ ↦ δ⁻¹ * ∫ s in (α - δ)..(α + δ), secondVariationIntegrand l P C Q (η δ) s)
      =ᶠ[𝓝[>] 0] (fun δ ↦ 2 * ∫ t in (0 : ℝ)..1, G (δ, t)) := hIoo_mem.mono fun δ hδ0 ↦ by
    have hδ : δ ∈ Ioo 0 (min α (l - α)) := ⟨hδ0.1, lt_trans hδ0.2 hδ₀_lt⟩
    have hcongr : ∫ t in (0 : ℝ)..1, secondVariationIntegrand l P C Q (η δ) (sδ δ t) =
        ∫ t in (0 : ℝ)..1, G (δ, t) := intervalIntegral.integral_congr fun t ht ↦ by
      rw [uIcc_of_le zero_le_one] at ht; obtain ⟨h1, h2⟩ := hη_eq δ hδ (sδ δ t) (hsub_mem hδ ht)
      have hsub_eq : (sδ δ t - (α - sgn * δ)) / (sgn * (2 * δ)) = t := by
        dsimp [sδ]; rw [add_sub_cancel_right,
          mul_div_cancel_left₀ t (mul_ne_zero hsgn_ne (by linarith [hδ.1]))]
      have hU : η δ (sδ δ t) = U δ t := by
        rw [h1]; simp only [hermiteBump, show α + sgn * δ - (α - sgn * δ) = sgn * (2 * δ) by ring,
          hsub_eq, show (sgn * (2 * δ)) ^ 2 = 4 * δ ^ 2 by linear_combination 4 * δ ^ 2 * hsgn_sq]
        rfl
      have hV : derivWithin (η δ) (Icc 0 l) (sδ δ t) = V δ t := by
        rw [h2]; simp only [hermiteBump', show α + sgn * δ - (α - sgn * δ) = sgn * (2 * δ) by ring,
          hsub_eq, V, slp, ne_of_gt hδ.1, ↓reduceIte, smul_smul]; congr 2; congr 1
        field_simp [hsgn_ne, ne_of_gt hδ.1]
      simp only [secondVariationIntegrand_apply, hU, hV, G]
    have hcomp := intervalIntegral.integral_comp_mul_add
      (fun s ↦ secondVariationIntegrand l P C Q (η δ) s)
      (mul_ne_zero hsgn_ne (by linarith [hδ.1] : (2 : ℝ) * δ ≠ 0)) (α - sgn * δ) (a := 0) (b := 1)
    dsimp only; rw [← hcongr]; dsimp only [sδ]; rw [hcomp, smul_eq_mul]
    rcases hsgn with rfl | rfl
    · rw [show 1 * (2 * δ) * 0 + (α - 1 * δ) = α - δ by ring,
        show 1 * (2 * δ) * 1 + (α - 1 * δ) = α + δ by ring]; field_simp [ne_of_gt hδ.1]
    · rw [show (-1) * (2 * δ) * 0 + (α - (-1) * δ) = α + δ by ring,
        show (-1) * (2 * δ) * 1 + (α - (-1) * δ) = α - δ by ring, intervalIntegral.integral_symm]
      field_simp [ne_of_gt hδ.1]
  have hmid : Tendsto (fun δ ↦ δ⁻¹ * ∫ s in (α - δ)..(α + δ),
      secondVariationIntegrand l P C Q (η δ) s) (𝓝[>] 0)
        (𝓝 ((26 / 35 : ℝ) * (w ⬝ᵥ (P α *ᵥ w)))) := by
    simpa only [show (2 : ℝ) * ((13 / 35 : ℝ) * (w ⬝ᵥ (P α *ᵥ w))) =
      (26 / 35 : ℝ) * (w ⬝ᵥ (P α *ᵥ w)) by ring] using
      ((tendsto_const_nhds (x := (2 : ℝ))).mul hint_tend).congr' hev_eq.symm
  have hd0 : Tendsto (fun δ : ℝ ↦ δ) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hαs : Tendsto (fun δ ↦ α + sgn * δ) (𝓝[>] 0) (𝓝 α) := by
    simpa only [mul_zero, add_zero] using
      (tendsto_const_nhds (x := α)).add ((tendsto_const_nhds (x := sgn)).mul hd0)
  have hmom : Tendsto (fun δ ↦ jacobiMomentum l P C h (α + sgn * δ)) (𝓝[>] 0) (𝓝 (P α *ᵥ w)) := by
    have hP_t : Tendsto (fun δ ↦ P (α + sgn * δ)) (𝓝[>] 0) (𝓝 (P α)) :=
      (hP.continuousOn.continuousAt hIcc).tendsto.comp hαs
    have hC_t : Tendsto (fun δ ↦ C (α + sgn * δ)) (𝓝[>] 0) (𝓝 (C α)) :=
      (hC.continuousOn.continuousAt hIcc).tendsto.comp hαs
    have hCT_t : Tendsto (fun δ ↦ (C (α + sgn * δ))ᵀ) (𝓝[>] 0) (𝓝 (C α)ᵀ) :=
      (Continuous.matrix_transpose continuous_id).continuousAt.tendsto.comp hC_t
    have hh_t : Tendsto (fun δ ↦ h (α + sgn * δ)) (𝓝[>] 0) (𝓝 0) := by
      simpa only [Function.comp_def, hz] using
        (hh_cd.continuousOn.continuousAt hIcc).tendsto.comp hαs
    have hh'_t : Tendsto (fun δ ↦ h' (α + sgn * δ)) (𝓝[>] 0) (𝓝 w) :=
      (hh'_cd.continuousOn.continuousAt hIcc).tendsto.comp hαs
    simpa only [jacobiMomentum_apply, show P α *ᵥ w + (C α)ᵀ *ᵥ 0 = P α *ᵥ w by simp] using
      (tendsto_mulVec hP_t hh'_t).add (tendsto_mulVec hCT_t hh_t)
  have hsum : Tendsto (fun δ ↦ (δ⁻¹ * ∫ s in (α - δ)..(α + δ),
      secondVariationIntegrand l P C Q (η δ) s) -
        (((sgn * δ)⁻¹ • h (α + sgn * δ)) ⬝ᵥ jacobiMomentum l P C h (α + sgn * δ)))
      (𝓝[>] 0) (𝓝 (-(9 / 35 : ℝ) * (w ⬝ᵥ (P α *ᵥ w)))) := by
    convert hmid.sub (tendsto_dotProduct hslope hmom) using 2
    dsimp only [w, h']; ring
  have hκ_pos : 0 < w ⬝ᵥ (P α *ᵥ w) := by
    simpa only [star_trivial] using (hP_pos α (Ioo_subset_Icc_self hα)).dotProduct_mulVec_pos hw_ne
  have hIoo : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioo 0 (min α (l - α)) :=
    Ioo_mem_nhdsGT (lt_min hα.1 (sub_pos.mpr hα.2))
  obtain ⟨δ, hδ, hneg⟩ := (hIoo.and (hsum.eventually_lt_const
    (by linarith : -(9 / 35 : ℝ) * (w ⬝ᵥ (P α *ᵥ w)) < 0))).exists
  refine ⟨δ, hδ, ?_⟩
  have hinv : δ⁻¹ * sgn = (sgn * δ)⁻¹ := by rcases hsgn with rfl | rfl <;> simp
  have hmul : δ⁻¹ * ((∫ s in (α - δ)..(α + δ), secondVariationIntegrand l P C Q (η δ) s) -
      sgn * (h (α + sgn * δ) ⬝ᵥ jacobiMomentum l P C h (α + sgn * δ))) =
      (δ⁻¹ * ∫ s in (α - δ)..(α + δ), secondVariationIntegrand l P C Q (η δ) s) -
        (((sgn * δ)⁻¹ • h (α + sgn * δ)) ⬝ᵥ jacobiMomentum l P C h (α + sgn * δ)) := by
    simp only [smul_dotProduct, smul_eq_mul]; rw [mul_sub, ← mul_assoc, hinv]
  rw [← hmul] at hneg; exact (pos_iff_neg_of_mul_neg hneg).mp (inv_pos.mpr hδ.1)

private lemma exists_hermiteSmooth_signed {l α sgn : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {h : ℝ → Fin p → ℝ}
    (hl : 0 < l) (hα : α ∈ Ioo 0 l) (hsgn : sgn = 1 ∨ sgn = -1)
    (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hh_ext : IsAccessoryExtremalOn l P C Q h)
    (hz : h α = 0) (hw_ne : derivWithin h (Icc 0 l) α ≠ 0) :
    ∃ δ ∈ Ioo 0 (min α (l - α)), ∃ η : ℝ → Fin p → ℝ,
      ContDiffOn ℝ 2 η (Icc 0 l) ∧ EqOn η (if sgn = 1 then 0 else h) (Iic (α - δ)) ∧
      EqOn η (if sgn = 1 then h else 0) (Ici (α + δ)) ∧
      (∀ s ∈ Icc 0 l, α + δ ≤ s →
        derivWithin η (Icc 0 l) s = if sgn = 1 then derivWithin h (Icc 0 l) s else 0) ∧
      (∫ s in (0 : ℝ)..l, secondVariationIntegrand l P C Q η s) +
        (if sgn = 1 then -(h l ⬝ᵥ jacobiMomentum l P C h l)
         else (h 0 ⬝ᵥ jacobiMomentum l P C h 0)) < 0 := by
  obtain ⟨hh_cd, _⟩ := isAccessoryExtremalOn_iff.mp hh_ext; have hud := uniqueDiffOn_Icc hl
  let h' := derivWithin h (Icc 0 l); let h'' := derivWithin h' (Icc 0 l)
  have hh'_cd : ContDiffOn ℝ 1 h' (Icc 0 l) := hh_cd.derivWithin hud (by norm_num)
  have hf₀ : (∀ s ∈ Icc 0 l, HasDerivWithinAt (0 : ℝ → Fin p → ℝ)
        ((0 : ℝ → Fin p → ℝ) s) (Icc 0 l) s) ∧
      (∀ s ∈ Icc 0 l, HasDerivWithinAt (0 : ℝ → Fin p → ℝ) ((0 : ℝ → Fin p → ℝ) s) (Icc 0 l) s) ∧
      ContinuousOn (0 : ℝ → Fin p → ℝ) (Icc 0 l) :=
    ⟨fun s _ ↦ hasDerivWithinAt_const s (Icc 0 l) (0 : Fin p → ℝ),
     fun s _ ↦ hasDerivWithinAt_const s (Icc 0 l) (0 : Fin p → ℝ),
     continuousOn_const⟩
  have hf₁ : (∀ s ∈ Icc 0 l, HasDerivWithinAt h (h' s) (Icc 0 l) s) ∧
      (∀ s ∈ Icc 0 l, HasDerivWithinAt h' (h'' s) (Icc 0 l) s) ∧
      ContinuousOn h'' (Icc 0 l) :=
    ⟨fun s hs ↦ (hh_cd.of_succ.differentiableOn one_ne_zero s hs).hasDerivWithinAt,
     fun s hs ↦ (hh'_cd.differentiableOn one_ne_zero s hs).hasDerivWithinAt,
     (hh'_cd.derivWithin (m := 0) hud le_rfl).continuousOn⟩
  let fL := if sgn = 1 then (0 : ℝ → Fin p → ℝ) else h
  let fR := if sgn = 1 then h else (0 : ℝ → Fin p → ℝ)
  let fL' := if sgn = 1 then (0 : ℝ → Fin p → ℝ) else h'
  let fR' := if sgn = 1 then h' else (0 : ℝ → Fin p → ℝ)
  let fM δ := hermiteBump (α - sgn * δ) (α + sgn * δ)
    (h (α + sgn * δ)) (h' (α + sgn * δ)) (h'' (α + sgn * δ))
  let fM' δ := hermiteBump' (α - sgn * δ) (α + sgn * δ)
    (h (α + sgn * δ)) (h' (α + sgn * δ)) (h'' (α + sgn * δ))
  let η δ := piecewise3 (α - δ) (α + δ) fL (fM δ) fR
  have hη_props : ∀ δ ∈ Ioo 0 (min α (l - α)), ContDiffOn ℝ 2 (η δ) (Icc 0 l) ∧
      (∀ s ∈ Icc 0 l,
        derivWithin (η δ) (Icc 0 l) s = piecewise3 (α - δ) (α + δ) fL' (fM' δ) fR' s) ∧
      (∀ s ∈ Icc (α - δ) (α + δ), η δ s = fM δ s ∧ derivWithin (η δ) (Icc 0 l) s = fM' δ s) :=
    fun δ hδ ↦ by
    have ha0 : 0 < α - δ := sub_pos.mpr (lt_of_lt_of_le hδ.2 (min_le_left _ _))
    have hbl : α + δ < l := by linarith [lt_of_lt_of_le hδ.2 (min_le_right _ _)]
    have hab : α - δ < α + δ := by linarith [hδ.1]
    have hsne : (α + sgn * δ) - (α - sgn * δ) ≠ 0 := by
      rcases hsgn with rfl | rfl <;> linarith [hδ.1]
    have hbd := hermiteBump_endpoints hsne (h (α + sgn * δ)) (h' (α + sgn * δ)) (h'' (α + sgn * δ))
    have hm1 : ∀ s ∈ Icc (α - δ) (α + δ),
        HasDerivWithinAt (fM δ) (fM' δ s) (Icc (α - δ) (α + δ)) s :=
      fun s _ ↦ (hasDerivAt_hermiteBump_both hsne _ _ _ s).1.hasDerivWithinAt
    have hm2 : ∀ s ∈ Icc (α - δ) (α + δ), HasDerivWithinAt (fM' δ) (hermiteBump'' (α - sgn * δ)
        (α + sgn * δ) (h (α + sgn * δ)) (h' (α + sgn * δ)) (h'' (α + sgn * δ)) s)
        (Icc (α - δ) (α + δ)) s :=
      fun s _ ↦ (hasDerivAt_hermiteBump_both hsne _ _ _ s).2.hasDerivWithinAt
    have hm3 : ContinuousOn (hermiteBump'' (α - sgn * δ) (α + sgn * δ)
        (h (α + sgn * δ)) (h' (α + sgn * δ)) (h'' (α + sgn * δ))) (Icc (α - δ) (α + δ)) :=
      (by unfold hermiteBump'' qpoly''; fun_prop : Continuous _).continuousOn
    rcases hsgn with rfl | rfl
    · simp only [one_mul, ↓reduceIte, fL, fR, fL', fR', fM, fM', η] at *
      obtain ⟨hcd, hd⟩ := contDiffOn_two_piecewise3 ha0 hab hbl hf₀.1 hf₀.2.1 hf₀.2.2
        hm1 hm2 hm3 hf₁.1 hf₁.2.1 hf₁.2.2 hbd.1.1 hbd.2.1 hbd.1.2.1 hbd.2.2.1 hbd.1.2.2 hbd.2.2.2
      exact ⟨hcd, hd, fun s hs ↦ ⟨piecewise3_eqOn_mid _ _ _ hbd.1.1 hbd.2.1 hs,
        (hd s ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans
          (piecewise3_eqOn_mid _ _ _ hbd.1.2.1 hbd.2.2.1 hs)⟩⟩
    · simp only [show (-1 : ℝ) = 1 ↔ False by norm_num, ↓reduceIte,
        show α - (-1 : ℝ) * δ = α + δ by ring, show α + (-1 : ℝ) * δ = α - δ by ring,
        fL, fR, fL', fR', fM, fM', η] at *
      obtain ⟨hcd, hd⟩ := contDiffOn_two_piecewise3 ha0 hab hbl hf₁.1 hf₁.2.1 hf₁.2.2
        hm1 hm2 hm3 hf₀.1 hf₀.2.1 hf₀.2.2 hbd.2.1 hbd.1.1 hbd.2.2.1 hbd.1.2.1 hbd.2.2.2 hbd.1.2.2
      exact ⟨hcd, hd, fun s hs ↦ ⟨piecewise3_eqOn_mid _ _ _ hbd.2.1 hbd.1.1 hs,
        (hd s ⟨by linarith [hs.1], by linarith [hs.2]⟩).trans
          (piecewise3_eqOn_mid _ _ _ hbd.2.2.1 hbd.1.2.1 hs)⟩⟩
  obtain ⟨δ, hδ, hneg⟩ := exists_neg_of_hermiteSmoothing hl hα hsgn hP_pos hP hC hQ hh_cd hz
    hw_ne (fun δ hδ s hs ↦ (hη_props δ hδ).2.2 s hs)
  obtain ⟨hcd, hd, _⟩ := hη_props δ hδ
  have ha0 : 0 < α - δ := sub_pos.mpr (lt_of_lt_of_le hδ.2 (min_le_left _ _))
  have hbl : α + δ < l := by linarith [lt_of_lt_of_le hδ.2 (min_le_right _ _)]
  have hab : α - δ < α + δ := by linarith [hδ.1]
  have hsplit := intervalIntegral_split3 ha0.le hab.le hbl.le
    (continuousOn_secondVariationIntegrand hl hP.continuousOn hC.continuousOn hQ hcd)
  refine ⟨δ, hδ, η δ, hcd, piecewise3_eqOn_left _ _ _ _ _, piecewise3_eqOn_right hab _ _ _,
    fun s hs hsi ↦ by
      rw [hd s hs, piecewise3_eqOn_right hab _ _ _ hsi]
      dsimp only [fR', h']; split_ifs <;> rfl, ?_⟩
  rcases hsgn with rfl | rfl
  · have h0L : ∫ s in (0 : ℝ)..(α - δ), secondVariationIntegrand l P C Q (η δ) s = 0 :=
      (integral_secondVariationIntegrand_eq_zero_of_Ioo l P C Q ha0.le
        (Icc_subset_Icc_right (hab.trans hbl).le) fun s hs ↦ by
          simpa [η, fL] using piecewise3_eqOn_left (α - δ) (α + δ) fL (fM δ) fR hs.2.le).2
    have hR : ∫ s in (α + δ)..l, secondVariationIntegrand l P C Q (η δ) s =
        (h l ⬝ᵥ jacobiMomentum l P C h l) - (h (α + δ) ⬝ᵥ jacobiMomentum l P C h (α + δ)) :=
      tail_integral_eq_mom hl hbl.le (Icc_subset_Icc_left (ha0.trans hab).le) hP hC hQ hh_ext
        fun s hs ↦ by simpa [η, fR] using piecewise3_eqOn_right hab fL (fM δ) fR hs.1.le
    simp only [↓reduceIte, one_mul] at hneg ⊢; rw [hsplit, h0L, zero_add, hR]; linarith
  · have hne : (-1 : ℝ) ≠ 1 := by norm_num
    have h0R : ∫ s in (α + δ)..l, secondVariationIntegrand l P C Q (η δ) s = 0 :=
      (integral_secondVariationIntegrand_eq_zero_of_Ioo l P C Q hbl.le
        (Icc_subset_Icc_left (ha0.trans hab).le) fun s hs ↦ by
          simpa [η, fR, hne] using piecewise3_eqOn_right hab fL (fM δ) fR hs.1.le).2
    have hL : ∫ s in (0 : ℝ)..(α - δ), secondVariationIntegrand l P C Q (η δ) s =
        (h (α - δ) ⬝ᵥ jacobiMomentum l P C h (α - δ)) - (h 0 ⬝ᵥ jacobiMomentum l P C h 0) :=
      tail_integral_eq_mom hl ha0.le (Icc_subset_Icc_right (hab.trans hbl).le) hP hC hQ hh_ext
        fun s hs ↦ by
          simpa [η, fL, hne] using piecewise3_eqOn_left (α - δ) (α + δ) fL (fM δ) fR hs.2.le
    simp only [show (-1 : ℝ) = 1 ↔ False by norm_num, ↓reduceIte, neg_mul, one_mul,
      sub_neg_eq_add] at hneg ⊢
    rw [hsplit, h0R, add_zero, hL]
    rw [show α + -δ = α - δ by ring] at hneg
    linarith

end SmoothingHelpers

/-! ### 3. Interior Conjugate-Point Strict Negativity and Theorem 2 -/

section InteriorConjugatePoint

variable {p : ℕ}

private lemma secondVariation_ne_zero_of_lt {l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ} {η : ℝ → Fin p → ℝ}
    (hl : 0 < l) (h : secondVariation l P C Q B η < 0 ∨ secondVariationFixed l P C Q η < 0) :
    ∃ s ∈ Icc 0 l, η s ≠ 0 := by
  by_contra hzero; push Not at hzero
  have hint0 := (integral_secondVariationIntegrand_eq_zero_of_Ioo l P C Q hl.le Subset.rfl
    fun s hs ↦ hzero s (Ioo_subset_Icc_self hs)).2
  rcases h with h1 | h2
  · have : secondVariation l P C Q B η = 0 := by
      rw [secondVariation_def, hint0, hzero l ⟨hl.le, le_rfl⟩, dotProduct_zero, mul_zero, add_zero]
    linarith
  · have : secondVariationFixed l P C Q η = 0 := by rw [secondVariationFixed_def, hint0, mul_zero]
    linarith

/-- An interior point `lStar ∈ (0, l)` conjugate to the free end `s = l` produces an admissible
`C²` variation satisfying `SatisfiesLinearizedBC` with strictly negative second variation. -/
theorem exists_secondVariation_neg_of_hasInteriorConjugatePoint {l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hl : 0 < l) (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hconj : HasFreeEndConjugatePointOn l P C Q B (Ioo 0 l)) :
    ∃ η : ℝ → Fin p → ℝ, ContDiffOn ℝ 2 η (Icc 0 l) ∧ SatisfiesLinearizedBC l P C B η ∧
      (∃ s ∈ Icc 0 l, η s ≠ 0) ∧ secondVariation l P C Q B η < 0 := by
  obtain ⟨lStar, hlStar_ioo, hconj_l⟩ := hasFreeEndConjugatePointOn_iff.mp hconj
  obtain ⟨hlStar_icc, h, hh_ext, hnontriv, hz, hbc⟩ := isConjugateToFreeEnd_iff.mp hconj_l
  obtain ⟨δ, hδ, η, hcd, hL, hR, hdR, hneg⟩ := exists_hermiteSmooth_signed hl hlStar_ioo
    (Or.inl rfl) hP_pos hP hC hQ hh_ext hz
    (derivWithin_ne_zero_of_conjugate_witness hl hlStar_icc hP_pos hP hC hQ hh_ext hnontriv hz)
  have ha0 : 0 ≤ lStar - δ := sub_nonneg.mpr (le_trans hδ.2.le (min_le_left _ _))
  have hbl : lStar + δ ≤ l := by linarith [lt_of_lt_of_le hδ.2 (min_le_right _ _)]
  have hηl : η l = h l := by simpa using hR hbl
  have hsv_neg : secondVariation l P C Q B η < 0 := by
    have hmom_l : jacobiMomentum l P C h l = -(B *ᵥ h l) := by
      rw [jacobiMomentum_apply, eq_neg_iff_add_eq_zero]; exact hbc
    rw [secondVariation_def, ← mul_add, hηl]
    simp only [↓reduceIte, hmom_l, dotProduct_neg, neg_neg] at hneg
    rw [dotProduct_comm] at hneg; linarith
  exact ⟨η, hcd, satisfiesLinearizedBC_iff.mpr ⟨by simpa using hL ha0, by
    simpa [hηl, show derivWithin η (Icc 0 l) l = derivWithin h (Icc 0 l) l by
      simpa using hdR l ⟨hl.le, le_rfl⟩ hbl] using hbc⟩,
    secondVariation_ne_zero_of_lt hl (Or.inl hsv_neg), hsv_neg⟩

/-- Any conjugate point `lStar ∈ (0, l]` to the free end `s = l` lies strictly in `(0, l)` and
therefore yields an admissible `C²` variation with strictly negative second variation. -/
theorem exists_secondVariation_neg_of_hasConjugatePoint_Ioc {l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hl : 0 < l) (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hconj : HasFreeEndConjugatePointOn l P C Q B (Ioc 0 l)) :
    ∃ η : ℝ → Fin p → ℝ, ContDiffOn ℝ 2 η (Icc 0 l) ∧ SatisfiesLinearizedBC l P C B η ∧
      (∃ s ∈ Icc 0 l, η s ≠ 0) ∧ secondVariation l P C Q B η < 0 := by
  obtain ⟨lStar, hlStar_ioc, hconj_l⟩ := hasFreeEndConjugatePointOn_iff.mp hconj
  obtain ⟨hlStar_icc, h, hh_ext, hnontriv, hz, hbc⟩ := isConjugateToFreeEnd_iff.mp hconj_l
  exact exists_secondVariation_neg_of_hasInteriorConjugatePoint hl hP_pos hP hC hQ
    (hasFreeEndConjugatePointOn_iff.mpr ⟨lStar,
      ⟨hlStar_ioc.1, lt_of_conjugate_witness hl hlStar_icc hP_pos hP hC hQ hh_ext hnontriv hz hbc⟩,
      isConjugateToFreeEnd_iff.mpr ⟨hlStar_icc, h, hh_ext, hnontriv, hz, hbc⟩⟩)

/-- Fixed-fixed analogue: an interior fixed-fixed conjugate point `σ ∈ (0, l)` yields a `C²`
variation vanishing at `0` and `l` with strictly negative fixed-fixed second variation. -/
theorem exists_secondVariationFixed_neg_of_hasInteriorFixedConjugatePoint {l σ : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hl : 0 < l) (hσ : σ ∈ Ioo 0 l) (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hconj : IsFixedConjugatePoint l P C Q σ) :
    ∃ η : ℝ → Fin p → ℝ, ContDiffOn ℝ 2 η (Icc 0 l) ∧ SatisfiesFixedFixedBC l η ∧
      (∃ s ∈ Icc 0 l, η s ≠ 0) ∧ secondVariationFixed l P C Q η < 0 := by
  rw [isFixedConjugatePoint_def] at hconj
  obtain ⟨hσ_icc, h, hh_ext, ⟨s₀, hs₀, hs₀_ne⟩, hz0, hzσ⟩ := hconj
  obtain ⟨δ, hδ, η, hcd, hL, hR, _, hneg⟩ := exists_hermiteSmooth_signed hl hσ (Or.inr rfl)
    hP_pos hP hC hQ hh_ext hzσ (derivWithin_ne_zero_of_conjugate_witness hl hσ_icc hP_pos hP hC
      hQ hh_ext ⟨s₀, ⟨hs₀.1, hs₀.2.trans hσ_icc.2⟩, hs₀_ne⟩ hzσ)
  have ha0 : 0 ≤ σ - δ := sub_nonneg.mpr (le_trans hδ.2.le (min_le_left _ _))
  have hbl : σ + δ ≤ l := by linarith [lt_of_lt_of_le hδ.2 (min_le_right _ _)]
  have hne : (-1 : ℝ) ≠ 1 := by norm_num
  have hsv_neg : secondVariationFixed l P C Q η < 0 := by
    rw [secondVariationFixed_def]
    simp only [show (-1 : ℝ) = 1 ↔ False by norm_num, ↓reduceIte, hz0, zero_dotProduct,
      add_zero] at hneg; linarith
  exact ⟨η, hcd, satisfiesFixedFixedBC_iff.mpr
    ⟨by simpa [hne, hz0] using hL ha0, by simpa [hne] using hR hbl⟩,
    secondVariation_ne_zero_of_lt (B := 0) hl (Or.inr hsv_neg), hsv_neg⟩

/-- If `P(s) > 0` on `[0, l]` and `[0, l]` contains a point conjugate to the free end `s = l`,
then there exists a non-trivial `C²` variation satisfying `SatisfiesLinearizedBC` whose second
variation is non-positive (`= 0` when `lStar = 0`, `< 0` when `lStar ∈ (0, l)`). -/
theorem exists_secondVariation_nonpos_of_hasConjugatePoint {l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hl : 0 < l) (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hconj : HasFreeEndConjugatePointOn l P C Q B (Icc 0 l)) :
    ∃ η : ℝ → Fin p → ℝ, ContDiffOn ℝ 2 η (Icc 0 l) ∧ SatisfiesLinearizedBC l P C B η ∧
      (∃ s ∈ Icc 0 l, η s ≠ 0) ∧ secondVariation l P C Q B η ≤ 0 := by
  obtain ⟨lStar, hlStar_icc, hconj_l⟩ := hasFreeEndConjugatePointOn_iff.mp hconj
  obtain ⟨_, h, hh_ext, hnontriv, hz, hbc⟩ := isConjugateToFreeEnd_iff.mp hconj_l
  rcases eq_or_lt_of_le hlStar_icc.1 with rfl | hpos
  · exact ⟨h, (isAccessoryExtremalOn_iff.mp hh_ext).1, satisfiesLinearizedBC_iff.mpr ⟨hz, hbc⟩,
      hnontriv, by rw [secondVariation_def, ← mul_add,
        tail_secondVariation_eq_zero_of_conjugate_witness hl hlStar_icc hP hC hQ hh_ext hz hbc,
        mul_zero]⟩
  · obtain ⟨η, hcd, hbc_η, hne, hsv⟩ := exists_secondVariation_neg_of_hasConjugatePoint_Ioc
      hl hP_pos hP hC hQ (hasFreeEndConjugatePointOn_iff.mpr ⟨lStar, ⟨hpos, hlStar_icc.2⟩,
        isConjugateToFreeEnd_iff.mpr ⟨hlStar_icc, h, hh_ext, hnontriv, hz, hbc⟩⟩)
    exact ⟨η, hcd, hbc_η, hne, hsv.le⟩

/-- Negation form of the sufficient conjugate-point condition: under `P(s) > 0` and a conjugate
point in `[0, l]`, the second variation cannot be strictly positive on all non-trivial `C²`
admissible variations. -/
theorem not_forall_secondVariation_pos_of_hasConjugatePoint {l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hl : 0 < l) (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hconj : HasFreeEndConjugatePointOn l P C Q B (Icc 0 l)) :
    ¬ ∀ η : ℝ → Fin p → ℝ, ContDiffOn ℝ 2 η (Icc 0 l) → SatisfiesLinearizedBC l P C B η →
      (∃ s ∈ Icc 0 l, η s ≠ 0) → 0 < secondVariation l P C Q B η := fun hpos ↦
  let ⟨η, hcd, hbc, hne, hsv⟩ :=
    exists_secondVariation_nonpos_of_hasConjugatePoint hl hP_pos hP hC hQ hconj
  absurd (hpos η hcd hbc hne) (not_lt_of_ge hsv)

/-- `C¹` variant of `not_forall_secondVariation_pos_of_hasConjugatePoint`. -/
theorem not_forall_secondVariation_pos_of_hasConjugatePoint_contDiffOne {l : ℝ}
    {P C Q : ℝ → Matrix (Fin p) (Fin p) ℝ} {B : Matrix (Fin p) (Fin p) ℝ}
    (hl : 0 < l) (hP_pos : ∀ s ∈ Icc 0 l, (P s).PosDef)
    (hP : ContDiffOn ℝ 1 P (Icc 0 l)) (hC : ContDiffOn ℝ 1 C (Icc 0 l))
    (hQ : ContinuousOn Q (Icc 0 l)) (hconj : HasFreeEndConjugatePointOn l P C Q B (Icc 0 l)) :
    ¬ ∀ η : ℝ → Fin p → ℝ, ContDiffOn ℝ 1 η (Icc 0 l) → SatisfiesLinearizedBC l P C B η →
      (∃ s ∈ Icc 0 l, η s ≠ 0) → 0 < secondVariation l P C Q B η := fun hpos ↦
  let ⟨η, hcd, hbc, hne, hsv⟩ :=
    exists_secondVariation_nonpos_of_hasConjugatePoint hl hP_pos hP hC hQ hconj
  absurd (hpos η (hcd.of_le (by norm_num)) hbc hne) (not_lt_of_ge hsv)

end InteriorConjugatePoint

/-! ### 4. Concrete Harmonic and Multi-Dimensional Witnesses -/

section HarmonicWitnesses

private lemma hasDerivAt_const_cos {p : ℕ} (c s : ℝ) :
    HasDerivAt (fun τ (_ : Fin p) ↦ Real.cos (τ - c)) (fun _ ↦ -Real.sin (s - c)) s :=
  hasDerivAt_pi.mpr fun _ ↦ by
    simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_cos (s - c)).comp s ((hasDerivAt_id' s).sub_const c)

private lemma const_cos_isAccessoryExtremalOn {p : ℕ} {l c : ℝ}
    {P C Q : Matrix (Fin p) (Fin p) ℝ} (hl : 0 < l)
    (hC : (C - Cᵀ) *ᵥ (fun _ ↦ 1) = 0) (hPQ : (P + Q) *ᵥ (fun _ ↦ 1) = 0) :
    IsAccessoryExtremalOn l (fun _ ↦ P) (fun _ ↦ C) (fun _ ↦ Q) (fun s _ ↦ Real.cos (s - c)) := by
  let h : ℝ → Fin p → ℝ := fun s _ ↦ Real.cos (s - c)
  let h' : ℝ → Fin p → ℝ := fun s _ ↦ -Real.sin (s - c)
  let h'' : ℝ → Fin p → ℝ := fun s _ ↦ -Real.cos (s - c)
  have hud := uniqueDiffOn_Icc hl
  have hd1 : ∀ s, HasDerivAt h (h' s) s := fun s ↦ hasDerivAt_const_cos c s
  have hd2 : ∀ s, HasDerivAt h' (h'' s) s := fun s ↦ hasDerivAt_pi.mpr fun _ ↦
    (by simpa only [Function.comp_def, mul_one] using
      (Real.hasDerivAt_sin (s - c)).comp s ((hasDerivAt_id' s).sub_const c) :
      HasDerivAt (fun x ↦ Real.sin (x - c)) (Real.cos (s - c)) s).neg
  have hdw1 : ∀ s ∈ Icc 0 l, derivWithin h (Icc 0 l) s = h' s := fun s hs ↦
    (hd1 s).hasDerivWithinAt.derivWithin (hud s hs)
  refine isAccessoryExtremalOn_iff.mpr ⟨contDiffOn_pi.mpr fun _ ↦
    (Real.contDiff_cos.comp (contDiff_id.sub contDiff_const)).contDiffOn, fun s hs ↦ ?_⟩
  have hm : HasDerivWithinAt (jacobiMomentum l (fun _ ↦ P) (fun _ ↦ C) h)
      (P *ᵥ h'' s + Cᵀ *ᵥ h' s) (Icc 0 l) s :=
    (((hasDerivWithinAt_mulVec (A' := fun _ ↦ 0) (hasDerivWithinAt_const s (Icc 0 l) P)
      (hd2 s).hasDerivWithinAt).add (hasDerivWithinAt_mulVec (A' := fun _ ↦ 0)
      (hasDerivWithinAt_const s (Icc 0 l) Cᵀ) (hd1 s).hasDerivWithinAt)).congr
      (fun τ hτ ↦ by simp only [jacobiMomentum_apply, hdw1 τ hτ]; rfl)
      (by simp only [jacobiMomentum_apply, hdw1 s hs]; rfl)).congr_deriv (by simp)
  rw [jacobiOp_def, hm.derivWithin (hud s hs), hdw1 s hs]; ext i
  have hCi := congrFun hC i; have hPQi := congrFun hPQ i
  simp only [mulVec, dotProduct, Matrix.sub_apply, Matrix.transpose_apply, Matrix.add_apply,
    Pi.zero_apply, mul_one, Finset.sum_sub_distrib, Finset.sum_add_distrib] at hCi hPQi
  simp only [h', h'', Pi.add_apply, Pi.neg_apply, Pi.zero_apply, mulVec, dotProduct,
    Matrix.transpose_apply, mul_neg, Finset.sum_neg_distrib, ← Finset.sum_mul, sub_eq_zero.mp hCi,
    eq_neg_of_add_eq_zero_right hPQi]; ring

private lemma const_cos_conj {p : ℕ} [NeZero p] {l lStar : ℝ} {P C Q B : Matrix (Fin p) (Fin p) ℝ}
    (hl : 0 < l) (hlStar : lStar ∈ Icc 0 l) (hC : (C - Cᵀ) *ᵥ (fun _ ↦ 1) = 0)
    (hPQ : (P + Q) *ᵥ (fun _ ↦ 1) = 0) (hz : Real.cos (lStar - l) = 0)
    (hB : (Cᵀ + B) *ᵥ (fun _ ↦ 1) = 0) :
    IsConjugateToFreeEnd l (fun _ ↦ P) (fun _ ↦ C) (fun _ ↦ Q) B lStar :=
  isConjugateToFreeEnd_iff.mpr ⟨hlStar, (fun s _ ↦ Real.cos (s - l)),
    const_cos_isAccessoryExtremalOn hl hC hPQ,
    ⟨l, ⟨hl.le, le_rfl⟩, fun h ↦ by simpa using congrFun h 0⟩, by ext; simp [hz], by
    have hdw : derivWithin (fun s (_ : Fin p) ↦ Real.cos (s - l)) (Icc 0 l) l = 0 :=
      ((hasDerivAt_const_cos (p := p) l l).congr_deriv <| by ext; simp).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Icc hl _ ⟨hl.le, le_rfl⟩)
    simpa [hdw, add_mulVec] using hB⟩

/-- At `l = π / 2`, the 1D harmonic system `(P, C, Q, B) = (1, 0, -1, 0)` has `lStar = 0` as a
boundary conjugate point with accessory extremal `s ↦ fun _ ↦ sin s`. -/
theorem harmonicOne_isConjugateToFreeEnd_pi_div_two :
    IsConjugateToFreeEnd (Real.pi / 2) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
      (fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 :=
  const_cos_conj (P := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C := 0) (Q := -1) (B := 0)
    (half_pos Real.pi_pos) ⟨le_rfl, (half_pos Real.pi_pos).le⟩
    (by ext; simp) (by ext; simp) (by simp) (by ext; simp)

/-- Boundary threshold sharpness at `l = π / 2`: the witness `s ↦ fun _ ↦ sin s` gives zero
second variation when `lStar = 0`. -/
theorem harmonicOne_secondVariation_pi_div_two :
    secondVariation (Real.pi / 2) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
      (fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 (fun s _ ↦ Real.sin s) = 0 := by
  have hl : (0 : ℝ) < Real.pi / 2 := half_pos Real.pi_pos
  have hacc : IsAccessoryExtremalOn (Real.pi / 2) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
      (fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (fun s _ ↦ Real.sin s) := by
    rw [show (fun s (_ : Fin 1) ↦ Real.sin s) = fun s _ ↦ Real.cos (s - Real.pi / 2) from
      funext fun s ↦ funext fun _ ↦ (Real.cos_sub_pi_div_two s).symm]
    exact const_cos_isAccessoryExtremalOn (P := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C := 0) (Q := -1)
      hl (by ext; simp) (by ext; simp)
  have hdw : derivWithin (fun s (_ : Fin 1) ↦ Real.sin s) (Icc 0 (Real.pi / 2)) (Real.pi / 2) = 0 :=
    ((hasDerivAt_pi.mpr fun _ ↦ Real.hasDerivAt_sin _).hasDerivWithinAt.derivWithin
      (uniqueDiffOn_Icc hl _ ⟨hl.le, le_rfl⟩)).trans (by ext i; fin_cases i; simp)
  simpa [secondVariation_def] using tail_secondVariation_eq_zero_of_conjugate_witness
    (P := fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C := (0 : ℝ → Matrix (Fin 1) (Fin 1) ℝ))
    (Q := fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) (B := (0 : Matrix (Fin 1) (Fin 1) ℝ))
    hl ⟨le_rfl, hl.le⟩ contDiffOn_const contDiffOn_const continuousOn_const hacc
    (by ext; simp) (by simp [hdw])

/-- At `l = 3 * π / 4`, the 1D harmonic system `(1, 0, -1, 0)` admits an interior conjugate point
at `lStar = π / 4 ∈ (0, 3 * π / 4)` with witness `s ↦ fun _ ↦ cos (s - 3 * π / 4)`. -/
theorem harmonicOne_hasInteriorConjugatePoint_three_pi_div_four :
    HasFreeEndConjugatePointOn (3 * Real.pi / 4) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
      (fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 (Ioo 0 (3 * Real.pi / 4)) :=
  hasFreeEndConjugatePointOn_iff.mpr ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩, const_cos_conj (P := (1 : Matrix (Fin 1) (Fin 1) ℝ)) (C := 0)
      (Q := -1) (B := 0) (by linarith [Real.pi_pos])
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ (by ext; simp) (by ext; simp)
      (by rw [show Real.pi / 4 - 3 * Real.pi / 4 = -(Real.pi / 2) by ring]; simp) (by ext; simp)⟩

/-- Existence of an admissible `C²` variation with strictly negative second variation for the 1D
harmonic system at `l = 3 * π / 4`. -/
theorem harmonicOne_secondVariation_neg_three_pi_div_four :
    ∃ η : ℝ → Fin 1 → ℝ, ContDiffOn ℝ 2 η (Icc 0 (3 * Real.pi / 4)) ∧
      SatisfiesLinearizedBC (3 * Real.pi / 4) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 0 η ∧
      (∃ s ∈ Icc 0 (3 * Real.pi / 4), η s ≠ 0) ∧
      secondVariation (3 * Real.pi / 4) (fun _ ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ)) 0
        (fun _ ↦ (-1 : Matrix (Fin 1) (Fin 1) ℝ)) 0 η < 0 :=
  exists_secondVariation_neg_of_hasInteriorConjugatePoint (by linarith [Real.pi_pos])
    (fun _ _ ↦ Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_one, fun x hx ↦ by
      have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i; exact h)
      simpa [dotProduct] using mul_self_pos.mpr hx0⟩)
    contDiffOn_const contDiffOn_const continuousOn_const
    harmonicOne_hasInteriorConjugatePoint_three_pi_div_four

/-- Anisotropic positive-definite 3D stiffness matrix `diag(1, 2, 3)`. -/
def harmonicThreeP : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 2, 3]
theorem harmonicThreeP_def : harmonicThreeP = Matrix.diagonal ![1, 2, 3] := by rfl

/-- Non-symmetric 3D cross-coupling matrix with `(C - Cᵀ) [1, 1, 1]ᵀ = 0`. -/
def harmonicThreeC : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, 1, -1], ![-1, 1, 1], ![1, -1, 1] ]
theorem harmonicThreeC_def :
    harmonicThreeC = Matrix.of ![![1, 1, -1], ![-1, 1, 1], ![1, -1, 1] ] := by rfl

/-- Negative diagonal 3D potential stiffness matrix `diag(-1, -2, -3)`. -/
def harmonicThreeQ : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![-1, -2, -3]
theorem harmonicThreeQ_def : harmonicThreeQ = Matrix.diagonal ![-1, -2, -3] := by rfl

/-- Non-zero symmetric 3D terminal boundary Hessian matching `(Cᵀ + B) [1, 1, 1]ᵀ = 0`. -/
def harmonicThreeB : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0] ]
theorem harmonicThreeB_def :
    harmonicThreeB = Matrix.of ![![-1, 0, 0], ![0, 0, -1], ![0, -1, 0] ] := by rfl

/-- `harmonicThreeP` is strictly positive definite. -/
theorem harmonicThreeP_posDef : harmonicThreeP.PosDef :=
  Matrix.posDef_iff_dotProduct_mulVec.mpr ⟨Matrix.isHermitian_diagonal _, fun x hx ↦ by
    simp only [harmonicThreeP, star_trivial, dotProduct, mulVec_diagonal, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
      by_contra! h; exact hx (by ext i; fin_cases i <;> tauto)
    rcases hne with h | h | h <;>
      nlinarith [mul_self_pos.mpr h, sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]⟩

/-- `harmonicThreeB` is symmetric and non-zero, and `harmonicThreeC` is non-symmetric. -/
theorem harmonicThree_matrices_nondegenerate :
    harmonicThreeB.IsSymm ∧ harmonicThreeB ≠ 0 ∧ harmonicThreeC ≠ harmonicThreeCᵀ := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [harmonicThreeB], fun h0 ↦ ?_,
    fun hsym ↦ ?_⟩
  · have := congrFun (congrFun h0 0) 0; simp [harmonicThreeB] at this
  · have := congrFun (congrFun hsym 0) 1; simp [harmonicThreeC] at this; norm_num at this

/-- On `[0, 3 * π / 4]`, the coupled 3D system `(harmonicThreeP, harmonicThreeC, harmonicThreeQ,
harmonicThreeB)` has an interior conjugate point at `lStar = π / 4`. -/
theorem harmonicThree_hasInteriorConjugatePoint :
    HasFreeEndConjugatePointOn (3 * Real.pi / 4) (fun _ ↦ harmonicThreeP)
      (fun _ ↦ harmonicThreeC) (fun _ ↦ harmonicThreeQ) harmonicThreeB
      (Ioo 0 (3 * Real.pi / 4)) :=
  hasFreeEndConjugatePointOn_iff.mpr ⟨Real.pi / 4, ⟨by linarith [Real.pi_pos],
    by linarith [Real.pi_pos]⟩, const_cos_conj (by linarith [Real.pi_pos])
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
      (by ext i; fin_cases i <;> simp [harmonicThreeC, mulVec, dotProduct, Fin.sum_univ_three])
      (by ext i; fin_cases i <;>
        simp [harmonicThreeP, harmonicThreeQ, mulVec, dotProduct, Fin.sum_univ_three])
      (by rw [show Real.pi / 4 - 3 * Real.pi / 4 = -(Real.pi / 2) by ring]; simp)
      (by ext i; fin_cases i <;>
        simp [harmonicThreeC, harmonicThreeB, mulVec, dotProduct, Fin.sum_univ_three])⟩

/-- Joint non-vacuity of the sufficient conjugate-point theorem in dimension `p = 3`: existence of
an admissible `C²` variation with strictly negative second variation for the coupled 3D system. -/
theorem harmonicThree_secondVariation_neg :
    ∃ η : ℝ → Fin 3 → ℝ, ContDiffOn ℝ 2 η (Icc 0 (3 * Real.pi / 4)) ∧
      SatisfiesLinearizedBC (3 * Real.pi / 4) (fun _ ↦ harmonicThreeP)
        (fun _ ↦ harmonicThreeC) harmonicThreeB η ∧
      (∃ s ∈ Icc 0 (3 * Real.pi / 4), η s ≠ 0) ∧
      secondVariation (3 * Real.pi / 4) (fun _ ↦ harmonicThreeP) (fun _ ↦ harmonicThreeC)
        (fun _ ↦ harmonicThreeQ) harmonicThreeB η < 0 :=
  exists_secondVariation_neg_of_hasInteriorConjugatePoint (by linarith [Real.pi_pos])
    (fun _ _ ↦ harmonicThreeP_posDef) contDiffOn_const contDiffOn_const continuousOn_const
    harmonicThree_hasInteriorConjugatePoint

end HarmonicWitnesses

end Papers.arxiv_2407_07601
