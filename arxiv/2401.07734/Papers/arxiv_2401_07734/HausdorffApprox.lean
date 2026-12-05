module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Alessandro Rudi, "Solving
   Moment and Polynomial Optimization Problems on Sobolev Spaces", arXiv:2401.07734v3,
   https://arxiv.org/abs/2401.07734, DOI: https://doi.org/10.1137/24m163133x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Papers.arxiv_2401_07734.ConeApproximation

import PaperLib.Optimization.SumOfSquares.MarkovLukacs
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Hausdorff Approximation, Exactness at `ρ_A = 0`, and Proposition 7 Counterexample

Formalization of Proposition 7 (Section 4.1, lines 275–302 of
`sobolevmoments-arxiv3.tex`, Didier Henrion and Alessandro Rudi,
*Solving Moment and Polynomial Optimization Problems on Sobolev Spaces*, arXiv:2401.07734v3):
1. Normalized probability slices, `ℓ²` projection bound, and Hausdorff convergence.
2. Exactness for `ρ_A = 0` on normalized slices and full cones via Markov–Lukács.
3. Unnormalized-cone counterexample (`d_H = ⊤` for all `r`) via the ternary Motzkin sextic.

All proofs use standard Lean axioms.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2401_07734

/-! ### 1. Normalized Probability Slices, Projection Bound, and Asymptotic Convergence -/
section RepairedPropSeven

/-- Simplification of the Hausdorff distance between compact normalized moment slices (lines
291–294): since `sobolevMomentSlice ⊆ outerMomentSlice`, `d_H(S, T) = sup_{y ∈ T} infDist y S`. -/
theorem hausdorffDist_outerMomentSlice_eq_iSup_infDist {n m N r ρ : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N} (hi₀ : A i₀ = 0)
    (hr : indexAlgDegree A ≤ 2 * r) (hρ : indexHarmDegree A ≤ ρ) :
    Metric.hausdorffDist (sobolevMomentSlice n m N A i₀) (outerMomentSlice n m N r ρ A i₀) =
      ⨆ y : outerMomentSlice n m N r ρ A i₀,
        Metric.infDist y.1 (sobolevMomentSlice n m N A i₀) := by
  let S := sobolevMomentSlice n m N A i₀; let T := outerMomentSlice n m N r ρ A i₀
  have hsub : S ⊆ T := sobolevMomentSlice_subset_outerMomentSlice n m N r ρ A i₀
  have hSne : S.Nonempty := nonempty_sobolevMomentSlice hi₀; have hTne := hSne.mono hsub
  have hfin : Metric.hausdorffEDist S T ≠ ⊤ := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded
    hSne hTne (isCompact_sobolevMomentSlice hi₀).isBounded
    (isCompact_outerMomentSlice hi₀ hr hρ).isBounded
  have hle_d (y : T) : Metric.infDist y.1 S ≤ Metric.hausdorffDist S T := by
    rw [Metric.hausdorffDist_comm]
    exact Metric.infDist_le_hausdorffDist_of_mem y.2 (by rwa [Metric.hausdorffEDist_comm])
  have hbdd : BddAbove (Set.range fun y : T ↦ Metric.infDist y.1 S) :=
    ⟨Metric.hausdorffDist S T, by rintro _ ⟨y, rfl⟩; exact hle_d y⟩
  have : Nonempty T := hTne.to_subtype; refine le_antisymm ?_ (ciSup_le hle_d)
  obtain ⟨y₀, hy₀⟩ := hTne
  have hnn : 0 ≤ ⨆ y : T, Metric.infDist y.1 S :=
    Metric.infDist_nonneg.trans (le_ciSup hbdd ⟨y₀, hy₀⟩)
  exact Metric.hausdorffDist_le_of_infDist hnn
    (fun x hx ↦ by rw [Metric.infDist_zero_of_mem (hsub hx)]; exact hnn)
    (fun y hy ↦ le_ciSup hbdd ⟨y, hy⟩)

/-- **Repaired Proposition 7 (normalized slices, asymptotic Hausdorff convergence)**: for every
`n, m, N, ρ : ℕ`, index tuple `A` with `A i₀ = 0` and `indexHarmDegree A ≤ ρ`, the Hausdorff
distance between the normalized Sobolev moment slice and the normalized outer relaxation slices
tends to `0` as `r → ∞`. -/
theorem tendsto_hausdorffDist_outerMomentSlice {n m N ρ : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N} (hi₀ : A i₀ = 0) (hρ : indexHarmDegree A ≤ ρ) :
    Tendsto (fun r ↦ Metric.hausdorffDist (sobolevMomentSlice n m N A i₀)
      (outerMomentSlice n m N r ρ A i₀)) atTop (𝓝 0) := by
  let S := sobolevMomentSlice n m N A i₀; let T (r : ℕ) := outerMomentSlice n m N r ρ A i₀
  rw [Metric.tendsto_atTop]; intro ε hε; let δ : ℝ := ε / 2; have hδ : 0 < δ := half_pos hε
  let U := Metric.thickening δ S; let r₁ := indexAlgDegree A; let K (k : ℕ) := T (r₁ + k) ∩ Uᶜ
  have hK_comp (k) : IsCompact (K k) := (isCompact_outerMomentSlice hi₀ (by omega) hρ).inter_right
    Metric.isOpen_thickening.isClosed_compl
  have hK_inter : (⋂ k : ℕ, K k) = ∅ := by
    have hT_inter : (⋂ k : ℕ, T (r₁ + k)) = S := by
      dsimp only [S, T, r₁]; rw [← iInter_outerMomentSlice_eq_sobolevMomentSlice (m := m) hi₀ hρ]
      ext v; simp only [Set.mem_iInter, Set.mem_Ici]
      exact ⟨fun h r hr ↦ by rw [← Nat.add_sub_of_le hr]; exact h (r - indexAlgDegree A),
        fun h k ↦ h (indexAlgDegree A + k) (Nat.le_add_right _ _)⟩
    rw [show (⋂ k : ℕ, K k) = (⋂ k : ℕ, T (r₁ + k)) ∩ Uᶜ by
      ext v; simp only [K, Set.mem_iInter, Set.mem_inter_iff]
      exact ⟨fun h ↦ ⟨fun k ↦ (h k).1, (h 0).2⟩, fun ⟨h1, h2⟩ k ↦ ⟨h1 k, h2⟩⟩, hT_inter]
    exact Set.eq_empty_of_forall_notMem fun v ⟨hS, hU⟩ ↦ hU (Metric.self_subset_thickening hδ S hS)
  have hex : ∃ k₀ : ℕ, K k₀ = ∅ := by
    by_contra hall; push Not at hall
    have hne := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K
      (fun k ↦ Set.inter_subset_inter_left _ (outerMomentSlice_anti (by omega) le_rfl A i₀))
      hall (hK_comp 0) (fun k ↦ (hK_comp k).isClosed)
    rw [hK_inter] at hne; exact Set.not_nonempty_empty hne
  rcases hex with ⟨k₀, hk₀⟩; refine ⟨r₁ + k₀, fun r hr ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.hausdorffDist_nonneg]
  have hT_sub : T r ⊆ U := fun v hv ↦ by
    by_contra hvU; have hmem : v ∈ K k₀ := ⟨outerMomentSlice_anti hr le_rfl A i₀ hv, hvU⟩
    rwa [hk₀] at hmem
  have hle : Metric.hausdorffDist S (T r) ≤ δ := Metric.hausdorffDist_le_of_mem_dist hδ.le
    (fun x hx ↦ ⟨x, sobolevMomentSlice_subset_outerMomentSlice n m N r ρ A i₀ hx, by simp [hδ.le]⟩)
    (fun y hy ↦ let ⟨x, hx, hd⟩ := Metric.mem_thickening_iff.1 (hT_sub hy); ⟨x, hx, hd.le⟩)
  dsimp only [S, T, δ] at hle; linarith

/-- Euclidean/Frobenius projection inequality (lines 295–300 of the proof of Proposition 7):
when `A` has distinct entries (`Function.Injective A`) and `indexHarmDegree A ≤ ρ`, restricting
`y - y'` to `A` does not increase the `ℓ²` norm compared to the full degree-`(r_A, ρ)` vector. -/
theorem norm_proj_le_of_injective_index {n N ρ : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)} (hA : Function.Injective A)
    (hρ : indexHarmDegree A ≤ ρ) (y y' : Multiset (Fin n → ℤ) → ℂ) :
    ‖WithLp.toLp 2 (fun i : Fin N ↦ y (A i) - y' (A i))‖ ≤
      ‖WithLp.toLp 2 (fun a : ↥(monomialIndexFinset n (indexAlgDegree A) ρ) ↦ y a.1 - y' a.1)‖ := by
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; refine Real.sqrt_le_sqrt ?_
  let emb : Fin N ↪ ↥(monomialIndexFinset n (indexAlgDegree A) ρ) :=
    ⟨fun i ↦ ⟨A i, mem_monomialIndexFinset_iff.2
        ⟨algebraicDegree_le_indexAlgDegree A i, (harmonicDegree_le_indexHarmDegree A i).trans hρ⟩⟩,
      fun _ _ h ↦ hA (congrArg Subtype.val h)⟩
  calc ∑ i : Fin N, ‖y (A i) - y' (A i)‖ ^ 2
      = ∑ a ∈ Finset.univ.map emb, ‖y a.1 - y' a.1‖ ^ 2 := by rw [Finset.sum_map]; rfl
    _ ≤ ∑ a : ↥(monomialIndexFinset n (indexAlgDegree A) ρ), ‖y a.1 - y' a.1‖ ^ 2 :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Sharpness of `Function.Injective A` in `norm_proj_le_of_injective_index`: duplicating the zero
multi-index increases the Euclidean norm by a factor of `√2 > 1`. -/
theorem exists_not_norm_proj_le_of_not_injective :
    ∃ (A : Fin 2 → Multiset (Fin 1 → ℤ)) (y y' : Multiset (Fin 1 → ℤ) → ℂ),
      indexHarmDegree A ≤ 0 ∧
      ¬ (‖WithLp.toLp 2 (fun i : Fin 2 ↦ y (A i) - y' (A i))‖ ≤
          ‖WithLp.toLp 2 (fun a : ↥(monomialIndexFinset 1 (indexAlgDegree A) 0) ↦
            y a.1 - y' a.1)‖) := by
  let A : Fin 2 → Multiset (Fin 1 → ℤ) := fun _ ↦ 0
  let y : Multiset (Fin 1 → ℤ) → ℂ := fun _ ↦ 1; let y' : Multiset (Fin 1 → ℤ) → ℂ := fun _ ↦ 0
  have hdegA : indexAlgDegree A = 0 :=
    Nat.eq_zero_of_le_zero (indexAlgDegree_def A ▸ Finset.sup_le fun _ _ ↦ by simp [A])
  refine ⟨A, y, y', indexHarmDegree_def A ▸ Finset.sup_le fun _ _ ↦ by simp [A], ?_⟩
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2, hdegA,
    show ∑ i : Fin 2, ‖y (A i) - y' (A i)‖ ^ 2 = 2 by simp [y, y'],
    Finset.sum_coe_sort (monomialIndexFinset 1 0 0) (fun a ↦ ‖y a - y' a‖ ^ 2),
    show monomialIndexFinset 1 0 0 = {0} by
      ext a; simp only [mem_monomialIndexFinset_iff, Finset.mem_singleton, Nat.le_zero,
        algebraicDegree_def, Multiset.card_eq_zero]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, by simp [h]⟩⟩]
  simp only [Finset.sum_singleton, y, y', sub_zero, norm_one, one_pow, not_le]
  exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
end RepairedPropSeven

/-! ### 2. Exactness for `ρ_A = 0` (Univariate Case via Markov–Lukács) -/

section UnivariateExactness

private lemma rieszEval_smul_seq {n : ℕ} (t : ℝ) (y : Multiset (Fin n → ℤ) → ℂ)
    (p : SobolevPoly n) : rieszEval (fun a ↦ (t : ℂ) * y a) p = (t : ℂ) * rieszEval y p := by
  rw [rieszEval_def, rieszEval_def, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring
private lemma isHermitianSeq_smul {n : ℕ} (t : ℝ) {y : Multiset (Fin n → ℤ) → ℂ}
    (hy : IsHermitianSeq y) : IsHermitianSeq (fun a ↦ (t : ℂ) * y a) := by
  rw [isHermitianSeq_def] at hy ⊢; intro a; rw [map_mul, Complex.conj_ofReal, hy a]
private lemma isHermitianSeq_im_zero {n : ℕ} {y : Multiset (Fin n → ℤ) → ℂ}
    (hy : IsHermitianSeq y) : (y 0).im = 0 := by
  rw [isHermitianSeq_def] at hy; have h := hy 0; rw [Multiset.map_zero] at h
  exact Complex.conj_eq_iff_im.1 h.symm
private lemma isFiniteMeasure_ofReal_smul {n : ℕ} (c : ℝ) (ν : Measure (LpReal n))
    [IsFiniteMeasure ν] : IsFiniteMeasure (ENNReal.ofReal c • ν) := ⟨by
  rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
private def pt1 (n : ℕ) (x : ℝ) : LpReal n :=
  ⟨⟨fun a ↦ if a = 0 then (x : ℂ) else 0,
      (memℓp_gen_iff (by norm_num)).2 <| summable_of_ne_finset_zero (s := {0}) fun a ha ↦ by
        simp [show a ≠ 0 from fun h ↦ ha (Finset.mem_singleton.2 h)]⟩,
    (mem_lpRealSubmodule_iff n _).2 fun a ↦ by
      change (if -a = 0 then (x : ℂ) else 0) = star (if a = 0 then (x : ℂ) else 0)
      by_cases ha : a = 0 <;> simp [ha]⟩
private lemma pt1_mem_fourierEllipsoidReal {n m : ℕ} {x : ℝ} (hx : x ∈ Set.Icc (-1 : ℝ) 1) :
    pt1 n x ∈ fourierEllipsoidReal n m := by
  rw [mem_fourierEllipsoidReal_iff, mem_fourierEllipsoid_iff_summable]
  have hsupp : ∀ a : Fin n → ℤ, a ∉ ({0} : Finset (Fin n → ℤ)) →
      sobolevWeight n m a * ‖((pt1 n x : LpReal n) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) a‖ ^ 2 = 0 :=
    fun a ha ↦ by simp [pt1, show a ≠ 0 from fun h ↦ ha (Finset.mem_singleton.2 h)]
  refine ⟨summable_of_ne_finset_zero hsupp, ?_⟩; rw [tsum_eq_sum hsupp, Finset.sum_singleton]
  change sobolevWeight n m 0 * ‖if (0 : Fin n → ℤ) = 0 then (x : ℂ) else 0‖ ^ 2 ≤ 1
  rw [ite_eq_left rfl, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    show sobolevWeight n m (0 : Fin n → ℤ) = 1 by simp [sobolevWeight_def], one_mul]
  have := abs_le.2 hx; nlinarith [sq_abs x, abs_nonneg x]
private def zeroMonomial (n k : ℕ) : Multiset (Fin n → ℤ) := Multiset.replicate k (0 : Fin n → ℤ)
private lemma eq_zeroMonomial_of_harmonicDegree_zero {n : ℕ} {a : Multiset (Fin n → ℤ)}
    (ha : harmonicDegree a = 0) : a = zeroMonomial n (algebraicDegree a) := by
  rw [zeroMonomial, algebraicDegree_def, Multiset.eq_replicate]
  exact ⟨rfl, fun v hv ↦ funext fun i ↦
    Int.natAbs_eq_zero.1 (Nat.eq_zero_of_le_zero ((natAbs_le_harmonicDegree hv i).trans ha.le))⟩
private lemma fourierMonomial_zeroMonomial_pt1 (n k : ℕ) (x : ℝ) :
    fourierMonomial (zeroMonomial n k)
      ((pt1 n x : LpReal n) : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) = (x : ℂ) ^ k := by
  induction k with
  | zero => simp [zeroMonomial]
  | succ k ih =>
    rw [zeroMonomial, Multiset.replicate_succ, fourierMonomial_cons]
    change (if (0 : Fin n → ℤ) = 0 then (x : ℂ) else 0) * _ = _
    rw [ite_eq_left rfl, ← zeroMonomial, ih, pow_succ']
private def ofUniPoly (n : ℕ) (P : Polynomial ℝ) : SobolevPoly n :=
  P.sum fun k c ↦ Finsupp.single (zeroMonomial n k) (c : ℂ)
private lemma ofUniPoly_monomial (n k : ℕ) (c : ℝ) :
    ofUniPoly n (Polynomial.monomial k c) = Finsupp.single (zeroMonomial n k) (c : ℂ) := by
  by_cases hc : c = 0 <;> simp [hc, ofUniPoly, Polynomial.sum_monomial_index]
private lemma ofUniPoly_add (n : ℕ) (P Q : Polynomial ℝ) :
    ofUniPoly n (P + Q) = ofUniPoly n P + ofUniPoly n Q :=
  Polynomial.sum_add_index P Q _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [Finsupp.single_add])
private lemma ofUniPoly_mul (n : ℕ) (P Q : Polynomial ℝ) :
    ofUniPoly n (P * Q) = polyMul (ofUniPoly n P) (ofUniPoly n Q) := by
  induction P using Polynomial.induction_on' with
  | add _ _ ih₁ ih₂ => rw [add_mul, ofUniPoly_add, ofUniPoly_add, add_polyMul, ih₁, ih₂]
  | monomial k a =>
    induction Q using Polynomial.induction_on' with
    | add _ _ ih₁ ih₂ => rw [mul_add, ofUniPoly_add, ofUniPoly_add, polyMul_add, ih₁, ih₂]
    | monomial j b =>
      rw [Polynomial.monomial_mul_monomial, ofUniPoly_monomial, ofUniPoly_monomial,
        ofUniPoly_monomial, polyMul_single, Complex.ofReal_mul]
      congr 1; simp [zeroMonomial, Multiset.replicate_add]
private lemma ofUniPoly_sum {ι : Type*} (n : ℕ) (s : Finset ι) (f : ι → Polynomial ℝ) :
    ofUniPoly n (∑ i ∈ s, f i) = ∑ i ∈ s, ofUniPoly n (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [ofUniPoly] | insert i s hi ih => simp [Finset.sum_insert hi, ofUniPoly_add, ih]
private lemma ofUniPoly_mem_hermitianSOS_of_isUniBoundedSOS {n k : ℕ} {s : Polynomial ℝ}
    (hs : Optimization.SumOfSquares.IsUniBoundedSOS k s) : ofUniPoly n s ∈ hermitianSOS n k 0 := by
  have hH (P : Polynomial ℝ) : IsHermitianPoly (ofUniPoly n P) := by
    induction P using Polynomial.induction_on' with
    | add _ _ ih₁ ih₂ => rw [ofUniPoly_add]; exact ih₁.add ih₂
    | monomial j a =>
      rw [ofUniPoly_monomial, isHermitianPoly_iff, polyStar_single,
        show (zeroMonomial n j).map (-·) = zeroMonomial n j by simp [zeroMonomial],
        Complex.conj_ofReal]
  have hsub (P : Polynomial ℝ) (hP : P.natDegree ≤ k) : inPolySubspace k 0 (ofUniPoly n P) := by
    rw [inPolySubspace_iff, ofUniPoly, Polynomial.sum]
    refine ⟨SobolevPoly.algebraicDegree_sum_le _ _ fun j hj ↦ ?_,
      SobolevPoly.harmonicDegree_sum_le _ _ fun j hj ↦ ?_⟩
    · rw [SobolevPoly.algebraicDegree_single _ (Complex.ofReal_ne_zero.2
          (Polynomial.mem_support_iff.1 hj)),
        show algebraicDegree (zeroMonomial n j) = j by simp [zeroMonomial, algebraicDegree_def]]
      exact (Polynomial.le_natDegree_of_mem_supp j hj).trans hP
    · rw [SobolevPoly.harmonicDegree_single _ (Complex.ofReal_ne_zero.2
          (Polynomial.mem_support_iff.1 hj))]
      exact harmonicDegree_le_iff.2 fun v hv _ ↦ by rw [Multiset.eq_of_mem_replicate hv]; simp
  rcases hs with ⟨m, f, hf, rfl⟩; rw [ofUniPoly_sum]
  refine sum_mem_hermitianSOS Finset.univ fun j _ ↦ ?_
  rw [sq, ofUniPoly_mul, show polyMul (ofUniPoly n (f j)) (ofUniPoly n (f j)) =
    polyMul (polyStar (ofUniPoly n (f j))) (ofUniPoly n (f j)) by
      rw [isHermitianPoly_iff.1 (hH (f j))]]
  exact polyMul_polyStar_self_mem_hermitianSOS (hsub (f j) (hf j))
private lemma ofUniPoly_mem_quadModule_of_nonneg {n m r : ℕ} {P : Polynomial ℝ}
    (hdeg : P.natDegree ≤ 2 * r) (hnn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ P.eval x) :
    ofUniPoly n P ∈ quadModule n m r 0 := by
  have hml := (Optimization.SumOfSquares.mem_intervalSOSCone_iff (by norm_num)).2 ⟨hdeg, hnn⟩
  cases r with
  | zero =>
    rw [mul_zero, Optimization.SumOfSquares.mem_intervalSOSCone_zero_iff] at hml
    exact mem_quadModule_zero_iff.2 (ofUniPoly_mem_hermitianSOS_of_isUniBoundedSOS hml)
  | succ r =>
    rw [Optimization.SumOfSquares.mem_intervalSOSCone_two_mul_succ_iff] at hml
    rcases hml with ⟨s₀, s₁, hs₀, hs₁, rfl⟩
    have htn : ofUniPoly n ((Polynomial.X - Polynomial.C (-1 : ℝ)) *
        (Polynomial.C (1 : ℝ) - Polynomial.X)) = truncNormPoly n m 0 := by
      have hpoly : (Polynomial.X - Polynomial.C (-1 : ℝ)) * (Polynomial.C (1 : ℝ) - Polynomial.X) =
          Polynomial.monomial 0 (1 : ℝ) - Polynomial.monomial 2 (1 : ℝ) := by
        rw [Polynomial.monomial_zero_left, ← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul,
          map_neg, map_one]; ring
      have hsub (A B : Polynomial ℝ) : ofUniPoly n (A - B) = ofUniPoly n A - ofUniPoly n B :=
        eq_sub_of_add_eq (by rw [← ofUniPoly_add, sub_add_cancel])
      have hbox : modeBoxInt n 0 = {(0 : Fin n → ℤ)} := by
        ext a; simp only [mem_modeBoxInt_iff, Finset.mem_singleton, Nat.le_zero, Int.natAbs_eq_zero]
        exact ⟨fun h ↦ funext h, fun h ↦ by simp [h]⟩
      rw [hpoly, hsub, ofUniPoly_monomial, ofUniPoly_monomial, Complex.ofReal_one,
        truncNormPoly_def, hbox, Finset.sum_singleton,
        show sobolevWeight n m (0 : Fin n → ℤ) = 1 by simp [sobolevWeight_def],
        Complex.ofReal_one, one_smul, polyOne_def]; simp [zeroMonomial, Multiset.replicate_succ]
    exact mem_quadModule_succ_iff.2 ⟨ofUniPoly n s₀,
      ofUniPoly_mem_hermitianSOS_of_isUniBoundedSOS hs₀, ofUniPoly n s₁,
      ofUniPoly_mem_hermitianSOS_of_isUniBoundedSOS hs₁, by
        rw [ofUniPoly_add, ofUniPoly_mul, htn, polyMul_comm]⟩
private lemma smul_mem_sobolevMomentConeReal {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {t : ℝ} (ht : 0 ≤ t) {v : Fin N → ℂ} (hv : v ∈ sobolevMomentConeReal n m N A) :
    t • v ∈ sobolevMomentConeReal n m N A := by
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff] at hv ⊢
  rcases hv with ⟨ν, _, hsupp, hν⟩
  refine ⟨ENNReal.ofReal t • ν, isFiniteMeasure_ofReal_smul t ν, by simp [hsupp], fun i ↦ ?_⟩
  rw [Pi.smul_apply, hν i, fourierMomentReal_def, fourierMomentReal_def]
  simp only [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal ht]
private lemma convex_sobolevMomentSlice {n m N : ℕ} {A : Fin N → Multiset (Fin n → ℤ)}
    {i₀ : Fin N} : Convex ℝ (sobolevMomentSlice n m N A i₀) := by
  intro v₁ hv₁ v₂ hv₂ a b ha hb hab
  rcases mem_sobolevMomentSlice_iff.1 hv₁ with ⟨hv₁C, hv₁1⟩
  rcases mem_sobolevMomentSlice_iff.1 hv₂ with ⟨hv₂C, hv₂1⟩
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff] at hv₁C hv₂C
  rcases hv₁C with ⟨ν₁, _, hsupp₁, hν₁⟩; rcases hv₂C with ⟨ν₂, _, hsupp₂, hν₂⟩
  have := isFiniteMeasure_ofReal_smul a ν₁; have := isFiniteMeasure_ofReal_smul b ν₂
  let μ : Measure (LpReal n) := ENNReal.ofReal a • ν₁ + ENNReal.ofReal b • ν₂
  have hint (ν : Measure (LpReal n)) [IsFiniteMeasure ν] (k : Multiset (Fin n → ℤ)) :
      Integrable (fun c : LpReal n ↦ fourierMonomial k (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2))
        (ν.restrict (fourierEllipsoidReal n m)) := by
    refine Integrable.of_bound
      ((continuous_fourierMonomial n k).comp continuous_subtype_val).aestronglyMeasurable 1 ?_
    filter_upwards [ae_restrict_mem (measurableSet_fourierEllipsoidReal n m)] with c hc
    induction k using Multiset.induction_on with
    | empty => simp
    | cons w k ih =>
      rw [fourierMonomial_cons, norm_mul]
      exact (mul_le_mul ((fourierEllipsoid_subset_hilbertBox (mem_fourierEllipsoidReal_iff.1 hc)
        w).trans (Real.rpow_le_one_of_one_le_of_nonpos (one_le_sobolevWeight n m w) (by norm_num)))
        ih (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)
  refine mem_sobolevMomentSlice_iff.2 ⟨?_, by simp only [Pi.add_apply, Pi.smul_apply, hv₁1, hv₂1,
    Complex.real_smul, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]⟩
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
  refine ⟨μ, inferInstance, by simp [μ, hsupp₁, hsupp₂], fun i ↦ ?_⟩
  rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, hν₁ i, hν₂ i, fourierMomentReal_def,
    fourierMomentReal_def, fourierMomentReal_def,
    show μ.restrict (fourierEllipsoidReal n m) = _ + _ from Measure.restrict_add _ _ _,
    integral_add_measure (hint _ (A i)) (hint _ (A i))]
  simp only [Measure.restrict_smul, integral_smul_measure, ENNReal.toReal_ofReal ha,
    ENNReal.toReal_ofReal hb]

/-- **Exactness for `ρ_A = 0` on normalized slices**: when `indexHarmDegree A = 0` and
`indexAlgDegree A ≤ 2 * r`, the degree-`r` outer relaxation slice equals the exact Sobolev moment
slice (via Markov–Lukács on `[-1, 1]`). -/
theorem outerMomentSlice_eq_sobolevMomentSlice_of_harmonicDegree_zero {n m N r : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N} (hi₀ : A i₀ = 0)
    (hρ : indexHarmDegree A = 0) (hr : indexAlgDegree A ≤ 2 * r) :
    outerMomentSlice n m N r 0 A i₀ = sobolevMomentSlice n m N A i₀ := by
  refine Set.Subset.antisymm ?_ (sobolevMomentSlice_subset_outerMomentSlice n m N r 0 A i₀)
  intro v hv; by_contra hv_not
  obtain ⟨f, u, hf_lt, hu_lt⟩ := geometric_hahn_banach_closed_point
    convex_sobolevMomentSlice (isCompact_sobolevMomentSlice hi₀).isClosed hv_not
  let g : (Fin N → ℂ) → ℝ := fun w ↦ u * (w i₀).re - f w
  let c : Fin N → ℝ := fun i ↦ g (Pi.single i (1 : ℂ))
  have hg_neg : g v < 0 := by
    dsimp only [g]; rw [(mem_outerMomentSlice_iff.1 hv).2, Complex.one_re, mul_one]; linarith
  have hg_eq (w : Fin N → ℂ) (hw : ∀ i, (w i).im = 0) : g w = ∑ i : Fin N, c i * (w i).re := by
    have hwd : w = ∑ i : Fin N, (w i).re • Pi.single i (1 : ℂ) := by
      ext j; simp only [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, Complex.real_smul,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ j]; simp [Complex.ext_iff, hw j]
    have hfl : f w = ∑ i : Fin N, (w i).re * f (Pi.single i (1 : ℂ)) := by
      conv_lhs => rw [hwd]
      rw [map_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
    have hr0 : (w i₀).re = ∑ i : Fin N, (w i).re * ((Pi.single i (1 : ℂ) : Fin N → ℂ) i₀).re := by
      rw [Finset.sum_eq_single i₀ (fun _ _ hi ↦ by simp [hi.symm])
        (fun h ↦ absurd (Finset.mem_univ i₀) h)]; simp
    dsimp only [g, c]; rw [hfl, hr0, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  let P : Polynomial ℝ := ∑ i : Fin N, Polynomial.monomial (algebraicDegree (A i)) (c i)
  have hA_eq (i : Fin N) : A i = zeroMonomial n (algebraicDegree (A i)) :=
    eq_zeroMonomial_of_harmonicDegree_zero
      (Nat.eq_zero_of_le_zero ((harmonicDegree_le_indexHarmDegree A i).trans hρ.le))
  have hP_deg : P.natDegree ≤ 2 * r := (Polynomial.natDegree_sum_le Finset.univ _).trans
    (Finset.sup_le fun i _ ↦ (Polynomial.natDegree_monomial_le _).trans
      ((algebraicDegree_le_indexAlgDegree A i).trans hr))
  have hP_nn : ∀ x ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ P.eval x := fun x hx ↦ by
    let ν : Measure (LpReal n) := Measure.dirac (pt1 n x)
    have hsupp : ν (fourierEllipsoidReal n m)ᶜ = 0 := by
      rw [Measure.dirac_apply' _ (measurableSet_fourierEllipsoidReal n m).compl]
      simp [Set.indicator_of_notMem, pt1_mem_fourierEllipsoidReal hx]
    let w : Fin N → ℂ := fun i ↦ ((x : ℂ) ^ algebraicDegree (A i))
    have hw_mem : w ∈ sobolevMomentSlice n m N A i₀ := mem_sobolevMomentSlice_iff.2 ⟨by
      rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
      refine ⟨ν, inferInstance, hsupp, fun i ↦ ?_⟩
      rw [fourierMomentReal_def, Measure.restrict_eq_self_of_ae_mem (ae_iff.2 hsupp),
        integral_dirac, hA_eq i, fourierMonomial_zeroMonomial_pt1],
      by dsimp only [w]; rw [hi₀]; simp [algebraicDegree_def]⟩
    rw [show P.eval x = g w by
      rw [hg_eq w (fun i ↦ by dsimp only [w]; rw [← Complex.ofReal_pow, Complex.ofReal_im])]
      change Polynomial.evalRingHom x P = _; rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (Polynomial.monomial (algebraicDegree (A i)) (c i)).eval x = _
      rw [Polynomial.eval_monomial]; dsimp only [w]; rw [← Complex.ofReal_pow, Complex.ofReal_re]]
    dsimp only [g]; rw [(mem_sobolevMomentSlice_iff.1 hw_mem).2, Complex.one_re, mul_one]
    linarith [hf_lt w hw_mem]
  rcases mem_outerMomentCone_iff.1 (mem_outerMomentSlice_iff.1 hv).1 with ⟨y, hyH, hyQ, hvy⟩
  have hnonneg := hyQ _ (ofUniPoly_mem_quadModule_of_nonneg hP_deg hP_nn)
  have hv_im (i : Fin N) : (v i).im = 0 := by
    rw [isHermitianSeq_def] at hyH; rw [hvy i, hA_eq i]
    have hsym := hyH (zeroMonomial n (algebraicDegree (A i)))
    rw [show (zeroMonomial n (algebraicDegree (A i))).map (-·) =
      zeroMonomial n (algebraicDegree (A i)) by simp [zeroMonomial]] at hsym
    exact Complex.conj_eq_iff_im.1 hsym.symm
  have hriesz_eq : (rieszEval y (ofUniPoly n P)).re = g v := by
    rw [hg_eq v hv_im]; dsimp only [P]; rw [ofUniPoly_sum, rieszEval_sum, Complex.re_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [ofUniPoly_monomial, rieszEval_single, ← hA_eq i, ← hvy i, Complex.re_ofReal_mul]
  linarith

/-- Hausdorff distance vanishes on normalized slices when `indexHarmDegree A = 0` and
`indexAlgDegree A ≤ 2 * r`. -/
theorem hausdorffDist_outerMomentSlice_eq_zero_of_harmonicDegree_zero {n m N r : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)} {i₀ : Fin N} (hi₀ : A i₀ = 0)
    (hρ : indexHarmDegree A = 0) (hr : indexAlgDegree A ≤ 2 * r) :
    Metric.hausdorffDist (sobolevMomentSlice n m N A i₀) (outerMomentSlice n m N r 0 A i₀) = 0 := by
  rw [outerMomentSlice_eq_sobolevMomentSlice_of_harmonicDegree_zero hi₀ hρ hr,
    Metric.hausdorffDist_self_zero]

/-- **Exactness for `ρ_A = 0` on full moment cones**: when `0 ∈ Set.range A`,
`indexHarmDegree A = 0`, and `indexAlgDegree A ≤ 2 * r`, the degree-`r` outer moment cone equals
the exact Sobolev moment cone. -/
theorem outerMomentCone_eq_sobolevMomentConeReal_of_harmonicDegree_zero {n m N r : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)} (h0 : 0 ∈ Set.range A) (hρ : indexHarmDegree A = 0)
    (hr : indexAlgDegree A ≤ 2 * r) :
    outerMomentCone n m N r 0 A = sobolevMomentConeReal n m N A := by
  refine Set.Subset.antisymm ?_ (sobolevMomentConeReal_subset_outerMomentCone n m N r 0 A)
  rcases h0 with ⟨i₀, hi₀⟩; intro v hv; rcases mem_outerMomentCone_iff.1 hv with ⟨y, hyH, hyQ, hvy⟩
  rcases eq_or_lt_of_le (rieszEval_zero_re_nonneg_of_quadModule hyQ) with hy0_zero | hy0_pos
  · have hv0 : v = 0 := by
      ext i; rw [Pi.zero_apply, hvy i]
      have hbd := norm_rieszEval_le_of_quadModule hyH hyQ
        ((algebraicDegree_le_indexAlgDegree A i).trans hr)
        ((harmonicDegree_le_indexHarmDegree A i).trans hρ.le)
      rw [← hy0_zero] at hbd; exact norm_le_zero_iff.1 hbd
    rw [hv0, sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff]
    exact ⟨0, inferInstance, by simp, fun i ↦ by simp [fourierMomentReal_def]⟩
  · let t : ℝ := (y 0).re
    have hv'_mem : t⁻¹ • v ∈ outerMomentSlice n m N r 0 A i₀ :=
      mem_outerMomentSlice_iff.2 ⟨mem_outerMomentCone_iff.2 ⟨fun a ↦ ((t⁻¹ : ℝ) : ℂ) * y a,
        isHermitianSeq_smul t⁻¹ hyH, fun p hp ↦ by
          rw [rieszEval_smul_seq, Complex.re_ofReal_mul]; exact mul_nonneg (inv_nonneg.2 hy0_pos.le)
            (hyQ p hp), fun i ↦ by simp [hvy i, Complex.real_smul]⟩, by
        simp only [Pi.smul_apply, hvy i₀, hi₀, Complex.real_smul]
        rw [show y 0 = (t : ℂ) from Complex.ext rfl (isHermitianSeq_im_zero hyH),
          ← Complex.ofReal_mul, inv_mul_cancel₀ hy0_pos.ne', Complex.ofReal_one]⟩
    rw [outerMomentSlice_eq_sobolevMomentSlice_of_harmonicDegree_zero hi₀ hρ hr] at hv'_mem
    rw [show v = t • (t⁻¹ • v) by rw [smul_smul, mul_inv_cancel₀ hy0_pos.ne', one_smul]]
    exact smul_mem_sobolevMomentConeReal hy0_pos.le (mem_sobolevMomentSlice_iff.1 hv'_mem).1

/-- Extended Hausdorff distance vanishes on full moment cones when `0 ∈ Set.range A`,
`indexHarmDegree A = 0`, and `indexAlgDegree A ≤ 2 * r`. -/
theorem hausdorffEDist_outerMomentCone_eq_zero_of_harmonicDegree_zero {n m N r : ℕ}
    {A : Fin N → Multiset (Fin n → ℤ)} (h0 : 0 ∈ Set.range A) (hρ : indexHarmDegree A = 0)
    (hr : indexAlgDegree A ≤ 2 * r) :
    Metric.hausdorffEDist (sobolevMomentConeReal n m N A) (outerMomentCone n m N r 0 A) = 0 := by
  rw [outerMomentCone_eq_sobolevMomentConeReal_of_harmonicDegree_zero h0 hρ hr,
    Metric.hausdorffEDist_self]
end UnivariateExactness

/-! ### 3. Unnormalized-Cone Counterexample (Proposition 7 Erratum Witness via Motzkin) -/
section MotzkinCounterexample

private def modeZero : Fin 1 → ℤ := fun _ ↦ 0
private def modePos : Fin 1 → ℤ := fun _ ↦ 1
private def modeNeg : Fin 1 → ℤ := fun _ ↦ -1
private lemma neg_modeZero : -modeZero = modeZero := funext fun _ ↦ by simp [modeZero]
private lemma neg_modePos : -modePos = modeNeg := funext fun _ ↦ by simp [modePos, modeNeg]
private lemma neg_modeNeg : -modeNeg = modePos := funext fun _ ↦ by simp [modePos, modeNeg]
private lemma modeBoxInt_one_one : modeBoxInt 1 1 = {modeZero, modePos, modeNeg} := by
  ext a; simp only [mem_modeBoxInt_iff, Finset.mem_insert, Finset.mem_singleton, Fin.forall_fin_one]
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl | rfl) <;> simp [modeZero, modePos, modeNeg]⟩
  rcases (by omega : a 0 = 0 ∨ a 0 = 1 ∨ a 0 = -1) with h0 | h1 | hm1
  · exact Or.inl (funext fun i ↦ by fin_cases i; exact h0)
  · exact Or.inr (Or.inl (funext fun i ↦ by fin_cases i; exact h1))
  · exact Or.inr (Or.inr (funext fun i ↦ by fin_cases i; exact hm1))
private def polyPow {n : ℕ} (p : SobolevPoly n) : ℕ → SobolevPoly n
  | 0 => polyOne n | k + 1 => polyMul p (polyPow p k)
private lemma isHermitianPoly_polyPow {n : ℕ} {p : SobolevPoly n} (hp : IsHermitianPoly p)
    (k : ℕ) : IsHermitianPoly (polyPow p k) := by
  induction k with | zero => exact isHermitianPoly_polyOne | succ _ ih => exact hp.polyMul ih
private lemma algebraicDegree_polyPow_le {n : ℕ} (p : SobolevPoly n) (k : ℕ) :
    (polyPow p k).algebraicDegree ≤ k * p.algebraicDegree := by
  induction k with
  | zero => simp [polyPow]
  | succ _ ih => rw [polyPow, Nat.succ_mul]; exact (algebraicDegree_polyMul_le _ _).trans (by omega)
private lemma harmonicDegree_polyPow_le {n : ℕ} (p : SobolevPoly n) (k : ℕ) :
    (polyPow p k).harmonicDegree ≤ p.harmonicDegree := by
  induction k with
  | zero => simp [polyPow]
  | succ _ ih => exact (harmonicDegree_polyMul_le _ _).trans (max_le le_rfl ih)
private lemma evalRealPoly_polyPow {n : ℕ} {p : SobolevPoly n} (hp : IsHermitianPoly p)
    (k : ℕ) (c : LpReal n) : evalRealPoly (polyPow p k) c = (evalRealPoly p c) ^ k := by
  induction k with
  | zero => simp [polyPow]
  | succ k ih =>
    rw [polyPow, evalRealPoly_polyMul_of_isHermitianPoly hp (isHermitianPoly_polyPow hp k), ih,
      pow_succ']
private def coordX : SobolevPoly 1 := Finsupp.single {modeZero} 1
private def coordY : SobolevPoly 1 :=
  (1 / 2 : ℂ) • (Finsupp.single {modePos} 1 + Finsupp.single {modeNeg} 1)
private def coordZ : SobolevPoly 1 :=
  (-(Complex.I / 2)) • (Finsupp.single {modePos} 1 - Finsupp.single {modeNeg} 1)
private lemma isHermitianPoly_coordX : IsHermitianPoly coordX := by
  rw [isHermitianPoly_iff, coordX, polyStar_single, map_one, Multiset.map_singleton, neg_modeZero]
private lemma isHermitianPoly_coordY : IsHermitianPoly coordY := by
  rw [isHermitianPoly_iff, coordY, polyStar_smul, polyStar_add, polyStar_single, polyStar_single,
    map_one, Multiset.map_singleton, Multiset.map_singleton, neg_modePos, neg_modeNeg, add_comm,
    show starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 by rw [map_div₀, map_one, map_ofNat]]
private lemma isHermitianPoly_coordZ : IsHermitianPoly coordZ := by
  rw [isHermitianPoly_iff, coordZ, polyStar_smul, polyStar_sub, polyStar_single, polyStar_single,
    map_one, Multiset.map_singleton, Multiset.map_singleton, neg_modePos, neg_modeNeg]
  ext a; simp only [Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul, map_neg, map_div₀,
    Complex.conj_I, map_ofNat]; ring

/-- Number of monomials in `monomialIndexFinset 1 6 1` (`n = 1`, `d ≤ 6`, `ρ ≤ 1`). -/
abbrev motzkinCard : ℕ := (monomialIndexFinset 1 6 1).card

/-- Bijective enumeration of `monomialIndexFinset 1 6 1` for the Proposition 7 counterexample. -/
def motzkinIndex : Fin motzkinCard → Multiset (Fin 1 → ℤ) :=
  fun i ↦ ((monomialIndexFinset 1 6 1).equivFin.symm i).1
theorem motzkinIndex_def :
    motzkinIndex = fun i ↦ ((monomialIndexFinset 1 6 1).equivFin.symm i).1 := by rfl

/-- The index in `Fin motzkinCard` corresponding to the constant monomial `0`. -/
def motzkinZeroIdx : Fin motzkinCard :=
  (monomialIndexFinset 1 6 1).equivFin ⟨0, mem_monomialIndexFinset_iff.2 ⟨by simp, by simp⟩⟩
theorem motzkinZeroIdx_def : motzkinZeroIdx = (monomialIndexFinset 1 6 1).equivFin
    ⟨0, mem_monomialIndexFinset_iff.2 ⟨by simp, by simp⟩⟩ := by rfl
theorem motzkinIndex_injective : Function.Injective motzkinIndex := fun _ _ h ↦
  (monomialIndexFinset 1 6 1).equivFin.symm.injective (Subtype.ext h)
theorem motzkinIndex_motzkinZeroIdx : motzkinIndex motzkinZeroIdx = 0 := by
  simp [motzkinIndex, motzkinZeroIdx]
theorem motzkinIndex_mem (i : Fin motzkinCard) : motzkinIndex i ∈ monomialIndexFinset 1 6 1 :=
  ((monomialIndexFinset 1 6 1).equivFin.symm i).2
theorem indexAlgDegree_motzkinIndex : indexAlgDegree motzkinIndex = 6 := by
  refine le_antisymm (indexAlgDegree_def _ ▸ Finset.sup_le fun i _ ↦
      (mem_monomialIndexFinset_iff.1 (motzkinIndex_mem i)).1) ?_
  have ha6 : Multiset.replicate 6 modeZero ∈ monomialIndexFinset 1 6 1 :=
    mem_monomialIndexFinset_iff.2 ⟨by simp [algebraicDegree_def],
      harmonicDegree_le_iff.2 fun v hv _ ↦ by rw [Multiset.eq_of_mem_replicate hv]; simp [modeZero]⟩
  let i6 := (monomialIndexFinset 1 6 1).equivFin ⟨_, ha6⟩
  calc 6 = algebraicDegree (motzkinIndex i6) := by simp [motzkinIndex, i6, algebraicDegree_def]
    _ ≤ indexAlgDegree motzkinIndex := algebraicDegree_le_indexAlgDegree motzkinIndex i6
theorem indexHarmDegree_motzkinIndex : indexHarmDegree motzkinIndex = 1 := by
  refine le_antisymm (indexHarmDegree_def _ ▸ Finset.sup_le fun i _ ↦
      (mem_monomialIndexFinset_iff.1 (motzkinIndex_mem i)).2) ?_
  have ha1 : ({modePos} : Multiset _) ∈ monomialIndexFinset 1 6 1 := mem_monomialIndexFinset_iff.2
    ⟨by simp [algebraicDegree_def], harmonicDegree_le_iff.2 fun v hv _ ↦ by
      rw [Multiset.mem_singleton.1 hv]; simp [modePos]⟩
  let i1 := (monomialIndexFinset 1 6 1).equivFin ⟨_, ha1⟩
  have hi1 : motzkinIndex i1 = {modePos} := by simp [motzkinIndex, i1]
  calc 1 = (modePos 0).natAbs := by simp [modePos]
    _ ≤ harmonicDegree (motzkinIndex i1) :=
        hi1 ▸ natAbs_le_harmonicDegree (Multiset.mem_singleton_self modePos) 0
    _ ≤ indexHarmDegree motzkinIndex := harmonicDegree_le_indexHarmDegree motzkinIndex i1

/-- The ternary Motzkin polynomial `M(x, y, z) = z^6 + x^4 y^2 + x^2 y^4 - 3 x^2 y^2 z^2` in the
real Fourier coordinates `(x, y, z) = (c_0, Re c_1, Im c_1)` as an element of `SobolevPoly 1`. -/
def motzkinPoly : SobolevPoly 1 :=
  polyPow coordZ 6 + polyMul (polyPow coordX 4) (polyPow coordY 2) +
    polyMul (polyPow coordX 2) (polyPow coordY 4) -
    (3 : ℂ) • polyMul (polyPow coordX 2) (polyMul (polyPow coordY 2) (polyPow coordZ 2))
theorem isHermitianPoly_motzkinPoly : IsHermitianPoly motzkinPoly := by
  have hx := isHermitianPoly_polyPow isHermitianPoly_coordX
  have hy := isHermitianPoly_polyPow isHermitianPoly_coordY
  have hz := isHermitianPoly_polyPow isHermitianPoly_coordZ
  exact ((((hz 6).add ((hx 4).polyMul (hy 2))).add ((hx 2).polyMul (hy 4))).sub
    (by simpa using (((hx 2).polyMul ((hy 2).polyMul (hz 2))).smul_real 3)))
theorem algebraicDegree_motzkinPoly_le : motzkinPoly.algebraicDegree ≤ 6 := by
  have hs (m : Fin 1 → ℤ) : SobolevPoly.algebraicDegree (Finsupp.single ({m} : Multiset _) 1) ≤ 1 :=
    by rw [SobolevPoly.algebraicDegree_single _ one_ne_zero]; simp [algebraicDegree_def]
  have hp {p : SobolevPoly 1} (hp1 : p.algebraicDegree ≤ 1) (k) :
      (polyPow p k).algebraicDegree ≤ k := (algebraicDegree_polyPow_le p k).trans (by nlinarith)
  have hx : coordX.algebraicDegree ≤ 1 := hs modeZero
  have hy : coordY.algebraicDegree ≤ 1 := (SobolevPoly.algebraicDegree_smul_le _ _).trans
    ((SobolevPoly.algebraicDegree_add_le _ _).trans (max_le (hs modePos) (hs modeNeg)))
  have hz : coordZ.algebraicDegree ≤ 1 := (SobolevPoly.algebraicDegree_smul_le _ _).trans
    ((SobolevPoly.algebraicDegree_sub_le _ _).trans (max_le (hs modePos) (hs modeNeg)))
  have hm {p q : SobolevPoly 1} {a b} (ha : p.algebraicDegree ≤ a) (hb : q.algebraicDegree ≤ b) :
      (polyMul p q).algebraicDegree ≤ a + b := (algebraicDegree_polyMul_le p q).trans (by omega)
  exact (SobolevPoly.algebraicDegree_sub_le _ _).trans (max_le
    ((SobolevPoly.algebraicDegree_add_le _ _).trans (max_le
      ((SobolevPoly.algebraicDegree_add_le _ _).trans (max_le (hp hz 6) (hm (hp hx 4) (hp hy 2))))
      (hm (hp hx 2) (hp hy 4))))
    ((SobolevPoly.algebraicDegree_smul_le _ _).trans (hm (hp hx 2) (hm (hp hy 2) (hp hz 2)))))
theorem harmonicDegree_motzkinPoly_le : motzkinPoly.harmonicDegree ≤ 1 := by
  have h1 (m : Fin 1 → ℤ) (hm : (m 0).natAbs ≤ 1) :
      SobolevPoly.harmonicDegree (Finsupp.single ({m} : Multiset (Fin 1 → ℤ)) (1 : ℂ)) ≤ 1 := by
    rw [SobolevPoly.harmonicDegree_single _ one_ne_zero, harmonicDegree_singleton]
    exact Finset.sup_le fun i _ ↦ by fin_cases i; exact hm
  have hx : coordX.harmonicDegree ≤ 1 := h1 modeZero (by simp [modeZero])
  have hy : coordY.harmonicDegree ≤ 1 := (SobolevPoly.harmonicDegree_smul_le _ _).trans
    ((SobolevPoly.harmonicDegree_add_le _ _).trans
      (max_le (h1 modePos (by simp [modePos])) (h1 modeNeg (by simp [modeNeg]))))
  have hz : coordZ.harmonicDegree ≤ 1 := (SobolevPoly.harmonicDegree_smul_le _ _).trans
    ((SobolevPoly.harmonicDegree_sub_le _ _).trans
      (max_le (h1 modePos (by simp [modePos])) (h1 modeNeg (by simp [modeNeg]))))
  have hm {p q : SobolevPoly 1} (hp : p.harmonicDegree ≤ 1) (hq : q.harmonicDegree ≤ 1) :
      (polyMul p q).harmonicDegree ≤ 1 := (harmonicDegree_polyMul_le p q).trans (max_le hp hq)
  have hp {p : SobolevPoly 1} (h : p.harmonicDegree ≤ 1) (k) :
      (polyPow p k).harmonicDegree ≤ 1 := (harmonicDegree_polyPow_le p k).trans h
  exact (SobolevPoly.harmonicDegree_sub_le _ _).trans (max_le
    ((SobolevPoly.harmonicDegree_add_le _ _).trans (max_le
      ((SobolevPoly.harmonicDegree_add_le _ _).trans (max_le (hp hz 6) (hm (hp hx 4) (hp hy 2))))
      (hm (hp hx 2) (hp hy 4))))
    ((SobolevPoly.harmonicDegree_smul_le _ _).trans (hm (hp hx 2) (hm (hp hy 2) (hp hz 2)))))

/-- Explicit evaluation formula for `motzkinPoly` in `(c_0, Re c_1, Im c_1)`. -/
theorem evalRealPoly_motzkinPoly (c : LpReal 1) :
    let x := ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 0)).re
    let y := ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 1)).re
    let z := ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 1)).im
    evalRealPoly motzkinPoly c =
      z ^ 6 + x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 * z ^ 2 := by
  have hxH := isHermitianPoly_coordX; have hyH := isHermitianPoly_coordY
  have hzH := isHermitianPoly_coordZ
  have hcx : evalRealPoly coordX c = ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 0)).re := by
    simp [coordX, evalRealPoly_def]; rfl
  have hcy : evalRealPoly coordY c = ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 1)).re := by
    rw [coordY, evalRealPoly_def, evalFourierPoly_smul, evalFourierPoly_add,
      evalFourierPoly_single, evalFourierPoly_single, one_mul, one_mul, fourierMonomial_singleton,
      fourierMonomial_singleton, ← neg_modePos, c.coeff_neg_eq_star, Complex.star_def,
      show modePos = fun _ ↦ 1 from rfl]; simp [Complex.mul_re]; ring
  have hcz : evalRealPoly coordZ c = ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 1)).im := by
    rw [coordZ, evalRealPoly_def, evalFourierPoly_smul, evalFourierPoly_sub,
      evalFourierPoly_single, evalFourierPoly_single, one_mul, one_mul, fourierMonomial_singleton,
      fourierMonomial_singleton, ← neg_modePos, c.coeff_neg_eq_star, Complex.star_def,
      show modePos = fun _ ↦ 1 from rfl]; simp [Complex.mul_re]; ring
  have hM {p q : SobolevPoly 1} (hp : IsHermitianPoly p) (hq : IsHermitianPoly q) :=
    evalRealPoly_polyMul_of_isHermitianPoly hp hq c
  have hP {p : SobolevPoly 1} (hp : IsHermitianPoly p) (k) := evalRealPoly_polyPow hp k c
  have hH {p : SobolevPoly 1} (hp : IsHermitianPoly p) (k) := isHermitianPoly_polyPow hp k
  let t := polyMul (polyPow coordX 2) (polyMul (polyPow coordY 2) (polyPow coordZ 2))
  dsimp only; unfold motzkinPoly
  rw [evalRealPoly_sub, evalRealPoly_add, evalRealPoly_add,
    show evalRealPoly ((3 : ℂ) • t) c = 3 * evalRealPoly t c by
      simpa using evalRealPoly_smul_real 3 t c,
    hM (hH hxH 4) (hH hyH 2), hM (hH hxH 2) (hH hyH 4),
    hM (hH hxH 2) ((hH hyH 2).polyMul (hH hzH 2)), hM (hH hyH 2) (hH hzH 2),
    hP hxH, hP hxH, hP hyH, hP hyH, hP hzH, hP hzH, hcx, hcy, hcz]; ring
theorem evalRealPoly_motzkinPoly_nonneg (c : LpReal 1) : 0 ≤ evalRealPoly motzkinPoly c := by
  rw [evalRealPoly_motzkinPoly c]
  set x := ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 0)).re
  set y := ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 1)).re
  set z := ((c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2) (fun _ ↦ 1)).im; set s := |x * y|
  rw [show z ^ 6 + x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 * z ^ 2 =
      x ^ 2 * y ^ 2 * (|x| - |y|) ^ 2 + (2 * s + z ^ 2) * (s - z ^ 2) ^ 2 by
    nlinarith [abs_mul x y, show s ^ 2 = x ^ 2 * y ^ 2 by rw [sq_abs]; ring, sq_abs x, sq_abs y]]
  exact add_nonneg (by positivity) (mul_nonneg (by linarith [abs_nonneg (x * y), sq_nonneg z])
    (sq_nonneg _))

/-! #### Trivariate Polynomial Correspondence (`modeBoxInt 1 1 → MvPolynomial (Fin 3) ℂ`) -/
private abbrev Mv3 (R : Type*) [CommSemiring R] := MvPolynomial (Fin 3) R
private lemma mvCoeff_add {R : Type*} [CommSemiring R] (p q : Mv3 R) (α : Fin 3 →₀ ℕ) :
    (p + q).coeff α = p.coeff α + q.coeff α := by simp [AddMonoidAlgebra.coeff_add]
private lemma cont_finset_sum {X ι : Type*} [TopologicalSpace X] (s : Finset ι) {f : ι → X → ℝ}
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun x ↦ ∑ i ∈ s, f i x) := by
  classical induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
private lemma totalDegree_C_mul_le {σ R : Type*} [CommSemiring R] (c : R) (p : MvPolynomial σ R) :
    (MvPolynomial.C c * p).totalDegree ≤ p.totalDegree :=
  (MvPolynomial.totalDegree_mul _ _).trans (by simp [MvPolynomial.totalDegree_C])
private lemma totalDegree_finsetSum_le {σ R ι : Type*} [CommSemiring R] (s : Finset ι)
    (f : ι → MvPolynomial σ R) : (∑ i ∈ s, f i).totalDegree ≤ s.sup fun i ↦ (f i).totalDegree := by
  classical induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sup_insert]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le_max le_rfl ih)
private def modeToMvC (a : Fin 1 → ℤ) : Mv3 ℂ :=
  if a 0 = 0 then MvPolynomial.X 0
  else if a 0 = 1 then MvPolynomial.X 1 + MvPolynomial.C Complex.I * MvPolynomial.X 2
  else if a 0 = -1 then MvPolynomial.X 1 - MvPolynomial.C Complex.I * MvPolynomial.X 2 else 0
private def monomialToMvC (α : Multiset (Fin 1 → ℤ)) : Mv3 ℂ := (α.map modeToMvC).prod
private lemma totalDegree_monomialToMvC_le (α : Multiset (Fin 1 → ℤ)) :
    (monomialToMvC α).totalDegree ≤ algebraicDegree α := by
  have hmode (a : Fin 1 → ℤ) : (modeToMvC a).totalDegree ≤ 1 := by
    dsimp only [modeToMvC]; split_ifs
    · exact (MvPolynomial.totalDegree_X 0).le
    · exact (MvPolynomial.totalDegree_add _ _).trans (max_le (MvPolynomial.totalDegree_X 1).le
        ((totalDegree_C_mul_le _ _).trans (MvPolynomial.totalDegree_X 2).le))
    · exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (MvPolynomial.totalDegree_X 1).le
        ((totalDegree_C_mul_le _ _).trans (MvPolynomial.totalDegree_X 2).le))
    · simp
  induction α using Multiset.induction_on with
  | empty => simp [monomialToMvC, algebraicDegree_def]
  | cons a α ih =>
    rw [monomialToMvC, Multiset.map_cons, Multiset.prod_cons, ← monomialToMvC]
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [algebraicDegree_def, Multiset.card_cons]; have := hmode a; rw [algebraicDegree_def] at ih
    omega
private lemma monomialToMvC_map_neg {α : Multiset (Fin 1 → ℤ)} (hα : harmonicDegree α ≤ 1) :
    monomialToMvC (α.map (-·)) = MvPolynomial.map (starRingEnd ℂ) (monomialToMvC α) := by
  induction α using Multiset.induction_on with
  | empty => simp [monomialToMvC]
  | cons a α ih =>
    have ha : a ∈ modeBoxInt 1 1 := mem_modeBoxInt_iff.2 fun i ↦
      (natAbs_le_harmonicDegree (Multiset.mem_cons_self a α) i).trans hα
    have hα' : harmonicDegree α ≤ 1 := harmonicDegree_le_iff.2 fun v hv ↦
      harmonicDegree_le_iff.1 hα v (Multiset.mem_cons_of_mem hv)
    simp only [monomialToMvC, Multiset.map_cons, Multiset.prod_cons, map_mul]
    rw [modeBoxInt_one_one, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha
    have hneg : modeToMvC (-a) = MvPolynomial.map (starRingEnd ℂ) (modeToMvC a) := by
      rcases ha with rfl | rfl | rfl <;>
        simp [modeToMvC, modeZero, modePos, modeNeg, sub_eq_add_neg]
    rw [hneg]; exact congrArg _ (ih hα')
private def toMvPolyC (p : SobolevPoly 1) : Mv3 ℂ :=
  p.sum fun α z ↦ MvPolynomial.C z * monomialToMvC α
private lemma toMvPolyC_single (α : Multiset (Fin 1 → ℤ)) (z : ℂ) :
    toMvPolyC (Finsupp.single α z) = MvPolynomial.C z * monomialToMvC α := by
  simp [toMvPolyC, Finsupp.sum_single_index]
private lemma toMvPolyC_add (p q : SobolevPoly 1) : toMvPolyC (p + q) = toMvPolyC p + toMvPolyC q :=
  Finsupp.sum_add_index' (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add, add_mul])
private lemma toMvPolyC_sub (p q : SobolevPoly 1) : toMvPolyC (p - q) = toMvPolyC p - toMvPolyC q :=
  eq_sub_of_add_eq (by rw [← toMvPolyC_add, sub_add_cancel])
private lemma toMvPolyC_smul (z : ℂ) (p : SobolevPoly 1) :
    toMvPolyC (z • p) = MvPolynomial.C z * toMvPolyC p := by
  induction p using Finsupp.induction_linear with
  | zero => simp [toMvPolyC]
  | add _ _ ih₁ ih₂ => rw [smul_add, toMvPolyC_add, toMvPolyC_add, ih₁, ih₂, mul_add]
  | single α w =>
    rw [Finsupp.smul_single, smul_eq_mul, toMvPolyC_single, toMvPolyC_single, map_mul, mul_assoc]
private lemma toMvPolyC_sum {ι : Type*} (s : Finset ι) (f : ι → SobolevPoly 1) :
    toMvPolyC (∑ i ∈ s, f i) = ∑ i ∈ s, toMvPolyC (f i) := by
  classical induction s using Finset.induction_on with
  | empty => simp [toMvPolyC] | insert i s hi ih => simp [Finset.sum_insert hi, toMvPolyC_add, ih]
private lemma toMvPolyC_polyMul (p q : SobolevPoly 1) :
    toMvPolyC (polyMul p q) = toMvPolyC p * toMvPolyC q := by
  induction p using Finsupp.induction_linear with
  | zero => simp [toMvPolyC]
  | add _ _ ih₁ ih₂ => rw [add_polyMul, toMvPolyC_add, toMvPolyC_add, ih₁, ih₂, add_mul]
  | single α za =>
    induction q using Finsupp.induction_linear with
    | zero => simp [toMvPolyC]
    | add _ _ ih₁ ih₂ => rw [polyMul_add, toMvPolyC_add, toMvPolyC_add, ih₁, ih₂, mul_add]
    | single β zb =>
      rw [polyMul_single, toMvPolyC_single, toMvPolyC_single, toMvPolyC_single, map_mul]
      simp only [monomialToMvC, Multiset.map_add, Multiset.prod_add]; ring
private lemma toMvPolyC_polyPow (p : SobolevPoly 1) (k : ℕ) :
    toMvPolyC (polyPow p k) = (toMvPolyC p) ^ k := by
  induction k with
  | zero => simp [polyPow, polyOne_def, toMvPolyC_single, monomialToMvC]
  | succ k ih => rw [polyPow, toMvPolyC_polyMul, ih, pow_succ']
private lemma toMvPolyC_polyStar {p : SobolevPoly 1} (hp : p.harmonicDegree ≤ 1) :
    toMvPolyC (polyStar p) = MvPolynomial.map (starRingEnd ℂ) (toMvPolyC p) := by
  rw [polyStar_def, Finsupp.sum, toMvPolyC_sum, toMvPolyC, Finsupp.sum, map_sum]
  exact Finset.sum_congr rfl fun α hα ↦ by
    rw [toMvPolyC_single, map_mul, MvPolynomial.map_C,
      monomialToMvC_map_neg (SobolevPoly.harmonicDegree_le_iff.1 hp α hα)]
private lemma totalDegree_toMvPolyC_le (p : SobolevPoly 1) :
    (toMvPolyC p).totalDegree ≤ p.algebraicDegree := by
  rw [toMvPolyC, Finsupp.sum]
  exact (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun α hα ↦
    (totalDegree_C_mul_le _ _).trans
      ((totalDegree_monomialToMvC_le α).trans (SobolevPoly.algebraicDegree_le_iff.1 le_rfl α hα)))
private def motzkinMvR : Mv3 ℝ :=
  MvPolynomial.X 2 ^ 6 + MvPolynomial.X 0 ^ 4 * MvPolynomial.X 1 ^ 2 +
    MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 4 -
    3 * MvPolynomial.X 0 ^ 2 * MvPolynomial.X 1 ^ 2 * MvPolynomial.X 2 ^ 2
private def ellipMvR : Mv3 ℝ :=
  1 - MvPolynomial.X 0 ^ 2 - 4 * MvPolynomial.X 1 ^ 2 - 4 * MvPolynomial.X 2 ^ 2
private lemma mvC_I_sq : MvPolynomial.C Complex.I * MvPolynomial.C Complex.I = (-1 : Mv3 ℂ) := by
  rw [← map_mul, Complex.I_mul_I, map_neg, map_one]
private lemma toMvPolyC_motzkinPoly :
    toMvPolyC motzkinPoly = MvPolynomial.map Complex.ofRealHom motzkinMvR := by
  have hx : toMvPolyC coordX = MvPolynomial.X 0 := by
    simp [coordX, toMvPolyC_single, monomialToMvC, modeToMvC, modeZero]
  have hy : toMvPolyC coordY = MvPolynomial.X 1 := by
    rw [coordY, toMvPolyC_smul, toMvPolyC_add, toMvPolyC_single, toMvPolyC_single]
    simp only [map_one, one_mul, monomialToMvC, Multiset.map_singleton, Multiset.prod_singleton,
      modeToMvC, modePos, modeNeg]; norm_num
    have h1 : MvPolynomial.C (1 / 2 : ℂ) * (2 : Mv3 ℂ) = 1 := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul]; norm_num
    linear_combination MvPolynomial.X 1 * h1
  have hz : toMvPolyC coordZ = MvPolynomial.X 2 := by
    rw [coordZ, toMvPolyC_smul, toMvPolyC_sub, toMvPolyC_single, toMvPolyC_single]
    simp only [map_one, one_mul, monomialToMvC, Multiset.map_singleton, Multiset.prod_singleton,
      modeToMvC, modePos, modeNeg]; norm_num
    have hI : Complex.I / 2 * (2 * Complex.I) = -1 := by
      rw [div_mul_eq_mul_div, mul_comm (2 : ℂ), ← mul_assoc, Complex.I_mul_I]; norm_num
    have h1 : MvPolynomial.C (Complex.I / 2) * (2 * MvPolynomial.C Complex.I) = (-1 : Mv3 ℂ) := by
      rw [← map_ofNat MvPolynomial.C 2, ← map_mul, ← map_mul, hI, map_neg, map_one]
    linear_combination -MvPolynomial.X 2 * h1
  unfold motzkinPoly
  simp only [toMvPolyC_sub, toMvPolyC_add, toMvPolyC_smul, toMvPolyC_polyMul, toMvPolyC_polyPow,
    hx, hy, hz, motzkinMvR, map_sub, map_add, map_mul, map_pow, map_ofNat, MvPolynomial.map_X]; ring
private lemma toMvPolyC_truncNormPoly_one_one_one :
    toMvPolyC (truncNormPoly 1 1 1) = MvPolynomial.map Complex.ofRealHom ellipMvR := by
  have hne01 : modeZero ≠ modePos := fun h ↦ by simpa [modeZero, modePos] using congrFun h 0
  have hne0m1 : modeZero ≠ modeNeg := fun h ↦ by simpa [modeZero, modeNeg] using congrFun h 0
  have hne1m1 : modePos ≠ modeNeg := fun h ↦ by simpa [modePos, modeNeg] using congrFun h 0
  rw [truncNormPoly_def, modeBoxInt_one_one, toMvPolyC_sub,
    show toMvPolyC (polyOne 1) = 1 by simp [polyOne_def, toMvPolyC_single, monomialToMvC],
    toMvPolyC_sum, Finset.sum_insert (by simp [hne01, hne0m1]),
    Finset.sum_insert (by simp [hne1m1]), Finset.sum_singleton,
    show sobolevWeight 1 1 modeZero = 1 by simp [sobolevWeight_def, modeZero],
    show sobolevWeight 1 1 modePos = 2 by simp [sobolevWeight_def, modePos]; norm_num,
    show sobolevWeight 1 1 modeNeg = 2 by simp [sobolevWeight_def, modeNeg]; norm_num,
    toMvPolyC_smul, toMvPolyC_smul, toMvPolyC_smul, toMvPolyC_single, toMvPolyC_single,
    toMvPolyC_single]
  simp only [map_one, one_mul, monomialToMvC, Multiset.insert_eq_cons, Multiset.map_cons,
    Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_singleton, neg_modeZero, neg_modePos,
    neg_modeNeg, modeToMvC, modeZero, modePos, modeNeg, ellipMvR, map_sub, map_one, map_mul,
    map_pow, map_ofNat, MvPolynomial.map_X]; norm_num
  rw [show MvPolynomial.C (2 : ℂ) = (2 : Mv3 ℂ) from map_ofNat _ 2]
  linear_combination 4 * MvPolynomial.X 2 ^ 2 * mvC_I_sq
private def mvPolyPart (π : ℂ → ℝ) (P : Mv3 ℂ) : Mv3 ℝ :=
  ∑ α ∈ P.support, MvPolynomial.monomial α (π (P.coeff α))
private abbrev mvPolyRe := mvPolyPart Complex.re
private abbrev mvPolyIm := mvPolyPart Complex.im
private lemma coeff_mvPolyPart {π : ℂ → ℝ} (h0 : π 0 = 0) (P : Mv3 ℂ) (α : Fin 3 →₀ ℕ) :
    (mvPolyPart π P).coeff α = π (P.coeff α) := by
  classical rw [mvPolyPart, MvPolynomial.coeff_sum]; simp_rw [MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ P.support
  · rw [Finset.sum_eq_single α (fun _ _ h ↦ ite_eq_right h) (fun h ↦ absurd hα h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun β hβ ↦ ite_eq_right fun h : β = α ↦ hα (h ▸ hβ),
      MvPolynomial.notMem_support_iff.1 hα, h0]
private lemma coeff_mvPolyRe (P : Mv3 ℂ) (α) : (mvPolyRe P).coeff α = (P.coeff α).re :=
  coeff_mvPolyPart Complex.zero_re P α
private lemma coeff_mvPolyIm (P : Mv3 ℂ) (α) : (mvPolyIm P).coeff α = (P.coeff α).im :=
  coeff_mvPolyPart Complex.zero_im P α
private lemma totalDegree_mvPolyPart_le {π : ℂ → ℝ} (h0 : π 0 = 0) (P : Mv3 ℂ) :
    (mvPolyPart π P).totalDegree ≤ P.totalDegree :=
  Finset.sup_le fun α hα ↦ MvPolynomial.le_totalDegree <| MvPolynomial.mem_support_iff.2 fun hc ↦
    MvPolynomial.mem_support_iff.1 hα (by rw [coeff_mvPolyPart h0, hc, h0])
private lemma mvPoly_conj_mul_self (P : Mv3 ℂ) :
    MvPolynomial.map (starRingEnd ℂ) P * P =
      MvPolynomial.map Complex.ofRealHom (mvPolyRe P ^ 2 + mvPolyIm P ^ 2) := by
  have hP : P = MvPolynomial.map Complex.ofRealHom (mvPolyRe P) +
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (mvPolyIm P) := by
    ext α; rw [mvCoeff_add, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map,
      MvPolynomial.coeff_map, coeff_mvPolyRe, coeff_mvPolyIm, Complex.ofRealHom_eq_coe]
    apply Complex.ext <;> simp
  have hPc : MvPolynomial.map (starRingEnd ℂ) P = MvPolynomial.map Complex.ofRealHom (mvPolyRe P) -
      MvPolynomial.C Complex.I * MvPolynomial.map Complex.ofRealHom (mvPolyIm P) := by
    conv_lhs => rw [hP]
    simp only [map_add, map_mul, MvPolynomial.map_C, MvPolynomial.map_map, Complex.conj_I, map_neg]
    rw [show (starRingEnd ℂ).comp Complex.ofRealHom = Complex.ofRealHom by ext; simp]; ring
  rw [hPc]; conv_lhs => arg 2; rw [hP]
  rw [map_add, map_pow, map_pow]
  linear_combination -MvPolynomial.map Complex.ofRealHom (mvPolyIm P) ^ 2 * mvC_I_sq
private lemma mvPolyRe_map_ofReal (P : Mv3 ℝ) :
    mvPolyRe (MvPolynomial.map Complex.ofRealHom P) = P := by
  ext β; rw [coeff_mvPolyRe, MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe, Complex.ofReal_re]

/-! #### Algebraic Proof that `motzkinPoly ∉ quadModule 1 1 r 1` for All `r` -/

private def degTriple (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
private lemma degTriple_sum (a b c : ℕ) : (degTriple a b c).sum (fun _ k ↦ k) = a + b + c := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three]; simp [degTriple]
private lemma degTriple_ext {α : Fin 3 →₀ ℕ} {a b c : ℕ}
    (h0 : α 0 = a) (h1 : α 1 = b) (h2 : α 2 = c) : α = degTriple a b c := by
  ext i; fin_cases i <;> simp [degTriple, h0, h1, h2]
private lemma poly_sq_div_X {k₀ k₁ d : ℕ} {a c : ℝ}
    {P : Fin k₀ → Polynomial ℝ} {Q : Fin k₁ → Polynomial ℝ}
    (h : Polynomial.C c * Polynomial.X ^ (2 * (d + 1)) =
      (∑ i, P i ^ 2) + (∑ j, Q j ^ 2) * (1 - Polynomial.C a * Polynomial.X ^ 2)) :
    Polynomial.C c * Polynomial.X ^ (2 * d) =
      (∑ i, (P i).divX ^ 2) + (∑ j, (Q j).divX ^ 2) * (1 - Polynomial.C a * Polynomial.X ^ 2) := by
  have hev := congrArg (Polynomial.evalRingHom 0) h
  simp only [map_mul, map_add, map_sub, map_one, map_pow, map_sum, Polynomial.coe_evalRingHom,
    Polynomial.eval_C, Polynomial.eval_X, zero_pow (by omega : 2 * (d + 1) ≠ 0),
    zero_pow (by norm_num : (2 : ℕ) ≠ 0), mul_zero, sub_zero, mul_one] at hev
  have hfac : ∀ {m} (R : Fin m → Polynomial ℝ), (∑ i, (R i).eval 0 ^ 2) = 0 →
      ∀ i, R i ^ 2 = Polynomial.X ^ 2 * (R i).divX ^ 2 := fun R hs i ↦ by
    have h0 : (R i).coeff 0 = 0 := Polynomial.coeff_zero_eq_eval_zero (R i) ▸ sq_eq_zero_iff.1
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hs i (Finset.mem_univ i))
    have hX := Polynomial.X_mul_divX_add (R i); rw [h0, map_zero, add_zero] at hX
    conv_lhs => rw [← hX]
    rw [mul_pow]
  have h1 : 0 ≤ ∑ i, (P i).eval 0 ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ∑ j, (Q j).eval 0 ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hPfac := hfac P (by linarith); have hQfac := hfac Q (by linarith)
  refine mul_left_cancel₀ (pow_ne_zero 2 Polynomial.X_ne_zero) ?_
  calc Polynomial.X ^ 2 * (Polynomial.C c * Polynomial.X ^ (2 * d))
      = Polynomial.C c * Polynomial.X ^ (2 * (d + 1)) := by rw [Nat.mul_succ, pow_add]; ring
    _ = (∑ i, Polynomial.X ^ 2 * (P i).divX ^ 2) + (∑ j, Polynomial.X ^ 2 * (Q j).divX ^ 2) *
          (1 - Polynomial.C a * Polynomial.X ^ 2) := by simp_rw [← hPfac, ← hQfac]; exact h
    _ = Polynomial.X ^ 2 * ((∑ i, (P i).divX ^ 2) + (∑ j, (Q j).divX ^ 2) *
          (1 - Polynomial.C a * Polynomial.X ^ 2)) := by
      rw [← Finset.mul_sum, ← Finset.mul_sum]; ring
private lemma not_motzkinMvR_eq_quad {k₀ k₁ : ℕ} (f : Fin k₀ → Mv3 ℝ) (g : Fin k₁ → Mv3 ℝ)
    (heq : motzkinMvR = (∑ i, f i ^ 2) + (∑ j, g j ^ 2) * ellipMvR) : False := by
  let H : Fin k₀ ⊕ Fin k₁ → Mv3 ℝ := Sum.elim
    (fun i ↦ MvPolynomial.homogeneousComponent 3 (f i))
    (fun j ↦ MvPolynomial.homogeneousComponent 3 (g j))
  have hM_eq (v : Fin 3 → ℝ) :
      MvPolynomial.eval v motzkinMvR = ∑ k, (MvPolynomial.eval v (H k)) ^ 2 := by
    let φ : Mv3 ℝ →+* Polynomial ℝ :=
      MvPolynomial.eval₂Hom Polynomial.C fun r ↦ Polynomial.C (v r) * Polynomial.X
    have hφ_coeff (h : Mv3 ℝ) :
        (φ h).coeff 3 = MvPolynomial.eval v (MvPolynomial.homogeneousComponent 3 h) := by
      have hφ_eq : φ h = ∑ α ∈ h.support,
          Polynomial.C (h.coeff α * (v 0 ^ α 0 * v 1 ^ α 1 * v 2 ^ α 2)) *
            Polynomial.X ^ (α 0 + α 1 + α 2) := by
        change MvPolynomial.eval₂ Polynomial.C (fun r ↦ Polynomial.C (v r) * Polynomial.X) h = _
        rw [MvPolynomial.eval₂_eq']; refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [Fin.prod_univ_three]; simp only [mul_pow, map_mul, map_pow, pow_add]; ring
      change (Polynomial.lcoeff ℝ 3) (φ h) = _; rw [hφ_eq, map_sum, MvPolynomial.eval_eq']
      have hsub : (MvPolynomial.homogeneousComponent 3 h).support ⊆ h.support := fun α hα ↦ by
        rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_homogeneousComponent] at hα
        exact MvPolynomial.mem_support_iff.2 fun h0 ↦ hα (by simp [h0])
      rw [Finset.sum_subset hsub fun α _ hα ↦ by
        rw [MvPolynomial.notMem_support_iff.1 hα, zero_mul]]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow,
        MvPolynomial.coeff_homogeneousComponent, Fin.prod_univ_three,
        show Finsupp.degree α = α 0 + α 1 + α 2 by
          change ∑ i ∈ α.support, α i = _
          rw [Finset.sum_subset (Finset.subset_univ _)
            (fun i _ hi ↦ Finsupp.notMem_support_iff.1 hi), Fin.sum_univ_three]]
      by_cases h3 : α 0 + α 1 + α 2 = 3 <;> simp [h3, Ne.symm]
    have hφ_motz : φ motzkinMvR =
        Polynomial.C (MvPolynomial.eval v motzkinMvR) * Polynomial.X ^ (2 * 3) := by
      simp only [φ, motzkinMvR, map_sub, map_add, map_mul, map_pow, map_ofNat,
        MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X, mul_pow]; ring
    have hφ_el : φ ellipMvR =
        1 - Polynomial.C (v 0 ^ 2 + 4 * v 1 ^ 2 + 4 * v 2 ^ 2) * Polynomial.X ^ 2 := by
      simp only [φ, ellipMvR, map_sub, map_add, map_one, map_mul, map_pow, map_ofNat,
        MvPolynomial.eval₂Hom_X', mul_pow]; ring
    have h3 : Polynomial.C (MvPolynomial.eval v motzkinMvR) * Polynomial.X ^ (2 * 3) =
        (∑ i, φ (f i) ^ 2) + (∑ j, φ (g j) ^ 2) *
          (1 - Polynomial.C (v 0 ^ 2 + 4 * v 1 ^ 2 + 4 * v 2 ^ 2) * Polynomial.X ^ 2) := by
      simpa only [hφ_motz, hφ_el, map_add, map_mul, map_sum, map_pow] using congrArg φ heq
    have hev := congrArg (Polynomial.evalRingHom 0)
      (poly_sq_div_X (poly_sq_div_X (poly_sq_div_X h3)))
    simp only [mul_zero, pow_zero, mul_one, map_mul, map_add, map_sub, map_one, map_pow, map_sum,
      Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
      zero_pow (by norm_num : (2 : ℕ) ≠ 0), sub_zero] at hev
    simp only [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_divX] at hev
    rw [hev, Fintype.sum_sum_type]
    congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [H, Sum.elim_inl, Sum.elim_inr]; rw [← hφ_coeff]
  have hM_eval (x y z : ℝ) : MvPolynomial.eval ![x, y, z] motzkinMvR =
      z ^ 6 + x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 * z ^ 2 := by simp [motzkinMvR]
  have hH_le (k) (v : Fin 3 → ℝ) :
      (MvPolynomial.eval v (H k)) ^ 2 ≤ MvPolynomial.eval v motzkinMvR :=
    hM_eq v ▸ Finset.single_le_sum (f := fun k ↦ (MvPolynomial.eval v (H k)) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  have hquad_zero {a b : ℝ} (h : ∀ x : ℝ, (a * x ^ 2 + b) ^ 2 ≤ 1) : a = 0 := by
    by_contra ha; have ha0 : 0 < |a| := abs_pos.2 ha; let x : ℝ := (|b| + 2) / |a| + 1
    have hx1 : 1 ≤ x := by linarith [div_nonneg (by positivity : (0 : ℝ) ≤ |b| + 2) ha0.le]
    have hax : |b| + 2 < |a| * x ^ 2 := by
      have : |a| * x = |b| + 2 + |a| := by dsimp only [x]; field_simp [ha0.ne']
      nlinarith [mul_le_mul_of_nonneg_left (show x ≤ x ^ 2 by nlinarith) ha0.le]
    have hab : |a * x ^ 2 + b| ≤ 1 := abs_le_of_sq_le_sq (by simpa using h x) zero_le_one
    have := abs_add_le (a * x ^ 2 + b) (-b)
    rw [show a * x ^ 2 + b + -b = a * x ^ 2 by ring, abs_neg, abs_mul,
      abs_of_nonneg (sq_nonneg x)] at this; linarith
  have hH_001 (k) : MvPolynomial.eval ![0, 0, 1] (H k) = 0 := by
    let Q := H k
    have hdeg {α : Fin 3 →₀ ℕ} (hα : α ∈ Q.support) : α 0 + α 1 + α 2 = 3 := by
      have hQ : Q.IsHomogeneous 3 := by
        rcases k with i | j <;> exact MvPolynomial.homogeneousComponent_isHomogeneous 3 _
      have hsum : (α.sum fun _ c ↦ c) = 3 := by
        simpa [Finsupp.weight_apply] using hQ (MvPolynomial.mem_support_iff.1 hα)
      rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hsum
    have he4 (s₁ s₂ : ℝ) (S : Finset (Fin 3 →₀ ℕ)) : MvPolynomial.eval ![s₁, s₂, 1] Q =
        ∑ α ∈ Q.support ∪ S, Q.coeff α * (s₁ ^ α 0 * s₂ ^ α 1) := by
      rw [MvPolynomial.eval_eq', Finset.sum_subset Finset.subset_union_left
        (fun α _ hα ↦ by rw [MvPolynomial.notMem_support_iff.1 hα, zero_mul])]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [Fin.prod_univ_three]; simp
    have hpair_bd {v w : Fin 3 → ℝ} {a : ℝ} (hs : MvPolynomial.eval v Q + MvPolynomial.eval w Q =
        2 * a) (hv : MvPolynomial.eval v motzkinMvR = 1) (hw : MvPolynomial.eval w motzkinMvR = 1) :
        a ^ 2 ≤ 1 := by
      dsimp only [Q] at hs; have h1 := hv ▸ hH_le k v; have h2 := hw ▸ hH_le k w
      have : (2 * a) ^ 2 = (MvPolynomial.eval v (H k) + MvPolynomial.eval w (H k)) ^ 2 := by rw [hs]
      nlinarith [sq_nonneg (MvPolynomial.eval v (H k) - MvPolynomial.eval w (H k))]
    have h201 : Q.coeff (degTriple 2 0 1) = 0 :=
      hquad_zero (b := Q.coeff (degTriple 0 0 3)) fun x ↦
        hpair_bd (v := ![x, 0, 1]) (w := ![-x, 0, 1]) (by
        let S : Finset _ := {degTriple 2 0 1, degTriple 0 0 3}
        rw [he4 x 0 S, he4 (-x) 0 S, ← Finset.sum_add_distrib, ← Finset.sum_subset
          Finset.subset_union_right fun α hα hnot ↦ by
            have hd := hdeg ((Finset.mem_union.1 hα).resolve_right hnot)
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            by_cases h1 : α 1 = 0
            · rcases (by omega : α 0 = 0 ∨ α 0 = 2 ∨ α 0 = 1 ∨ α 0 = 3) with h0 | h0 | h0 | h0
              · exact absurd (degTriple_ext h0 h1 (by omega)) hnot.2
              · exact absurd (degTriple_ext h0 h1 (by omega)) hnot.1
              all_goals (simp only [h0, h1, pow_zero, mul_one]; ring)
            · simp [zero_pow h1]]
        rw [Finset.sum_pair fun h ↦ by simpa [degTriple] using congrFun (congrArg DFunLike.coe h) 0]
        simp [degTriple]; ring) (by rw [hM_eval]; norm_num) (by rw [hM_eval]; norm_num)
    have h021 : Q.coeff (degTriple 0 2 1) = 0 :=
      hquad_zero (b := Q.coeff (degTriple 0 0 3)) fun y ↦
        hpair_bd (v := ![0, y, 1]) (w := ![0, -y, 1]) (by
        let S : Finset _ := {degTriple 0 2 1, degTriple 0 0 3}
        rw [he4 0 y S, he4 0 (-y) S, ← Finset.sum_add_distrib, ← Finset.sum_subset
          Finset.subset_union_right fun α hα hnot ↦ by
            have hd := hdeg ((Finset.mem_union.1 hα).resolve_right hnot)
            simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
            by_cases h0 : α 0 = 0
            · rcases (by omega : α 1 = 0 ∨ α 1 = 2 ∨ α 1 = 1 ∨ α 1 = 3) with h1 | h1 | h1 | h1
              · exact absurd (degTriple_ext h0 h1 (by omega)) hnot.2
              · exact absurd (degTriple_ext h0 h1 (by omega)) hnot.1
              all_goals (simp only [h0, h1, pow_zero]; ring)
            · simp [zero_pow h0]]
        rw [Finset.sum_pair fun h ↦ by simpa [degTriple] using congrFun (congrArg DFunLike.coe h) 1]
        simp [degTriple]; ring) (by rw [hM_eval]; norm_num) (by rw [hM_eval]; norm_num)
    have hz (s₁ s₂ : ℝ) (h1 : s₁ ^ 2 = 1) (h2 : s₂ ^ 2 = 1) :
        MvPolynomial.eval ![s₁, s₂, 1] Q = 0 := by
      have hle := hH_le k ![s₁, s₂, 1]; rw [hM_eval] at hle
      exact sq_eq_zero_iff.1 (le_antisymm (by
        nlinarith [(show s₁ ^ 4 = 1 by nlinarith), (show s₂ ^ 4 = 1 by nlinarith)]) (sq_nonneg _))
    have h003 : Q.coeff (degTriple 0 0 3) = 0 := by
      have h4 : MvPolynomial.eval ![1, 1, 1] Q + MvPolynomial.eval ![1, -1, 1] Q +
          (MvPolynomial.eval ![-1, 1, 1] Q + MvPolynomial.eval ![-1, -1, 1] Q) =
          4 * Q.coeff (degTriple 0 0 3) := by
        rw [he4 1 1 {degTriple 0 0 3}, he4 1 (-1) {degTriple 0 0 3}, he4 (-1) 1 {degTriple 0 0 3},
          he4 (-1) (-1) {degTriple 0 0 3}, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
          ← Finset.sum_add_distrib, Finset.sum_eq_single (degTriple 0 0 3)]
        · simp [degTriple]; ring
        · intro α _ hne; by_cases hαQ : α ∈ Q.support
          · have hd := hdeg hαQ
            by_cases hodd : α 0 = 1 ∨ α 0 = 3 ∨ α 1 = 1 ∨ α 1 = 3
            · rcases hodd with h | h | h | h <;> simp [h] <;> ring
            · rcases (by omega : (α 0 = 2 ∧ α 1 = 0 ∧ α 2 = 1) ∨
                  (α 0 = 0 ∧ α 1 = 2 ∧ α 2 = 1) ∨ (α 0 = 0 ∧ α 1 = 0 ∧ α 2 = 3))
                with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
              · rw [degTriple_ext a b c, h201]; ring
              · rw [degTriple_ext a b c, h021]; ring
              · exact absurd (degTriple_ext a b c) hne
          · rw [MvPolynomial.notMem_support_iff.1 hαQ]; ring
        · exact fun h ↦ absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h
      rw [hz 1 1 (by norm_num) (by norm_num), hz 1 (-1) (by norm_num) (by norm_num),
        hz (-1) 1 (by norm_num) (by norm_num), hz (-1) (-1) (by norm_num) (by norm_num)] at h4
      linarith
    rw [he4 0 0 ∅, Finset.union_empty]; refine Finset.sum_eq_zero fun α hα ↦ ?_
    by_cases h0 : α 0 = 0
    · by_cases h1 : α 1 = 0
      · rw [degTriple_ext (c := 3) h0 h1 (by have := hdeg hα; omega), h003, zero_mul]
      · simp [zero_pow h1]
    · simp [zero_pow h0]
  have h1 := hM_eq ![0, 0, 1]
  rw [hM_eval, Finset.sum_eq_zero fun k _ ↦ by rw [hH_001 k]; norm_num] at h1; norm_num at h1
private lemma quadModule_to_mvPolyR {r : ℕ} {p : SobolevPoly 1}
    (hp : p ∈ quadModule 1 1 (r + 1) 1) :
    ∃ (k₀ k₁ : ℕ) (f : Fin k₀ → Mv3 ℝ) (g : Fin k₁ → Mv3 ℝ),
      (∀ i, (f i).totalDegree ≤ r + 1) ∧ (∀ j, (g j).totalDegree ≤ r) ∧
      toMvPolyC p = MvPolynomial.map Complex.ofRealHom
        ((∑ i, f i ^ 2) + (∑ j, g j ^ 2) * ellipMvR) := by
  rcases mem_quadModule_succ_iff.1 hp with ⟨s₀, hs₀, s₁, hs₁, rfl⟩
  rcases mem_hermitianSOS_iff.1 hs₀ with ⟨k₀, u, hu, rfl⟩
  rcases mem_hermitianSOS_iff.1 hs₁ with ⟨k₁, v, hv, rfl⟩
  have hsum_sos : ∀ {d k : ℕ} (w : Fin k → SobolevPoly 1), (∀ i, inPolySubspace d 1 (w i)) →
      ∃ (f : Fin (k + k) → Mv3 ℝ), (∀ i, (f i).totalDegree ≤ d) ∧
        (∑ i : Fin k, toMvPolyC (polyMul (polyStar (w i)) (w i))) =
          MvPolynomial.map Complex.ofRealHom (∑ i, f i ^ 2) := fun {d k} w hw ↦ by
    let F : Fin (k + k) → Mv3 ℝ :=
      Fin.addCases (fun a ↦ mvPolyRe (toMvPolyC (w a))) (fun b ↦ mvPolyIm (toMvPolyC (w b)))
    refine ⟨F, fun i ↦ Fin.addCases (motive := fun i ↦ (F i).totalDegree ≤ d)
        (fun a ↦ by simp only [F, Fin.addCases_left]; exact (totalDegree_mvPolyPart_le
          Complex.zero_re _).trans ((totalDegree_toMvPolyC_le _).trans
            (inPolySubspace_iff.1 (hw a)).1))
        (fun b ↦ by simp only [F, Fin.addCases_right]; exact (totalDegree_mvPolyPart_le
          Complex.zero_im _).trans ((totalDegree_toMvPolyC_le _).trans
            (inPolySubspace_iff.1 (hw b)).1)) i, ?_⟩
    rw [Fin.sum_univ_add, map_add, map_sum, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp only [F, Fin.addCases_left, Fin.addCases_right]
      rw [toMvPolyC_polyMul, toMvPolyC_polyStar (inPolySubspace_iff.1 (hw i)).2,
        mvPoly_conj_mul_self, map_add]
  obtain ⟨f, hf, hfeq⟩ := hsum_sos u hu; obtain ⟨g, hg, hgeq⟩ := hsum_sos v hv
  refine ⟨k₀ + k₀, k₁ + k₁, f, g, hf, hg, ?_⟩
  rw [toMvPolyC_add, toMvPolyC_polyMul, toMvPolyC_truncNormPoly_one_one_one, toMvPolyC_sum,
    toMvPolyC_sum, hfeq, hgeq, ← map_mul, ← map_add]

/-- The Motzkin polynomial `motzkinPoly` does NOT belong to `quadModule 1 1 r 1` for ANY
relaxation order `r : ℕ`. -/
theorem motzkinPoly_notMem_quadModule (r : ℕ) : motzkinPoly ∉ quadModule 1 1 r 1 := fun hmem ↦ by
  obtain ⟨_, _, f, g, _, _, heq⟩ :=
    quadModule_to_mvPolyR (quadModule_mono (Nat.le_succ r) le_rfl hmem)
  rw [toMvPolyC_motzkinPoly] at heq
  exact not_motzkinMvR_eq_quad f g
    (MvPolynomial.map_injective Complex.ofRealHom Complex.ofReal_injective heq)

/-! #### Closedness in `MvPolynomial (Fin 3) ℝ`, Hahn–Banach Separation, and Counterexample -/

private def degFinset (d : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  (((Finset.range (d + 1)) ×ˢ ((Finset.range (d + 1)) ×ˢ (Finset.range (d + 1)))).filter
    fun t ↦ t.1 + t.2.1 + t.2.2 ≤ d).image fun t ↦ degTriple t.1 t.2.1 t.2.2
private abbrev B3 (d : ℕ) := ↥(degFinset d) → ℝ
private lemma mem_degFinset_iff {d : ℕ} {α : Fin 3 →₀ ℕ} :
    α ∈ degFinset d ↔ α.sum (fun _ k ↦ k) ≤ d := by
  simp only [degFinset, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  refine ⟨by rintro ⟨⟨a, b, c⟩, ⟨_, hle⟩, rfl⟩; rwa [degTriple_sum], fun hle ↦ ?_⟩
  have hsum : α 0 + α 1 + α 2 ≤ d := by
    rwa [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three] at hle
  exact ⟨(α 0, α 1, α 2), ⟨⟨by dsimp; omega, by dsimp; omega, by dsimp; omega⟩, hsum⟩,
    (degTriple_ext rfl rfl rfl).symm⟩
private def polyOfVec {d : ℕ} (v : B3 d) : Mv3 ℝ :=
  ∑ α : ↥(degFinset d), MvPolynomial.monomial α.1 (v α)
private def vecOfPoly (d : ℕ) (P : Mv3 ℝ) : B3 d := fun α ↦ P.coeff α.1
private lemma vecOfPoly_polyOfVec {d : ℕ} (v : B3 d) : vecOfPoly d (polyOfVec v) = v := by
  ext α; simp only [vecOfPoly, polyOfVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  rw [Finset.sum_eq_single α (fun _ _ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext h))
    (fun h ↦ absurd (Finset.mem_univ α) h), ite_eq_left rfl]
private lemma polyOfVec_vecOfPoly {d : ℕ} {P : Mv3 ℝ} (hP : P.totalDegree ≤ d) :
    polyOfVec (vecOfPoly d P) = P := by
  ext α; simp only [polyOfVec, vecOfPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  by_cases hα : α ∈ degFinset d
  · rw [Finset.sum_eq_single ⟨α, hα⟩ (fun _ _ hne ↦ ite_eq_right fun h ↦ hne (Subtype.ext h))
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl]
  · rw [Finset.sum_eq_zero fun β _ ↦ ite_eq_right fun h : β.1 = α ↦ hα (h ▸ β.2)]
    symm; by_contra hne; exact hα (mem_degFinset_iff.2
      ((MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.2 hne)).trans hP))
private lemma totalDegree_polyOfVec_le {d : ℕ} (v : B3 d) : (polyOfVec v).totalDegree ≤ d :=
  (totalDegree_finsetSum_le _ _).trans (Finset.sup_le fun α _ ↦
    (MvPolynomial.totalDegree_monomial_le α.1 (v α)).trans (mem_degFinset_iff.1 α.2))
private lemma polyOfVec_smul {d : ℕ} (t : ℝ) (u : B3 d) :
    polyOfVec (t • u) = MvPolynomial.C t * polyOfVec u := by
  simp only [polyOfVec, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, MvPolynomial.C_mul_monomial]
private lemma totalDegree_sq_le {k : ℕ} {P : Mv3 ℝ} (hP : P.totalDegree ≤ k) :
    (P ^ 2).totalDegree ≤ 2 * k := by
  rw [sq]; exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
private lemma caratheodory_sos (k : ℕ) :
    let D := Module.finrank ℝ (B3 (2 * k)) + 1
    ∀ (m : ℕ) (f : Fin m → Mv3 ℝ), (∀ i, (f i).totalDegree ≤ k) →
      ∃ w : Fin D → B3 k, (∑ i : Fin m, f i ^ 2) = ∑ j : Fin D, polyOfVec (w j) ^ 2 := by
  classical intro D m f hf
  by_cases hm : m = 0; · subst hm; exact ⟨0, by simp [polyOfVec]⟩
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.2 (Nat.pos_of_ne_zero hm)
  let vop := vecOfPoly (2 * k)
  let S : Set (B3 (2 * k)) := Set.range fun u : B3 k ↦ vop (polyOfVec u ^ 2)
  let s : B3 (2 * k) := (m : ℝ)⁻¹ • ∑ i : Fin m, vop (f i ^ 2)
  have hs_hull : s ∈ convexHull ℝ S := by
    rw [show s = Finset.univ.centerMass (fun _ : Fin m ↦ (1 : ℝ)) (fun i ↦ vop (f i ^ 2)) by
      simp [Finset.centerMass, s]]
    exact Finset.centerMass_mem_convexHull _ (fun _ _ ↦ zero_le_one) (by simp [hm_pos]) fun i _ ↦
      ⟨vecOfPoly k (f i), by dsimp only [vop]; rw [polyOfVec_vecOfPoly (hf i)]⟩
  rw [convexHull_eq_union] at hs_hull; simp only [Set.mem_iUnion] at hs_hull
  rcases hs_hull with ⟨t, htS, htaff, hst⟩
  have hcard : t.card ≤ D := by
    have h1 := htaff.card_le_finrank_succ; rw [Fintype.card_coe] at h1
    exact h1.trans (Nat.add_le_add_right (Submodule.finrank_le _) 1)
  rw [Finset.convexHull_eq] at hst; rcases hst with ⟨c, hc0, hc1, hcs⟩
  choose u hu using fun x : ↥t ↦ htS x.2; let e : ↥t ≃ Fin t.card := t.equivFin
  let w : Fin D → B3 k := fun j ↦
    if hj : j.1 < t.card then
      Real.sqrt ((m : ℝ) * c (e.symm ⟨j.1, hj⟩).1) • u (e.symm ⟨j.1, hj⟩) else 0
  refine ⟨w, ?_⟩
  have hvec_eq : vop (∑ i : Fin m, f i ^ 2) = vop (∑ j : Fin D, polyOfVec (w j) ^ 2) := by
    have hlin {n} (F : Fin n → Mv3 ℝ) : vop (∑ i : Fin n, F i) = ∑ i : Fin n, vop (F i) := by
      ext α; simp [vop, vecOfPoly]
    rw [hlin, hlin, show ∑ i : Fin m, vop (f i ^ 2) = (m : ℝ) • s by
        simp [s, smul_smul, mul_inv_cancel₀ hm_pos.ne'],
      ← hcs, Finset.centerMass_eq_of_sum_1 _ _ hc1, Finset.smul_sum]
    have hsplit : ∑ j : Fin D, vop (polyOfVec (w j) ^ 2) =
        ∑ j : Fin t.card, vop (polyOfVec (w (Fin.castLE hcard j)) ^ 2) := by
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (Fin.castLE hcard))),
        Finset.sum_image fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)]
      intro j _ hnot; have hge : ¬ j.1 < t.card := fun hlt ↦
        hnot (Finset.mem_image.2 ⟨⟨j.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      ext α; simp [w, hge, polyOfVec, vop, vecOfPoly]
    rw [hsplit, ← Equiv.sum_comp e, ← Finset.sum_coe_sort t]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [show w (Fin.castLE hcard (e x)) = Real.sqrt ((m : ℝ) * c x.1) • u x by simp [w, (e x).2],
      show (m : ℝ) • c x.1 • id x.1 = ((m : ℝ) * c x.1) • vop (polyOfVec (u x) ^ 2) by
        rw [id_eq, smul_smul]; exact congrArg _ (hu x).symm,
      polyOfVec_smul, mul_pow, ← map_pow, Real.sq_sqrt (mul_nonneg hm_pos.le (hc0 x.1 x.2))]
    ext α; rw [Pi.smul_apply, smul_eq_mul]; simp only [vop, vecOfPoly, MvPolynomial.coeff_C_mul]
  rw [← polyOfVec_vecOfPoly ((totalDegree_finsetSum_le _ _).trans
      (Finset.sup_le fun i _ ↦ totalDegree_sq_le (hf i))),
    ← polyOfVec_vecOfPoly ((totalDegree_finsetSum_le _ _).trans
      (Finset.sup_le fun j _ ↦ totalDegree_sq_le (totalDegree_polyOfVec_le (w j))))]
  exact congrArg polyOfVec hvec_eq
private lemma isClosed_range_homog_sq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E → F)
    (hcont : Continuous Φ) (hhom : ∀ (t : ℝ) (x : E), Φ (t • x) = (t ^ 2) • Φ x)
    (hker : ∀ x : E, Φ x = 0 → x = 0) : IsClosed (Set.range Φ) := by
  by_cases hSne : (Metric.sphere (0 : E) 1).Nonempty
  · obtain ⟨x₀, hx₀S, hx₀min⟩ :=
      (isCompact_sphere (0 : E) 1).exists_isMinOn hSne hcont.norm.continuousOn
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by have : ‖x₀‖ = 1 := (by simpa using hx₀S); simp [h0] at this
    have hc_pos : 0 < ‖Φ x₀‖ := norm_pos_iff.2 fun h0 ↦ hx₀_ne (hker x₀ h0)
    have hcoerc (x : E) : ‖Φ x₀‖ * ‖x‖ ^ 2 ≤ ‖Φ x‖ := by
      by_cases hx0 : x = 0; · simp [hx0]
      have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx0
      have hle : ‖Φ x₀‖ ≤ ‖Φ (‖x‖⁻¹ • x)‖ :=
        hx₀min (by simp [norm_smul, inv_mul_cancel₀ hnx.ne'])
      rw [hhom, norm_smul, Real.norm_of_nonneg (sq_nonneg _), inv_pow] at hle
      have := mul_le_mul_of_nonneg_right hle (sq_nonneg ‖x‖)
      rwa [inv_mul_eq_div, div_mul_cancel₀ _ (sq_pos_of_pos hnx).ne'] at this
    refine isSeqClosed_iff_isClosed.1 fun u y hu huy ↦ ?_; choose x hx using hu
    obtain ⟨R₀, hR₀⟩ := Metric.isBounded_range_iff.1 huy.cauchySeq.isBounded_range
    obtain ⟨xLim, -, φ, hφ_mono, hφ_lim⟩ :=
      (isCompact_closedBall (0 : E) (Real.sqrt ((R₀ + ‖u 0‖) / ‖Φ x₀‖))).tendsto_subseq fun k ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        have h1 : ‖u k‖ ≤ R₀ + ‖u 0‖ := by
          have := hR₀ k 0; rw [dist_eq_norm] at this; linarith [norm_sub_norm_le (u k) (u 0)]
        exact Real.le_sqrt_of_sq_le ((le_div_iff₀' hc_pos).2 ((hx k ▸ hcoerc (x k)).trans h1))
    exact ⟨xLim, tendsto_nhds_unique ((hcont.tendsto xLim).comp hφ_lim)
      (by simpa only [Function.comp_def, hx] using huy.comp hφ_mono.tendsto_atTop)⟩
  · have hsub : Set.range Φ ⊆ {Φ 0} := by
      rintro _ ⟨x, rfl⟩; by_cases hx0 : x = 0; · simp [hx0]
      exact (hSne ⟨‖x‖⁻¹ • x, by simp [norm_smul, inv_mul_cancel₀ (norm_pos_iff.2 hx0).ne']⟩).elim
    rw [Set.Subset.antisymm hsub (by rintro _ rfl; exact ⟨0, rfl⟩)]; exact isClosed_singleton
private lemma exists_separating_seq_motzkin {r : ℕ} (hr : 3 ≤ r) :
    ∃ y : Multiset (Fin 1 → ℤ) → ℂ, IsHermitianSeq y ∧
      (∀ p ∈ quadModule 1 1 r 1, 0 ≤ (rieszEval y p).re) ∧
      y 0 = 1 ∧ (rieszEval y motzkinPoly).re < 0 := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  let D₀ := Module.finrank ℝ (B3 (2 * (r' + 1))) + 1; let D₁ := Module.finrank ℝ (B3 (2 * r')) + 1
  let E := (Fin D₀ → B3 (r' + 1)) × (Fin D₁ → B3 r'); let vop := vecOfPoly (2 * (r' + 1))
  let Φpoly : E → Mv3 ℝ := fun fg ↦
    (∑ i : Fin D₀, polyOfVec (fg.1 i) ^ 2) + (∑ j : Fin D₁, polyOfVec (fg.2 j) ^ 2) * ellipMvR
  let Φ : E → B3 (2 * (r' + 1)) := fun fg ↦ vop (Φpoly fg)
  have hΦpoly_deg (fg : E) : (Φpoly fg).totalDegree ≤ 2 * (r' + 1) := by
    have hsqX (i : Fin 3) : (MvPolynomial.X i ^ 2 : Mv3 ℝ).totalDegree ≤ 2 :=
      totalDegree_sq_le (MvPolynomial.totalDegree_X i).le
    have h4sq (i : Fin 3) : (4 * MvPolynomial.X i ^ 2 : Mv3 ℝ).totalDegree ≤ 2 := by
      rw [show (4 : Mv3 ℝ) = MvPolynomial.C 4 from (map_ofNat _ _).symm]
      exact (totalDegree_C_mul_le _ _).trans (hsqX i)
    have h2b : ellipMvR.totalDegree ≤ 2 := (MvPolynomial.totalDegree_sub _ _).trans (max_le
      ((MvPolynomial.totalDegree_sub _ _).trans (max_le ((MvPolynomial.totalDegree_sub _ _).trans
        (max_le (by simp) (hsqX 0))) (h4sq 1))) (h4sq 2))
    have h1 := (totalDegree_finsetSum_le Finset.univ _).trans
      (Finset.sup_le fun i _ ↦ totalDegree_sq_le (totalDegree_polyOfVec_le (fg.1 i)))
    have h2 := (totalDegree_finsetSum_le Finset.univ _).trans
      (Finset.sup_le fun j _ ↦ totalDegree_sq_le (totalDegree_polyOfVec_le (fg.2 j)))
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le h1 ((MvPolynomial.totalDegree_mul _ _).trans (by omega)))
  have hΦ_cont : Continuous Φ := continuous_pi fun α ↦ by
    have hsq (d : ℕ) (β : Fin 3 →₀ ℕ) : Continuous (fun u : B3 d ↦ (polyOfVec u ^ 2).coeff β) := by
      have hc (γ : Fin 3 →₀ ℕ) : Continuous (fun u : B3 d ↦ (polyOfVec u).coeff γ) := by
        simp only [polyOfVec, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
        exact cont_finset_sum _ fun δ _ ↦ by
          by_cases hδ : δ.1 = γ <;> simp [hδ, continuous_apply, continuous_const]
      simp_rw [sq, MvPolynomial.coeff_mul]
      exact cont_finset_sum _ fun p _ ↦ (hc p.1).mul (hc p.2)
    rw [show (fun fg : E ↦ Φ fg α) = fun fg ↦
        (∑ i : Fin D₀, (polyOfVec (fg.1 i) ^ 2).coeff α.1) + ∑ p ∈ Finset.antidiagonal α.1,
          (∑ j : Fin D₁, (polyOfVec (fg.2 j) ^ 2).coeff p.1) * ellipMvR.coeff p.2 from
      funext fun fg ↦ by
        simp only [Φ, vop, Φpoly, vecOfPoly, mvCoeff_add, MvPolynomial.coeff_mul,
          MvPolynomial.coeff_sum]]
    exact (cont_finset_sum Finset.univ fun i _ ↦
        (hsq (r' + 1) α.1).comp ((continuous_apply i).comp continuous_fst)).add
      (cont_finset_sum (Finset.antidiagonal α.1) fun p _ ↦ (cont_finset_sum Finset.univ fun j _ ↦
        (hsq r' p.1).comp ((continuous_apply j).comp continuous_snd)).mul continuous_const)
  have hΦ_hom (t : ℝ) (fg : E) : Φ (t • fg) = (t ^ 2) • Φ fg := by
    have hpoly : Φpoly (t • fg) = MvPolynomial.C (t ^ 2) * Φpoly fg := by
      dsimp only [Φpoly]
      have hsc {d} (u : B3 d) : polyOfVec (t • u) ^ 2 = MvPolynomial.C (t ^ 2) * polyOfVec u ^ 2 :=
        by rw [polyOfVec_smul, mul_pow, ← map_pow]
      change (∑ i, polyOfVec (t • fg.1 i) ^ 2) + (∑ j, polyOfVec (t • fg.2 j) ^ 2) * ellipMvR = _
      simp only [hsc, ← Finset.mul_sum]; ring
    ext α; rw [Pi.smul_apply, smul_eq_mul]
    simp only [Φ, vop, vecOfPoly, hpoly, MvPolynomial.coeff_C_mul]
  have hΦ_ker (fg : E) (h0 : Φ fg = 0) : fg = 0 := by
    let box := Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (-1 / 4 : ℝ) (1 / 4))
    have hpoly0 : Φpoly fg = 0 := by
      rw [← polyOfVec_vecOfPoly (hΦpoly_deg fg),
        show vecOfPoly (2 * (r' + 1)) (Φpoly fg) = 0 from h0]; simp [polyOfVec]
    have hbox (v : Fin 3 → ℝ) (hv : v ∈ box) :
        (∀ i, MvPolynomial.eval v (polyOfVec (fg.1 i)) = 0) ∧
        (∀ j, MvPolynomial.eval v (polyOfVec (fg.2 j)) = 0) := by
      have hv0 := hv 0 (Set.mem_univ 0); have hv1 := hv 1 (Set.mem_univ 1)
      have hv2 := hv 2 (Set.mem_univ 2)
      have hellip : 0 < MvPolynomial.eval v ellipMvR := by
        simp only [ellipMvR, map_sub, map_one, map_mul, map_pow, map_ofNat, MvPolynomial.eval_X]
        nlinarith [hv0.1, hv0.2, hv1.1, hv1.2, hv2.1, hv2.2]
      have hev := congrArg (MvPolynomial.eval v) hpoly0
      simp only [Φpoly, map_zero, map_add, map_mul, map_sum, map_pow] at hev
      have h1nn : 0 ≤ ∑ i : Fin D₀, MvPolynomial.eval v (polyOfVec (fg.1 i)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h2nn : 0 ≤ ∑ j : Fin D₁, MvPolynomial.eval v (polyOfVec (fg.2 j)) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h10 : ∑ i : Fin D₀, MvPolynomial.eval v (polyOfVec (fg.1 i)) ^ 2 = 0 := by nlinarith
      have h20 : ∑ j : Fin D₁, MvPolynomial.eval v (polyOfVec (fg.2 j)) ^ 2 = 0 := by nlinarith
      exact ⟨fun i ↦ sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1
          h10 i (Finset.mem_univ i)), fun j ↦ sq_eq_zero_iff.1
        ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 h20 j (Finset.mem_univ j))⟩
    have hzero {d} (u : B3 d) (hu : ∀ v ∈ box, MvPolynomial.eval v (polyOfVec u) = 0) : u = 0 := by
      have hp0 : polyOfVec u = 0 := MvPolynomial.funext_set
        (fun _ : Fin 3 ↦ Set.Ioo (-1 / 4 : ℝ) (1 / 4)) (fun _ ↦ Set.Ioo_infinite (by norm_num))
        fun v hv ↦ by rw [map_zero]; exact hu v hv
      rw [← vecOfPoly_polyOfVec u, hp0]; ext α; simp [vecOfPoly]
    exact Prod.ext (funext fun i ↦ hzero _ fun v hv ↦ (hbox v hv).1 i)
      (funext fun j ↦ hzero _ fun v hv ↦ (hbox v hv).2 j)
  have hmem_range {k₀ k₁ : ℕ} (f : Fin k₀ → Mv3 ℝ) (g : Fin k₁ → Mv3 ℝ)
      (hf : ∀ i, (f i).totalDegree ≤ r' + 1) (hg : ∀ j, (g j).totalDegree ≤ r') :
      vop ((∑ i, f i ^ 2) + (∑ j, g j ^ 2) * ellipMvR) ∈ Set.range Φ := by
    obtain ⟨w₀, hw₀⟩ := caratheodory_sos (r' + 1) k₀ f hf
    obtain ⟨w₁, hw₁⟩ := caratheodory_sos r' k₁ g hg
    exact ⟨(w₀, w₁), by dsimp only [Φ, Φpoly]; rw [← hw₀, ← hw₁]⟩
  have hQ_cone (t : ℝ) (ht : 0 ≤ t) {x : B3 (2 * (r' + 1))} (hx : x ∈ Set.range Φ) :
      t • x ∈ Set.range Φ := by
    rcases hx with ⟨fg, rfl⟩; exact ⟨Real.sqrt t • fg, by rw [hΦ_hom, Real.sq_sqrt ht]⟩
  have hQ_conv : Convex ℝ (Set.range Φ) := fun _ hx _ hy _ _ ha hb _ ↦ by
    rcases hQ_cone _ ha hx with ⟨fg₁, h1⟩; rcases hQ_cone _ hb hy with ⟨fg₂, h2⟩; rw [← h1, ← h2]
    let F₁ := Fin.addCases (motive := fun _ : Fin (D₀ + D₀) ↦ Mv3 ℝ)
      (fun a ↦ polyOfVec (fg₁.1 a)) (fun b ↦ polyOfVec (fg₂.1 b))
    let F₂ := Fin.addCases (motive := fun _ : Fin (D₁ + D₁) ↦ Mv3 ℝ)
      (fun a ↦ polyOfVec (fg₁.2 a)) (fun b ↦ polyOfVec (fg₂.2 b))
    rw [show Φ fg₁ + Φ fg₂ = vop ((∑ i, F₁ i ^ 2) + (∑ j, F₂ j ^ 2) * ellipMvR) by
      rw [Fin.sum_univ_add (a := D₀) (b := D₀), Fin.sum_univ_add (a := D₁) (b := D₁)]
      simp only [F₁, F₂, Fin.addCases_left, Fin.addCases_right]
      ext α; rw [Pi.add_apply]; dsimp only [Φ, vop, Φpoly, vecOfPoly]
      rw [add_mul, mvCoeff_add, mvCoeff_add, mvCoeff_add, mvCoeff_add, mvCoeff_add]; ring]
    exact hmem_range F₁ F₂
      (fun i ↦ Fin.addCases (motive := fun i ↦ (F₁ i).totalDegree ≤ r' + 1)
        (fun _ ↦ by simp only [F₁, Fin.addCases_left]; exact totalDegree_polyOfVec_le _)
        (fun _ ↦ by simp only [F₁, Fin.addCases_right]; exact totalDegree_polyOfVec_le _) i)
      (fun j ↦ Fin.addCases (motive := fun j ↦ (F₂ j).totalDegree ≤ r')
        (fun _ ↦ by simp only [F₂, Fin.addCases_left]; exact totalDegree_polyOfVec_le _)
        (fun _ ↦ by simp only [F₂, Fin.addCases_right]; exact totalDegree_polyOfVec_le _) j)
  have hm_deg : motzkinMvR.totalDegree ≤ 2 * (r' + 1) := by
    have h1 := totalDegree_toMvPolyC_le motzkinPoly; rw [toMvPolyC_motzkinPoly] at h1
    exact (Finset.sup_le fun α hα ↦ MvPolynomial.le_totalDegree <| by
      rw [MvPolynomial.mem_support_iff] at hα ⊢
      simp [MvPolynomial.coeff_map, Complex.ofRealHom_eq_coe, hα]).trans
      (h1.trans (algebraicDegree_motzkinPoly_le.trans (by omega)))
  have hm_not : vop motzkinMvR ∉ Set.range Φ := fun ⟨fg, hfg⟩ ↦
    not_motzkinMvR_eq_quad (fun i ↦ polyOfVec (fg.1 i)) (fun j ↦ polyOfVec (fg.2 j)) (by
      change motzkinMvR = Φpoly fg
      rw [← polyOfVec_vecOfPoly hm_deg, ← polyOfVec_vecOfPoly (hΦpoly_deg fg)]
      exact congrArg polyOfVec hfg.symm)
  obtain ⟨f, u, hf_lt, hu_lt⟩ := geometric_hahn_banach_closed_point hQ_conv
    (isClosed_range_homog_sq Φ hΦ_cont hΦ_hom hΦ_ker) hm_not
  have hQ_nn : ∀ w ∈ Set.range Φ, 0 ≤ -f w := fun w hw ↦ by
    by_contra hlt; push Not at hlt; have hfw : 0 < f w := by linarith
    let t : ℝ := max 0 ((u + 1) / f w)
    have htw := hf_lt (t • w) (hQ_cone t (le_max_left _ _) hw); rw [map_smul, smul_eq_mul] at htw
    have := (div_mul_cancel₀ (u + 1) hfw.ne').symm.trans_le
      (mul_le_mul_of_nonneg_right (le_max_right 0 ((u + 1) / f w)) hfw.le); linarith
  have hm_neg : -f (vop motzkinMvR) < 0 := by
    have h0 := hf_lt 0 ⟨0, by ext α; simp [Φ, vop, Φpoly, polyOfVec, vecOfPoly]⟩
    rw [map_zero] at h0; linarith
  let y₀ : Multiset (Fin 1 → ℤ) → ℂ := fun α ↦ if harmonicDegree α ≤ 1 then
      ⟨-f (vop (mvPolyRe (monomialToMvC α))), -f (vop (mvPolyIm (monomialToMvC α)))⟩ else 0
  have hy₀H : IsHermitianSeq y₀ := by
    rw [isHermitianSeq_def]; intro α
    by_cases hα : harmonicDegree α ≤ 1
    · have hα' : harmonicDegree (α.map (-·)) ≤ 1 := by rwa [harmonicDegree_map_neg]
      have hre : mvPolyRe (monomialToMvC (α.map (-·))) = mvPolyRe (monomialToMvC α) := by
        rw [monomialToMvC_map_neg hα]; ext β; simp [coeff_mvPolyRe, MvPolynomial.coeff_map]
      have him : mvPolyIm (monomialToMvC (α.map (-·))) = -mvPolyIm (monomialToMvC α) := by
        rw [monomialToMvC_map_neg hα]; ext β; simp [coeff_mvPolyIm, MvPolynomial.coeff_map]
      have hvn : vop (-mvPolyIm (monomialToMvC α)) = -vop (mvPolyIm (monomialToMvC α)) := by
        ext β; simp [vop, vecOfPoly]
      simp only [y₀, ite_eq_left hα, ite_eq_left hα', hre, him, hvn, map_neg]
      exact Complex.ext rfl (by simp)
    · have hα' : ¬ harmonicDegree (α.map (-·)) ≤ 1 := by rwa [harmonicDegree_map_neg]
      simp [y₀, hα]
  have hriesz_eq (p : SobolevPoly 1) (hp : p.harmonicDegree ≤ 1) :
      (rieszEval y₀ p).re = -f (vop (mvPolyRe (toMvPolyC p))) := by
    have hre_split : vop (mvPolyRe (toMvPolyC p)) = ∑ α ∈ p.support,
        ((p α).re • vop (mvPolyRe (monomialToMvC α)) -
          (p α).im • vop (mvPolyIm (monomialToMvC α))) := by
      ext β; simp only [vop, vecOfPoly, coeff_mvPolyRe, coeff_mvPolyIm, Finset.sum_apply,
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul, toMvPolyC, Finsupp.sum, MvPolynomial.coeff_sum,
        Complex.re_sum]
      exact Finset.sum_congr rfl fun α _ ↦ by rw [MvPolynomial.coeff_C_mul, Complex.mul_re]
    rw [hre_split, map_sum, ← Finset.sum_neg_distrib, rieszEval_def, Finsupp.sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun α hα ↦ ?_
    rw [map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    simp only [y₀, ite_eq_left (SobolevPoly.harmonicDegree_le_iff.1 hp α hα), Complex.mul_re]; ring
  have hy₀Q : ∀ p ∈ quadModule 1 1 (r' + 1) 1, 0 ≤ (rieszEval y₀ p).re := fun p hp ↦ by
    obtain ⟨_, _, f₁, g₁, hf₁, hg₁, heq⟩ := quadModule_to_mvPolyR hp
    rw [hriesz_eq p (harmonicDegree_le_of_mem_quadModule hp), heq, mvPolyRe_map_ofReal]
    exact hQ_nn _ (hmem_range f₁ g₁ hf₁ hg₁)
  have hy₀M : (rieszEval y₀ motzkinPoly).re < 0 := by
    rw [hriesz_eq motzkinPoly harmonicDegree_motzkinPoly_le, toMvPolyC_motzkinPoly,
      mvPolyRe_map_ofReal]; exact hm_neg
  have hy₀0_pos : 0 < (y₀ 0).re := by
    rcases eq_or_lt_of_le (rieszEval_zero_re_nonneg_of_quadModule hy₀Q) with h0 | hpos
    · exfalso; have hzero : rieszEval y₀ motzkinPoly = 0 := by
        rw [rieszEval_def, Finsupp.sum]; refine Finset.sum_eq_zero fun α hα ↦ ?_
        have hbd := norm_rieszEval_le_of_quadModule hy₀H hy₀Q
          ((SobolevPoly.algebraicDegree_le_iff.1 algebraicDegree_motzkinPoly_le α hα).trans
            (by omega)) (SobolevPoly.harmonicDegree_le_iff.1 harmonicDegree_motzkinPoly_le α hα)
        rw [← h0] at hbd; rw [norm_le_zero_iff.1 hbd, mul_zero]
      rw [hzero, Complex.zero_re] at hy₀M; exact lt_irrefl 0 hy₀M
    · exact hpos
  let t : ℝ := (y₀ 0).re
  refine ⟨fun a ↦ ((t⁻¹ : ℝ) : ℂ) * y₀ a, isHermitianSeq_smul t⁻¹ hy₀H, fun p hp ↦ by
      rw [rieszEval_smul_seq, Complex.re_ofReal_mul]
      exact mul_nonneg (inv_nonneg.2 hy₀0_pos.le) (hy₀Q p hp), ?_, by
    rw [rieszEval_smul_seq, Complex.re_ofReal_mul]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hy₀0_pos) hy₀M⟩
  dsimp only; rw [show y₀ 0 = (t : ℂ) from Complex.ext rfl (isHermitianSeq_im_zero hy₀H),
    ← Complex.ofReal_mul, inv_mul_cancel₀ hy₀0_pos.ne', Complex.ofReal_one]
private def motzkinLin (w : Fin motzkinCard → ℂ) : ℝ :=
  (∑ i : Fin motzkinCard, motzkinPoly (motzkinIndex i) * w i).re
private lemma motzkinLin_eq_rieszEval (y : Multiset (Fin 1 → ℤ) → ℂ) :
    motzkinLin (fun i ↦ y (motzkinIndex i)) = (rieszEval y motzkinPoly).re := by
  dsimp only [motzkinLin]; rw [rieszEval_def, Finsupp.sum]; congr 1
  have hsupp : motzkinPoly.support ⊆ monomialIndexFinset 1 6 1 :=
    support_subset_monomialIndexFinset_of_inPolySubspace
      (inPolySubspace_iff.2 ⟨algebraicDegree_motzkinPoly_le, harmonicDegree_motzkinPoly_le⟩)
  rw [show ∑ i : Fin motzkinCard, motzkinPoly (motzkinIndex i) * y (motzkinIndex i) =
      ∑ a ∈ monomialIndexFinset 1 6 1, motzkinPoly a * y a by
    rw [← Finset.sum_coe_sort (monomialIndexFinset 1 6 1)]
    exact Equiv.sum_comp (monomialIndexFinset 1 6 1).equivFin.symm
      (fun a : ↥(monomialIndexFinset 1 6 1) ↦ motzkinPoly a.1 * y a.1)]
  exact (Finset.sum_subset hsupp fun α _ hα ↦ by simp [Finsupp.notMem_support_iff.1 hα]).symm
private lemma motzkinLin_nonneg_of_mem_sobolevMomentConeReal {w : Fin motzkinCard → ℂ}
    (hw : w ∈ sobolevMomentConeReal 1 1 motzkinCard motzkinIndex) : 0 ≤ motzkinLin w := by
  rw [sobolevMomentConeReal_eq_fourierMomentConeReal, mem_fourierMomentConeReal_iff] at hw
  rcases hw with ⟨ν, _, _, hν⟩
  rw [show w = fun i ↦ fourierMomentReal 1 ν (motzkinIndex i) from funext hν,
    motzkinLin_eq_rieszEval, rieszEval_fourierMomentReal,
    show (fun c : LpReal 1 ↦ evalFourierPoly motzkinPoly (c : lp (fun _ : Fin 1 → ℤ ↦ ℂ) 2)) =
      fun c ↦ (evalRealPoly motzkinPoly c : ℂ) from
      funext fun c ↦ (isHermitianPoly_motzkinPoly.ofReal_evalRealPoly c).symm,
    integral_complex_ofReal, Complex.ofReal_re]
  exact setIntegral_nonneg (measurableSet_fourierEllipsoidReal 1 1)
    fun c _ ↦ evalRealPoly_motzkinPoly_nonneg c

/-- **Strict gap on normalized slices (Proposition 7 sharpness)**: for every relaxation order
`r ≥ 3`, the normalized outer moment slice strictly contains the exact Sobolev moment slice and
their Hausdorff distance is strictly positive. -/
theorem propSeven_normalized_strict_gap {r : ℕ} (hr : 3 ≤ r) :
    sobolevMomentSlice 1 1 motzkinCard motzkinIndex motzkinZeroIdx ⊂
      outerMomentSlice 1 1 motzkinCard r 1 motzkinIndex motzkinZeroIdx ∧
    0 < Metric.hausdorffDist (sobolevMomentSlice 1 1 motzkinCard motzkinIndex motzkinZeroIdx)
      (outerMomentSlice 1 1 motzkinCard r 1 motzkinIndex motzkinZeroIdx) := by
  let S := sobolevMomentSlice 1 1 motzkinCard motzkinIndex motzkinZeroIdx
  let T := outerMomentSlice 1 1 motzkinCard r 1 motzkinIndex motzkinZeroIdx
  obtain ⟨y, hyH, hyQ, hy0, hyM⟩ := exists_separating_seq_motzkin hr
  let v : Fin motzkinCard → ℂ := fun i ↦ y (motzkinIndex i)
  have hv_outer : v ∈ T := mem_outerMomentSlice_iff.2 ⟨mem_outerMomentCone_iff.2
    ⟨y, hyH, hyQ, fun _ ↦ rfl⟩, by simp [v, motzkinIndex_motzkinZeroIdx, hy0]⟩
  have hv_not : v ∉ S := fun hv ↦ by
    have hnn := motzkinLin_nonneg_of_mem_sobolevMomentConeReal (mem_sobolevMomentSlice_iff.1 hv).1
    rw [motzkinLin_eq_rieszEval] at hnn; linarith
  have hsub : S ⊆ T := sobolevMomentSlice_subset_outerMomentSlice 1 1 motzkinCard r 1 _ _
  have hssub : S ⊂ T := Set.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hv_not (heq ▸ hv_outer)⟩
  have hS := isCompact_sobolevMomentSlice (n := 1) (m := 1) motzkinIndex_motzkinZeroIdx
  have hT := isCompact_outerMomentSlice (n := 1) (m := 1) (r := r) (ρ := 1)
    motzkinIndex_motzkinZeroIdx (by rw [indexAlgDegree_motzkinIndex]; omega)
    (by rw [indexHarmDegree_motzkinIndex])
  have hSne := nonempty_sobolevMomentSlice (n := 1) (m := 1) motzkinIndex_motzkinZeroIdx
  have hfin := Metric.hausdorffEDist_ne_top_of_nonempty_of_bounded hSne (hSne.mono hsub)
    hS.isBounded hT.isBounded
  exact ⟨hssub, lt_of_le_of_ne Metric.hausdorffDist_nonneg
    (Ne.symm (mt (hS.isClosed.hausdorffDist_zero_iff_eq hT.isClosed hfin).1 hssub.ne))⟩

/-- **Compiling erratum witness for Proposition 7 (unnormalized cones)**: for EVERY relaxation order
`r : ℕ`, the extended Hausdorff distance between the unnormalized Sobolev moment cone and the
unnormalized outer moment cone on `motzkinIndex` (`n = 1`, `m = 1`, `r_A = 6`, `ρ_A = 1`) is `⊤`. -/
theorem propSeven_unnormalized_hausdorffEdist_eq_top (r : ℕ) :
    Metric.hausdorffEDist (sobolevMomentConeReal 1 1 motzkinCard motzkinIndex)
      (outerMomentCone 1 1 motzkinCard r 1 motzkinIndex) = ⊤ := by
  let K₀ := sobolevMomentConeReal 1 1 motzkinCard motzkinIndex
  let K₁ := outerMomentCone 1 1 motzkinCard r 1 motzkinIndex
  obtain ⟨y, hyH, hyQ, _, hyM⟩ := exists_separating_seq_motzkin (le_max_right r 3)
  let v : Fin motzkinCard → ℂ := fun i ↦ y (motzkinIndex i)
  have hv_neg : motzkinLin v < 0 := by rwa [motzkinLin_eq_rieszEval]
  let C : ℝ := ∑ i : Fin motzkinCard, ‖motzkinPoly (motzkinIndex i)‖
  have hlin_bd (u : Fin motzkinCard → ℂ) : |motzkinLin u| ≤ C * ‖u‖ := by
    dsimp only [motzkinLin, C]; rw [Finset.sum_mul]
    exact (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_le_pi_norm u i) (norm_nonneg _)))
  have hC_pos : 0 < C := lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun h0 ↦ by
    have := hlin_bd v; rw [← h0, zero_mul] at this; linarith [abs_pos.2 hv_neg.ne]
  have hlower (t : ℝ) (ht : 0 < t) :
      ENNReal.ofReal (t * (-motzkinLin v) / C) ≤ Metric.hausdorffEDist K₀ K₁ := by
    have htv : t • v ∈ K₁ := outerMomentCone_anti (le_max_left r 3) le_rfl motzkinIndex
      (mem_outerMomentCone_iff.2 ⟨fun a ↦ (t : ℂ) * y a, isHermitianSeq_smul t hyH, fun p hp ↦ by
        rw [rieszEval_smul_seq, Complex.re_ofReal_mul]; exact mul_nonneg ht.le (hyQ p hp),
        fun i ↦ by simp [v, Complex.real_smul]⟩)
    rw [Metric.hausdorffEDist_comm]
    refine le_trans ?_ (Metric.infEDist_le_hausdorffEDist_of_mem htv)
    rw [Metric.le_infEDist]; intro w hw; rw [edist_dist]; refine ENNReal.ofReal_le_ofReal ?_
    have hw_nn := motzkinLin_nonneg_of_mem_sobolevMomentConeReal hw
    have hdiff : motzkinLin (w - t • v) = motzkinLin w - t * motzkinLin v := by
      simp only [motzkinLin, Pi.sub_apply, Pi.smul_apply, Complex.real_smul, mul_sub,
        Finset.sum_sub_distrib, Complex.sub_re]; congr 1
      rw [show ∑ i, motzkinPoly (motzkinIndex i) * ((t : ℂ) * v i) =
          (t : ℂ) * ∑ i, motzkinPoly (motzkinIndex i) * v i by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, Complex.re_ofReal_mul]
    have hbd := hlin_bd (w - t • v); rw [hdiff] at hbd
    rw [dist_comm, dist_eq_norm]
    exact (div_le_iff₀ hC_pos).2 (by linarith [le_abs_self (motzkinLin w - t * motzkinLin v)])
  rw [eq_top_iff]; by_contra hlt
  have hne : Metric.hausdorffEDist K₀ K₁ ≠ ⊤ := fun htop ↦ hlt (by rw [htop])
  let R := (Metric.hausdorffEDist K₀ K₁).toReal; let t := (R + 1) * C / (-motzkinLin v)
  have hle := hlower t (div_pos (mul_pos (by linarith [ENNReal.toReal_nonneg (a :=
    Metric.hausdorffEDist K₀ K₁)]) hC_pos) (by linarith))
  rw [show t * (-motzkinLin v) / C = R + 1 by
      dsimp only [t]; rw [div_mul_cancel₀ _ (by linarith), mul_div_cancel_right₀ _ hC_pos.ne'],
    ← ENNReal.ofReal_toReal hne, ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hle
  linarith

/-- Direct falsification of the unnormalized Proposition 7 bound (line 278) for every `r : ℕ`. -/
theorem propSeven_unnormalized_bound_false (r : ℕ) :
    ¬ (Metric.hausdorffEDist (sobolevMomentConeReal 1 1 motzkinCard motzkinIndex)
        (outerMomentCone 1 1 motzkinCard r 1 motzkinIndex) ≤
      ENNReal.ofReal (9 * (2 * 1 + 1 : ℝ) ^ 1 * (6 : ℝ) ^ 2 / (r : ℝ) ^ 2)) := by
  rw [propSeven_unnormalized_hausdorffEdist_eq_top r]; exact not_le.2 ENNReal.ofReal_lt_top
end MotzkinCounterexample
end Papers.arxiv_2401_07734
