module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott McCullough, Georgios Tsikalas, "The
   complete Pick property for pairs of kernels and Shimorin's factorization", arXiv:2405.16319,
   https://arxiv.org/abs/2405.16319v3, DOI: https://doi.org/10.1112/jlms.70325. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Choose.Multinomial
public import Papers.arxiv_2405_16319.Defs

import Papers.arxiv_2405_16319.Caratheodory.MasterCert
import Papers.arxiv_2405_16319.HolomorphicDomains
import Papers.arxiv_2405_16319.Reformulation.CoeffIdentity
import TauCeti.Analysis.Normed.Ring.InfiniteSum
import TauCeti.Analysis.SpecificLimits.Normed

/-!
# Bergman-Like Diagonal Kernels and Cubic Counterexample Ingredients

Bergman-like diagonal holomorphic kernels, coefficient inequalities, master-certificate formulas,
sub-unit domains, contractive row-multiplier characterizations, and univariate cubic counterexample
ingredients from Sections 6.2 and 7.2 of McCullough and Tsikalas, *"The complete Pick property for
pairs of kernels and Shimorin's factorization"* (`arXiv:2405.16319v3`), proved under standard Lean
axioms.

## Main declarations
* **Product Bergman-like** (Example 6.6 (finallyanex), Eq. (6.3) (mt-mfb)):
  `prodBergmanKernel`, `prodBergmanCoeff`, `isNormalizedDiagHolomorphicKernelOn_prodBergmanKernel`,
  `prodBergmanCoeff_le_mul_sub_single`, `masterCertCoeff_prodBergmanCoeff_single`,
  `masterCertCoeff_prodBergmanCoeff_of_two_le`, `diagSeriesKernel_masterCertCoeff_prodBergmanCoeff`,
  `diagUnitDomain_masterCertCoeff_prodBergmanCoeff`, `prodBergmanRowCLM`,
  `posSemidef_one_sub_prodBergman_mul_iff_multiplierDefectKernel`,
  `isContractiveMultiplier_prodBergmanRowCLM_iff`.
* **Ball Bergman-like** (Example 6.8 (finallyanex2), Eq. (6.4) (Ba), Eq. (6.5) (Ba:2)):
  `ballBergmanKernel`, `ballBergmanCoeff`, `isNormalizedDiagHolomorphicKernelOn_ballBergmanKernel`,
  `ballBergmanDefectSeq`, `ballBergmanDefectKernel`, `posSemidef_ballBergmanDefectKernel`,
  `ballBergmanKernel_eq_one_sub_div`, `ballBergmanCoeff_le_mul_sum_sub_single`,
  `masterCertCoeff_ballBergmanCoeff_single`, `masterCertCoeff_ballBergmanCoeff_of_two_le`,
  `diagSeriesKernel_masterCertCoeff_ballBergmanCoeff`,
  `diagUnitDomain_masterCertCoeff_ballBergmanCoeff`, `ballBergmanRowCLM`,
  `isContractiveMultiplier_ballBergmanRowCLM_iff`.
* **Cubic counterexample**: `cubicCounterKernel`, `szegoThreeFinOne`,
  `cubicCounterSeq`, `cubicCounterCoeff`, `isNormalizedDiagHolomorphicKernelOn_cubicCounterKernel`,
  `isNormalizedDiagHolomorphicKernelOn_szegoThreeFinOne`, `isCompletePickKernel_szegoThreeFinOne`,
  `posSemidef_szegoThreeFinOne_div_cubicCounterKernel`, `posSemidef_szegoThreeFinOne_div_self`,
  `ball_one_third_subset_diagUnitDomain_cubicCounter`, `masterCertKernel_cubicCounterCoeff_ne_zero`,
  `not_posSemidef_szegoThreeFinOne_div_masterCertKernel`.

## Source correspondence
`The_complete_Pick_property_for_pairs_of_kernels_and_`
`Shimorins_factorization.tex`: Example 6.6 (finallyanex), Eq. (6.3) (mt-mfb), Eq. (6.4) (Ba),
Eq. (6.5) (Ba:2) (lines 2275–2368); Proposition 7.4 (necbutnotsuf)
(lines 2488–2514).

## Formalization Notes
None.
-/

public section
noncomputable section
namespace Papers.arxiv_2405_16319
open Complex Filter InnerProductSpace Matrix Metric RKHS Set Topology
open scoped ComplexConjugate ComplexOrder InnerProductSpace MatrixOrder Nat

/-! ### 1. Shared Combinatorial, Series, and Row-Multiplier Helpers -/
section Helpers
private lemma choose_add_succ_le_mul_choose (k n : ℕ) :
    Nat.choose (n + (k + 1)) k ≤ (k + 1) * Nat.choose (n + k) k := by
  induction k generalizing n with
  | zero => simp
  | succ k ihk =>
    induction n with
    | zero =>
      rw [Nat.zero_add, Nat.zero_add, Nat.choose_self, mul_one,
        show k + 1 + 1 = (k + 1) + 1 from rfl, Nat.choose_succ_succ, Nat.choose_self]
      have h0 := ihk 0; simp only [Nat.zero_add, Nat.choose_self, mul_one] at h0; omega
    | succ n ihn =>
      conv_lhs => rw [show n + 1 + (k + 1 + 1) = (n + (k + 1) + 1) + 1 by omega,
        Nat.choose_succ_succ]
      conv_rhs => rw [show n + 1 + (k + 1) = (n + k + 1) + 1 by omega, Nat.choose_succ_succ,
        Nat.mul_add]
      refine Nat.add_le_add ?_ (by simpa [Nat.add_assoc] using ihn)
      calc Nat.choose (n + (k + 1) + 1) k
          = Nat.choose (n + 1 + (k + 1)) k := by
              rw [show n + (k + 1) + 1 = n + 1 + (k + 1) by omega]
        _ ≤ (k + 1) * Nat.choose (n + 1 + k) k := ihk (n + 1)
        _ ≤ (k + 1 + 1) * Nat.choose (n + k + 1) k := by
            rw [show n + 1 + k = n + k + 1 by omega]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
private lemma choose_add_le_mul_choose_pred {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    Nat.choose (n + m) (m - 1) ≤ m * Nat.choose (n + m - 1) (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [show n + (k + 1) - 1 = n + k by omega] using choose_add_succ_le_mul_choose k n
private lemma hasSum_choose_inv_one_sub_pow {m : ℕ} (hm : 1 ≤ m) {x : ℂ} (hx : ‖x‖ < 1) :
    HasSum (fun n : ℕ ↦ (Nat.choose (n + m - 1) (m - 1) : ℂ) * x ^ n) (((1 - x) ^ m)⁻¹) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have h := hasSum_choose_mul_geometric_of_norm_lt_one k hx; rw [one_div] at h
  exact h.congr_fun fun n ↦ by rw [show n + (k + 1) - 1 = n + k by omega, Nat.add_sub_cancel]
private lemma summable_norm_choose_mul_pow {m : ℕ} (hm : 1 ≤ m) {x : ℂ} (hx : ‖x‖ < 1) :
    Summable fun n : ℕ ↦ ‖(Nat.choose (n + m - 1) (m - 1) : ℂ) * x ^ n‖ :=
  (TauCeti.summable_norm_natCast_mul_pow (K := ℂ) (m - 1)
    (a := fun n ↦ Nat.choose (n + m - 1) (m - 1))
    (fun n ↦ by rw [show n + (m - 1) = n + m - 1 by omega]) (norm_nonneg x) hx).congr
    fun n ↦ by rw [norm_mul, norm_pow]
private lemma prod_mul_conj_pow {g : ℕ} (y : Fin g → ℂ) (a : Fin g → ℕ) :
    (∏ j : Fin g, (y j * starRingEnd ℂ (y j)) ^ a j) =
      ((∏ j : Fin g, ‖y j‖ ^ (2 * a j) : ℝ) : ℂ) := by
  push_cast; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_mul]; push_cast; rfl
private lemma isNormalizedDiagHolomorphicKernelOn_of_hasSum {g : ℕ} {Ω : Set (Fin g → ℂ)}
    {k : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {kc : (Fin g → ℕ) → ℝ} (hopen : IsOpen Ω)
    (hconn : IsPreconnected Ω) (h0 : (0 : Fin g → ℂ) ∈ Ω) (hk0 : kc 0 = 1) (hpos : ∀ a, 0 < kc a)
    (hsum : ∀ z ∈ Ω, ∀ w ∈ Ω, HasSum
      (fun a : Fin g → ℕ ↦ (kc a : ℂ) * ∏ j : Fin g, (z j * starRingEnd ℂ (w j)) ^ a j) (k z w)) :
    IsNormalizedDiagHolomorphicKernelOn Ω k kc := by
  rw [isNormalizedDiagHolomorphicKernelOn_iff, isDiagHolomorphicKernelOn_iff_diagConvDomain]
  refine ⟨⟨hopen, hconn, h0, hpos, fun x hx ↦ ?_, fun z hz w hw ↦ ?_⟩, hk0⟩
  · rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable]
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen x hx
    refine ⟨r, hr, fun y hy ↦ (Complex.reCLM.hasSum (hsum y (hball hy) y (hball hy))).summable.congr
      fun a ↦ ?_⟩
    rw [Complex.reCLM_apply, prod_mul_conj_pow, ← Complex.ofReal_mul, Complex.ofReal_re,
      abs_of_pos (hpos a)]
  · rw [Complex.diagSeriesKernel_def]; exact (hsum z hz w hw).tsum_eq.symm
private lemma single_one_injective {g : ℕ} :
    Function.Injective (fun i : Fin g ↦ Pi.single i (1 : ℕ)) := fun i j hij ↦ by
  by_contra hne; have := congr_fun hij i; simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at this
private lemma multiLen_eq_one_iff_exists_single {g : ℕ} {a : Fin g → ℕ} :
    multiLen a = 1 ↔ ∃ i : Fin g, a = Pi.single i 1 := by
  refine ⟨fun h1 ↦ ?_, fun ⟨i, ha⟩ ↦ ha ▸ multiLen_single i 1⟩
  have hne : a ≠ 0 := by rintro rfl; simp at h1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hne; rw [Pi.zero_apply] at hi
  have hai : a i = 1 := by have := apply_le_multiLen a i; omega
  refine ⟨i, funext fun j ↦ ?_⟩
  by_cases hij : j = i
  · subst hij; simp [hai]
  · simp only [Pi.single_eq_of_ne hij]; by_contra hj
    have hsum : 2 ≤ multiLen a := by
      rw [multiLen_def]
      calc 2 ≤ a i + a j := by omega
        _ = ∑ k ∈ ({i, j} : Finset (Fin g)), a k := (Finset.sum_pair (Ne.symm hij)).symm
        _ ≤ ∑ k : Fin g, a k :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ Nat.zero_le _
    omega
private lemma eq_zero_of_linear_support {g : ℕ} {c : (Fin g → ℕ) → ℝ} (hc0 : c 0 = 0)
    (hc2 : ∀ a, 2 ≤ multiLen a → c a = 0) {a : Fin g → ℕ}
    (ha : a ∉ Finset.univ.image (fun i : Fin g ↦ Pi.single i (1 : ℕ))) : c a = 0 := by
  rcases eq_or_ne (multiLen a) 0 with h0 | hne0
  · rw [multiLen_eq_zero_iff.mp h0, hc0]
  · rcases eq_or_ne (multiLen a) 1 with h1 | hne1
    · obtain ⟨i, rfl⟩ := multiLen_eq_one_iff_exists_single.mp h1
      exact (ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)).elim
    · exact hc2 a (by omega)
private lemma diagSeriesKernel_of_linear_support {g : ℕ} {c : (Fin g → ℕ) → ℝ} {q : Fin g → ℝ}
    (hc0 : c 0 = 0) (hc1 : ∀ i, c (Pi.single i 1) = q i) (hc2 : ∀ a, 2 ≤ multiLen a → c a = 0)
    (z w : Fin g → ℂ) :
    Complex.diagSeriesKernel c z w = ∑ i : Fin g, (q i : ℂ) * (z i * starRingEnd ℂ (w i)) := by
  classical
  rw [Complex.diagSeriesKernel_def,
    tsum_eq_sum (s := Finset.univ.image (fun i : Fin g ↦ Pi.single i (1 : ℕ)))]
  · rw [Finset.sum_image fun i _ j _ hij ↦ single_one_injective hij]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hc1 i, Finset.prod_eq_single i (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
  · intro a ha; rw [eq_zero_of_linear_support hc0 hc2 ha, Complex.ofReal_zero, zero_mul]
private lemma diagUnitDomain_of_linear_support {g : ℕ} {c : (Fin g → ℕ) → ℝ} {q : Fin g → ℝ}
    (hc0 : c 0 = 0) (hc1 : ∀ i, c (Pi.single i 1) = q i) (hc2 : ∀ a, 2 ≤ multiLen a → c a = 0) :
    diagUnitDomain c = {z : Fin g → ℂ | ∑ i : Fin g, q i * ‖z i‖ ^ 2 < 1} := by
  classical
  let S : Finset (Fin g → ℕ) := Finset.univ.image (fun i : Fin g ↦ Pi.single i (1 : ℕ))
  have hconv : Complex.diagConvDomain c = Set.univ := by
    ext x; simp only [Set.mem_univ, iff_true, Complex.diagConvDomain_eq_setOf_exists_ball_summable]
    refine ⟨1, one_pos, fun y _ ↦ summable_of_ne_finset_zero (s := S) fun a ha ↦ ?_⟩
    rw [eq_zero_of_linear_support hc0 hc2 ha, abs_zero, zero_mul]
  ext z; rw [mem_diagUnitDomain_iff, hconv]
  change True ∧ (∑' a : Fin g → ℕ,
      if a = 0 then (0 : ℝ) else c a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j)) < 1 ↔
    ∑ i : Fin g, q i * ‖z i‖ ^ 2 < 1
  have htsum : (∑' a : Fin g → ℕ, if a = 0 then (0 : ℝ) else c a * ∏ j : Fin g, ‖z j‖ ^ (2 * a j)) =
      ∑ i : Fin g, q i * ‖z i‖ ^ 2 := by
    rw [tsum_eq_sum (s := S)]
    · rw [Finset.sum_image fun i _ j _ hij ↦ single_one_injective hij]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hne0 : Pi.single i (1 : ℕ) ≠ (0 : Fin g → ℕ) := fun h ↦ by
        have := congr_fun h i; simp at this
      rw [ite_eq_right_iff.mpr fun h ↦ (hne0 h).elim, hc1 i, Finset.prod_eq_single i
        (fun j _ hji ↦ by simp [Pi.single_eq_of_ne hji])
        (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
    · intro a ha; split_ifs; exacts [rfl, by rw [eq_zero_of_linear_support hc0 hc2 ha, zero_mul]]
  rw [true_and, htsum]
private lemma posSemidef_rankOne_conj {X : Type*} (f : X → ℂ) :
    Matrix.PosSemidef fun z w ↦ f z * conj (f w) := by
  have heq : (fun z w ↦ star (star (f z)) * star (f w)) = fun z w ↦ f z * conj (f w) := by
    ext z w; simp [RCLike.star_def]
  exact heq ▸ TauCeti.posSemidef_rankOne (fun z ↦ star (f z))
private def weightedRowVec {g : ℕ} (q : Fin g → ℝ) (z : Fin g → ℂ) : EuclideanSpace ℂ (Fin g) :=
  WithLp.toLp 2 fun i : Fin g ↦ (Real.sqrt (q i) : ℂ) * starRingEnd ℂ (z i)
private lemma inner_weightedRowVec {g : ℕ} {q : Fin g → ℝ} (hq : ∀ i, 0 ≤ q i) (z w : Fin g → ℂ) :
    ⟪weightedRowVec q z, weightedRowVec q w⟫_ℂ =
      ∑ i : Fin g, (q i : ℂ) * (z i * starRingEnd ℂ (w i)) := by
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [weightedRowVec, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]
  have hsq : (Real.sqrt (q i) : ℂ) * (Real.sqrt (q i) : ℂ) = (q i : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hq i)]
  linear_combination z i * starRingEnd ℂ (w i) * hsq
private lemma adjoint_innerSL_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] (u : E) (c : ℂ) : (innerSL ℂ u).adjoint c = c • u :=
  ext_inner_left ℂ fun v ↦ by
    rw [ContinuousLinearMap.adjoint_inner_right, inner_smul_right, RCLike.inner_apply]
    change c * starRingEnd ℂ ⟪u, v⟫_ℂ = c * ⟪v, u⟫_ℂ; rw [inner_conj_symm]
private lemma posSemidef_one_sub_weighted_iff_multiplierDefectKernel {g : ℕ} {q : Fin g → ℝ}
    (hq : ∀ i, 0 ≤ q i) (Ω : Set (Fin g → ℂ)) (ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) :
    Matrix.PosSemidef (fun z w : Ω ↦
        (1 - ∑ i : Fin g, (q i : ℂ) * (z.1 i * starRingEnd ℂ (w.1 i))) * ℓ z.1 w.1) ↔
      (multiplierDefectKernel (fun z w : Ω ↦ ℓ z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
        (fun z : Ω ↦ innerSL ℂ (weightedRowVec q z.1))).PosSemidef := by
  rw [← posSemidef_positiveDefiniteKernelOperator_iff']
  have heq : TauCeti.positiveDefiniteKernelOperator (fun z w : Ω ↦
        (1 - ∑ i : Fin g, (q i : ℂ) * (z.1 i * starRingEnd ℂ (w.1 i))) * ℓ z.1 w.1) =
      multiplierDefectKernel (fun z w : Ω ↦ ℓ z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
        (fun z : Ω ↦ innerSL ℂ (weightedRowVec q z.1)) := by
    funext z w; refine ContinuousLinearMap.ext fun c ↦ ?_
    rw [TauCeti.positiveDefiniteKernelOperator_apply, multiplierDefectKernel_apply,
      adjoint_innerSL_apply, map_smul]
    change ((1 - ∑ i : Fin g, (q i : ℂ) * (z.1 i * starRingEnd ℂ (w.1 i))) * ℓ z.1 w.1) * c =
      ℓ z.1 w.1 * c - ℓ z.1 w.1 * (c * ⟪weightedRowVec q z.1, weightedRowVec q w.1⟫_ℂ)
    rw [inner_weightedRowVec hq]; ring
  rw [heq]
end Helpers

/-! ### 2. Product Bergman-Like Kernels on the Unit Polydisc -/
section ProductBergman
variable {g : ℕ}
/-- The product Bergman-like kernel `𝔟_p(z, w) = ∏ i, ((1 - z i * conj (w i)) ^ p i)⁻¹`. -/
def prodBergmanKernel (p : Fin g → ℕ) (z w : Fin g → ℂ) : ℂ :=
  ∏ i : Fin g, ((1 - z i * starRingEnd ℂ (w i)) ^ p i)⁻¹
theorem prodBergmanKernel_def (p : Fin g → ℕ) (z w : Fin g → ℂ) :
    prodBergmanKernel p z w = ∏ i : Fin g, ((1 - z i * starRingEnd ℂ (w i)) ^ p i)⁻¹ := by rfl
@[simp] theorem prodBergmanKernel_apply (p : Fin g → ℕ) (z w : Fin g → ℂ) :
    prodBergmanKernel p z w = ∏ i : Fin g, ((1 - z i * starRingEnd ℂ (w i)) ^ p i)⁻¹ := by rfl
/-- The diagonal power-series coefficients `(𝔟_p)_a = ∏ i, Nat.choose (a i + p i - 1) (p i - 1)`. -/
def prodBergmanCoeff (p : Fin g → ℕ) (a : Fin g → ℕ) : ℝ :=
  ∏ i : Fin g, (Nat.choose (a i + p i - 1) (p i - 1) : ℝ)
theorem prodBergmanCoeff_def (p : Fin g → ℕ) (a : Fin g → ℕ) :
    prodBergmanCoeff p a = ∏ i : Fin g, (Nat.choose (a i + p i - 1) (p i - 1) : ℝ) := by rfl
@[simp] theorem prodBergmanCoeff_zero (p : Fin g → ℕ) : prodBergmanCoeff p 0 = 1 := by
  simp [prodBergmanCoeff]
/-- On each basis multi-index `Pi.single j 1`, `prodBergmanCoeff p = p j` (`∀ i, 1 ≤ p i`). -/
theorem prodBergmanCoeff_single {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i) (j : Fin g) :
    prodBergmanCoeff p (Pi.single j 1) = p j := by
  rw [prodBergmanCoeff_def, Finset.prod_eq_single j
    (fun i _ hij ↦ by simp [Pi.single_eq_of_ne hij]) (fun hj ↦ (hj (Finset.mem_univ j)).elim)]
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' (hp j); simp [hk]
/-- Every coefficient `prodBergmanCoeff p a` is strictly positive whenever `∀ i, 1 ≤ p i`. -/
theorem prodBergmanCoeff_pos {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i) (a : Fin g → ℕ) :
    0 < prodBergmanCoeff p a := by
  rw [prodBergmanCoeff_def]
  exact Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Nat.choose_pos (by have := hp i; omega))
/-- Normalized diagonal holomorphic kernel property of `prodBergmanKernel p` on the polydisc. -/
theorem isNormalizedDiagHolomorphicKernelOn_prodBergmanKernel {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i) :
    IsNormalizedDiagHolomorphicKernelOn {z : Fin g → ℂ | ∀ i, ‖z i‖ < 1}
      (prodBergmanKernel p) (prodBergmanCoeff p) := by
  have hpi : {z : Fin g → ℂ | ∀ i, ‖z i‖ < 1} = Set.univ.pi fun _ ↦ ball (0 : ℂ) 1 := by ext; simp
  refine isNormalizedDiagHolomorphicKernelOn_of_hasSum
    (hpi ▸ isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_ball)
    (hpi ▸ (convex_pi fun _ _ ↦ convex_ball (0 : ℂ) 1).isPreconnected)
    (by simp) (prodBergmanCoeff_zero p) (prodBergmanCoeff_pos hp) fun z hz w hw ↦ ?_
  have hx_lt (i : Fin g) : ‖z i * starRingEnd ℂ (w i)‖ < 1 := by
    rw [norm_mul, RCLike.norm_conj]; nlinarith [hz i, hw i, norm_nonneg (z i), norm_nonneg (w i)]
  have hprod := TauCeti.hasSum_prod_of_summable_norm
    (f := fun (i : Fin g) (n : ℕ) ↦
      (Nat.choose (n + p i - 1) (p i - 1) : ℂ) * (z i * starRingEnd ℂ (w i)) ^ n)
    (s := fun i : Fin g ↦ ((1 - z i * starRingEnd ℂ (w i)) ^ p i)⁻¹)
    (fun i ↦ hasSum_choose_inv_one_sub_pow (hp i) (hx_lt i))
    (fun i ↦ summable_norm_choose_mul_pow (hp i) (hx_lt i))
  rw [prodBergmanKernel_def]
  exact hprod.congr_fun fun a ↦ by
    rw [Finset.prod_mul_distrib, prodBergmanCoeff_def]; push_cast; rfl
/-- Coordinate ratio bound `(𝔟_p)_a ≤ p_j * (𝔟_p)_{a - e_j}` for `Pi.single j 1 ≤ a`. -/
theorem prodBergmanCoeff_le_mul_sub_single {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i) (j : Fin g)
    {a : Fin g → ℕ} (ha : Pi.single j 1 ≤ a) :
    prodBergmanCoeff p a ≤ (p j : ℝ) * prodBergmanCoeff p (a - Pi.single j 1) := by
  classical
  let ej : Fin g → ℕ := Pi.single j 1
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ a j by simpa [ej] using ha j)
  change prodBergmanCoeff p a ≤ (p j : ℝ) * prodBergmanCoeff p (a - ej)
  rw [prodBergmanCoeff_def, prodBergmanCoeff_def,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), ← mul_assoc]
  have herase : (∏ i ∈ Finset.univ.erase j, (Nat.choose ((a - ej) i + p i - 1) (p i - 1) : ℝ)) =
      ∏ i ∈ Finset.univ.erase j, (Nat.choose (a i + p i - 1) (p i - 1) : ℝ) :=
    Finset.prod_congr rfl fun i hi ↦ by simp [ej, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
  rw [herase]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
  rw [hn, show (a - ej) j = n by simp [ej, hn], show n + 1 + p j - 1 = n + p j by omega]
  exact_mod_cast choose_add_le_mul_choose_pred (hp j) n
/-- First-order master certificate coefficients `ϑ_{e_j} = p_j` of `prodBergmanCoeff p`. -/
theorem masterCertCoeff_prodBergmanCoeff_single {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i) (j : Fin g) :
    masterCertCoeff (prodBergmanCoeff p) (Pi.single j 1) = p j := by
  rw [masterCertCoeff_single, prodBergmanCoeff_single hp]
/-- Vanishing of higher-order master certificate coefficients `ϑ_a = 0` (`2 ≤ multiLen a`). -/
theorem masterCertCoeff_prodBergmanCoeff_of_two_le {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i)
    {a : Fin g → ℕ} (ha : 2 ≤ multiLen a) :
    masterCertCoeff (prodBergmanCoeff p) a = 0 := by
  classical
  have hne0 : a ≠ 0 := by rintro rfl; simp at ha
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne0; rw [Pi.zero_apply] at hj
  have hle_a : Pi.single j 1 ≤ a := fun i ↦ by
    by_cases hij : i = j
    · subst hij; simp; omega
    · simp [Pi.single_eq_of_ne hij]
  have hj_mem : Pi.single j 1 ∈ multiBoxProper a := mem_multiBoxProper_iff.mpr
    ⟨hle_a, fun h ↦ by have := congr_fun h j; simp at this, fun h ↦ by
      have := congrArg multiLen h; rw [multiLen_single] at this; omega⟩
  have hnn (b : Fin g → ℕ) : 0 ≤ prodBergmanCoeff p b := (prodBergmanCoeff_pos hp b).le
  have hsingle_le := Finset.single_le_sum
    (f := fun w ↦ masterCertCoeff (prodBergmanCoeff p) w * prodBergmanCoeff p (a - w))
    (fun w _ ↦ mul_nonneg (masterCertCoeff_nonneg hnn w) (hnn _)) hj_mem
  rw [masterCertCoeff_prodBergmanCoeff_single hp j] at hsingle_le
  rw [masterCertCoeff_of_one_lt_multiLen _ (by omega), max_eq_left_iff]
  linarith [prodBergmanCoeff_le_mul_sub_single hp j hle_a]
/-- Master-certificate power series `ϑ(z conj w) = ∑ i, p i * (z i * conj (w i))`. -/
theorem diagSeriesKernel_masterCertCoeff_prodBergmanCoeff {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i)
    (z w : Fin g → ℂ) :
    Complex.diagSeriesKernel (masterCertCoeff (prodBergmanCoeff p)) z w =
      ∑ i : Fin g, (p i : ℂ) * (z i * starRingEnd ℂ (w i)) :=
  diagSeriesKernel_of_linear_support (q := fun i ↦ (p i : ℝ)) (masterCertCoeff_zero _)
    (masterCertCoeff_prodBergmanCoeff_single hp)
    (fun _ ha ↦ masterCertCoeff_prodBergmanCoeff_of_two_le hp ha) z w
/-- Sub-unit domain `Ω_ϑ^1 = {z : Fin g → ℂ | ∑ i, p i * ‖z i‖ ^ 2 < 1}` of `prodBergmanCoeff p`. -/
theorem diagUnitDomain_masterCertCoeff_prodBergmanCoeff {p : Fin g → ℕ} (hp : ∀ i, 1 ≤ p i) :
    diagUnitDomain (masterCertCoeff (prodBergmanCoeff p)) =
      {z : Fin g → ℂ | ∑ i : Fin g, (p i : ℝ) * ‖z i‖ ^ 2 < 1} :=
  diagUnitDomain_of_linear_support (masterCertCoeff_zero _)
    (masterCertCoeff_prodBergmanCoeff_single hp)
    (fun _ ha ↦ masterCertCoeff_prodBergmanCoeff_of_two_le hp ha)
/-- The `1 × g` row-multiplier functional `Φ(z) = [√(p_1) z_1, ..., √(p_g) z_g]`. -/
def prodBergmanRowCLM (p : Fin g → ℕ) (z : Fin g → ℂ) : EuclideanSpace ℂ (Fin g) →L[ℂ] ℂ :=
  innerSL ℂ (weightedRowVec (fun i ↦ (p i : ℝ)) z)
theorem prodBergmanRowCLM_def (p : Fin g → ℕ) (z : Fin g → ℂ) :
    prodBergmanRowCLM p z = innerSL ℂ
      (WithLp.toLp 2 fun i : Fin g ↦ (Real.sqrt (p i) : ℂ) * starRingEnd ℂ (z i)) := by rfl
@[simp] theorem prodBergmanRowCLM_apply (p : Fin g → ℕ) (z : Fin g → ℂ)
    (v : EuclideanSpace ℂ (Fin g)) :
    prodBergmanRowCLM p z v = ∑ i : Fin g, (Real.sqrt (p i) : ℂ) * z i * v.ofLp i := by
  change ⟪weightedRowVec (fun i ↦ (p i : ℝ)) z, v⟫_ℂ = _
  rw [PiLp.inner_apply]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [weightedRowVec, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
/-- Defect-kernel characterization for `prodBergmanRowCLM p` on `Ω`. -/
theorem posSemidef_one_sub_prodBergman_mul_iff_multiplierDefectKernel (p : Fin g → ℕ)
    (Ω : Set (Fin g → ℂ)) (ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) :
    Matrix.PosSemidef (fun z w : Ω ↦
        (1 - ∑ i : Fin g, (p i : ℂ) * (z.1 i * starRingEnd ℂ (w.1 i))) * ℓ z.1 w.1) ↔
      (multiplierDefectKernel (fun z w : Ω ↦ ℓ z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
        (fun z : Ω ↦ prodBergmanRowCLM p z.1)).PosSemidef := by
  rw [show (fun z : Ω ↦ prodBergmanRowCLM p z.1) =
    fun z : Ω ↦ innerSL ℂ (weightedRowVec (fun i ↦ (p i : ℝ)) z.1) from rfl]
  exact posSemidef_one_sub_weighted_iff_multiplierDefectKernel (fun i ↦ Nat.cast_nonneg (p i)) Ω ℓ
/-- Contractivity of `prodBergmanRowCLM p` from `H_ℓ ⊗ ℂ^g` to `H_ℓ`. -/
theorem isContractiveMultiplier_prodBergmanRowCLM_iff {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {Hk Hℓ : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℂ Hk] [CompleteSpace Hk] [RKHS ℂ Hk Ω (EuclideanSpace ℂ (Fin g))]
    [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ] [CompleteSpace Hℓ] [RKHS ℂ Hℓ Ω ℂ]
    (hk : RKHS.kernel Hk = scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) (EuclideanSpace ℂ (Fin g)))
    (hℓ : RKHS.kernel Hℓ = scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) ℂ) (p : Fin g → ℕ) :
    IsContractiveMultiplier Hk Hℓ (fun z : Ω ↦ prodBergmanRowCLM p z.1) ↔
      Matrix.PosSemidef (fun z w : Ω ↦
        (1 - ∑ i : Fin g, (p i : ℂ) * (z.1 i * starRingEnd ℂ (w.1 i))) * ℓ z.1 w.1) := by
  rw [isContractiveMultiplier_iff_posSemidef hk hℓ,
    ← posSemidef_one_sub_prodBergman_mul_iff_multiplierDefectKernel]
end ProductBergman

/-! ### 3. Ball / Drury-Arveson Bergman-Like Kernels on the Euclidean Unit Ball -/
section BallBergman
/-- The ball Bergman-like kernel `𝔟_α(z, w) = ((1 - ∑ i, z i * conj (w i)) ^ α)⁻¹`. -/
def ballBergmanKernel (g : ℕ) (α : ℕ) (z w : Fin g → ℂ) : ℂ :=
  ((1 - ∑ i : Fin g, z i * starRingEnd ℂ (w i)) ^ α)⁻¹
theorem ballBergmanKernel_def (g : ℕ) (α : ℕ) (z w : Fin g → ℂ) :
    ballBergmanKernel g α z w = ((1 - ∑ i : Fin g, z i * starRingEnd ℂ (w i)) ^ α)⁻¹ := by rfl
@[simp] theorem ballBergmanKernel_apply (g : ℕ) (α : ℕ) (z w : Fin g → ℂ) :
    ballBergmanKernel g α z w = ((1 - ∑ i : Fin g, z i * starRingEnd ℂ (w i)) ^ α)⁻¹ := by rfl
/-- Diagonal power-series coefficients `(𝔟_α)_a = choose (|a| + α - 1) (α - 1) * multinomial a`. -/
def ballBergmanCoeff {g : ℕ} (α : ℕ) (a : Fin g → ℕ) : ℝ :=
  ((Nat.choose (multiLen a + α - 1) (α - 1) * Nat.multinomial Finset.univ a : ℕ) : ℝ)
theorem ballBergmanCoeff_def {g : ℕ} (α : ℕ) (a : Fin g → ℕ) :
    ballBergmanCoeff α a =
      ((Nat.choose (multiLen a + α - 1) (α - 1) * Nat.multinomial Finset.univ a : ℕ) : ℝ) := by rfl
@[simp] theorem ballBergmanCoeff_zero {g : ℕ} (α : ℕ) : ballBergmanCoeff (g := g) α 0 = 1 := by
  simp [ballBergmanCoeff, Nat.multinomial]
/-- On each coordinate basis multi-index `Pi.single j 1`, `ballBergmanCoeff α = α` (`1 ≤ α`). -/
theorem ballBergmanCoeff_single {g α : ℕ} (hα : 1 ≤ α) (j : Fin g) :
    ballBergmanCoeff α (Pi.single j 1) = α := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hα; simp [ballBergmanCoeff, Nat.multinomial_single]
/-- Every coefficient `ballBergmanCoeff α a` is strictly positive whenever `1 ≤ α`. -/
theorem ballBergmanCoeff_pos {g α : ℕ} (hα : 1 ≤ α) (a : Fin g → ℕ) :
    0 < ballBergmanCoeff α a := by
  rw [ballBergmanCoeff_def]
  exact Nat.cast_pos.mpr (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.multinomial_pos _ a))
private lemma isOpen_sum_norm_sq_lt {g : ℕ} (R : ℝ) :
    IsOpen {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < R} :=
  isOpen_Iio.preimage (show Continuous fun z : Fin g → ℂ ↦ ∑ i : Fin g, ‖z i‖ ^ 2 by fun_prop)
private lemma convex_sum_norm_sq_lt_one {g : ℕ} :
    Convex ℝ {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < 1} := fun z hz w hw a b ha hb hab ↦ by
  have hcoord (i : Fin g) : ‖a • z i + b • w i‖ ^ 2 ≤ a * ‖z i‖ ^ 2 + b * ‖w i‖ ^ 2 := by
    have h1 := pow_le_pow_left₀ (norm_nonneg _) ((norm_add_le (a • z i) (b • w i)).trans_eq (by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb])) 2
    exact h1.trans (by nlinarith [hab, mul_nonneg (mul_nonneg ha hb) (sq_nonneg (‖z i‖ - ‖w i‖))])
  calc ∑ i : Fin g, ‖a • z i + b • w i‖ ^ 2
      ≤ ∑ i : Fin g, (a * ‖z i‖ ^ 2 + b * ‖w i‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ hcoord i
    _ = a * (∑ i : Fin g, ‖z i‖ ^ 2) + b * (∑ i : Fin g, ‖w i‖ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    _ < 1 := by
        change ∑ i : Fin g, ‖z i‖ ^ 2 < 1 at hz; change ∑ i : Fin g, ‖w i‖ ^ 2 < 1 at hw
        rcases eq_or_lt_of_le ha with rfl | ha_pos <;> nlinarith
private lemma sum_norm_mul_conj_lt {g : ℕ} {R : ℝ} {z w : Fin g → ℂ}
    (hz : ∑ i : Fin g, ‖z i‖ ^ 2 < R) (hw : ∑ i : Fin g, ‖w i‖ ^ 2 < R) :
    ∑ i : Fin g, ‖z i * starRingEnd ℂ (w i)‖ < R := by
  have hle : ∑ i : Fin g, ‖z i * starRingEnd ℂ (w i)‖ ≤
      ((∑ i : Fin g, ‖z i‖ ^ 2) + ∑ i : Fin g, ‖w i‖ ^ 2) / 2 := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]; refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [norm_mul, RCLike.norm_conj]; nlinarith [sq_nonneg (‖z i‖ - ‖w i‖)]
  linarith
/-- Normalized diagonal holomorphic kernel property of `ballBergmanKernel g α` on the unit ball. -/
theorem isNormalizedDiagHolomorphicKernelOn_ballBergmanKernel {g α : ℕ} (hα : 1 ≤ α) :
    IsNormalizedDiagHolomorphicKernelOn {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < 1}
      (ballBergmanKernel g α) (ballBergmanCoeff α) := by
  classical
  refine isNormalizedDiagHolomorphicKernelOn_of_hasSum
    (isOpen_sum_norm_sq_lt 1) convex_sum_norm_sq_lt_one.isPreconnected
    (by simp) (ballBergmanCoeff_zero α) (ballBergmanCoeff_pos hα) fun z hz w hw ↦ ?_
  let u : Fin g → ℂ := fun i ↦ z i * starRingEnd ℂ (w i)
  let s : ℂ := ∑ i : Fin g, u i; let R : ℝ := ∑ i : Fin g, ‖u i‖
  have hR0 : 0 ≤ R := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hR1 : R < 1 := sum_norm_mul_conj_lt hz hw
  have hs1 : ‖s‖ < 1 := (norm_sum_le Finset.univ u).trans_lt hR1
  let F : (Fin g → ℕ) → ℂ := fun a ↦ (ballBergmanCoeff α a : ℂ) * ∏ j : Fin g, u j ^ a j
  let A (n : ℕ) : Finset (Fin g → ℕ) := Finset.piAntidiag Finset.univ n
  have hnorm_sum (n : ℕ) : (∑ a : A n, ‖F a.1‖) =
      (Nat.choose (n + α - 1) (α - 1) : ℝ) * R ^ n := by
    rw [Finset.sum_coe_sort (A n) (fun a ↦ ‖F a‖),
      show R ^ n = (∑ i ∈ Finset.univ, ‖u i‖) ^ n from rfl,
      Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have hlen : multiLen a = n := by rw [multiLen_def]; exact (Finset.mem_piAntidiag.mp ha).1
    simp only [F, ballBergmanCoeff_def, hlen, norm_mul, Complex.norm_real, Real.norm_natCast,
      norm_prod, norm_pow]; push_cast; ring
  have houter : Summable fun n : ℕ ↦ (Nat.choose (n + α - 1) (α - 1) : ℝ) * R ^ n :=
    (TauCeti.summable_norm_natCast_mul_pow (K := ℝ) (α - 1)
      (a := fun n ↦ Nat.choose (n + α - 1) (α - 1))
      (fun n ↦ by rw [show n + (α - 1) = n + α - 1 by omega]) hR0 hR1).congr fun n ↦ by
      rw [Real.norm_natCast]
  have hnorm_summable : Summable (fun p : Σ n : ℕ, A n ↦ ‖F p.2.1‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    exact ⟨fun _ ↦ Summable.of_finite,
      houter.congr fun n ↦ ((tsum_fintype fun a : A n ↦ ‖F a.1‖).trans (hnorm_sum n)).symm⟩
  have hfiber (n : ℕ) :
      HasSum (fun a : A n ↦ F a.1) ((Nat.choose (n + α - 1) (α - 1) : ℂ) * s ^ n) := by
    have hsum_eq : (∑ a : A n, F a.1) = (Nat.choose (n + α - 1) (α - 1) : ℂ) * s ^ n := by
      rw [Finset.sum_coe_sort (A n) F, show s ^ n = (∑ i ∈ Finset.univ, u i) ^ n from rfl,
        Finset.sum_pow_eq_sum_piAntidiag, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have hlen : multiLen a = n := by rw [multiLen_def]; exact (Finset.mem_piAntidiag.mp ha).1
      simp only [F, ballBergmanCoeff_def, hlen]; push_cast; ring
    exact hsum_eq ▸ hasSum_fintype (fun a : A n ↦ F a.1)
  have hsigma : HasSum (fun p : Σ n : ℕ, A n ↦ F p.2.1) (ballBergmanKernel g α z w) :=
    HasSum.sigma_of_hasSum (hasSum_choose_inv_one_sub_pow hα hs1) hfiber
      (Summable.of_norm hnorm_summable)
  let e : (Σ n : ℕ, A n) ≃ (Fin g → ℕ) :=
    ⟨fun p ↦ p.2.1, fun a ↦ ⟨multiLen a, ⟨a, Finset.mem_piAntidiag.mpr
        ⟨(multiLen_def a).symm, fun _ _ ↦ Finset.mem_univ _⟩⟩⟩,
      fun ⟨n, ⟨a, ha⟩⟩ ↦ by
        have hn : multiLen a = n := by rw [multiLen_def]; exact (Finset.mem_piAntidiag.mp ha).1
        subst hn; rfl, fun _ ↦ rfl⟩
  exact e.hasSum_iff.mp hsigma
/-- Nonnegative univariate coefficient sequence `b_n` of `B̃_α`. -/
def ballBergmanDefectSeq (α : ℕ) : ℕ → ℝ
  | 0 => 0 | m + 1 => (α * Nat.choose (m + α - 1) (α - 1) : ℝ) - (Nat.choose (m + α) (α - 1) : ℝ)
@[simp] theorem ballBergmanDefectSeq_zero (α : ℕ) : ballBergmanDefectSeq α 0 = 0 := by rfl
@[simp] theorem ballBergmanDefectSeq_succ (α m : ℕ) : ballBergmanDefectSeq α (m + 1) =
    (α * Nat.choose (m + α - 1) (α - 1) : ℝ) - (Nat.choose (m + α) (α - 1) : ℝ) := by rfl
/-- Every term `ballBergmanDefectSeq α n` is nonnegative whenever `1 ≤ α`. -/
theorem ballBergmanDefectSeq_nonneg {α : ℕ} (hα : 1 ≤ α) (n : ℕ) :
    0 ≤ ballBergmanDefectSeq α n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [ballBergmanDefectSeq_succ, sub_nonneg]; exact_mod_cast choose_add_le_mul_choose_pred hα m
/-- The radial defect kernel `B̃_α(z, w) = ∑' n, b_n * (∑ i, z i * conj (w i)) ^ n`. -/
def ballBergmanDefectKernel (g α : ℕ) (z w : Fin g → ℂ) : ℂ :=
  ∑' n : ℕ, (ballBergmanDefectSeq α n : ℂ) * (∑ i : Fin g, z i * starRingEnd ℂ (w i)) ^ n
theorem ballBergmanDefectKernel_def (g α : ℕ) (z w : Fin g → ℂ) :
    ballBergmanDefectKernel g α z w =
      ∑' n : ℕ, (ballBergmanDefectSeq α n : ℂ) * (∑ i : Fin g, z i * starRingEnd ℂ (w i)) ^ n := by
  rfl
private lemma hasSum_ballBergmanDefectSeq {α : ℕ} (hα : 1 ≤ α) {s : ℂ} (hs : ‖s‖ < 1) :
    HasSum (fun n : ℕ ↦ (ballBergmanDefectSeq α n : ℂ) * s ^ n)
      (1 - ((1 - s) ^ α)⁻¹ * (1 - (α : ℂ) * s)) := by
  have hc := hasSum_choose_inv_one_sub_pow hα hs
  have hshift : HasSum (fun m : ℕ ↦ (Nat.choose (m + α) (α - 1) : ℂ) * s ^ (m + 1))
      (((1 - s) ^ α)⁻¹ - 1) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hc
    simp only [Finset.sum_range_one, zero_add, pow_zero, mul_one, Nat.choose_self, Nat.cast_one]
      at h1
    exact h1.congr_fun fun m ↦ by rw [show m + 1 + α - 1 = m + α by omega]
  have hmul : HasSum (fun m : ℕ ↦ ((α : ℂ) * (Nat.choose (m + α - 1) (α - 1) : ℂ)) * s ^ (m + 1))
      ((α : ℂ) * s * ((1 - s) ^ α)⁻¹) :=
    (hc.mul_left ((α : ℂ) * s)).congr_fun fun m ↦ by rw [pow_succ']; ring
  have h := hmul.sub hshift
  rw [show (α : ℂ) * s * ((1 - s) ^ α)⁻¹ - (((1 - s) ^ α)⁻¹ - 1) =
      1 - ((1 - s) ^ α)⁻¹ * (1 - (α : ℂ) * s) by ring] at h
  rw [← hasSum_nat_add_iff' 1]; simpa using (h.congr_fun fun m ↦ by simp [sub_mul])
/-- Positive semidefiniteness of `ballBergmanDefectKernel g α` on `{z | ∑ ‖z i‖^2 < (α : ℝ)⁻¹}`. -/
theorem posSemidef_ballBergmanDefectKernel {g α : ℕ} (hα : 1 ≤ α) :
    Matrix.PosSemidef fun z w : {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹} ↦
      ballBergmanDefectKernel g α z.1 w.1 := by
  let Ω := {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹}
  let S : Ω → Ω → ℂ := fun z w ↦ ∑ i : Fin g, z.1 i * starRingEnd ℂ (w.1 i)
  have hS_psd : Matrix.PosSemidef S := by
    have heq : S = ∑ i ∈ Finset.univ, fun z w : Ω ↦ z.1 i * conj (w.1 i) := by
      ext z w; simp [S, Finset.sum_apply]
    exact heq ▸ Matrix.posSemidef_sum Finset.univ fun i _ ↦
      posSemidef_rankOne_conj (fun z : Ω ↦ z.1 i)
  have hk_eq : (fun z w : Ω ↦ ballBergmanDefectKernel g α z.1 w.1) =
      TauCeti.powerSeriesKernel (ballBergmanDefectSeq α) S := by
    ext z w; rw [ballBergmanDefectKernel_def, TauCeti.powerSeriesKernel_def]; rfl
  rw [hk_eq]
  refine TauCeti.posSemidef_powerSeriesKernel (ballBergmanDefectSeq_nonneg hα) hS_psd fun z w ↦
    (hasSum_ballBergmanDefectSeq hα ?_).summable
  exact (norm_sum_le Finset.univ _).trans_lt
    ((sum_norm_mul_conj_lt z.2 w.2).trans_le (inv_le_one_of_one_le₀ (by exact_mod_cast hα)))
/-- Identity `1 - 𝔟_α(z, w) * (1 - α ⟨z, w⟩) = B̃_α(z, w)` on `{z | ∑ i, ‖z i‖ ^ 2 < (α : ℝ)⁻¹}`. -/
theorem one_sub_ballBergmanKernel_mul_eq {g α : ℕ} (hα : 1 ≤ α) {z w : Fin g → ℂ}
    (hz : ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹) (hw : ∑ i : Fin g, ‖w i‖ ^ 2 < (α : ℝ)⁻¹) :
    1 - ballBergmanKernel g α z w * (1 - (α : ℂ) * ∑ i : Fin g, z i * starRingEnd ℂ (w i)) =
      ballBergmanDefectKernel g α z w := by
  have hs_lt : ‖∑ i : Fin g, z i * starRingEnd ℂ (w i)‖ < 1 :=
    (norm_sum_le Finset.univ _).trans_lt
      ((sum_norm_mul_conj_lt hz hw).trans_le (inv_le_one_of_one_le₀ (by exact_mod_cast hα)))
  rw [ballBergmanDefectKernel_def, ballBergmanKernel_def]
  exact (hasSum_ballBergmanDefectSeq hα hs_lt).tsum_eq.symm
/-- Analytic factorization `𝔟_α(z, w) = (1 - B̃_α(z, w)) / (1 - α ⟨z, w⟩)`. -/
theorem ballBergmanKernel_eq_one_sub_div {g α : ℕ} (hα : 1 ≤ α) {z w : Fin g → ℂ}
    (hz : ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹) (hw : ∑ i : Fin g, ‖w i‖ ^ 2 < (α : ℝ)⁻¹) :
    ballBergmanKernel g α z w = (1 - ballBergmanDefectKernel g α z w) /
      (1 - (α : ℂ) * ∑ i : Fin g, z i * starRingEnd ℂ (w i)) := by
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  have hs_lt : ‖∑ i : Fin g, z i * starRingEnd ℂ (w i)‖ < (α : ℝ)⁻¹ :=
    (norm_sum_le Finset.univ _).trans_lt (sum_norm_mul_conj_lt hz hw)
  have hmul_lt : ‖(α : ℂ) * ∑ i : Fin g, z i * starRingEnd ℂ (w i)‖ < 1 := by
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_lt_mul_of_pos_left hs_lt hα_pos).trans_eq (mul_inv_cancel₀ hα_pos.ne')
  have hden_ne : 1 - (α : ℂ) * ∑ i : Fin g, z i * starRingEnd ℂ (w i) ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ lt_irrefl (1 : ℝ) (by rwa [← h, norm_one] at hmul_lt)
  rw [← one_sub_ballBergmanKernel_mul_eq hα hz hw, sub_sub_cancel, mul_div_cancel_right₀ _ hden_ne]
private lemma multinomial_univ_eq_sum_sub_single {g : ℕ} {u : Fin g → ℕ} (hu : u ≠ 0) :
    Nat.multinomial Finset.univ u =
      ∑ i ∈ Finset.univ.filter (fun i : Fin g ↦ Pi.single i 1 ≤ u),
        Nat.multinomial Finset.univ (u - Pi.single i 1) := by
  classical
  let P : ℕ := ∏ j : Fin g, (u j)!
  have hP_pos : 0 < P := Finset.prod_pos fun j _ ↦ Nat.factorial_pos (u j)
  refine Nat.eq_of_mul_eq_mul_left hP_pos ?_
  have hlen_pos : 0 < multiLen u := Nat.pos_of_ne_zero (mt multiLen_eq_zero_iff.mp hu)
  have hlhs : P * Nat.multinomial Finset.univ u = (multiLen u)! := by
    rw [multiLen_def]; exact Nat.multinomial_spec Finset.univ u
  rw [hlhs, Finset.mul_sum]
  have hterm (i : Fin g) (hi : Pi.single i 1 ≤ u) :
      P * Nat.multinomial Finset.univ (u - Pi.single i 1) = u i * (multiLen u - 1)! := by
    let ei : Fin g → ℕ := Pi.single i 1
    have hui : 1 ≤ u i := by simpa [ei] using hi i
    have hP_split : P = u i * ∏ j : Fin g, ((u - ei) j)! := by
      dsimp only [P]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
        ← Finset.mul_prod_erase Finset.univ (fun j ↦ ((u - ei) j)!) (Finset.mem_univ i)]
      have herase : (∏ j ∈ Finset.univ.erase i, ((u - ei) j)!) =
          ∏ j ∈ Finset.univ.erase i, (u j)! :=
        Finset.prod_congr rfl fun j hj ↦ by
          simp [ei, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
      rw [herase, ← mul_assoc, Pi.sub_apply, show ei i = 1 by simp [ei],
        Nat.mul_factorial_pred (by omega)]
    change P * Nat.multinomial Finset.univ (u - ei) = _
    rw [hP_split, mul_assoc, Nat.multinomial_spec Finset.univ (u - ei)]
    congr 2; rw [← multiLen_def, multiLen_sub hi, multiLen_single]
  have hsum_eq : (∑ i ∈ Finset.univ.filter (fun i : Fin g ↦ Pi.single i 1 ≤ u),
        P * Nat.multinomial Finset.univ (u - Pi.single i 1)) =
      ∑ i : Fin g, u i * (multiLen u - 1)! := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin g ↦ Pi.single i 1 ≤ u)
      (fun i ↦ u i * (multiLen u - 1)!)]
    have hzero : (∑ i ∈ Finset.univ.filter (fun i : Fin g ↦ ¬ Pi.single i 1 ≤ u),
        u i * (multiLen u - 1)!) = 0 := Finset.sum_eq_zero fun i hi ↦ by
      have hnot := (Finset.mem_filter.mp hi).2
      have hui0 : u i = 0 := by
        by_contra hne; exact hnot fun j ↦ by
          by_cases hji : j = i
          · subst hji; simp; omega
          · simp [Pi.single_eq_of_ne hji]
      simp [hui0]
    rw [hzero, add_zero]
    exact Finset.sum_congr rfl fun i hi ↦ hterm i (Finset.mem_filter.mp hi).2
  rw [hsum_eq, ← Finset.sum_mul, ← multiLen_def, Nat.mul_factorial_pred hlen_pos.ne']
/-- Total-degree recurrence `(𝔟_α)_u ≤ α * ∑_{e_i ≤ u} (𝔟_α)_{u - e_i}` (`2 ≤ multiLen u`). -/
theorem ballBergmanCoeff_le_mul_sum_sub_single {g α : ℕ} (hα : 1 ≤ α) {u : Fin g → ℕ}
    (hu : 2 ≤ multiLen u) : ballBergmanCoeff α u ≤
      (α : ℝ) * ∑ i ∈ Finset.univ.filter (fun i : Fin g ↦ Pi.single i 1 ≤ u),
        ballBergmanCoeff α (u - Pi.single i 1) := by
  have hu_ne : u ≠ 0 := by rintro rfl; simp at hu
  obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ multiLen u by omega)
  have hrhs : (∑ i ∈ Finset.univ.filter (fun i : Fin g ↦ Pi.single i 1 ≤ u),
        ballBergmanCoeff α (u - Pi.single i 1)) =
      (Nat.choose (n + α - 1) (α - 1) : ℝ) * (Nat.multinomial Finset.univ u : ℝ) := by
    rw [multinomial_univ_eq_sum_sub_single hu_ne, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [ballBergmanCoeff_def, multiLen_sub (Finset.mem_filter.mp hi).2, multiLen_single, hn,
      Nat.add_sub_cancel, Nat.cast_mul]
  rw [hrhs, ← mul_assoc, ballBergmanCoeff_def, hn, show n + 1 + α - 1 = n + α by omega,
    Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast choose_add_le_mul_choose_pred hα n) (Nat.cast_nonneg _)
/-- First-order master certificate coefficients `ϑ_{e_j} = α` of `ballBergmanCoeff α` (`1 ≤ α`). -/
theorem masterCertCoeff_ballBergmanCoeff_single {g α : ℕ} (hα : 1 ≤ α) (j : Fin g) :
    masterCertCoeff (ballBergmanCoeff (g := g) α) (Pi.single j 1) = α := by
  rw [masterCertCoeff_single, ballBergmanCoeff_single hα]
/-- Vanishing of higher-order master certificate coefficients `ϑ_u = 0` (`2 ≤ multiLen u`). -/
theorem masterCertCoeff_ballBergmanCoeff_of_two_le {g α : ℕ} (hα : 1 ≤ α) {u : Fin g → ℕ}
    (hu : 2 ≤ multiLen u) : masterCertCoeff (ballBergmanCoeff (g := g) α) u = 0 := by
  classical
  let S := Finset.univ.filter (fun i : Fin g ↦ Pi.single i 1 ≤ u)
  have himg_sub : S.image (fun i : Fin g ↦ Pi.single i (1 : ℕ)) ⊆ multiBoxProper u := by
    intro w hw; obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
    refine mem_multiBoxProper_iff.mpr ⟨(Finset.mem_filter.mp hi).2,
      fun h ↦ by have := congr_fun h i; simp at this, fun h ↦ ?_⟩
    have := congrArg multiLen h; rw [multiLen_single] at this; omega
  have hnn (b : Fin g → ℕ) : 0 ≤ ballBergmanCoeff (g := g) α b := (ballBergmanCoeff_pos hα b).le
  have hsub_le := Finset.sum_le_sum_of_subset_of_nonneg
    (f := fun w ↦ masterCertCoeff (ballBergmanCoeff (g := g) α) w * ballBergmanCoeff α (u - w))
    himg_sub fun w _ _ ↦ mul_nonneg (masterCertCoeff_nonneg hnn w) (hnn (u - w))
  rw [Finset.sum_image fun i _ j _ hij ↦ single_one_injective hij] at hsub_le
  have hsum_eq : (∑ i ∈ S, masterCertCoeff (ballBergmanCoeff (g := g) α) (Pi.single i 1) *
        ballBergmanCoeff α (u - Pi.single i 1)) =
      (α : ℝ) * ∑ i ∈ S, ballBergmanCoeff α (u - Pi.single i 1) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [masterCertCoeff_ballBergmanCoeff_single hα i]
  rw [hsum_eq] at hsub_le
  rw [masterCertCoeff_of_one_lt_multiLen _ (by omega), max_eq_left_iff]
  linarith [ballBergmanCoeff_le_mul_sum_sub_single hα hu]
/-- Master-certificate power series `ϑ(z conj w) = α * ∑ i, z i * conj (w i)` (`1 ≤ α`). -/
theorem diagSeriesKernel_masterCertCoeff_ballBergmanCoeff {g α : ℕ} (hα : 1 ≤ α)
    (z w : Fin g → ℂ) :
    Complex.diagSeriesKernel (masterCertCoeff (ballBergmanCoeff (g := g) α)) z w =
      (α : ℂ) * ∑ i : Fin g, z i * starRingEnd ℂ (w i) := by
  rw [diagSeriesKernel_of_linear_support (q := fun _ ↦ (α : ℝ)) (masterCertCoeff_zero _)
    (masterCertCoeff_ballBergmanCoeff_single hα)
    (fun _ hu ↦ masterCertCoeff_ballBergmanCoeff_of_two_le hα hu), Finset.mul_sum]; simp
/-- Sub-unit domain `Ω_ϑ^1 = {z : Fin g → ℂ | ∑ i, ‖z i‖ ^ 2 < (α : ℝ)⁻¹}` (`1 ≤ α`). -/
theorem diagUnitDomain_masterCertCoeff_ballBergmanCoeff {g α : ℕ} (hα : 1 ≤ α) :
    diagUnitDomain (masterCertCoeff (ballBergmanCoeff (g := g) α)) =
      {z : Fin g → ℂ | ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹} := by
  rw [diagUnitDomain_of_linear_support (q := fun _ ↦ (α : ℝ)) (masterCertCoeff_zero _)
    (masterCertCoeff_ballBergmanCoeff_single hα)
    (fun _ hu ↦ masterCertCoeff_ballBergmanCoeff_of_two_le hα hu)]
  have hα_pos : (0 : ℝ) < α := Nat.cast_pos.mpr hα
  ext z; change (∑ i : Fin g, (α : ℝ) * ‖z i‖ ^ 2 < 1) ↔ ∑ i : Fin g, ‖z i‖ ^ 2 < (α : ℝ)⁻¹
  rw [← Finset.mul_sum, ← one_div, lt_div_iff₀' hα_pos]
/-- The `1 × g` row-multiplier functional `Ψ(z) = √α [z_1, ..., z_g]`. -/
def ballBergmanRowCLM (g α : ℕ) (z : Fin g → ℂ) : EuclideanSpace ℂ (Fin g) →L[ℂ] ℂ :=
  innerSL ℂ (weightedRowVec (fun _ : Fin g ↦ (α : ℝ)) z)
theorem ballBergmanRowCLM_def (g α : ℕ) (z : Fin g → ℂ) : ballBergmanRowCLM g α z =
    innerSL ℂ (WithLp.toLp 2 fun i : Fin g ↦ (Real.sqrt α : ℂ) * starRingEnd ℂ (z i)) := by rfl
@[simp] theorem ballBergmanRowCLM_apply (g α : ℕ) (z : Fin g → ℂ)
    (v : EuclideanSpace ℂ (Fin g)) :
    ballBergmanRowCLM g α z v = (Real.sqrt α : ℂ) * ∑ i : Fin g, z i * v.ofLp i := by
  change ⟪weightedRowVec (fun _ : Fin g ↦ (α : ℝ)) z, v⟫_ℂ = _
  rw [PiLp.inner_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [weightedRowVec, WithLp.ofLp_toLp, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
    RingHomCompTriple.comp_apply, RingHom.id_apply]; ring
/-- Defect-kernel characterization for `ballBergmanRowCLM g α` on `Ω`. -/
theorem posSemidef_one_sub_ballBergman_mul_iff_multiplierDefectKernel (g α : ℕ)
    (Ω : Set (Fin g → ℂ)) (ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ) :
    Matrix.PosSemidef (fun z w : Ω ↦
        (1 - (α : ℂ) * ∑ i : Fin g, z.1 i * starRingEnd ℂ (w.1 i)) * ℓ z.1 w.1) ↔
      (multiplierDefectKernel (fun z w : Ω ↦ ℓ z.1 w.1) (fun z w : Ω ↦ ℓ z.1 w.1)
        (fun z : Ω ↦ ballBergmanRowCLM g α z.1)).PosSemidef := by
  rw [show (fun z : Ω ↦ ballBergmanRowCLM g α z.1) =
    fun z : Ω ↦ innerSL ℂ (weightedRowVec (fun _ : Fin g ↦ (α : ℝ)) z.1) from rfl]
  simpa only [Finset.mul_sum, Complex.ofReal_natCast] using
    posSemidef_one_sub_weighted_iff_multiplierDefectKernel (fun _ : Fin g ↦ Nat.cast_nonneg α) Ω ℓ
/-- Contractivity of `ballBergmanRowCLM g α` from `H_ℓ ⊗ ℂ^g` to `H_ℓ`. -/
theorem isContractiveMultiplier_ballBergmanRowCLM_iff {g : ℕ} {Ω : Set (Fin g → ℂ)}
    {ℓ : (Fin g → ℂ) → (Fin g → ℂ) → ℂ} {Hk Hℓ : Type*} [NormedAddCommGroup Hk]
    [InnerProductSpace ℂ Hk] [CompleteSpace Hk] [RKHS ℂ Hk Ω (EuclideanSpace ℂ (Fin g))]
    [NormedAddCommGroup Hℓ] [InnerProductSpace ℂ Hℓ] [CompleteSpace Hℓ] [RKHS ℂ Hℓ Ω ℂ]
    (hk : RKHS.kernel Hk = scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) (EuclideanSpace ℂ (Fin g)))
    (hℓ : RKHS.kernel Hℓ = scalarOpKernel (fun z w : Ω ↦ ℓ z.1 w.1) ℂ) (α : ℕ) :
    IsContractiveMultiplier Hk Hℓ (fun z : Ω ↦ ballBergmanRowCLM g α z.1) ↔
      Matrix.PosSemidef (fun z w : Ω ↦
        (1 - (α : ℂ) * ∑ i : Fin g, z.1 i * starRingEnd ℂ (w.1 i)) * ℓ z.1 w.1) := by
  rw [isContractiveMultiplier_iff_posSemidef hk hℓ,
    ← posSemidef_one_sub_ballBergman_mul_iff_multiplierDefectKernel]
end BallBergman

/-! ### 4. Cubic Kernel Ingredients Separating Positivity from Complete Pick -/
section CubicCounterexample
/-- Univariate rational diagonal kernel `k(z, w) = ((1 + x + 4 x^2)(1 - 3 x))⁻¹` on `Fin 1 → ℂ`. -/
def cubicCounterKernel (z w : Fin 1 → ℂ) : ℂ :=
  ((1 + (z 0 * starRingEnd ℂ (w 0)) + 4 * (z 0 * starRingEnd ℂ (w 0)) ^ 2) *
    (1 - 3 * (z 0 * starRingEnd ℂ (w 0))))⁻¹
theorem cubicCounterKernel_def (z w : Fin 1 → ℂ) : cubicCounterKernel z w =
    ((1 + (z 0 * starRingEnd ℂ (w 0)) + 4 * (z 0 * starRingEnd ℂ (w 0)) ^ 2) *
      (1 - 3 * (z 0 * starRingEnd ℂ (w 0))))⁻¹ := by rfl
@[simp] theorem cubicCounterKernel_apply (z w : Fin 1 → ℂ) : cubicCounterKernel z w =
    ((1 + (z 0 * starRingEnd ℂ (w 0)) + 4 * (z 0 * starRingEnd ℂ (w 0)) ^ 2) *
      (1 - 3 * (z 0 * starRingEnd ℂ (w 0))))⁻¹ := by rfl
/-- Rescaled univariate Szegő kernel `s̃(z, w) = (1 - 3 * z 0 * conj (w 0))⁻¹` on `Fin 1 → ℂ`. -/
def szegoThreeFinOne (z w : Fin 1 → ℂ) : ℂ := (1 - 3 * (z 0 * starRingEnd ℂ (w 0)))⁻¹
theorem szegoThreeFinOne_def (z w : Fin 1 → ℂ) :
    szegoThreeFinOne z w = (1 - 3 * (z 0 * starRingEnd ℂ (w 0)))⁻¹ := by rfl
@[simp] theorem szegoThreeFinOne_apply (z w : Fin 1 → ℂ) :
    szegoThreeFinOne z w = (1 - 3 * (z 0 * starRingEnd ℂ (w 0)))⁻¹ := by rfl
private lemma cubicCounter_denom_eq (x : ℂ) :
    (1 + x + 4 * x ^ 2) * (1 - 3 * x) = 1 - 2 * x + x ^ 2 - 12 * x ^ 3 := by ring
/-- Factored identity `(1 + x + 4 x^2)(1 - 3 x) = (1 - x)^2 * (1 - 12 x^3 / (1 - x)^2)`. -/
theorem cubicCounter_denom_eq_sq_mul {x : ℂ} (hx : 1 - x ≠ 0) :
    (1 + x + 4 * x ^ 2) * (1 - 3 * x) = (1 - x) ^ 2 * (1 - 12 * x ^ 3 / (1 - x) ^ 2) := by
  have hsq : (1 - x) ^ 2 ≠ 0 := pow_ne_zero 2 hx; field_simp [hsq]; ring
/-- Recurrence sequence `kc_n` of power-series coefficients of `(1 - 2 x + x^2 - 12 x^3)⁻¹`. -/
def cubicCounterSeq : ℕ → ℝ
  | 0 => 1 | 1 => 2 | 2 => 3
  | n + 3 => 2 * cubicCounterSeq (n + 2) - cubicCounterSeq (n + 1) + 12 * cubicCounterSeq n
/-- Multi-index coefficient family `cubicCounterCoeff a = cubicCounterSeq (a 0)` on `Fin 1 → ℕ`. -/
def cubicCounterCoeff (a : Fin 1 → ℕ) : ℝ := cubicCounterSeq (a 0)
theorem cubicCounterCoeff_def (a : Fin 1 → ℕ) : cubicCounterCoeff a = cubicCounterSeq (a 0) := by
  rfl
@[simp] theorem cubicCounterCoeff_zero : cubicCounterCoeff 0 = 1 := by rfl
/-- First power-series coefficient `k_1 = 2` of `cubicCounterKernel`. -/
theorem cubicCounterCoeff_one : cubicCounterCoeff (fun _ ↦ 1) = 2 := by rfl
/-- Second power-series coefficient `k_2 = 3` of `cubicCounterKernel`. -/
theorem cubicCounterCoeff_two : cubicCounterCoeff (fun _ ↦ 2) = 3 := by rfl
/-- Third power-series coefficient `k_3 = 16` of `cubicCounterKernel`. -/
theorem cubicCounterCoeff_three : cubicCounterCoeff (fun _ ↦ 3) = 16 := by
  change 2 * (3 : ℝ) - 2 + 12 * 1 = 16; norm_num
private lemma cubicCounterSeq_one_le_and_mono :
    ∀ n : ℕ, 1 ≤ cubicCounterSeq n ∧ cubicCounterSeq n ≤ cubicCounterSeq (n + 1) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | m
    · exact ⟨by change (1 : ℝ) ≤ 1; norm_num, by change (1 : ℝ) ≤ 2; norm_num⟩
    · exact ⟨by change (1 : ℝ) ≤ 2; norm_num, by change (2 : ℝ) ≤ 3; norm_num⟩
    · obtain ⟨h0, hm0⟩ := ih m (by omega); obtain ⟨h1, hm1⟩ := ih (m + 1) (by omega)
      have hrec : cubicCounterSeq (m + 3) =
          2 * cubicCounterSeq (m + 2) - cubicCounterSeq (m + 1) + 12 * cubicCounterSeq m := rfl
      exact ⟨by linarith, by linarith⟩
private lemma cubicCounterSeq_le_four_pow (n : ℕ) : cubicCounterSeq n ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | _ | m
    · change (1 : ℝ) ≤ 4 ^ 0; norm_num
    · change (2 : ℝ) ≤ 4 ^ 1; norm_num
    · change (3 : ℝ) ≤ 4 ^ 2; norm_num
    · have h0 := ih m (by omega); have h2 := ih (m + 2) (by omega)
      have hpos1 : 0 ≤ cubicCounterSeq (m + 1) := by
        linarith [(cubicCounterSeq_one_le_and_mono (m + 1)).1]
      have hrec : cubicCounterSeq (m + 3) =
          2 * cubicCounterSeq (m + 2) - cubicCounterSeq (m + 1) + 12 * cubicCounterSeq m := rfl
      linarith [show (4 : ℝ) ^ (m + 2) = 16 * 4 ^ m by ring,
        show (4 : ℝ) ^ (m + 3) = 64 * 4 ^ m by ring, show (0 : ℝ) ≤ 4 ^ m by positivity]
private lemma hasSum_cubicCounterSeq {x : ℂ} (hx : ‖x‖ < 1 / 4) :
    HasSum (fun n : ℕ ↦ (cubicCounterSeq n : ℂ) * x ^ n)
      (((1 + x + 4 * x ^ 2) * (1 - 3 * x))⁻¹) := by
  have hgeom : Summable fun n : ℕ ↦ (4 * ‖x‖) ^ n :=
    summable_geometric_of_lt_one (by positivity) (by linarith)
  have hsum_cpx : Summable fun n : ℕ ↦ (cubicCounterSeq n : ℂ) * x ^ n :=
    Summable.of_norm_bounded hgeom fun n ↦ by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
        (by linarith [(cubicCounterSeq_one_le_and_mono n).1]), norm_pow, mul_pow]
      exact mul_le_mul_of_nonneg_right (cubicCounterSeq_le_four_pow n)
        (pow_nonneg (norm_nonneg x) n)
  let S : ℂ := ∑' n : ℕ, (cubicCounterSeq n : ℂ) * x ^ n
  have h0 : HasSum (fun n : ℕ ↦ (cubicCounterSeq n : ℂ) * x ^ n) S := hsum_cpx.hasSum
  have h1 : HasSum (fun n : ℕ ↦ (cubicCounterSeq (n + 1) : ℂ) * x ^ (n + 1)) (S - 1) := by
    simpa [cubicCounterSeq] using (hasSum_nat_add_iff' 1).mpr h0
  have h2 : HasSum (fun n : ℕ ↦ (cubicCounterSeq (n + 2) : ℂ) * x ^ (n + 2)) (S - 1 - 2 * x) := by
    have h := (hasSum_nat_add_iff' 2).mpr h0
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h; simpa [cubicCounterSeq, sub_sub] using h
  have h3 : HasSum (fun n : ℕ ↦ (cubicCounterSeq (n + 3) : ℂ) * x ^ (n + 3))
      (S - 1 - 2 * x - 3 * x ^ 2) := by
    have h := (hasSum_nat_add_iff' 3).mpr h0
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simpa [cubicCounterSeq, sub_sub] using h
  have hcomb := ((h3.sub (h2.mul_left (2 * x))).add (h1.mul_left (x ^ 2))).sub
    (h0.mul_left (12 * x ^ 3))
  have hzero_term : HasSum (fun _ : ℕ ↦ (0 : ℂ))
      ((S - 1 - 2 * x - 3 * x ^ 2 - 2 * x * (S - 1 - 2 * x) + x ^ 2 * (S - 1)) - 12 * x ^ 3 * S) :=
    hcomb.congr_fun fun n ↦ by
      have hrec : (cubicCounterSeq (n + 3) : ℂ) = 2 * (cubicCounterSeq (n + 2) : ℂ) -
          (cubicCounterSeq (n + 1) : ℂ) + 12 * (cubicCounterSeq n : ℂ) := by
        exact_mod_cast (rfl : cubicCounterSeq (n + 3) = _)
      rw [hrec]; ring
  have heq0 := (hasSum_zero (α := ℂ) (β := ℕ)).unique hzero_term
  have hmul_one : ((1 + x + 4 * x ^ 2) * (1 - 3 * x)) * S = 1 := by
    rw [cubicCounter_denom_eq]; linear_combination -heq0
  exact eq_inv_of_mul_eq_one_right hmul_one ▸ h0
/-- Normalized diagonal holomorphic kernel property of `cubicCounterKernel` on `ball 0 (1 / 3)`. -/
theorem isNormalizedDiagHolomorphicKernelOn_cubicCounterKernel :
    IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) (1 / 3))
      cubicCounterKernel cubicCounterCoeff := by
  refine isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff
    (k := fun z w ↦ ((1 + (z * starRingEnd ℂ w) + 4 * (z * starRingEnd ℂ w) ^ 2) *
      (1 - 3 * (z * starRingEnd ℂ w)))⁻¹) (kc := cubicCounterSeq) |>.mpr
    ⟨by norm_num, rfl, fun n ↦ by linarith [(cubicCounterSeq_one_le_and_mono n).1],
      fun z hz w hw ↦ hasSum_cubicCounterSeq ?_⟩
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw, norm_nonneg z, norm_nonneg w]
/-- Normalized diagonal holomorphic kernel property of `szegoThreeFinOne` on `ball 0 (1 / 3)`. -/
theorem isNormalizedDiagHolomorphicKernelOn_szegoThreeFinOne :
    IsNormalizedDiagHolomorphicKernelOn (ball (0 : Fin 1 → ℂ) (1 / 3))
      szegoThreeFinOne (fun a ↦ 3 ^ a 0) := by
  refine isNormalizedDiagHolomorphicKernelOn_ball_finOne_iff
    (k := fun z w ↦ (1 - 3 * (z * starRingEnd ℂ w))⁻¹) (kc := fun n ↦ 3 ^ n) |>.mpr
    ⟨by norm_num, by norm_num, fun n ↦ by positivity, fun z hz w hw ↦ ?_⟩
  have hx : ‖3 * (z * starRingEnd ℂ w)‖ < 1 := by
    rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_ofNat]
    nlinarith [mem_ball_zero_iff.mp hz, mem_ball_zero_iff.mp hw, norm_nonneg z, norm_nonneg w]
  exact (hasSum_geometric_of_norm_lt_one hx).congr_fun fun n ↦ by push_cast; ring
/-- On `Metric.ball (0 : Fin 1 → ℂ) (1 / 3)`, `szegoThreeFinOne` is a complete Pick kernel. -/
theorem isCompletePickKernel_szegoThreeFinOne :
    IsCompletePickKernel fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦ szegoThreeFinOne z.1 w.1 := by
  let Ω := ball (0 : Fin 1 → ℂ) (1 / 3)
  let p : Ω → Ω → ℂ := fun z w ↦ 3 * (z.1 0 * starRingEnd ℂ (w.1 0))
  have hp_psd : Matrix.PosSemidef p := by
    have heq : p = fun z w : Ω ↦
        ((Real.sqrt 3 : ℂ) * z.1 0) * starRingEnd ℂ ((Real.sqrt 3 : ℂ) * w.1 0) := by
      ext z w
      have hsq : (Real.sqrt 3 : ℂ) * (Real.sqrt 3 : ℂ) = 3 := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
      rw [map_mul, Complex.conj_ofReal]; linear_combination -(z.1 0 * starRingEnd ℂ (w.1 0)) * hsq
    exact heq ▸ posSemidef_rankOne_conj (fun z : Ω ↦ (Real.sqrt 3 : ℂ) * z.1 0)
  refine isCompletePickKernel_inv_one_sub hp_psd fun x ↦ ?_
  have hx : ‖x.1 0‖ < 1 / 3 := (norm_le_pi_norm x.1 0).trans_lt (mem_ball_zero_iff.mp x.2)
  change (3 * (x.1 0 * starRingEnd ℂ (x.1 0))).re < 1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, show (3 : ℂ) = ((3 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_mul, Complex.ofReal_re]
  nlinarith [norm_nonneg (x.1 0)]
private lemma poly_factors_ne_zero {x : ℂ} (hx : ‖x‖ < 1 / 9) :
    1 + x + 4 * x ^ 2 ≠ 0 ∧ 1 - 3 * x ≠ 0 := by
  refine ⟨fun h0 ↦ ?_, fun h0 ↦ ?_⟩
  · have h1 : (1 : ℂ) = -(x + 4 * x ^ 2) := by linear_combination h0
    have hn : (1 : ℝ) ≤ ‖x‖ + 4 * ‖x‖ ^ 2 :=
      calc (1 : ℝ) = ‖-(x + 4 * x ^ 2)‖ := by rw [← h1, norm_one]
        _ ≤ ‖x‖ + ‖(4 : ℂ) * x ^ 2‖ := (norm_neg _).trans_le (norm_add_le x _)
        _ = ‖x‖ + 4 * ‖x‖ ^ 2 := by rw [norm_mul, Complex.norm_ofNat, norm_pow]
    nlinarith [norm_nonneg x]
  · have hn : (1 : ℝ) = 3 * ‖x‖ := by
      rw [← norm_one (α := ℂ), sub_eq_zero.mp h0, norm_mul, Complex.norm_ofNat]
    linarith
private lemma factors_ne_zero_of_mem_ball_one_third {z w : Fin 1 → ℂ}
    (hz : z ∈ ball (0 : Fin 1 → ℂ) (1 / 3)) (hw : w ∈ ball (0 : Fin 1 → ℂ) (1 / 3)) :
    1 + (z 0 * starRingEnd ℂ (w 0)) + 4 * (z 0 * starRingEnd ℂ (w 0)) ^ 2 ≠ 0 ∧
      1 - 3 * (z 0 * starRingEnd ℂ (w 0)) ≠ 0 := by
  refine poly_factors_ne_zero ?_; rw [norm_mul, RCLike.norm_conj]
  nlinarith [(norm_le_pi_norm z 0).trans_lt (mem_ball_zero_iff.mp hz),
    (norm_le_pi_norm w 0).trans_lt (mem_ball_zero_iff.mp hw), norm_nonneg (z 0), norm_nonneg (w 0)]
/-- On `Metric.ball (0 : Fin 1 → ℂ) (1 / 3)`, `s̃ / k = 1 + x + 4 * x ^ 2`. -/
theorem szegoThreeFinOne_div_cubicCounterKernel {z w : Fin 1 → ℂ}
    (hz : z ∈ ball (0 : Fin 1 → ℂ) (1 / 3)) (hw : w ∈ ball (0 : Fin 1 → ℂ) (1 / 3)) :
    szegoThreeFinOne z w / cubicCounterKernel z w =
      1 + (z 0 * starRingEnd ℂ (w 0)) + 4 * (z 0 * starRingEnd ℂ (w 0)) ^ 2 := by
  obtain ⟨_, hs⟩ := factors_ne_zero_of_mem_ball_one_third hz hw
  rw [szegoThreeFinOne_def, cubicCounterKernel_def, div_inv_eq_mul, inv_mul_eq_div,
    mul_div_cancel_right₀ _ hs]
/-- Positive semidefiniteness of `s̃ / k = 1 + x + 4 * x ^ 2` on `ball (0 : Fin 1 → ℂ) (1 / 3)`. -/
theorem posSemidef_szegoThreeFinOne_div_cubicCounterKernel :
    Matrix.PosSemidef fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦
      szegoThreeFinOne z.1 w.1 / cubicCounterKernel z.1 w.1 := by
  let Ω := ball (0 : Fin 1 → ℂ) (1 / 3)
  have heq : (fun z w : Ω ↦ szegoThreeFinOne z.1 w.1 / cubicCounterKernel z.1 w.1) =
      fun z w : Ω ↦ (1 : ℂ) * conj (1 : ℂ) + z.1 0 * conj (w.1 0) +
        (2 * z.1 0 ^ 2) * conj (2 * w.1 0 ^ 2) := by
    ext z w; rw [szegoThreeFinOne_div_cubicCounterKernel z.2 w.2]
    simp only [map_one, map_mul, map_ofNat, map_pow]; ring
  exact heq ▸ ((posSemidef_rankOne_conj fun _ : Ω ↦ (1 : ℂ)).add
    (posSemidef_rankOne_conj fun z : Ω ↦ z.1 0)).add
    (posSemidef_rankOne_conj fun z : Ω ↦ 2 * z.1 0 ^ 2)
/-- Positive semidefiniteness of the self-quotient `s̃ / s̃ = 1` on
`ball (0 : Fin 1 → ℂ) (1 / 3)`. -/
theorem posSemidef_szegoThreeFinOne_div_self :
    Matrix.PosSemidef fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦
      szegoThreeFinOne z.1 w.1 / szegoThreeFinOne z.1 w.1 := by
  let Ω := ball (0 : Fin 1 → ℂ) (1 / 3)
  have heq : (fun z w : Ω ↦ szegoThreeFinOne z.1 w.1 / szegoThreeFinOne z.1 w.1) =
      fun _ _ : Ω ↦ (1 : ℂ) * conj (1 : ℂ) := by
    ext z w
    have hne : szegoThreeFinOne z.1 w.1 ≠ 0 := by
      rw [szegoThreeFinOne_def]; exact inv_ne_zero (factors_ne_zero_of_mem_ball_one_third z.2 w.2).2
    rw [div_self hne]; simp
  exact heq ▸ posSemidef_rankOne_conj fun _ : Ω ↦ (1 : ℂ)
private def finOneConstEmb : ℕ ↪ (Fin 1 → ℕ) := ⟨fun k _ ↦ k, fun _ _ h ↦ congr_fun h 0⟩
@[simp] private lemma finOneConstEmb_apply (k : ℕ) : finOneConstEmb k = fun _ ↦ k := rfl
private lemma multiBoxProper_finOne_eq (n : ℕ) :
    multiBoxProper (fun _ : Fin 1 ↦ n) = (Finset.Ioo 0 n).map finOneConstEmb := by
  ext w; simp only [mem_multiBoxProper_iff, Finset.mem_map, Finset.mem_Ioo]
  have hw_eq : w = (fun _ : Fin 1 ↦ w 0) := funext fun j ↦ by fin_cases j; rfl
  refine ⟨fun ⟨hle, hne0, hnen⟩ ↦ ⟨w 0, ⟨Nat.pos_of_ne_zero fun h0 ↦
      hne0 (hw_eq.trans (by rw [h0]; rfl)),
    lt_of_le_of_ne (hle 0) fun hn ↦ hnen (hw_eq.trans (by rw [hn]))⟩, hw_eq.symm⟩, ?_⟩
  rintro ⟨k, ⟨hk0, hkn⟩, rfl⟩
  refine ⟨fun _ ↦ hkn.le, fun h ↦ ?_, fun h ↦ ?_⟩
  · have hk := congr_fun h 0; change k = 0 at hk; omega
  · have hk := congr_fun h 0; change k = n at hk; omega
/-- First master-certificate coefficient `ϑ_1 = 2` of `cubicCounterCoeff`. -/
theorem masterCertCoeff_cubicCounterCoeff_one :
    masterCertCoeff cubicCounterCoeff (fun _ ↦ 1) = 2 := by
  rw [masterCertCoeff_of_multiLen_eq_one _ (by rw [multiLen_def]; simp), cubicCounterCoeff_one]
/-- Second master-certificate coefficient `ϑ_2 = 0` of `cubicCounterCoeff`. -/
theorem masterCertCoeff_cubicCounterCoeff_two :
    masterCertCoeff cubicCounterCoeff (fun _ ↦ 2) = 0 := by
  rw [masterCertCoeff_of_one_lt_multiLen _ (by rw [multiLen_def]; simp), multiBoxProper_finOne_eq 2,
    show Finset.Ioo 0 2 = {1} by decide, Finset.map_singleton, Finset.sum_singleton,
    finOneConstEmb_apply]
  have hsub : ((fun _ : Fin 1 ↦ 2) - fun _ : Fin 1 ↦ 1) = fun _ ↦ 1 := rfl
  rw [hsub, masterCertCoeff_cubicCounterCoeff_one, cubicCounterCoeff_two, cubicCounterCoeff_one]
  norm_num
/-- Third master-certificate coefficient `ϑ_3 = 10` of `cubicCounterCoeff`. -/
theorem masterCertCoeff_cubicCounterCoeff_three :
    masterCertCoeff cubicCounterCoeff (fun _ ↦ 3) = 10 := by
  rw [masterCertCoeff_of_one_lt_multiLen _ (by rw [multiLen_def]; simp), multiBoxProper_finOne_eq 3,
    show Finset.Ioo 0 3 = {1, 2} by decide, Finset.sum_map, Finset.sum_pair (by decide),
    finOneConstEmb_apply, finOneConstEmb_apply]
  have hsub1 : ((fun _ : Fin 1 ↦ 3) - fun _ : Fin 1 ↦ 1) = fun _ ↦ 2 := rfl
  have hsub2 : ((fun _ : Fin 1 ↦ 3) - fun _ : Fin 1 ↦ 2) = fun _ ↦ 1 := rfl
  rw [hsub1, hsub2, masterCertCoeff_cubicCounterCoeff_one, masterCertCoeff_cubicCounterCoeff_two,
    cubicCounterCoeff_three, cubicCounterCoeff_two, cubicCounterCoeff_one]; norm_num
/-- Inclusion `ball (0 : Fin 1 → ℂ) (1 / 3) ⊆ diagUnitDomain (masterCertCoeff cubicCounterCoeff)`.
-/
theorem ball_one_third_subset_diagUnitDomain_cubicCounter :
    ball (0 : Fin 1 → ℂ) (1 / 3) ⊆ diagUnitDomain (masterCertCoeff cubicCounterCoeff) := by
  have hk := isNormalizedDiagHolomorphicKernelOn_cubicCounterKernel
  have hk_nn (a : Fin 1 → ℕ) : 0 ≤ cubicCounterCoeff a :=
    (hk.isDiagHolomorphicKernelOn.coeff_pos a).le
  have hϑ_nn (a : Fin 1 → ℕ) : 0 ≤ masterCertCoeff cubicCounterCoeff a :=
    masterCertCoeff_nonneg hk_nn a
  have hϑ_le (a : Fin 1 → ℕ) : masterCertCoeff cubicCounterCoeff a ≤ cubicCounterCoeff a :=
    masterCertCoeff_le hk_nn a
  have hϑ_pow (a : Fin 1 → ℕ) : masterCertCoeff cubicCounterCoeff a ≤ 4 ^ a 0 :=
    (hϑ_le a).trans (cubicCounterSeq_le_four_pow (a 0))
  intro x hx
  have hx_conv : x ∈ Complex.diagConvDomain (masterCertCoeff cubicCounterCoeff) := by
    have hx_k := hk.isDiagHolomorphicKernelOn.subset_diagConvDomain hx
    rw [Complex.diagConvDomain_eq_setOf_exists_ball_summable] at hx_k ⊢
    obtain ⟨r, hr, hsum⟩ := hx_k
    refine ⟨r, hr, fun y hy ↦ Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun a ↦ ?_)
      (hsum y hy)⟩
    rw [abs_of_nonneg (hϑ_nn a), abs_of_nonneg (hk_nn a)]
    exact mul_le_mul_of_nonneg_right (hϑ_le a)
      (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (norm_nonneg _) _)
  refine mem_diagUnitDomain_iff.mpr ⟨hx_conv, ?_⟩
  let eqv : ℕ ≃ (Fin 1 → ℕ) :=
    ⟨fun n _ ↦ n, fun a ↦ a 0, fun _ ↦ rfl, fun a ↦ funext fun j ↦ by fin_cases j; rfl⟩
  let t : ℝ := ‖x 0‖ ^ 2
  have ht0 : 0 ≤ t := sq_nonneg _
  have ht9 : t < 1 / 9 := by
    dsimp only [t]
    nlinarith [(norm_le_pi_norm x 0).trans_lt (mem_ball_zero_iff.mp hx), norm_nonneg (x 0)]
  have hshift : HasSum (fun n : ℕ ↦ if n = 0 then (0 : ℝ) else (4 * t) ^ n)
      ((1 - 4 * t)⁻¹ - 1) := by
    rw [← hasSum_nat_add_iff' 1]
    simpa using (hasSum_nat_add_iff' 1).mpr
      (hasSum_geometric_of_lt_one (by positivity) (by linarith))
  have hdom (n : ℕ) : (if eqv n = 0 then (0 : ℝ) else
        masterCertCoeff cubicCounterCoeff (eqv n) * ∏ j : Fin 1, ‖x j‖ ^ (2 * eqv n j)) ≤
      (if n = 0 then (0 : ℝ) else (4 * t) ^ n) := by
    have h0 : eqv n = 0 ↔ n = 0 := ⟨fun h ↦ congr_fun h 0, fun h ↦ by subst h; rfl⟩
    rw [if_congr h0 rfl rfl]; split_ifs
    · exact le_rfl
    · simp only [eqv, Finset.univ_unique, Fin.default_eq_zero, Finset.prod_singleton, pow_mul,
        mul_pow, t]
      exact mul_le_mul_of_nonneg_right (hϑ_pow (fun _ ↦ n)) (pow_nonneg ht0 n)
  have hsum_ϑ := Summable.of_nonneg_of_le (fun n ↦ by
    split_ifs; exacts [le_rfl, mul_nonneg (hϑ_nn _) (by positivity)]) hdom hshift.summable
  have hle : (∑' a : Fin 1 → ℕ, if a = 0 then (0 : ℝ) else
        masterCertCoeff cubicCounterCoeff a * ∏ j : Fin 1, ‖x j‖ ^ (2 * a j)) ≤
      (1 - 4 * t)⁻¹ - 1 := by
    rw [← eqv.tsum_eq, ← hshift.tsum_eq]; exact hsum_ϑ.tsum_le_tsum hdom hshift.summable
  have hinv : (1 - 4 * t)⁻¹ < 2 := by rw [← one_div, div_lt_iff₀ (by linarith)]; linarith
  linarith
/-- Nonvanishing of `masterCertKernel cubicCounterCoeff` on `ball (0 : Fin 1 → ℂ) (1 / 3)`. -/
theorem masterCertKernel_cubicCounterCoeff_ne_zero {z w : Fin 1 → ℂ}
    (hz : z ∈ ball (0 : Fin 1 → ℂ) (1 / 3)) (hw : w ∈ ball (0 : Fin 1 → ℂ) (1 / 3)) :
    masterCertKernel cubicCounterCoeff z w ≠ 0 := by
  let Ω := ball (0 : Fin 1 → ℂ) (1 / 3)
  have hU := ball_one_third_subset_diagUnitDomain_cubicCounter
  have hk_nn (a : Fin 1 → ℕ) : 0 ≤ cubicCounterCoeff a :=
    (isNormalizedDiagHolomorphicKernelOn_cubicCounterKernel.isDiagHolomorphicKernelOn.coeff_pos
      a).le
  have hp_psd : Matrix.PosSemidef
      (fun x y : Ω ↦ Complex.diagSeriesKernel (masterCertCoeff cubicCounterCoeff) x.1 y.1) :=
    ((Complex.isHolomorphicKernelOn_diagSeriesKernel (masterCertCoeff_nonneg hk_nn)).mono
      (hU.trans (diagUnitDomain_subset_diagConvDomain _))).posSemidef
  have hp_lt (x : Ω) :
      (Complex.diagSeriesKernel (masterCertCoeff cubicCounterCoeff) x.1 x.1).re < 1 := by
    have hterm (a : Fin 1 → ℕ) :
        (masterCertCoeff cubicCounterCoeff a : ℂ) *
            ∏ j : Fin 1, (x.1 j * starRingEnd ℂ (x.1 j)) ^ a j =
          ((if a = 0 then (0 : ℝ) else
            masterCertCoeff cubicCounterCoeff a * ∏ j : Fin 1, ‖x.1 j‖ ^ (2 * a j) : ℝ) : ℂ) := by
      rw [prod_mul_conj_pow]; split_ifs with ha; exacts [ha ▸ by simp, by simp]
    rw [Complex.diagSeriesKernel_def]
    simp only [hterm, ← Complex.ofReal_tsum, Complex.ofReal_re]
    exact (mem_diagUnitDomain_iff.mp (hU x.2)).2
  rw [masterCertKernel_apply]
  exact inv_ne_zero (one_sub_ne_zero_of_posSemidef_of_re_lt_one hp_psd hp_lt ⟨z, hz⟩ ⟨w, hw⟩)
/-- Non-positivity of `szegoThreeFinOne / masterCertKernel` on `ball (0 : Fin 1 → ℂ) (1 / 3)`. -/
theorem not_posSemidef_szegoThreeFinOne_div_masterCertKernel :
    ¬ Matrix.PosSemidef fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦
      szegoThreeFinOne z.1 w.1 / masterCertKernel cubicCounterCoeff z.1 w.1 := by
  intro hpsd
  let fc : ℕ → ℝ := fun n ↦ if n = 0 then 1 else - masterCertCoeff cubicCounterCoeff (fun _ ↦ n)
  let dc : ℕ → ℝ := fun n ↦ if n = 0 then 1 else if n = 1 then -3 else 0
  let F : ℂ → ℂ → ℂ := fun z w ↦
    1 - Complex.diagSeriesKernel (masterCertCoeff cubicCounterCoeff) (fun _ ↦ z) (fun _ ↦ w)
  let D : ℂ → ℂ → ℂ := fun z w ↦ 1 - 3 * (z * starRingEnd ℂ w)
  let eqv : ℕ ≃ (Fin 1 → ℕ) :=
    ⟨fun n _ ↦ n, fun a ↦ a 0, fun _ ↦ rfl, fun a ↦ funext fun j ↦ by fin_cases j; rfl⟩
  have hUD := ball_one_third_subset_diagUnitDomain_cubicCounter.trans
    (diagUnitDomain_subset_diagConvDomain _)
  have hball_mem {z : ℂ} (hz : z ∈ ball (0 : ℂ) (1 / 3)) :
      (fun _ : Fin 1 ↦ z) ∈ ball (0 : Fin 1 → ℂ) (1 / 3) := by
    rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)]; intro _; exact mem_ball_zero_iff.mp hz
  have hF_sum (z : ℂ) (hz : z ∈ ball (0 : ℂ) (1 / 3)) (w : ℂ) (hw : w ∈ ball (0 : ℂ) (1 / 3)) :
      HasSum (fun n : ℕ ↦ (fc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (F z w) := by
    have h1 : HasSum (fun n : ℕ ↦ ((if n = 0 then (1 : ℝ) else 0) : ℂ) *
        (z * starRingEnd ℂ w) ^ n) 1 :=
      (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ by split_ifs with hn <;> simp [hn]
    have hϑ : HasSum (fun n : ℕ ↦ (masterCertCoeff cubicCounterCoeff (fun _ ↦ n) : ℂ) *
        (z * starRingEnd ℂ w) ^ n)
        (Complex.diagSeriesKernel (masterCertCoeff cubicCounterCoeff) (fun _ ↦ z) (fun _ ↦ w)) := by
      rw [Complex.diagSeriesKernel_def]
      exact (eqv.hasSum_iff.mpr (Complex.summable_diagSeriesKernel_of_mem_diagConvDomain
        (hUD (hball_mem hz)) (hUD (hball_mem hw))).hasSum).congr_fun fun n ↦ by simp [eqv]
    refine (h1.sub hϑ).congr_fun fun n ↦ ?_; dsimp only [fc]
    by_cases hn : n = 0
    · subst hn
      have h0 : masterCertCoeff cubicCounterCoeff (fun _ ↦ 0) = 0 :=
        masterCertCoeff_zero cubicCounterCoeff
      simp [h0]
    · simp [hn, sub_eq_add_neg]
  have hD_sum (z : ℂ) (_hz : z ∈ ball (0 : ℂ) (1 / 3)) (w : ℂ) (_hw : w ∈ ball (0 : ℂ) (1 / 3)) :
      HasSum (fun n : ℕ ↦ (dc n : ℂ) * (z * starRingEnd ℂ w) ^ n) (D z w) := by
    let x : ℂ := z * starRingEnd ℂ w
    refine ((hasSum_ite_eq 0 (1 : ℂ)).sub (hasSum_ite_eq 1 ((3 : ℂ) * x))).congr_fun fun n ↦ ?_
    rcases n with _ | _ | m <;> simp [dc, x]
  let emb : ball (0 : ℂ) (1 / 3) → ball (0 : Fin 1 → ℂ) (1 / 3) :=
    fun z ↦ ⟨fun _ ↦ z.1, hball_mem z.2⟩
  have hpsd_div : Matrix.PosSemidef fun z w : ball (0 : ℂ) (1 / 3) ↦ F z.1 w.1 / D z.1 w.1 := by
    have heq : Matrix.submatrix (fun z w : ball (0 : Fin 1 → ℂ) (1 / 3) ↦
          szegoThreeFinOne z.1 w.1 / masterCertKernel cubicCounterCoeff z.1 w.1) emb emb =
        fun z w : ball (0 : ℂ) (1 / 3) ↦ F z.1 w.1 / D z.1 w.1 := by
      funext z w
      change szegoThreeFinOne (emb z).1 (emb w).1 /
          masterCertKernel cubicCounterCoeff (emb z).1 (emb w).1 = F z.1 w.1 / D z.1 w.1
      rw [szegoThreeFinOne_apply, masterCertKernel_apply, div_inv_eq_mul, inv_mul_eq_div]
    exact heq ▸ hpsd.submatrix emb
  have hnn3 := nonneg_divSeriesCoeff_of_posSemidef_div (by norm_num : (0 : ℝ) < 1 / 3)
    (by simp [dc]) hD_sum hF_sum hpsd_div 3
  have hi1 : invSeriesCoeff dc 1 = 3 := by rw [invSeriesCoeff_one]; norm_num [dc]
  have hi2 : invSeriesCoeff dc 2 = 9 := by rw [invSeriesCoeff_two]; norm_num [dc]
  have hi3 : invSeriesCoeff dc 3 = 27 := by
    rw [invSeriesCoeff_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      invSeriesCoeff_zero, hi1, hi2]; norm_num [dc]
  have hd3 : divSeriesCoeff fc dc 3 = -1 := by
    rw [divSeriesCoeff_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, invSeriesCoeff_zero, hi1, hi2, hi3]
    simp only [fc, Nat.succ_ne_zero, ↓reduceIte, masterCertCoeff_cubicCounterCoeff_one,
      masterCertCoeff_cubicCounterCoeff_two, masterCertCoeff_cubicCounterCoeff_three]; norm_num
  linarith
end CubicCounterexample
end Papers.arxiv_2405_16319
