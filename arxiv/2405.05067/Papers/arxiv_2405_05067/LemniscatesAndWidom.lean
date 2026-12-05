module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lennart Aljoscha Hübner, Olof Rubin,
   "Computing Chebyshev polynomials using the complex Remez algorithm", arXiv:2405.05067 (v1),
   https://arxiv.org/abs/2405.05067, DOI: https://doi.org/10.1080/10586458.2025.2514710.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_05067.Defs
public import PaperLib.Analysis.Complex.LogarithmicCapacity.WidomFactor
public import PaperLib.Analysis.Polynomial.ZeroClustering

import PaperLib.Analysis.Approximation.WeightedChebyshev.Symmetry
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic

/-!
# Widom Factors and Explicit Lemniscate Chebyshev Polynomials (`arXiv:2405.05067v1`)

Formalizes the Widom factor identities and explicit lemniscate results from Hübner and Rubin,
*Computing Chebyshev polynomials using the complex Remez algorithm* (`arXiv:2405.05067v1`),
under standard Lean axioms:

1. **Szegő inequality, unit circle, and affine invariance (`§1.1`, `§3.1`)**:
   `szego_inequality`, `chebyshevPoly_unitCircle`, `paperWidomFactor_unitCircle`,
   `paperWidomFactor_eq_complex_widomFactor`, and `widomFactor_affine_invariant`.
2. **Polynomial and `m`-fold lemniscate Chebyshev polynomials & unit Widom factors
   (`§1.2`, `§3.2.1`)**:
   `chebyshevPoly_polySublevelLemniscate_mul`, `paperWidomFactor_polySublevelLemniscate_mul`,
   `logCapacity_lemniscate_eq`, `chebyshevPoly_lemniscate_mul`, `paperWidomFactor_lemniscate_mul`,
   and `lemniscate_chebyshevPoly_decomp`.
3. **Slit circular lune `C_2 = [-2, 2]` Widom factor (`§4.1.3`)**:
   `logCapacity_circularLuneTwo`, `chebyshevNorm_circularLuneTwo`, and
   `paperWidomFactor_circularLuneTwo`.
4. **Even-degree Bernoulli lemniscate zero-counting measure (`§4.3.4`)**:
   `zeroCountingMeasure_chebyshevPoly_bernoulli_even`.
-/

public section

namespace Papers.arxiv_2405_05067

open Bornology Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal Polynomial Real

/-! ### 1. Szegő Inequality, Unit Circle, and Affine Invariance (`§1.1`, `§3.1`) -/

section AffineInvariance

/-- `paperWidomFactor` coincides definitionally with `Complex.widomFactor`. -/
theorem paperWidomFactor_eq_complex_widomFactor (n : ℕ) (E : Set ℂ) :
    paperWidomFactor n E = Complex.widomFactor n E :=
  rfl

/-- Affine invariance of Widom factors under `z ↦ α * z + β` for `α ≠ 0`. -/
theorem widomFactor_affine_invariant {α β : ℂ} (hα : α ≠ 0) {E : Set ℂ}
    (hbdd : Bornology.IsBounded E) (hcap : 0 < Complex.logCapacity E) (n : ℕ) :
    paperWidomFactor n ((fun z ↦ α * z + β) '' E) = paperWidomFactor n E := by
  rw [paperWidomFactor_eq_complex_widomFactor, paperWidomFactor_eq_complex_widomFactor]
  exact Complex.widomFactor_image_affine hα hbdd hcap n

/-- Szegő's lower bound (`§1.1`, `\eqref{eq:szego_inequality}`): for every nonempty compact
subset `E ⊆ ℂ` and degree `n : ℕ`, `(Cap E)^n ≤ ‖T_n^E‖_E`. -/
theorem szego_inequality {E : Set ℂ} (hE : IsCompact E) (hne : E.Nonempty) (n : ℕ) :
    (Complex.logCapacity E) ^ n ≤ chebyshevNorm E n := by
  rw [chebyshevNorm_def]
  rcases eq_or_lt_of_le (Complex.logCapacity_nonneg E) with hcap0 | hcap_pos
  · rw [← hcap0]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [pow_zero, Complex.complexWeightedChebyshevNorm_one_eq_chebyshevNumber hE hne 0,
        Complex.chebyshevNumber_zero hne hE.isBounded]
    · rw [zero_pow hn.ne']
      exact Polynomial.complexWeightedChebyshevNorm_nonneg _ _ _
  · have h1 := Complex.one_le_widomFactor hE hne hcap_pos n
    rw [Complex.widomFactor_def] at h1
    exact (one_le_div (pow_pos hcap_pos n)).mp h1

private lemma chebyshevNorm_unitCircle (n : ℕ) :
    chebyshevNorm (Metric.sphere (0 : ℂ) 1) n = 1 := by
  let T : Set ℂ := Metric.sphere (0 : ℂ) 1
  have hT_comp : IsCompact T := isCompact_sphere 0 1
  have hT_ne : T.Nonempty := ⟨1, by simp [T]⟩
  have hT_cap : Complex.logCapacity T = 1 := Complex.logCapacity_sphere 0 zero_lt_one
  have h_upper : chebyshevNorm T n ≤ 1 := by
    rw [chebyshevNorm_def]
    refine (Polynomial.complexWeightedChebyshevNorm_le (Polynomial.monic_X_pow n)
      (Polynomial.natDegree_X_pow n)).trans ?_
    refine Polynomial.complexWeightedSupNorm_le zero_le_one fun z hz ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hz
    simp [hz]
  have h_lower : 1 ≤ chebyshevNorm T n := by
    have h1 := szego_inequality hT_comp hT_ne n
    rwa [hT_cap, one_pow] at h1
  exact le_antisymm h_upper h_lower

/-- On the unit circle `𝕋 = {z ∈ ℂ : |z| = 1}`, the degree-`n` Chebyshev polynomial is `X^n`. -/
theorem chebyshevPoly_unitCircle (n : ℕ) :
    chebyshevPoly (Metric.sphere (0 : ℂ) 1) n = Polynomial.X ^ n := by
  let T : Set ℂ := Metric.sphere (0 : ℂ) 1
  let w : ℂ → ℝ := fun _ ↦ 1
  have hw : ContinuousOn w T := continuousOn_const
  let Q₀ : ℂ[X] := Polynomial.X ^ n
  have hT_comp : IsCompact T := isCompact_sphere 0 1
  have hQ₀_mon : Q₀.Monic := Polynomial.monic_X_pow n
  have hQ₀_deg : Q₀.natDegree = n := Polynomial.natDegree_X_pow n
  have hnorm : Polynomial.complexWeightedChebyshevNorm w T n = 1 := by
    simpa [chebyshevNorm_def, w, T] using chebyshevNorm_unitCircle n
  have hsup_le : Polynomial.complexWeightedSupNorm w T Q₀ ≤ 1 := by
    refine Polynomial.complexWeightedSupNorm_le zero_le_one fun z hz ↦ ?_
    rw [mem_sphere_zero_iff_norm] at hz
    simp [w, Q₀, hz]
  have hsup_eq : Polynomial.complexWeightedSupNorm w T Q₀ =
      Polynomial.complexWeightedChebyshevNorm w T n := by
    rw [hnorm]
    exact le_antisymm hsup_le (hnorm ▸ Polynomial.complexWeightedChebyshevNorm_le hQ₀_mon hQ₀_deg)
  have h1 := Polynomial.isComplexWeightedChebyshev_complexWeightedChebyshev hT_comp hw n
  have h2 : Polynomial.IsComplexWeightedChebyshev w T n Q₀ :=
    Polynomial.isComplexWeightedChebyshev_iff.mpr ⟨hQ₀_mon, hQ₀_deg, hsup_eq⟩
  have hT_inf : T.Infinite := by
    intro hfin
    have h0 := Complex.logCapacity_of_finite hfin
    rw [Complex.logCapacity_sphere 0 zero_lt_one] at h0
    exact one_ne_zero h0
  obtain ⟨s, hs_sub, hs_card⟩ := hT_inf.exists_subset_card_eq n
  let e : Fin n ↪ ℂ :=
    (s.equivFinOfCardEq hs_card).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hsupp : ∃ z : Fin n → ℂ, Function.Injective z ∧ ∀ j, z j ∈ T ∧ w (z j) ≠ 0 :=
    ⟨e, e.injective, fun j ↦ ⟨hs_sub ((s.equivFinOfCardEq hs_card).symm j).2, one_ne_zero⟩⟩
  rw [chebyshevPoly_def]
  exact Polynomial.eq_of_isComplexWeightedChebyshev hT_comp hw hsupp h1 h2

/-- Every Widom factor of the unit circle `𝕋 = {z ∈ ℂ : |z| = 1}` equals `1`. -/
theorem paperWidomFactor_unitCircle (n : ℕ) :
    paperWidomFactor n (Metric.sphere (0 : ℂ) 1) = 1 := by
  rw [paperWidomFactor_def, chebyshevNorm_unitCircle n,
    Complex.logCapacity_sphere 0 zero_lt_one, one_pow, div_one]

end AffineInvariance

/-! ### 2. Lemniscate Chebyshev Polynomials & Unit Widom Factors (`§1.2`, `§3.2.1`) -/

section LemniscateWidom

/-- On an infinite filled polynomial lemniscate `{z : ℂ | ‖P(z)‖ ≤ r}`, the Chebyshev polynomial
of degree `n * P.natDegree` equals `P ^ n`. -/
theorem chebyshevPoly_polySublevelLemniscate_mul {P : ℂ[X]} (hP : P.Monic)
    (hm : 1 ≤ P.natDegree) {r : ℝ} (hr : 0 < r) (n : ℕ)
    (hinf : (polySublevelLemniscate P r).Infinite) :
    chebyshevPoly (polySublevelLemniscate P r) (n * P.natDegree) = P ^ n :=
  Complex.complexWeightedChebyshev_lemniscate_mul hP hm hr n hinf

/-- At multiples of `P.natDegree`, the Widom factor of `polySublevelLemniscate P r` is `1`. -/
theorem paperWidomFactor_polySublevelLemniscate_mul {P : ℂ[X]} (hP : P.Monic)
    (hm : 1 ≤ P.natDegree) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    paperWidomFactor (n * P.natDegree) (polySublevelLemniscate P r) = 1 := by
  rw [paperWidomFactor_eq_complex_widomFactor]
  exact Complex.widomFactor_lemniscate_mul hP hm hr n

/-- For `1 ≤ m`, `X ^ m - 1 : ℂ[X]` is monic. -/
lemma monic_X_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X ^ m - 1 : ℂ[X]).Monic := by
  refine (Polynomial.monic_X_pow m).sub_of_left ?_
  rw [Polynomial.degree_X_pow, Polynomial.degree_one]
  exact Nat.cast_pos.mpr hm

/-- For `1 ≤ m`, `(X ^ m - 1 : ℂ[X]).natDegree = m`. -/
lemma natDegree_X_pow_sub_one {m : ℕ} (hm : 1 ≤ m) :
    (Polynomial.X ^ m - 1 : ℂ[X]).natDegree = m := by
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
  · exact Polynomial.natDegree_X_pow m
  · simp
    omega

/-- For `1 ≤ m` and `0 ≤ r`, the `m`-fold lemniscate `L_m^r` is nonempty. -/
lemma nonempty_lemniscate_set {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 ≤ r) :
    (lemniscate m r).Nonempty := by
  let P : ℂ[X] := Polynomial.X ^ m - Polynomial.C (1 + (r : ℂ) ^ m)
  have hdeg : 0 < P.degree := by
    rw [Polynomial.degree_sub_eq_left_of_degree_lt]
    · rw [Polynomial.degree_X_pow]
      exact Nat.cast_pos.mpr hm
    · rw [Polynomial.degree_X_pow]
      exact Polynomial.degree_C_le.trans_lt (Nat.cast_pos.mpr hm)
  obtain ⟨z₀, hz₀⟩ := Complex.exists_root hdeg
  have hz₀_eq : z₀ ^ m - 1 = (r : ℂ) ^ m := by
    have h1 := Polynomial.IsRoot.def.mp hz₀
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_C] at h1
    linear_combination h1
  refine ⟨z₀, ?_⟩
  change ‖z₀ ^ m - 1‖ = r ^ m
  rw [hz₀_eq, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr]

/-- For `1 ≤ m`, the `m`-fold lemniscate `L_m^r` is compact. -/
lemma isCompact_lemniscate_set {m : ℕ} (hm : 1 ≤ m) (r : ℝ) :
    IsCompact (lemniscate m r) := by
  have hsub : lemniscate m r ⊆
      {z : ℂ | ‖(Polynomial.X ^ m - 1 : ℂ[X]).eval z‖ ≤ r ^ m} := by
    intro z hz
    change ‖z ^ m - 1‖ = r ^ m at hz
    simp [hz]
  have hcomp := Complex.isCompact_lemniscate (monic_X_pow_sub_one hm)
    (by rw [natDegree_X_pow_sub_one hm]; exact hm) r
  rw [natDegree_X_pow_sub_one hm] at hcomp
  exact hcomp.of_isClosed_subset
    (isClosed_eq (by fun_prop) continuous_const) hsub

private lemma norm_eval_le_of_mem_sublevel_lemniscate {m : ℕ} (hm : 1 ≤ m) {r : ℝ}
    (Q : ℂ[X]) {B : ℝ} (hB : ∀ w ∈ lemniscate m r, ‖Q.eval w‖ ≤ B)
    {z : ℂ} (hz : ‖z ^ m - 1‖ ≤ r ^ m) : ‖Q.eval z‖ ≤ B := by
  rcases eq_or_lt_of_le hz with heq | hlt
  · exact hB z heq
  · let U : Set ℂ := {w : ℂ | ‖w ^ m - 1‖ < r ^ m}
    have hU_open : IsOpen U := isOpen_lt (by fun_prop) continuous_const
    have hU_sub : U ⊆ {w : ℂ | ‖(Polynomial.X ^ m - 1 : ℂ[X]).eval w‖ ≤ r ^ m} := by
      intro w hw
      change ‖w ^ m - 1‖ < r ^ m at hw
      simp [hw.le]
    have hcomp := Complex.isCompact_lemniscate (monic_X_pow_sub_one hm)
      (by rw [natDegree_X_pow_sub_one hm]; exact hm) r
    rw [natDegree_X_pow_sub_one hm] at hcomp
    have hU_bdd : IsBounded U := hcomp.isBounded.subset hU_sub
    have hclosed : IsClosed {w : ℂ | ‖w ^ m - 1‖ ≤ r ^ m} :=
      isClosed_le (by fun_prop) continuous_const
    have hcl_sub : closure U ⊆ {w : ℂ | ‖w ^ m - 1‖ ≤ r ^ m} :=
      closure_minimal (fun _ (hw : ‖_ ^ m - 1‖ < r ^ m) ↦ hw.le) hclosed
    have hfront : ∀ w ∈ frontier U, ‖Q.eval w‖ ≤ B := by
      intro w hw
      have hw_le : ‖w ^ m - 1‖ ≤ r ^ m := hcl_sub hw.1
      rw [hU_open.frontier_eq] at hw
      have hw_ge : r ^ m ≤ ‖w ^ m - 1‖ := le_of_not_gt hw.2
      exact hB w (le_antisymm hw_le hw_ge)
    have hdiff : DiffContOnCl ℂ (fun w ↦ Q.eval w) U :=
      ⟨Q.differentiable.differentiableOn, Q.continuous.continuousOn⟩
    exact Complex.norm_le_of_forall_mem_frontier_norm_le hU_bdd hdiff hfront (subset_closure hlt)

/-- The logarithmic capacity of the `m`-fold lemniscate `L_m^r = {z : ℂ | ‖z^m - 1‖ = r^m}`
(`1 ≤ m`, `0 < r`) equals `r`. -/
theorem logCapacity_lemniscate_eq {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    Complex.logCapacity (lemniscate m r) = r := by
  let P : ℂ[X] := Polynomial.X ^ m - 1
  let F : Set ℂ := polySublevelLemniscate P (r ^ m)
  have hP_mon : P.Monic := monic_X_pow_sub_one hm
  have hP_deg : P.natDegree = m := natDegree_X_pow_sub_one hm
  have hF_eq : F = {z : ℂ | ‖P.eval z‖ ≤ r ^ P.natDegree} := by
    ext z
    simp [F, hP_deg]
  have hF_comp : IsCompact F := hF_eq ▸ Complex.isCompact_lemniscate hP_mon (by omega) r
  have hcap_F : Complex.logCapacity F = r :=
    hF_eq ▸ Complex.logCapacity_lemniscate hP_mon (by omega) hr.le
  have hE_comp : IsCompact (lemniscate m r) := isCompact_lemniscate_set hm r
  have hE_ne : (lemniscate m r).Nonempty := nonempty_lemniscate_set hm hr.le
  have hsub : lemniscate m r ⊆ F := fun z hz ↦ by
    change ‖z ^ m - 1‖ = r ^ m at hz
    simp [F, P, hz]
  refine le_antisymm ((Complex.logCapacity_mono hsub hF_comp.isBounded).trans_eq hcap_F) ?_
  have hle_F : Complex.logCapacity F ≤ Complex.logCapacity (lemniscate m r) := by
    refine ge_of_tendsto (Complex.tendsto_chebyshevNumber_rpow_inv hE_comp.isBounded)
      (Eventually.of_forall fun k ↦ ?_)
    have hcheb : Complex.chebyshevNumber (k + 1) F ≤
        Complex.chebyshevNumber (k + 1) (lemniscate m r) := by
      obtain ⟨Q, hQ_mon, hQ_deg, hQ_bound⟩ :=
        Complex.exists_monic_chebyshevPolynomial hE_comp hE_ne (k + 1)
      refine Complex.chebyshevNumber_le_of_monic hF_comp.isBounded hQ_mon hQ_deg
        (Complex.chebyshevNumber_nonneg _ _) fun z hz ↦ ?_
      simp only [F, P, polySublevelLemniscate_def, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one, mem_ofPred_eq] at hz
      exact norm_eval_le_of_mem_sublevel_lemniscate hm Q hQ_bound hz
    exact (Complex.logCapacity_le_chebyshevNumber_rpow hF_comp.isBounded (by omega)).trans
      (Real.rpow_le_rpow (Complex.chebyshevNumber_nonneg _ _) hcheb (by positivity))
  exact hcap_F.symm.trans_le hle_F

/-- For `1 ≤ m` and `0 < r`, the `m`-fold lemniscate `L_m^r` is infinite. -/
lemma infinite_lemniscate {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    (lemniscate m r).Infinite := by
  intro hfin
  have h0 := Complex.logCapacity_of_finite hfin
  rw [logCapacity_lemniscate_eq hm hr] at h0
  linarith

private lemma chebyshevNorm_lemniscate_mul {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    chebyshevNorm (lemniscate m r) (n * m) = r ^ (n * m) := by
  let E : Set ℂ := lemniscate m r
  let Q₀ : ℂ[X] := (Polynomial.X ^ m - 1) ^ n
  have hE_comp : IsCompact E := isCompact_lemniscate_set hm r
  have hE_ne : E.Nonempty := nonempty_lemniscate_set hm hr.le
  have hcap : Complex.logCapacity E = r := logCapacity_lemniscate_eq hm hr
  have hQ₀_mon : Q₀.Monic := (monic_X_pow_sub_one hm).pow n
  have hQ₀_deg : Q₀.natDegree = n * m := by
    rw [Polynomial.natDegree_pow, natDegree_X_pow_sub_one hm, mul_comm]
  have hsup_le : Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E Q₀ ≤ r ^ (n * m) := by
    refine Polynomial.complexWeightedSupNorm_le (pow_nonneg hr.le _) fun z hz ↦ ?_
    change ‖z ^ m - 1‖ = r ^ m at hz
    simp [Q₀, hz, ← pow_mul, mul_comm m n]
  have h_upper : chebyshevNorm E (n * m) ≤ r ^ (n * m) :=
    (Polynomial.complexWeightedChebyshevNorm_le hQ₀_mon hQ₀_deg).trans hsup_le
  have h_widom := Complex.one_le_widomFactor hE_comp hE_ne (hr.trans_eq hcap.symm) (n * m)
  rw [Complex.widomFactor_def, hcap] at h_widom
  have h_lower : r ^ (n * m) ≤ chebyshevNorm E (n * m) :=
    (one_le_div (pow_pos hr _)).mp h_widom
  exact le_antisymm h_upper h_lower

/-- On the `m`-fold lemniscate `L_m^r`, the Chebyshev polynomial of degree `n * m` is
`(X ^ m - 1) ^ n`. -/
theorem chebyshevPoly_lemniscate_mul {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    chebyshevPoly (lemniscate m r) (n * m) = (Polynomial.X ^ m - 1) ^ n := by
  let E : Set ℂ := lemniscate m r
  let w : ℂ → ℝ := fun _ ↦ 1
  have hw : ContinuousOn w E := continuousOn_const
  let Q₀ : ℂ[X] := (Polynomial.X ^ m - 1) ^ n
  have hE_comp : IsCompact E := isCompact_lemniscate_set hm r
  have hE_inf : E.Infinite := infinite_lemniscate hm hr
  have hQ₀_mon : Q₀.Monic := (monic_X_pow_sub_one hm).pow n
  have hQ₀_deg : Q₀.natDegree = n * m := by
    rw [Polynomial.natDegree_pow, natDegree_X_pow_sub_one hm, mul_comm]
  have hsup_eq : Polynomial.complexWeightedSupNorm w E Q₀ =
      Polynomial.complexWeightedChebyshevNorm w E (n * m) := by
    change Polynomial.complexWeightedSupNorm (fun _ ↦ 1) E Q₀ = chebyshevNorm E (n * m)
    rw [chebyshevNorm_lemniscate_mul hm hr n]
    refine le_antisymm ?_ ?_
    · refine Polynomial.complexWeightedSupNorm_le (pow_nonneg hr.le _) fun z hz ↦ ?_
      change ‖z ^ m - 1‖ = r ^ m at hz
      simp [Q₀, hz, ← pow_mul, mul_comm m n]
    · rw [← chebyshevNorm_lemniscate_mul hm hr n]
      exact Polynomial.complexWeightedChebyshevNorm_le hQ₀_mon hQ₀_deg
  have h1 := Polynomial.isComplexWeightedChebyshev_complexWeightedChebyshev hE_comp hw (n * m)
  have h2 : Polynomial.IsComplexWeightedChebyshev w E (n * m) Q₀ :=
    Polynomial.isComplexWeightedChebyshev_iff.mpr ⟨hQ₀_mon, hQ₀_deg, hsup_eq⟩
  obtain ⟨s, hs_sub, hs_card⟩ := hE_inf.exists_subset_card_eq (n * m)
  let e : Fin (n * m) ↪ ℂ :=
    (s.equivFinOfCardEq hs_card).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hsupp : ∃ z : Fin (n * m) → ℂ, Function.Injective z ∧ ∀ j, z j ∈ E ∧ w (z j) ≠ 0 :=
    ⟨e, e.injective, fun j ↦ ⟨hs_sub ((s.equivFinOfCardEq hs_card).symm j).2, one_ne_zero⟩⟩
  rw [chebyshevPoly_def]
  exact Polynomial.eq_of_isComplexWeightedChebyshev hE_comp hw hsupp h1 h2

/-- At every multiple `n * m`, the Widom factor of `L_m^r` equals `1`. -/
theorem paperWidomFactor_lemniscate_mul {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) (n : ℕ) :
    paperWidomFactor (n * m) (lemniscate m r) = 1 := by
  rw [paperWidomFactor_def, chebyshevNorm_lemniscate_mul hm hr n, logCapacity_lemniscate_eq hm hr,
    div_self (pow_ne_zero _ hr.ne')]

/-- Rotational-conjugation decomposition (`§3.2.1`, `\eqref{eq:cheb_lemniscate}`): on `L_m^r`
(`1 ≤ m`, `0 < r`), the Chebyshev polynomial of degree `n * m + l` (`l < m`) has real
coefficients and factors as `X ^ l * q (X ^ m)` for a monic real polynomial `q` of degree `n`. -/
theorem lemniscate_chebyshevPoly_decomp {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r)
    (n : ℕ) {l : ℕ} (hl : l < m) :
    ∃ q : ℝ[X], q.Monic ∧ q.natDegree = n ∧
      chebyshevPoly (lemniscate m r) (n * m + l) =
        Polynomial.X ^ l * (q.map (algebraMap ℝ ℂ)).comp (Polynomial.X ^ m) := by
  have hE : IsCompact (lemniscate m r) := isCompact_lemniscate_set hm r
  have hconj : ∀ z ∈ lemniscate m r, star z ∈ lemniscate m r := by
    intro z hz
    change ‖z ^ m - 1‖ = r ^ m at hz
    change ‖(star z) ^ m - 1‖ = r ^ m
    rw [← star_pow, ← star_one, ← star_sub, norm_star, hz]
  have hrot : ∀ z ∈ lemniscate m r,
      Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z ∈ lemniscate m r := by
    intro z hz
    change ‖z ^ m - 1‖ = r ^ m at hz
    change ‖(Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) * z) ^ m - 1‖ = r ^ m
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hω : Complex.exp (2 * Real.pi * Complex.I / (m : ℂ)) ^ m = 1 := by
      rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hm_ne, Complex.exp_two_pi_mul_I]
    rw [mul_pow, hω, one_mul, hz]
  let f := (infinite_lemniscate hm hr).natEmbedding
  have hsupp : ∃ z : Fin (n * m + l) → ℂ, Function.Injective z ∧ ∀ j, z j ∈ lemniscate m r :=
    ⟨fun j ↦ (f j.1 : ℂ), fun _ _ h ↦ Fin.ext (f.injective (Subtype.ext h)),
      fun j ↦ (f j.1).2⟩
  rw [chebyshevPoly_def]
  exact Polynomial.exists_real_monic_comp_pow_of_rot_conj_inv hE hconj hm hrot n hl hsupp

end LemniscateWidom

/-! ### 3. Slit Circular Lune `C_2 = [-2, 2]` Widom Factor (`§4.1.3`) -/

section CircularLuneTwo

/-- The logarithmic capacity of the slit circular lune `C_2 = [-2, 2]` equals `1`. -/
theorem logCapacity_circularLuneTwo : Complex.logCapacity circularLuneTwo = 1 := by
  rw [circularLuneTwo_def, Complex.logCapacity_ofReal_Icc (by norm_num)]
  norm_num

private noncomputable def scaledChebyshevTwo (n : ℕ) : ℂ[X] :=
  Polynomial.C (2 : ℂ) *
    (Polynomial.Chebyshev.T ℂ (n : ℤ)).comp (Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.X)

private lemma natDegree_half_X : (Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.X).natDegree = 1 :=
  Polynomial.natDegree_C_mul_X _ (inv_ne_zero two_ne_zero)

private lemma leadingCoeff_half_X :
    (Polynomial.C ((2 : ℂ)⁻¹) * Polynomial.X).leadingCoeff = (2 : ℂ)⁻¹ := by
  rw [Polynomial.leadingCoeff_C_mul_X]

private lemma scaledChebyshevTwo_natDegree (n : ℕ) : (scaledChebyshevTwo n).natDegree = n := by
  rw [scaledChebyshevTwo, Polynomial.natDegree_C_mul two_ne_zero, Polynomial.natDegree_comp,
    Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast, natDegree_half_X, mul_one]

private lemma scaledChebyshevTwo_monic {n : ℕ} (hn : 1 ≤ n) : (scaledChebyshevTwo n).Monic := by
  have hT_deg : (Polynomial.Chebyshev.T ℂ (n : ℤ)).natDegree = n := by
    rw [Polynomial.Chebyshev.natDegree_T, Int.natAbs_natCast]
  have hT_lc : (Polynomial.Chebyshev.T ℂ (n : ℤ)).leadingCoeff = 2 ^ (n - 1) := by
    rw [Polynomial.Chebyshev.leadingCoeff_T, Int.natAbs_natCast]
  rw [Polynomial.Monic.def, scaledChebyshevTwo, Polynomial.leadingCoeff_mul,
    Polynomial.leadingCoeff_C, Polynomial.leadingCoeff_comp (by rw [natDegree_half_X]; omega),
    hT_lc, hT_deg, leadingCoeff_half_X, ← mul_assoc]
  have hpow : (2 : ℂ) * 2 ^ (n - 1) = 2 ^ n := by
    conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hpow, ← mul_pow, mul_inv_cancel₀ two_ne_zero, one_pow]

private lemma scaledChebyshevTwo_eval_two_mul_cos (n : ℕ) (θ : ℝ) :
    (scaledChebyshevTwo n).eval ((2 * Real.cos θ : ℝ) : ℂ) =
      2 * ((Real.cos ((n : ℤ) * θ) : ℝ) : ℂ) := by
  simp only [scaledChebyshevTwo, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_X]
  have harg : (2 : ℂ)⁻¹ * ((2 * Real.cos θ : ℝ) : ℂ) = ((Real.cos θ : ℝ) : ℂ) := by
    push_cast
    field_simp [two_ne_zero]
  rw [harg, ← Polynomial.Chebyshev.complex_ofReal_eval_T, Polynomial.Chebyshev.T_real_cos]

private lemma chebyshevNorm_circularLuneTwo_le {n : ℕ} (hn : 1 ≤ n) :
    chebyshevNorm circularLuneTwo n ≤ 2 := by
  refine (Polynomial.complexWeightedChebyshevNorm_le
    (scaledChebyshevTwo_monic hn) (scaledChebyshevTwo_natDegree n)).trans ?_
  refine Polynomial.complexWeightedSupNorm_le (by norm_num) ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx2 : x / 2 ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hcos : 2 * Real.cos (Real.arccos (x / 2)) = x := by
    rw [Real.cos_arccos hx2.1 hx2.2]
    ring
  have hev : (scaledChebyshevTwo n).eval (x : ℂ) =
      2 * ((Real.cos ((n : ℤ) * Real.arccos (x / 2)) : ℝ) : ℂ) := by
    conv_lhs => rw [← hcos]
    exact scaledChebyshevTwo_eval_two_mul_cos n (Real.arccos (x / 2))
  rw [abs_one, one_mul, hev, norm_mul, Complex.norm_two, Complex.norm_real, Real.norm_eq_abs]
  linarith [Real.abs_cos_le_one ((n : ℤ) * Real.arccos (x / 2))]

private lemma le_chebyshevNorm_circularLuneTwo {n : ℕ} (hn : 1 ≤ n) :
    2 ≤ chebyshevNorm circularLuneTwo n := by
  refine Polynomial.le_complexWeightedChebyshevNorm fun P hP hdeg ↦ ?_
  by_contra hlt
  push Not at hlt
  set T₂ := scaledChebyshevTwo n
  have hT₂_mon : T₂.Monic := scaledChebyshevTwo_monic hn
  have hT₂_deg : T₂.natDegree = n := scaledChebyshevTwo_natDegree n
  let D : ℝ[X] := ∑ i ∈ Finset.range n,
    Polynomial.C (((T₂ - P).coeff i).re) * Polynomial.X ^ i
  have hD_deg : D.natDegree < n := by
    rcases eq_or_ne D 0 with h0 | hne
    · rw [h0, Polynomial.natDegree_zero]
      omega
    · refine (Polynomial.natDegree_lt_iff_degree_lt hne).mpr ?_
      refine (Polynomial.degree_sum_le (Finset.range n) _).trans_lt ?_
      rw [Finset.sup_lt_iff]
      · intro i hi
        rw [Finset.mem_range] at hi
        exact (Polynomial.degree_C_mul_X_pow_le i _).trans_lt (Nat.cast_lt.mpr hi)
      · exact WithBot.bot_lt_coe n
  have hD_eval : ∀ x : ℝ, D.eval x = ((T₂ - P).eval (x : ℂ)).re := by
    intro x
    have hcoeff_ge : ∀ m : ℕ, n ≤ m → (T₂ - P).coeff m = 0 := by
      intro m hm
      rw [Polynomial.coeff_sub]
      rcases eq_or_lt_of_le hm with rfl | hgt
      · rw [← hT₂_deg, Polynomial.coeff_natDegree, hT₂_mon.leadingCoeff,
          hT₂_deg, ← hdeg, Polynomial.coeff_natDegree, hP.leadingCoeff, sub_self]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hT₂_deg ▸ hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg ▸ hgt), sub_self]
    have hdeg_lt : (T₂ - P).natDegree < n + 1 := by
      rcases eq_or_ne (T₂ - P) 0 with h0 | hne
      · rw [h0, Polynomial.natDegree_zero]
        omega
      · have hle : (T₂ - P).natDegree ≤ n := by
          by_contra hgt
          push Not at hgt
          exact Polynomial.leadingCoeff_ne_zero.mpr hne (hcoeff_ge _ hgt.le)
        omega
    rw [Polynomial.eval_eq_sum_range' hdeg_lt, Finset.sum_range_succ, hcoeff_ge n le_rfl,
      zero_mul, add_zero]
    have hL : D.eval x = ∑ i ∈ Finset.range n, ((T₂ - P).coeff i).re * x ^ i := by
      rw [← Polynomial.coe_evalRingHom, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X_pow]
    have hR : (∑ i ∈ Finset.range n, (T₂ - P).coeff i * (x : ℂ) ^ i).re =
        ∑ i ∈ Finset.range n, ((T₂ - P).coeff i).re * x ^ i := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Complex.ofReal_pow, mul_comm, Complex.re_ofReal_mul, mul_comm]
    exact hL.trans hR.symm
  let θ : ℕ → ℝ := fun k ↦ (k : ℝ) * Real.pi / (n : ℝ)
  let x : ℕ → ℝ := fun k ↦ 2 * Real.cos (θ k)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hD_node : ∀ k ≤ n, D.eval (x k) = 2 * (-1 : ℝ) ^ k - (P.eval ((x k : ℝ) : ℂ)).re := by
    intro k hk
    rw [hD_eval, Polynomial.eval_sub, Complex.sub_re]
    have hT_node : (T₂.eval ((x k : ℝ) : ℂ)).re = 2 * (-1 : ℝ) ^ k := by
      rw [scaledChebyshevTwo_eval_two_mul_cos]
      have harg : ((n : ℤ) : ℝ) * θ k = (k : ℝ) * Real.pi := by
        dsimp [θ]
        push_cast
        field_simp [hn_pos.ne']
      simp only [Complex.mul_re, Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat,
        Complex.ofReal_im, zero_mul, sub_zero, harg, Real.cos_nat_mul_pi]
    rw [hT_node]
  have hP_node : ∀ k ≤ n, |(P.eval ((x k : ℝ) : ℂ)).re| < 2 := by
    intro k hk
    have hx_mem : ((x k : ℝ) : ℂ) ∈ circularLuneTwo := by
      refine ⟨x k, ⟨?_, ?_⟩, rfl⟩
      · linarith [Real.neg_one_le_cos (θ k)]
      · linarith [Real.cos_le_one (θ k)]
    have hle := @Polynomial.le_complexWeightedSupNorm_of_continuousOn
      (fun _ ↦ (1 : ℝ)) circularLuneTwo
      (isCompact_Icc.image Complex.continuous_ofReal) continuousOn_const P _ hx_mem
    rw [abs_one, one_mul] at hle
    exact (Complex.abs_re_le_norm _).trans_lt (hle.trans_lt hlt)
  have hx_anti : ∀ k < n, x (k + 1) < x k := by
    intro k hk
    have hθ_lt : θ k < θ (k + 1) := by
      dsimp [θ]
      exact div_lt_div_of_pos_right
        (mul_lt_mul_of_pos_right (by exact_mod_cast Nat.lt_succ_self k) Real.pi_pos) hn_pos
    have hθ_nonneg : 0 ≤ θ k := by
      dsimp [θ]
      positivity
    have hθ_le_pi : θ (k + 1) ≤ Real.pi := by
      dsimp [θ]
      rw [div_le_iff₀ hn_pos]
      have hkn : ((k + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk
      nlinarith [Real.pi_pos]
    exact mul_lt_mul_of_pos_left
      (Real.strictAntiOn_cos ⟨hθ_nonneg, hθ_le_pi.trans' hθ_lt.le⟩
        ⟨hθ_nonneg.trans hθ_lt.le, hθ_le_pi⟩ hθ_lt) two_pos
  have hex_root : ∀ k : Fin n, ∃ r ∈ Set.Ioo (x (k.1 + 1)) (x k.1), D.eval r = 0 := by
    intro k
    have hxk_lt : x (k.1 + 1) < x k.1 := hx_anti k.1 k.2
    rcases Nat.even_or_odd k.1 with hev | hodd
    · have hpos : 0 < D.eval (x k.1) := by
        rw [hD_node k.1 k.2.le, hev.neg_one_pow, mul_one]
        linarith [(abs_lt.mp (hP_node k.1 k.2.le)).2]
      have hneg : D.eval (x (k.1 + 1)) < 0 := by
        rw [hD_node (k.1 + 1) k.2, (hev.add_one).neg_one_pow, mul_neg_one]
        linarith [(abs_lt.mp (hP_node (k.1 + 1) k.2)).1]
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc hxk_lt.le D.continuous.continuousOn
        (⟨hneg.le, hpos.le⟩ : (0 : ℝ) ∈ Set.Icc (D.eval (x (k.1 + 1))) (D.eval (x k.1)))
      refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩, hr_eq⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
    · have hneg : D.eval (x k.1) < 0 := by
        rw [hD_node k.1 k.2.le, hodd.neg_one_pow, mul_neg_one]
        linarith [(abs_lt.mp (hP_node k.1 k.2.le)).1]
      have hpos : 0 < D.eval (x (k.1 + 1)) := by
        rw [hD_node (k.1 + 1) k.2, (hodd.add_odd odd_one).neg_one_pow, mul_one]
        linarith [(abs_lt.mp (hP_node (k.1 + 1) k.2)).2]
      obtain ⟨r, hr_mem, hr_eq⟩ := intermediate_value_Icc' hxk_lt.le D.continuous.continuousOn
        (⟨hneg.le, hpos.le⟩ : (0 : ℝ) ∈ Set.Icc (D.eval (x k.1)) (D.eval (x (k.1 + 1))))
      refine ⟨r, ⟨lt_of_le_of_ne hr_mem.1 ?_, lt_of_le_of_ne hr_mem.2 ?_⟩, hr_eq⟩
      · rintro rfl; linarith
      · rintro rfl; linarith
  choose r hr_mem hr_root using hex_root
  have hr_inj : Function.Injective r := by
    have hanti : StrictAnti r := by
      intro i j hij
      have hle : x j.1 ≤ x (i.1 + 1) := by
        have hstep : ∀ d : ℕ, i.1 + 1 + d ≤ n → x (i.1 + 1 + d) ≤ x (i.1 + 1) := by
          intro d hle_n
          induction d with
          | zero => simp
          | succ d ihd =>
            have hlt_n : i.1 + 1 + d < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hle_n
            exact (hx_anti _ hlt_n).le.trans (ihd (Nat.le_of_succ_le hle_n))
        obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hij)
        have hidx : (i.1).succ + d = i.1 + 1 + d := rfl
        have hjn : i.1 + 1 + d ≤ n := by
          rw [← hidx, ← hd]
          exact j.2.le
        have hres := hstep d hjn
        rwa [← hidx, ← hd] at hres
      exact (hr_mem j).2.trans_le (hle.trans (hr_mem i).1.le)
    exact hanti.injective
  have hD_zero : D = 0 := Polynomial.eq_zero_of_natDegree_lt_of_roots hD_deg hr_inj hr_root
  have h0_pos : 0 < D.eval (x 0) := by
    rw [hD_node 0 (Nat.zero_le n)]
    simp only [pow_zero, mul_one]
    linarith [(abs_lt.mp (hP_node 0 (Nat.zero_le n))).2]
  simp [hD_zero] at h0_pos

/-- For every `n ≥ 1`, the `n`-th Chebyshev constant of `C_2 = [-2, 2]` equals `2`. -/
theorem chebyshevNorm_circularLuneTwo {n : ℕ} (hn : 1 ≤ n) :
    chebyshevNorm circularLuneTwo n = 2 :=
  le_antisymm (chebyshevNorm_circularLuneTwo_le hn) (le_chebyshevNorm_circularLuneTwo hn)

/-- For every `n ≥ 1`, the `n`-th Widom factor of `C_2 = [-2, 2]` equals `2`. -/
theorem paperWidomFactor_circularLuneTwo {n : ℕ} (hn : 1 ≤ n) :
    paperWidomFactor n circularLuneTwo = 2 := by
  rw [paperWidomFactor_def, chebyshevNorm_circularLuneTwo hn, logCapacity_circularLuneTwo,
    one_pow, div_one]

end CircularLuneTwo

/-! ### 4. Zero-Counting Measure on Even-Degree Bernoulli Lemniscate Polynomials (`§4.3.4`) -/

section BernoulliZeroCounting

/-- For every `n ≥ 1`, the normalized zero-counting measure of the degree-`2n` Chebyshev
polynomial on the critical Bernoulli lemniscate `L = L_2^1` equals `(1 / 2) * (δ_{-1} + δ_1)`. -/
theorem zeroCountingMeasure_chebyshevPoly_bernoulli_even {n : ℕ} (hn : 1 ≤ n) :
    (chebyshevPoly criticalBernoulliLemniscate (2 * n)).zeroCountingMeasure =
      (1 / 2 : ℝ≥0∞) • (Measure.dirac (-1 : ℂ) + Measure.dirac (1 : ℂ)) := by
  have hT : chebyshevPoly criticalBernoulliLemniscate (2 * n) =
      (Polynomial.X ^ 2 - 1 : ℂ[X]) ^ n := by
    rw [criticalBernoulliLemniscate_def, bernoulliLemniscate_def, mul_comm 2 n]
    exact chebyshevPoly_lemniscate_mul (by omega : 1 ≤ 2) zero_lt_one n
  let P : ℂ[X] := (Polynomial.X ^ 2 - 1 : ℂ[X]) ^ n
  have hdeg : P.natDegree = 2 * n := by
    rw [Polynomial.natDegree_pow, natDegree_X_pow_sub_one (by omega : 1 ≤ 2), mul_comm]
  have hdeg_ne : P.natDegree ≠ 0 := by omega
  have hfac : (Polynomial.X ^ 2 - 1 : ℂ[X]) = (Polynomial.X - 1) * (Polynomial.X + 1) := by ring
  have hmul_ne : (Polynomial.X - 1 : ℂ[X]) * (Polynomial.X + 1) ≠ 0 := by
    simpa [sub_eq_add_neg] using
      ((Polynomial.monic_X_sub_C (1 : ℂ)).mul (Polynomial.monic_X_sub_C (-1 : ℂ))).ne_zero
  have hroots : P.roots = n • ((1 : ℂ) ::ₘ {(-1 : ℂ)}) := by
    dsimp [P]
    rw [hfac, Polynomial.roots_pow _ n, Polynomial.roots_mul hmul_ne]
    have hr1 : (Polynomial.X - 1 : ℂ[X]).roots = {1} := by
      simpa using Polynomial.roots_X_sub_C (1 : ℂ)
    have hr2 : (Polynomial.X + 1 : ℂ[X]).roots = {-1} := by
      simpa [sub_eq_add_neg] using Polynomial.roots_X_sub_C (-1 : ℂ)
    rw [hr1, hr2, Multiset.singleton_add]
  rw [hT]
  change P.zeroCountingMeasure = _
  rw [Polynomial.zeroCountingMeasure_of_natDegree_ne_zero hdeg_ne, hdeg, hroots,
    Multiset.map_nsmul, Multiset.sum_nsmul, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton, add_comm (Measure.dirac (1 : ℂ)),
    ← Nat.cast_smul_eq_nsmul ℝ≥0∞ n (Measure.dirac (-1 : ℂ) + Measure.dirac (1 : ℂ)), smul_smul]
  congr 1
  have hn_ne : (n : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hn_top : (n : ℝ≥0∞) ≠ ⊤ := ENNReal.natCast_ne_top n
  rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
    mul_assoc, ENNReal.inv_mul_cancel hn_ne hn_top, mul_one, one_div]

end BernoulliZeroCounting

end Papers.arxiv_2405_05067
