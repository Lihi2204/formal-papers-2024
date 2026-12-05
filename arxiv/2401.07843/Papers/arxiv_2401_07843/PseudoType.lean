module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Supriyo Jana, "Characterization and
   dynamics of certain classes of polynomial vector fields on the torus", arXiv:2401.07843,
   https://arxiv.org/abs/2401.07843, DOI: https://doi.org/10.1016/j.jmaa.2024.128875. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Flow.DarbouxIntegrability.Algebraic
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.CompactFlows
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals
public import Papers.arxiv_2401_07843.Defs
public import Papers.arxiv_2401_07843.InvariantCurves

import Mathlib.Algebra.MvPolynomial.Division
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Data.Set.Card
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Pseudo-Type Vector Fields, Lie Brackets, and Meridian Multiplicity Bounds

Classification, complete integrability, Lie-bracket structure, and invariant-meridian bounds for
pseudo-type-$n$ polynomial vector fields on $\mathbb{T}^2_a \subset \mathbb{R}^3$, together with
meridian extactic multiplicity and finiteness criteria for Supriyo Jana, *"Characterization and
dynamics of certain classes of polynomial vector fields on the torus"* (`arXiv:2401.07843`,
`manuscript_rev2.tex`).

## Main declarations

* `Papers.arxiv_2401_07843.chi_two_and_radial_eq_zero_of_isHomogeneous_le`,
  `Papers.arxiv_2401_07843.chi_two_eq_zero_of_isHomogeneous_le`: vanishing of `χ 2` and
  `χ 0 * X 0 + χ 1 * X 1` for homogeneous vector fields on `torusSet a`.
* `Papers.arxiv_2401_07843.isVecFieldOnTorus_pseudoType_iff`,
  `Papers.arxiv_2401_07843.isCompletelyIntegrable_of_isPseudoType`,
  `Papers.arxiv_2401_07843.polyLieBracket_pseudoType_two_eq_zero_or_three`: classification,
  complete integrability, and Lie-bracket dichotomy for pseudo-type vector fields on `torusSet a`.
* `Papers.arxiv_2401_07843.sum_meridianPlaneMult_le_totalDegree`,
  `Papers.arxiv_2401_07843.finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero`,
  `Papers.arxiv_2401_07843.finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero`,
  `Papers.arxiv_2401_07843.ncard_invariantMeridians_eq_two_mul_planes`: meridian factor
  multiplicity sum bound and finiteness / cardinality criteria.
* `Papers.arxiv_2401_07843.pseudoType_invariantMeridians_bound_and_singular`,
  `Papers.arxiv_2401_07843.exists_pseudoType_invariantMeridians_eq`,
  `Papers.arxiv_2401_07843.not_isPeriodicOrbitIn_of_isPseudoType_invariantMeridian`,
  `Papers.arxiv_2401_07843.polyLieBracket_pseudoType_two_invariantMeridians_le_two`: sharp
  invariant-meridian bounds, singular-locus containment, and non-periodicity.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`):
Proposition 1.1 (`\label{hom-lemma}`, L162–164, L469–481), Theorem 2.3 (`\label{thm:hom-vfld}`,
L187–189, L483–485), Corollary 4.8 (`\label{lie-pseudo-2}`, L487–492), Section 5 extactic bounds
(L503–536), Proposition 5.2 (`\label{ch-invariant-mer}`, L537–548), Remark 5.3 (L549–551), and
Proposition 5.7 (`\label{pseudo-2-mer}`, L644–649).

## Formalization Notes

None.

Developed under standard Lean axioms.
-/

public section
namespace Papers.arxiv_2401_07843
open MvPolynomial
open PaperLib
open PaperLib.MvPolynomial PaperLib.Dynamics

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "Poly3" => MvPolynomial (Fin 3) ℝ

/-! ### 1. Homogeneous Components on the Torus -/

private def horizWeight (s : Fin 3 →₀ ℕ) : ℕ := s 0 + s 1
private lemma horizWeight_ge_of_mem_support_mul {P Q : Poly3} {p q : ℕ}
    (hP : ∀ s ∈ P.support, p ≤ horizWeight s) (hQ : ∀ t ∈ Q.support, q ≤ horizWeight t) :
    ∀ μ ∈ (P * Q).support, p + q ≤ horizWeight μ := by
  classical
  intro μ hμ; rw [mem_support_iff, coeff_mul] at hμ
  obtain ⟨⟨s, t⟩, hst, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Finset.mem_antidiagonal] at hst; dsimp only at hst; rw [← hst]
  have hs := hP s (mem_support_iff.mpr (left_ne_zero_of_mul hne))
  have ht := hQ t (mem_support_iff.mpr (right_ne_zero_of_mul hne))
  simp only [horizWeight, Finsupp.add_apply] at *; omega
private lemma radSq_ne_zero : (X 0 ^ 2 + X 1 ^ 2 : Poly3) ≠ 0 := by
  intro h0; have hev := congr_arg (eval ![1, 0, 0]) h0; simp at hev
private lemma radSq_horizWeight_ge_two :
    ∀ t ∈ (X 0 ^ 2 + X 1 ^ 2 : Poly3).support, 2 ≤ horizWeight t := by
  classical
  intro t ht
  rcases Finset.mem_union.mp (support_add ht) with h0 | h1 <;> rw [X_pow_eq_monomial] at * <;>
    { have heq := Finset.mem_singleton.mp (support_monomial_subset ‹_›)
      subst heq; simp [horizWeight] }
private lemma homogeneousComponent_mul_isHomogeneous_right' {B v : Poly3} {k dv : ℕ}
    (hv : v.IsHomogeneous dv) :
    homogeneousComponent (k + dv) (B * v) = homogeneousComponent k B * v := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent B]; rw [Finset.sum_mul, map_sum]
  by_cases hk : k ∈ Finset.range (B.totalDegree + 1)
  · rw [Finset.sum_eq_single k (fun i _ hik ↦ ?_) (fun hk' ↦ absurd hk hk')]
    · exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous k B).mul hv)
    · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i B).mul hv),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · have hk_gt : B.totalDegree < k := by rw [Finset.mem_range, not_lt] at hk; omega
    rw [homogeneousComponent_eq_zero k B hk_gt, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i B).mul hv),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
private lemma sum_fin_three_of_isHomogeneous {P : Poly3} {k : ℕ} (hP : P.IsHomogeneous k)
    {μ : Fin 3 →₀ ℕ} (hμ : P.coeff μ ≠ 0) : horizWeight μ + μ 2 = k := by
  have hd := hP hμ
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at hd
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hd; rw [horizWeight]; omega

/-- If `χ` is a polynomial vector field on `torusSet a` (`1 < a`) with `χ 0`, `χ 1` homogeneous of
degree `n` and `χ 2` homogeneous of degree `m ≤ n`, then `χ 2 = 0` and `χ 0 * X 0 + χ 1 * X 1 = 0`.
-/
theorem chi_two_and_radial_eq_zero_of_isHomogeneous_le {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {n m : ℕ} (htorus : IsVecFieldOnTorus a χ)
    (h0 : (χ 0).IsHomogeneous n) (h1 : (χ 1).IsHomogeneous n)
    (h2 : (χ 2).IsHomogeneous m) (hmn : m ≤ n) : χ 2 = 0 ∧ χ 0 * X 0 + χ 1 * X 1 = 0 := by
  classical
  obtain ⟨K, hcof⟩ := isVecFieldOnTorus_iff.mp htorus
  set S : Poly3 := χ 0 * X 0 + χ 1 * X 1
  have hS_hom : S.IsHomogeneous (n + 1) :=
    (h0.mul (isHomogeneous_X ℝ 0)).add (h1.mul (isHomogeneous_X ℝ 1))
  have h2_hom : (C 2 * χ 2 * X 2).IsHomogeneous (m + 1) := (h2.C_mul 2).mul (isHomogeneous_X ℝ 2)
  have hvdeg : vecFieldDegree χ ≤ n := by
    rw [vecFieldDegree_le_iff]; intro i; fin_cases i
    exacts [h0.totalDegree_le, h1.totalDegree_le, h2.totalDegree_le.trans hmn]
  have hK_deg : K.totalDegree ≤ n - 1 := degree_cofactor_torusPoly_le hvdeg hcof
  have heq : C 4 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * S + C 2 * χ 2 * X 2 = K * torusPoly a := by
    have h := hasCofactor_iff.mp hcof; rw [mkDerivation_torusPoly] at h; simpa [map_ofNat] using h
  have hR_hom : (X 0 ^ 2 + X 1 ^ 2 : Poly3).IsHomogeneous 2 :=
    ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).add ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)
  have h4S_hom : (C 4 * ((X 0 ^ 2 + X 1 ^ 2) * S)).IsHomogeneous (n + 3) := by
    rw [show n + 3 = 2 + (n + 1) by omega]; exact (hR_hom.mul hS_hom).C_mul 4
  have hlo_deg : (C (-4 * a ^ 2) * S + C 2 * χ 2 * X 2).totalDegree ≤ n + 1 :=
    (totalDegree_add _ _).trans (max_le (hS_hom.C_mul _).totalDegree_le
      (h2_hom.totalDegree_le.trans (by omega)))
  have htop_lhs : homogeneousComponent (n + 3)
      (C 4 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * S + C 2 * χ 2 * X 2) =
      C 4 * ((X 0 ^ 2 + X 1 ^ 2) * S) := by
    rw [show C 4 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * S + C 2 * χ 2 * X 2 =
        C 4 * ((X 0 ^ 2 + X 1 ^ 2) * S) + (C (-4 * a ^ 2) * S + C 2 * χ 2 * X 2) by
        simp only [map_mul, map_neg, map_ofNat]; ring,
      map_add, homogeneousComponent_eq_self h4S_hom,
      homogeneousComponent_eq_zero _ _ (hlo_deg.trans_lt (by omega)), add_zero]
  have hK_zero : K = 0 := by
    rcases Nat.eq_zero_or_pos n with rfl | hn_pos
    · have hK_c : K = C (K.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
      have hev := congr_arg (eval ![a, 0, 0]) heq; rw [hK_c, torusPoly_def] at hev; simp at hev
      rw [hK_c, show K.coeff 0 = 0 by linarith, map_zero]
    · by_contra hK_ne
      let Tlo : Poly3 := C (-2 * a ^ 2) * (X 0 ^ 2 + X 1 ^ 2) + X 2 ^ 2 + C (a ^ 4 - 1)
      have hT_split : torusPoly a = (X 0 ^ 2 + X 1 ^ 2) ^ 2 + Tlo := by
        rw [torusPoly_def]
        simp only [Tlo, map_sub, map_pow, map_one, map_mul, map_neg, map_ofNat]; ring
      have hTlo_deg : Tlo.totalDegree ≤ 2 :=
        (totalDegree_add _ _).trans (max_le ((totalDegree_add _ _).trans (max_le
          (hR_hom.C_mul _).totalDegree_le (totalDegree_X_pow (2 : Fin 3) 2).le))
          (by rw [totalDegree_C]; omega))
      have h4S_eq : C 4 * S = homogeneousComponent (n - 1) K * (X 0 ^ 2 + X 1 ^ 2) := by
        have hrhs : homogeneousComponent (n + 3) (K * torusPoly a) =
            homogeneousComponent (n - 1) K * (X 0 ^ 2 + X 1 ^ 2) ^ 2 := by
          rw [hT_split, mul_add, map_add, show n + 3 = (n - 1) + 4 by omega,
            homogeneousComponent_mul_isHomogeneous_right' (hR_hom.pow 2),
            homogeneousComponent_eq_zero _ _ ((totalDegree_mul K Tlo).trans_lt (by omega)),
            add_zero]
        have htop := htop_lhs.symm.trans (by rw [heq, hrhs])
        exact mul_left_cancel₀ radSq_ne_zero (by linear_combination htop)
      have hsupp_ne : K.support.Nonempty := support_nonempty.mpr hK_ne
      set p : ℕ := (K.support.image horizWeight).min' (hsupp_ne.image horizWeight)
      have hp_le : ∀ s ∈ K.support, p ≤ horizWeight s := fun s hs ↦
        Finset.min'_le _ _ (Finset.mem_image_of_mem horizWeight hs)
      have hp_hom : ∀ s ∈ (homogeneousComponent (n - 1) K).support, p ≤ horizWeight s :=
        fun s hs ↦ hp_le s (by
          rw [support_homogeneousComponent, Finset.mem_filter] at hs; exact hs.1)
      have hzero_ge : ∀ {Q : Poly3}, (∀ s ∈ Q.support, 0 + p + 2 ≤ horizWeight s) →
          ∀ {μ}, horizWeight μ = p → Q.coeff μ = 0 := fun {Q} hQ {μ} hμ ↦ by
        by_contra hne; have := hQ μ (mem_support_iff.mpr hne); omega
      have hcoeff_eq : ∀ μ : Fin 3 →₀ ℕ, horizWeight μ = p →
          (C 2 * χ 2 * X 2).coeff μ = (K * X 2 ^ 2).coeff μ + (a ^ 4 - 1) * K.coeff μ := by
        intro μ hμ
        have hL1 : (C 4 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * S).coeff μ = 0 := by
          rw [show C 4 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * S =
            ((X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * homogeneousComponent (n - 1) K) *
              (X 0 ^ 2 + X 1 ^ 2) by linear_combination (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * h4S_eq]
          exact hzero_ge (horizWeight_ge_of_mem_support_mul (horizWeight_ge_of_mem_support_mul
            (fun _ _ ↦ Nat.zero_le _) hp_hom) radSq_horizWeight_ge_two) hμ
        let Thi : Poly3 := (X 0 ^ 2 + X 1 ^ 2 - 2 * C (a ^ 2)) * (X 0 ^ 2 + X 1 ^ 2)
        have hThi : (K * Thi).coeff μ = 0 := by
          rw [show K * Thi = (K * (X 0 ^ 2 + X 1 ^ 2 - 2 * C (a ^ 2))) * (X 0 ^ 2 + X 1 ^ 2) by
            dsimp [Thi]; ring]
          have hK0 := horizWeight_ge_of_mem_support_mul hp_le
            (Q := X 0 ^ 2 + X 1 ^ 2 - 2 * C (a ^ 2)) (fun _ _ ↦ Nat.zero_le _)
          exact hzero_ge (horizWeight_ge_of_mem_support_mul
            (fun s hs ↦ by simpa using hK0 s hs) radSq_horizWeight_ge_two) hμ
        have htor : torusPoly a = Thi + X 2 ^ 2 + C (a ^ 4 - 1) := by
          rw [torusPoly_def]; simp only [Thi, map_sub, map_pow, map_one]; ring
        have hc := congr_arg (fun P ↦ P.coeff μ) heq
        rwa [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hL1, zero_add, htor, mul_add, mul_add,
          AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          Finsupp.add_apply, hThi, zero_add, mul_comm K (C _), coeff_C_mul] at hc
      let Sp : Finset (Fin 3 →₀ ℕ) := K.support.filter (fun s ↦ horizWeight s = p)
      have hSp_ne : Sp.Nonempty := by
        obtain ⟨s, hs, hps⟩ := Finset.mem_image.mp (Finset.min'_mem _ (hsupp_ne.image horizWeight))
        exact ⟨s, Finset.mem_filter.mpr ⟨hs, hps⟩⟩
      obtain ⟨smin, hsmin, hzmin⟩ :=
        Finset.mem_image.mp (Finset.min'_mem _ (hSp_ne.image (fun s ↦ s 2)))
      obtain ⟨smax, hsmax, hmax⟩ := Finset.exists_max_image Sp (fun s ↦ s 2) hSp_ne
      have hsmin_f := Finset.mem_filter.mp hsmin; have hsmax_f := Finset.mem_filter.mp hsmax
      have hz_le : smin 2 ≤ smax 2 := hmax smin hsmin
      have hc_min_ne : (C 2 * χ 2 * X 2).coeff smin ≠ 0 := by
        have hkx2 : (K * X 2 ^ 2).coeff smin = 0 := by
          rw [X_pow_eq_monomial, coeff_mul_monomial', mul_one]; split_ifs with hle; swap; · rfl
          by_contra hne
          have hu_Sp : smin - Finsupp.single (2 : Fin 3) 2 ∈ Sp := Finset.mem_filter.mpr
            ⟨mem_support_iff.mpr hne, by simpa [horizWeight] using hsmin_f.2⟩
          have hge : smin 2 ≤ (smin - Finsupp.single (2 : Fin 3) 2 : Fin 3 →₀ ℕ) 2 :=
            hzmin ▸ Finset.min'_le _ _ (Finset.mem_image_of_mem (fun s ↦ s 2) hu_Sp)
          have hle2 : 2 ≤ smin 2 := by simpa using hle 2
          simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at hge; omega
        rw [hcoeff_eq smin hsmin_f.2, hkx2, zero_add]
        exact mul_ne_zero (by nlinarith [show 1 < a ^ 2 by nlinarith])
          (mem_support_iff.mp hsmin_f.1)
      let μmax : Fin 3 →₀ ℕ := smax + Finsupp.single 2 2
      have hμmax_hw : horizWeight μmax = p := by
        simpa [μmax, horizWeight, Finsupp.add_apply] using hsmax_f.2
      have hc_max_ne : (C 2 * χ 2 * X 2).coeff μmax ≠ 0 := by
        have hk_μmax : K.coeff μmax = 0 := by
          by_contra hne
          have hle := hmax μmax (Finset.mem_filter.mpr ⟨mem_support_iff.mpr hne, hμmax_hw⟩)
          have hμ2 : μmax 2 = smax 2 + 2 := by simp [μmax]
          omega
        rw [hcoeff_eq μmax hμmax_hw, hk_μmax, mul_zero, add_zero, X_pow_eq_monomial,
          show μmax = smax + Finsupp.single 2 2 from rfl, coeff_mul_monomial, mul_one]
        exact mem_support_iff.mp hsmax_f.1
      have hdeg_min := sum_fin_three_of_isHomogeneous h2_hom hc_min_ne
      have hdeg_max := sum_fin_three_of_isHomogeneous h2_hom hc_max_ne
      have hμ2_eq : μmax 2 = smax 2 + 2 := by simp [μmax]
      omega
  rw [hK_zero, zero_mul] at heq
  have hS_zero : S = 0 :=
    ((mul_eq_zero.mp ((mul_eq_zero.mp (htop_lhs.symm.trans (by rw [heq, map_zero]))).resolve_left
      (C_ne_zero.mpr (by norm_num)))).resolve_left radSq_ne_zero)
  rw [hS_zero, mul_zero, zero_add] at heq
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp heq).resolve_right (X_ne_zero 2))).resolve_left
    (C_ne_zero.mpr (by norm_num)), hS_zero⟩

/-- If `χ` is a polynomial vector field on `torusSet a` (`1 < a`) with `χ 0`, `χ 1` homogeneous of
degree `n` and `χ 2` homogeneous of degree `m ≤ n`, then `χ 2 = 0`. -/
theorem chi_two_eq_zero_of_isHomogeneous_le {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {n m : ℕ} (htorus : IsVecFieldOnTorus a χ)
    (h0 : (χ 0).IsHomogeneous n) (h1 : (χ 1).IsHomogeneous n)
    (h2 : (χ 2).IsHomogeneous m) (hmn : m ≤ n) : χ 2 = 0 :=
  (chi_two_and_radial_eq_zero_of_isHomogeneous_le ha htorus h0 h1 h2 hmn).1

/-! ### 2. Classification and Complete Integrability of Pseudo-Type-`n` Vector Fields -/

/-- Every axial rotational field `![A * X 1, -A * X 0, 0]` has cofactor `0` on `torusPoly a`. -/
theorem hasCofactor_axialRotational_torusPoly (a : ℝ) (A : MvPolynomial (Fin 3) ℝ) :
    HasCofactor ![A * X 1, -A * X 0, 0] (torusPoly a) 0 := by
  rw [hasCofactor_iff, mkDerivation_torusPoly]
  change 4 * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) * ((A * X 1) * X 0 + (-A * X 0) * X 1) +
    2 * 0 * X 2 = 0 * torusPoly a; ring

/-- Every axial rotational field `![A * X 1, -A * X 0, 0]` with `1 ≤ n`, `A` homogeneous of degree
`n - 1`, and `A ≠ 0` has pseudo-type `n`. -/
theorem isPseudoType_axialRotational {n : ℕ} (hn : 1 ≤ n)
    {A : MvPolynomial (Fin 3) ℝ} (hA : A.IsHomogeneous (n - 1)) (hAne : A ≠ 0) :
    IsPseudoType n ![A * X 1, -A * X 0, 0] := by
  rw [isPseudoType_iff]; have hn_eq : (n - 1) + 1 = n := by omega
  refine ⟨hn, by simpa [hn_eq] using hA.mul (isHomogeneous_X ℝ 1),
    by simpa [hn_eq] using hA.neg.mul (isHomogeneous_X ℝ 0), rfl, fun h0 ↦ ?_⟩
  have hc := congr_fun h0 0; simp only [Matrix.cons_val_zero, Pi.zero_apply] at hc
  exact hAne ((mul_eq_zero.mp hc).resolve_right (X_ne_zero 1))

/-- For `1 < a`, a pseudo-type-`n` polynomial vector field `χ` is tangent to `torusSet a` if and
only if `χ = ![A * X 1, -A * X 0, 0]` for some nonzero `A` homogeneous of degree `n - 1`. -/
theorem isVecFieldOnTorus_pseudoType_iff {a : ℝ} (ha : 1 < a) {n : ℕ}
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hpt : IsPseudoType n χ) :
    IsVecFieldOnTorus a χ ↔ ∃ A : MvPolynomial (Fin 3) ℝ,
      A.IsHomogeneous (n - 1) ∧ A ≠ 0 ∧ χ = ![A * X 1, -A * X 0, 0] := by
  refine ⟨fun htorus ↦ ?_, fun ⟨A, _, _, h⟩ ↦
    h ▸ isVecFieldOnTorus_iff.mpr ⟨0, hasCofactor_axialRotational_torusPoly a A⟩⟩
  obtain ⟨hn, h0, h1, h2, hne⟩ := isPseudoType_iff.mp hpt
  have h2_hom : (χ 2).IsHomogeneous 0 := by rw [h2]; exact isHomogeneous_zero (Fin 3) ℝ 0
  have hsyz := (chi_two_and_radial_eq_zero_of_isHomogeneous_le ha htorus h0 h1 h2_hom n.zero_le).2
  have hn_eq : (n - 1) + 1 = n := by omega
  obtain ⟨A, hA_hom, hχ0, hχ1⟩ :=
    exists_isHomogeneous_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero
      (by rwa [hn_eq]) (by rwa [hn_eq]) hsyz
  have hχ_eq : χ = ![A * X 1, -A * X 0, 0] := by funext i; fin_cases i <;> simp [hχ0, hχ1, h2]
  exact ⟨A, hA_hom, fun hA0 ↦ hne (by rw [hχ_eq, hA0]; funext i; fin_cases i <;> simp), hχ_eq⟩

/-- Every pseudo-type-`n` polynomial vector field on `torusSet a` (`1 < a`) is completely
integrable on `ℝ³`. -/
theorem isCompletelyIntegrable_of_isPseudoType {a : ℝ} (ha : 1 < a) {n : ℕ}
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hpt : IsPseudoType n χ) (htorus : IsVecFieldOnTorus a χ) :
    IsCompletelyIntegrable (realPolyVecField χ) := by
  obtain ⟨A, _, _, rfl⟩ := (isVecFieldOnTorus_pseudoType_iff ha hpt).mp htorus
  exact isCompletelyIntegrable_axialRotationalField A

/-- Combined classification and complete integrability of pseudo-type-`n` vector fields on
`torusSet a` (`1 < a`). -/
theorem isVecFieldOnTorus_pseudoType_iff_and_integrable {a : ℝ} (ha : 1 < a) {n : ℕ}
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hpt : IsPseudoType n χ) :
    (IsVecFieldOnTorus a χ ↔ ∃ A : MvPolynomial (Fin 3) ℝ,
      A.IsHomogeneous (n - 1) ∧ A ≠ 0 ∧ χ = ![A * X 1, -A * X 0, 0]) ∧
    (IsVecFieldOnTorus a χ → IsCompletelyIntegrable (realPolyVecField χ)) :=
  ⟨isVecFieldOnTorus_pseudoType_iff ha hpt, isCompletelyIntegrable_of_isPseudoType ha hpt⟩

/-! ### 3. Lie Bracket of Axial Rotational and Pseudo-Type-2 Vector Fields -/

private lemma eq_linear_of_isHomogeneous_one {P : Poly3} (hP : P.IsHomogeneous 1) :
    P = C (P.coeff (Finsupp.single 0 1)) * X 0 +
      C (P.coeff (Finsupp.single 1 1)) * X 1 + C (P.coeff (Finsupp.single 2 1)) * X 2 := by
  ext d; simp only [X, C_mul_monomial, mul_one, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
    coeff_monomial]
  by_cases hd : d = Finsupp.single 0 1 ∨ d = Finsupp.single 1 1 ∨ d = Finsupp.single 2 1
  · rcases hd with rfl | rfl | rfl <;> simp [Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0)]
  · push Not at hd
    have hP0 : P.coeff d = 0 := by
      by_contra hne; have h1 := sum_fin_three_of_isHomogeneous hP hne; rw [horizWeight] at h1
      rcases (show (d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0) ∨ (d 0 = 0 ∧ d 1 = 1 ∧ d 2 = 0) ∨
          (d 0 = 0 ∧ d 1 = 0 ∧ d 2 = 1) by omega) with ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
      · exact hd.1 (by ext j; fin_cases j <;> simp [a, b, c])
      · exact hd.2.1 (by ext j; fin_cases j <;> simp [a, b, c])
      · exact hd.2.2 (by ext j; fin_cases j <;> simp [a, b, c])
    simp [hP0, hd.1.symm, hd.2.1.symm, hd.2.2.symm]

/-- Explicit polynomial Lie bracket of two axial rotational vector fields. -/
theorem polyLieBracket_axialRotational (A B : MvPolynomial (Fin 3) ℝ) :
    polyLieBracket ![A * X 1, -A * X 0, 0] ![B * X 1, -B * X 0, 0] =
      ![(mkDerivation ℝ ![A * X 1, -A * X 0, 0] B - mkDerivation ℝ ![B * X 1, -B * X 0, 0] A) * X 1,
        -(mkDerivation ℝ ![A * X 1, -A * X 0, 0] B -
          mkDerivation ℝ ![B * X 1, -B * X 0, 0] A) * X 0, 0] := by
  let u : Fin 3 → Poly3 := ![A * X 1, -A * X 0, 0]; let v : Fin 3 → Poly3 := ![B * X 1, -B * X 0, 0]
  change polyLieBracket u v = ![(mkDerivation ℝ u B - mkDerivation ℝ v A) * X 1,
    -(mkDerivation ℝ u B - mkDerivation ℝ v A) * X 0, 0]
  funext i; rw [polyLieBracket_apply]; fin_cases i
  · dsimp [u, v]; simp only [Derivation.leibniz, smul_eq_mul, mkDerivation_X, Matrix.cons_val_one,
      Matrix.cons_val_zero]; ring
  · dsimp [u, v]; simp only [neg_mul, map_neg, Derivation.leibniz, smul_eq_mul, mkDerivation_X,
      Matrix.cons_val_zero]; ring
  · simp [u, v]

private lemma axialRotational_commutator_linear {A B : Poly3}
    (hA : A.IsHomogeneous 1) (hB : B.IsHomogeneous 1) :
    mkDerivation ℝ ![A * X 1, -A * X 0, 0] B - mkDerivation ℝ ![B * X 1, -B * X 0, 0] A =
      C (A.coeff (Finsupp.single 1 1) * B.coeff (Finsupp.single 0 1) -
          A.coeff (Finsupp.single 0 1) * B.coeff (Finsupp.single 1 1)) * (X 0 ^ 2 + X 1 ^ 2) +
      meridianPlanePoly
        (A.coeff (Finsupp.single 1 1) * B.coeff (Finsupp.single 2 1) -
          A.coeff (Finsupp.single 2 1) * B.coeff (Finsupp.single 1 1))
        (A.coeff (Finsupp.single 2 1) * B.coeff (Finsupp.single 0 1) -
          A.coeff (Finsupp.single 0 1) * B.coeff (Finsupp.single 2 1)) * X 2 := by
  have hlin : ∀ (P : Poly3) (c₀ c₁ c₂ : ℝ),
      mkDerivation ℝ ![P * X 1, -P * X 0, 0] (C c₀ * X 0 + C c₁ * X 1 + C c₂ * X 2) =
        C c₀ * (P * X 1) + C c₁ * (-P * X 0) := fun P c₀ c₁ c₂ ↦ by
    simp only [C_mul', map_add, Derivation.map_smul, mkDerivation_X]
    change c₀ • (P * X 1) + c₁ • (-P * X 0) + c₂ • (0 : Poly3) = c₀ • (P * X 1) + c₁ • (-P * X 0)
    simp
  conv_lhs => rw [eq_linear_of_isHomogeneous_one hB, hlin, eq_linear_of_isHomogeneous_one hA]
  rw [hlin, meridianPlanePoly_def]; simp only [map_sub, map_mul]; ring

/-- For `1 < a`, the Lie bracket of two pseudo-type-2 vector fields on `torusSet a` is either zero
or a pseudo-type-3 vector field. -/
theorem polyLieBracket_pseudoType_two_eq_zero_or_three {a : ℝ} (ha : 1 < a)
    {F G : Fin 3 → MvPolynomial (Fin 3) ℝ} (hF : IsPseudoType 2 F) (hG : IsPseudoType 2 G)
    (hFt : IsVecFieldOnTorus a F) (hGt : IsVecFieldOnTorus a G) :
    polyLieBracket F G = 0 ∨ IsPseudoType 3 (polyLieBracket F G) := by
  obtain ⟨A, hA_hom, _, rfl⟩ := (isVecFieldOnTorus_pseudoType_iff ha hF).mp hFt
  obtain ⟨B, hB_hom, _, rfl⟩ := (isVecFieldOnTorus_pseudoType_iff ha hG).mp hGt
  set C_poly : Poly3 :=
    mkDerivation ℝ ![A * X 1, -A * X 0, 0] B - mkDerivation ℝ ![B * X 1, -B * X 0, 0] A
  have hC_hom : C_poly.IsHomogeneous 2 := by
    rw [show C_poly = _ from axialRotational_commutator_linear hA_hom hB_hom]
    have hR : (X 0 ^ 2 + X 1 ^ 2 : Poly3).IsHomogeneous 2 :=
      ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).add ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)
    exact (hR.C_mul _).add ((isHomogeneous_meridianPlanePoly _ _).mul (isHomogeneous_X ℝ 2))
  rw [show polyLieBracket _ _ = ![C_poly * X 1, -C_poly * X 0, 0] from
    polyLieBracket_axialRotational A B]
  by_cases hC0 : C_poly = 0
  · left; rw [hC0]; funext i; fin_cases i <;> simp
  · right; exact isPseudoType_axialRotational (by decide) hC_hom hC0

/-! ### 4. Extactic Finiteness and Meridian Multiplicity Bounds -/

private lemma sq_add_sq_pos {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) : 0 < u ^ 2 + v ^ 2 :=
  h.elim (fun hu ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v))
    (fun hv ↦ add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))
private lemma isUnit_of_totalDegree_eq_zero {P : Poly3} (hP : P ≠ 0) (hdeg : P.totalDegree = 0) :
    IsUnit P := by
  have hC : P = C (P.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hdeg
  rw [hC]; exact (IsUnit.mk0 _ (fun hc0 ↦ hP (by rw [hC, hc0, map_zero]))).map C

/-- Every nondegenerate meridian-plane linear form `meridianPlanePoly u v` (`u ≠ 0 ∨ v ≠ 0`) is
irreducible in `MvPolynomial (Fin 3) ℝ`. -/
theorem meridianPlanePoly_irreducible {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    Irreducible (meridianPlanePoly u v) := by
  have hne := meridianPlanePoly_ne_zero huv
  have hdeg := (isHomogeneous_meridianPlanePoly u v).totalDegree hne
  refine irreducible_iff.mpr ⟨fun hu ↦ ?_, fun p q hpq ↦ ?_⟩
  · obtain ⟨w, hw⟩ := hu.exists_right_inv; have hmul := congr_arg totalDegree hw
    rw [totalDegree_mul_of_isDomain hne (fun hw0 ↦ by simp [hw0] at hw), hdeg,
      totalDegree_one] at hmul; omega
  · have hp : p ≠ 0 := fun h0 ↦ hne (by simp [hpq, h0])
    have hq : q ≠ 0 := fun h0 ↦ hne (by simp [hpq, h0])
    have hmul := congr_arg totalDegree hpq; rw [hdeg, totalDegree_mul_of_isDomain hp hq] at hmul
    exact (show p.totalDegree = 0 ∨ q.totalDegree = 0 by omega).imp
      (isUnit_of_totalDegree_eq_zero hp) (isUnit_of_totalDegree_eq_zero hq)

/-- Distinct nondegenerate meridian planes have relatively prime defining linear forms. -/
theorem meridianPlanePoly_isRelPrime_of_ne {u₁ v₁ u₂ v₂ : ℝ}
    (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0)
    (hne : meridianPlaneSet u₁ v₁ ≠ meridianPlaneSet u₂ v₂) :
    IsRelPrime (meridianPlanePoly u₁ v₁) (meridianPlanePoly u₂ v₂) := by
  rw [(meridianPlanePoly_irreducible h₁).isRelPrime_iff_not_dvd]; rintro ⟨Q, hQ⟩
  have hne₁ := meridianPlanePoly_ne_zero h₁; have hne₂ := meridianPlanePoly_ne_zero h₂
  have hQ_ne : Q ≠ 0 := fun hQ0 ↦ hne₂ (by simp [hQ, hQ0]); have hdeg := congr_arg totalDegree hQ
  rw [(isHomogeneous_meridianPlanePoly u₂ v₂).totalDegree hne₂,
    totalDegree_mul_of_isDomain hne₁ hQ_ne,
    (isHomogeneous_meridianPlanePoly u₁ v₁).totalDegree hne₁] at hdeg
  have hQ_c : Q = C (Q.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hsmul : meridianPlanePoly u₂ v₂ = meridianPlanePoly (Q.coeff 0 * u₁) (Q.coeff 0 * v₁) := by
    conv_lhs => rw [hQ, hQ_c]
    rw [mul_comm, ← meridianPlanePoly_smul]
  exact hne ((meridianPlaneSet_eq_iff h₁ h₂).mpr ⟨Q.coeff 0,
    fun h0 ↦ hQ_ne (by rw [hQ_c, h0, map_zero]),
    by simpa using congr_arg (fun P ↦ evalEuclidean P !₂[1, 0, 0]) hsmul,
    by simpa using congr_arg (fun P ↦ evalEuclidean P !₂[0, 1, 0]) hsmul⟩)

private lemma isHomogeneous_finset_prod {ι : Type*} (S : Finset ι) (f : ι → Poly3) (d : ι → ℕ)
    (hf : ∀ i ∈ S, (f i).IsHomogeneous (d i)) : (∏ i ∈ S, f i).IsHomogeneous (∑ i ∈ S, d i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [isHomogeneous_one]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private noncomputable def pCoords (H : Set ℝ³) : ℝ × ℝ := by
  classical
  exact if h : IsMeridianPlaneSet H then
    ((isMeridianPlaneSet_iff.mp h).choose, (isMeridianPlaneSet_iff.mp h).choose_spec.choose)
  else (0, 0)
private lemma pCoords_spec {H : Set ℝ³} (hH : IsMeridianPlaneSet H) :
    ((pCoords H).1 ≠ 0 ∨ (pCoords H).2 ≠ 0) ∧ H = meridianPlaneSet (pCoords H).1 (pCoords H).2 := by
  classical
  dsimp [pCoords]; split_ifs; exact (isMeridianPlaneSet_iff.mp hH).choose_spec.choose_spec
private lemma isInvariantMeridianPlane_pCoords {χ : Fin 3 → Poly3} {H : Set ℝ³}
    (hH : IsInvariantMeridianPlaneSet χ H) :
    IsMeridianPlaneSet H ∧ IsInvariantMeridianPlane χ (pCoords H).1 (pCoords H).2 := by
  obtain ⟨u, v, hinv, rfl⟩ := isInvariantMeridianPlaneSet_iff.mp hH
  have hmer := isMeridianPlaneSet_iff.mpr ⟨u, v, (isInvariantMeridianPlane_iff.mp hinv).1, rfl⟩
  exact ⟨hmer, (isInvariantMeridianPlaneSet_meridianPlaneSet_iff
    (pCoords_spec hmer).1).mp ((pCoords_spec hmer).2 ▸ hH)⟩
private theorem sum_meridianFactorMult_le_totalDegree {E : Poly3} (hE : E ≠ 0)
    (S : Finset (Set ℝ³)) (hS : ∀ H ∈ S, IsMeridianPlaneSet H) :
    ∑ H ∈ S, meridianFactorMult (pCoords H).1 (pCoords H).2 E ≤ E.totalDegree := by
  let f : Set ℝ³ → Poly3 := fun H ↦
    meridianPlanePoly (pCoords H).1 (pCoords H).2 ^ meridianFactorMult (pCoords H).1 (pCoords H).2 E
  have hcop : (S : Set (Set ℝ³)).Pairwise (Function.onFun IsRelPrime f) := fun H₁ h₁ H₂ h₂ hne ↦ by
    obtain ⟨huv₁, heq₁⟩ := pCoords_spec (hS H₁ h₁); obtain ⟨huv₂, heq₂⟩ := pCoords_spec (hS H₂ h₂)
    exact (meridianPlanePoly_isRelPrime_of_ne huv₁ huv₂ fun h ↦
      hne (heq₁.trans (h.trans heq₂.symm))).pow
  obtain ⟨Q, hQ⟩ := Finset.prod_dvd_of_isRelPrime hcop fun H _ ↦
    pow_meridianFactorMult_dvd (pCoords H).1 (pCoords H).2 E
  have hP_ne : ∏ H ∈ S, f H ≠ 0 := fun h0 ↦ hE (by rw [hQ, h0, zero_mul])
  have hQ_ne : Q ≠ 0 := fun h0 ↦ hE (by rw [hQ, h0, mul_zero])
  have hP_hom : (∏ H ∈ S, f H).IsHomogeneous
      (∑ H ∈ S, meridianFactorMult (pCoords H).1 (pCoords H).2 E) :=
    isHomogeneous_finset_prod S f _ fun _ _ ↦ by
      simpa using (isHomogeneous_meridianPlanePoly _ _).pow _
  have hdeg := congr_arg totalDegree hQ
  rw [totalDegree_mul_of_isDomain hP_ne hQ_ne, hP_hom.totalDegree hP_ne] at hdeg; omega
private lemma finite_and_ncard_le_totalDegree_of_dvd {E : Poly3} (hE : E ≠ 0) {P : Set (Set ℝ³)}
    (hP : ∀ H ∈ P, IsMeridianPlaneSet H ∧ meridianPlanePoly (pCoords H).1 (pCoords H).2 ∣ E) :
    P.Finite ∧ P.ncard ≤ E.totalDegree := by
  classical
  have hcard : ∀ S : Finset (Set ℝ³), (S : Set _) ⊆ P → S.card ≤ E.totalDegree := fun S hSP ↦ by
    have h1 : ∀ H ∈ S, 1 ≤ meridianFactorMult (pCoords H).1 (pCoords H).2 E := fun H hH ↦
      Nat.pos_of_ne_zero fun h0 ↦ not_pow_succ_meridianFactorMult_dvd hE
        (pCoords_spec (hP H (hSP hH)).1).1 (by simpa [h0] using (hP H (hSP hH)).2)
    have hsum : S.card ≤ ∑ H ∈ S, meridianFactorMult (pCoords H).1 (pCoords H).2 E := by
      simpa using Finset.sum_le_sum h1
    exact hsum.trans (sum_meridianFactorMult_le_totalDegree hE S fun H hH ↦ (hP H (hSP hH)).1)
  have hfin : P.Finite := by
    by_contra hinf
    obtain ⟨S, hSP, hSc⟩ := Set.Infinite.exists_subset_card_eq hinf (E.totalDegree + 1)
    have hle := hcard S hSP; omega
  exact ⟨hfin, by rw [← hfin.coe_toFinset, Set.ncard_coe_finset]; exact hcard _ (by simp)⟩

/-- When `meridianExtacticPoly χ ≠ 0`, the sum of `meridianPlaneMult χ H` over any finite set `S`
of meridian planes is bounded above by `(meridianExtacticPoly χ).totalDegree`. -/
theorem sum_meridianPlaneMult_le_totalDegree {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hE : meridianExtacticPoly χ ≠ 0) (S : Finset (Set (EuclideanSpace ℝ (Fin 3))))
    (hS : ∀ H ∈ S, IsMeridianPlaneSet H) :
    ∑ H ∈ S, meridianPlaneMult χ H ≤ (meridianExtacticPoly χ).totalDegree := by
  have hsum : ∑ H ∈ S, meridianPlaneMult χ H =
      ∑ H ∈ S, meridianFactorMult (pCoords H).1 (pCoords H).2 (meridianExtacticPoly χ) :=
    Finset.sum_congr rfl fun H hH ↦ by
      obtain ⟨huv, hHeq⟩ := pCoords_spec (hS H hH)
      conv_lhs => rw [hHeq]
      exact meridianPlaneMult_meridianPlaneSet huv
  rw [hsum]; exact sum_meridianFactorMult_le_totalDegree hE S hS

private lemma injective_meridianPlaneSet_one : Function.Injective (meridianPlaneSet 1) :=
  fun t₁ t₂ heq ↦ by
    obtain ⟨lam, _, h1, ht⟩ :=
      (meridianPlaneSet_eq_iff (Or.inl one_ne_zero) (Or.inl one_ne_zero)).mp heq
    rw [show lam = 1 by linarith, one_mul] at ht; exact ht.symm

/-- A polynomial vector field `χ` has finitely many invariant meridian planes if and only if its
meridian extactic polynomial `meridianExtacticPoly χ` is nonzero. -/
theorem finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero
    (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    {H | IsInvariantMeridianPlaneSet χ H}.Finite ↔ meridianExtacticPoly χ ≠ 0 := by
  refine ⟨fun hfin hE0 ↦ ?_, fun hE ↦ (finite_and_ncard_le_totalDegree_of_dvd hE fun H hH ↦
    ⟨(isInvariantMeridianPlane_pCoords hH).1,
      meridianPlanePoly_dvd_meridianExtacticPoly (isInvariantMeridianPlane_pCoords hH).2⟩).1⟩
  rw [meridianExtacticPoly_eq, sub_eq_zero] at hE0
  obtain ⟨K, hχ1, hχ0_neg⟩ := exists_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero
    (by linear_combination hE0 : χ 1 * X 0 + (-χ 0) * X 1 = 0)
  have hχ0 : χ 0 = K * X 0 := by linear_combination -hχ0_neg
  refine (Set.infinite_range_of_injective injective_meridianPlaneSet_one) (hfin.subset ?_)
  rintro _ ⟨t, rfl⟩; refine isInvariantMeridianPlaneSet_iff.mpr ⟨1, t, ?_, rfl⟩
  refine isInvariantMeridianPlane_iff.mpr ⟨Or.inl one_ne_zero, K, ?_⟩
  rw [hasCofactor_iff, meridianPlanePoly_def]
  conv_lhs => rw [C_mul', C_mul', map_add, Derivation.map_smul, Derivation.map_smul,
    mkDerivation_X, mkDerivation_X, hχ0, hχ1]
  simp only [Algebra.smul_def, algebraMap_eq]; ring

private noncomputable def planeRay (sgn a : ℝ) (H : Set ℝ³) : Set ℝ³ :=
  let u := (pCoords H).1; let v := (pCoords H).2; let d := Real.sqrt (u ^ 2 + v ^ 2)
  rayMeridian a (sgn * (-v / d)) (sgn * (u / d))
private lemma unit_scaled_perp {s u v d : ℝ} (hs : s ^ 2 = 1) (hd : d ≠ 0)
    (hd2 : d ^ 2 = u ^ 2 + v ^ 2) : (s * (-v / d)) ^ 2 + (s * (u / d)) ^ 2 = 1 := by
  field_simp [hd]; linear_combination (u ^ 2 + v ^ 2) * hs - hd2
private lemma planeRay_eq_iff {a s₁ s₂ : ℝ} (ha : 1 < a) (hs₁ : s₁ ^ 2 = 1) (hs₂ : s₂ ^ 2 = 1)
    {H₁ H₂ : Set ℝ³} (h₁ : IsMeridianPlaneSet H₁) (h₂ : IsMeridianPlaneSet H₂)
    (heq : planeRay s₁ a H₁ = planeRay s₂ a H₂) : H₁ = H₂ ∧ s₁ = s₂ := by
  rw [planeRay, planeRay] at heq
  obtain ⟨huv₁, hH₁_eq⟩ := pCoords_spec h₁; obtain ⟨huv₂, hH₂_eq⟩ := pCoords_spec h₂
  set u₁ := (pCoords H₁).1; set v₁ := (pCoords H₁).2
  set u₂ := (pCoords H₂).1; set v₂ := (pCoords H₂).2
  set d₁ := Real.sqrt (u₁ ^ 2 + v₁ ^ 2); set d₂ := Real.sqrt (u₂ ^ 2 + v₂ ^ 2)
  have hd₁ : 0 < d₁ := Real.sqrt_pos.mpr (sq_add_sq_pos huv₁)
  have hd₂ : 0 < d₂ := Real.sqrt_pos.mpr (sq_add_sq_pos huv₂)
  obtain ⟨hc, hs⟩ := rayMeridian_inj ha
    (unit_scaled_perp hs₁ hd₁.ne' (Real.sq_sqrt (sq_add_sq_pos huv₁).le))
    (unit_scaled_perp hs₂ hd₂.ne' (Real.sq_sqrt (sq_add_sq_pos huv₂).le)) heq
  have hs₁_ne : s₁ ≠ 0 := fun h0 ↦ by norm_num [h0] at hs₁
  have hs₂_ne : s₂ ≠ 0 := fun h0 ↦ by norm_num [h0] at hs₂
  have hH : H₁ = H₂ := by
    rw [hH₁_eq, hH₂_eq]; refine (meridianPlaneSet_eq_iff huv₁ huv₂).mpr
      ⟨s₁ * s₂ * (d₂ / d₁), mul_ne_zero (mul_ne_zero hs₁_ne hs₂_ne)
        (div_ne_zero hd₂.ne' hd₁.ne'), ?_, ?_⟩
    · have h1 : s₁ * u₁ * d₂ = s₂ * u₂ * d₁ := by field_simp [hd₁.ne', hd₂.ne'] at hs; linarith
      have hgoal : u₂ * d₁ = s₁ * s₂ * d₂ * u₁ := by linear_combination -s₂ * h1 - u₂ * d₁ * hs₂
      field_simp [hd₁.ne']; linarith
    · have h2 : s₁ * v₁ * d₂ = s₂ * v₂ * d₁ := by field_simp [hd₁.ne', hd₂.ne'] at hc; linarith
      have hgoal : v₂ * d₁ = s₁ * s₂ * d₂ * v₁ := by linear_combination -s₂ * h2 - v₂ * d₁ * hs₂
      field_simp [hd₁.ne']; linarith
  subst hH; refine ⟨rfl, huv₁.elim (fun hu ↦ mul_right_cancel₀ (div_ne_zero hu hd₁.ne') hs)
    (fun hv ↦ mul_right_cancel₀ (div_ne_zero (neg_ne_zero.mpr hv) hd₁.ne') hc)⟩
private lemma invariantMeridians_eq_image_union {a : ℝ} (ha : 1 < a) (χ : Fin 3 → Poly3) :
    {M | IsInvariantMeridian a χ M} =
      planeRay 1 a '' {H | IsInvariantMeridianPlaneSet χ H} ∪
        planeRay (-1) a '' {H | IsInvariantMeridianPlaneSet χ H} := by
  refine Set.Subset.antisymm (fun M hM ↦ ?_) ?_
  · obtain ⟨u', v', hinv', hM_or⟩ := isInvariantMeridian_iff.mp hM
    have hsq' := sq_add_sq_pos (isInvariantMeridianPlane_iff.mp hinv').1
    have hu1 := unit_scaled_perp (by norm_num : (1 : ℝ) ^ 2 = 1) (Real.sqrt_pos.mpr hsq').ne'
      (Real.sq_sqrt hsq'.le)
    obtain ⟨c, s, hcs, rfl⟩ : ∃ c s : ℝ, c ^ 2 + s ^ 2 = 1 ∧ M = rayMeridian a c s :=
      hM_or.elim (fun h ↦ ⟨_, _, by simpa using hu1, h⟩)
        (fun h ↦ ⟨_, _, by linear_combination hu1, h⟩)
    have hinv_cs := (isInvariantMeridian_rayMeridian_iff ha hcs).mp hM
    set H := meridianPlaneSet (-s) c
    have hHP : H ∈ {H | IsInvariantMeridianPlaneSet χ H} :=
      isInvariantMeridianPlaneSet_iff.mpr ⟨-s, c, hinv_cs, rfl⟩
    obtain ⟨huv, hHeq⟩ := pCoords_spec (isInvariantMeridianPlane_pCoords hHP).1
    set u := (pCoords H).1; set v := (pCoords H).2
    have hsq := sq_add_sq_pos huv; set d := Real.sqrt (u ^ 2 + v ^ 2)
    have hd : 0 < d := Real.sqrt_pos.mpr hsq
    obtain ⟨lam, _, hs_eq, hc_eq⟩ :=
      (meridianPlaneSet_eq_iff huv (isInvariantMeridianPlane_iff.mp hinv_cs).1).mp hHeq.symm
    have hed : (-lam * d) ^ 2 = 1 := by
      calc (-lam * d) ^ 2 = lam ^ 2 * (u ^ 2 + v ^ 2) := by rw [← Real.sq_sqrt hsq.le]; ring
        _ = c ^ 2 + s ^ 2 := by rw [hc_eq, show s = -(lam * u) by linarith]; ring
        _ = 1 := hcs
    have hray : planeRay (-lam * d) a H = rayMeridian a c s := by
      change rayMeridian a ((-lam * d) * (-v / d)) ((-lam * d) * (u / d)) = rayMeridian a c s
      congr 1
      · rw [hc_eq]; field_simp [hd.ne']
      · rw [show s = -(lam * u) by linarith]; field_simp [hd.ne']
    rcases sq_eq_one_iff.mp hed with h1 | hm1
    · exact Or.inl ⟨H, hHP, h1 ▸ hray⟩
    · exact Or.inr ⟨H, hHP, hm1 ▸ hray⟩
  · rintro M (⟨H, hH, rfl⟩ | ⟨H, hH, rfl⟩)
    · exact isInvariantMeridian_iff.mpr ⟨_, _, (isInvariantMeridianPlane_pCoords hH).2,
        Or.inl (by simp [planeRay])⟩
    · exact isInvariantMeridian_iff.mpr ⟨_, _, (isInvariantMeridianPlane_pCoords hH).2,
        Or.inr (by dsimp [planeRay]; congr 1 <;> ring)⟩
private lemma injOn_planeRay {a s : ℝ} (ha : 1 < a) (hs : s ^ 2 = 1) (χ : Fin 3 → Poly3) :
    Set.InjOn (planeRay s a) {H | IsInvariantMeridianPlaneSet χ H} :=
  fun _ h₁ _ h₂ h ↦ (planeRay_eq_iff ha hs hs
    (isInvariantMeridianPlane_pCoords h₁).1 (isInvariantMeridianPlane_pCoords h₂).1 h).1

/-- For `1 < a`, when `{H | IsInvariantMeridianPlaneSet χ H}` is finite, the number of invariant
meridians of `χ` on `torusSet a` equals twice the number of invariant meridian planes. -/
theorem ncard_invariantMeridians_eq_two_mul_planes {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hfin : {H | IsInvariantMeridianPlaneSet χ H}.Finite) :
    {M | IsInvariantMeridian a χ M}.ncard = 2 * {H | IsInvariantMeridianPlaneSet χ H}.ncard := by
  have hdisj : Disjoint (planeRay 1 a '' {H | IsInvariantMeridianPlaneSet χ H})
      (planeRay (-1) a '' {H | IsInvariantMeridianPlaneSet χ H}) := by
    rw [Set.disjoint_left]; rintro _ ⟨H₁, h₁, rfl⟩ ⟨H₂, h₂, heq⟩
    have hs := (planeRay_eq_iff ha (by norm_num) (by norm_num)
      (isInvariantMeridianPlane_pCoords h₂).1 (isInvariantMeridianPlane_pCoords h₁).1 heq).2
    norm_num at hs
  rw [invariantMeridians_eq_image_union ha, Set.ncard_union_eq hdisj (hfin.image _) (hfin.image _),
    (injOn_planeRay ha (by norm_num) χ).ncard_image,
    (injOn_planeRay ha (by norm_num) χ).ncard_image, two_mul]

/-- For `1 < a`, a polynomial vector field `χ` has finitely many invariant meridians on
`torusSet a` if and only if `meridianExtacticPoly χ ≠ 0`. -/
theorem finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero {a : ℝ} (ha : 1 < a)
    (χ : Fin 3 → MvPolynomial (Fin 3) ℝ) :
    {M | IsInvariantMeridian a χ M}.Finite ↔ meridianExtacticPoly χ ≠ 0 := by
  rw [← finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero,
    invariantMeridians_eq_image_union ha]
  exact ⟨fun hfin ↦ (hfin.subset Set.subset_union_left).of_finite_image
      (injOn_planeRay ha (by norm_num) χ),
    fun hfin ↦ (hfin.image _).union (hfin.image _)⟩

/-! ### 5. Invariant Meridians of Pseudo-Type-`n` Vector Fields -/

private lemma meridianExtacticPoly_axialRotational (A : Poly3) :
    meridianExtacticPoly ![A * X 1, -A * X 0, 0] = -A * (X 0 ^ 2 + X 1 ^ 2) := by
  rw [meridianExtacticPoly_eq]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; ring
private lemma meridianPlanePoly_isRelPrime_radSq {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    IsRelPrime (meridianPlanePoly u v) (X 0 ^ 2 + X 1 ^ 2) := by
  rw [(meridianPlanePoly_irreducible huv).isRelPrime_iff_not_dvd]; rintro ⟨Q, hQ⟩
  have hev := congr_arg (eval ![-v, u, 0]) hQ
  simp only [meridianPlanePoly_def, map_add, map_mul, eval_X, eval_C, pow_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  rw [show u * -v + v * u = 0 by ring, zero_mul] at hev; nlinarith [sq_add_sq_pos huv]

/-- A meridian plane `{u x + v y = 0}` is invariant under `![A * X 1, -A * X 0, 0]` if and only if
`(u, v) ≠ (0, 0)` and `meridianPlanePoly u v` divides `A`. -/
theorem isInvariantMeridianPlane_axialRotational_iff {A : MvPolynomial (Fin 3) ℝ} {u v : ℝ} :
    IsInvariantMeridianPlane ![A * X 1, -A * X 0, 0] u v ↔
      (u ≠ 0 ∨ v ≠ 0) ∧ meridianPlanePoly u v ∣ A := by
  refine ⟨fun hinv ↦ ?_, ?_⟩
  · have huv := (isInvariantMeridianPlane_iff.mp hinv).1
    have hdvd := meridianPlanePoly_dvd_meridianExtacticPoly hinv
    rw [meridianExtacticPoly_axialRotational] at hdvd
    exact ⟨huv, dvd_neg.mp ((meridianPlanePoly_isRelPrime_radSq huv).dvd_of_dvd_mul_right hdvd)⟩
  · rintro ⟨huv, Q, rfl⟩
    refine isInvariantMeridianPlane_iff.mpr ⟨huv, Q * (C u * X 1 - C v * X 0), ?_⟩
    rw [hasCofactor_iff]
    conv_lhs => rw [meridianPlanePoly_def, C_mul', C_mul', map_add, Derivation.map_smul,
      Derivation.map_smul, mkDerivation_X, mkDerivation_X]
    rw [meridianPlanePoly_def]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Algebra.smul_def, algebraMap_eq]; ring

/-- For `1 < a`, every pseudo-type-`n` vector field `χ` on `torusSet a` has finitely many
invariant meridians, at most `2 * (n - 1)` invariant meridians, and every invariant meridian lies
in `Dynamics.singularPtSet (MvPolynomial.realPolyVecField χ)`. -/
theorem pseudoType_invariantMeridians_bound_and_singular {a : ℝ} (ha : 1 < a) {n : ℕ}
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hpt : IsPseudoType n χ) (htorus : IsVecFieldOnTorus a χ) :
    {M | IsInvariantMeridian a χ M}.Finite ∧ {M | IsInvariantMeridian a χ M}.ncard ≤ 2 * (n - 1) ∧
      ∀ M, IsInvariantMeridian a χ M → M ⊆ singularPtSet (realPolyVecField χ) := by
  obtain ⟨A, hA_hom, hA_ne, rfl⟩ := (isVecFieldOnTorus_pseudoType_iff ha hpt).mp htorus
  obtain ⟨hfinP, hP_le⟩ := finite_and_ncard_le_totalDegree_of_dvd hA_ne
    (P := {H | IsInvariantMeridianPlaneSet ![A * X 1, -A * X 0, 0] H}) fun H hH ↦
      ⟨(isInvariantMeridianPlane_pCoords hH).1,
        (isInvariantMeridianPlane_axialRotational_iff.mp (isInvariantMeridianPlane_pCoords hH).2).2⟩
  have hfinM := (finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero ha _).mpr
    ((finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero _).mp hfinP)
  refine ⟨hfinM, ?_, fun M hM p hp ↦ ?_⟩
  · rw [ncard_invariantMeridians_eq_two_mul_planes ha hfinP]
    have hdeg := hA_hom.totalDegree_le; omega
  · obtain ⟨u, v, hinv, hM_or⟩ := isInvariantMeridian_iff.mp hM
    obtain ⟨huv, Q, hAQ⟩ := isInvariantMeridianPlane_axialRotational_iff.mp hinv
    have hunion := meridianPlaneSet_inter_torusSet_eq_union ha huv
    have hp_plane : p ∈ meridianPlaneSet u v :=
      hM_or.elim (fun h ↦ ((hunion ▸ Set.subset_union_left) (h ▸ hp)).1)
        (fun h ↦ ((hunion ▸ Set.subset_union_right) (h ▸ hp)).1)
    rw [mem_meridianPlaneSet_iff] at hp_plane
    have hevalA : evalEuclidean A p = 0 := by
      rw [hAQ, evalEuclidean_mul, evalEuclidean_meridianPlanePoly, hp_plane, zero_mul]
    rw [mem_singularPtSet_iff, realPolyVecField_eq_zero_iff]
    intro i; fin_cases i <;> simp [hevalA]

/-- Sharpness of the `2 * (n - 1)` bound: for every `1 < a` and `1 ≤ n`, there exists a
pseudo-type-`n` vector field on `torusSet a` with exactly `2 * (n - 1)` invariant meridians. -/
theorem exists_pseudoType_invariantMeridians_eq {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 1 ≤ n) :
    ∃ χ : Fin 3 → MvPolynomial (Fin 3) ℝ, IsPseudoType n χ ∧ IsVecFieldOnTorus a χ ∧
      {M | IsInvariantMeridian a χ M}.Finite ∧
      {M | IsInvariantMeridian a χ M}.ncard = 2 * (n - 1) := by
  let A : Poly3 := ∏ i ∈ Finset.range (n - 1), meridianPlanePoly 1 (i : ℝ)
  have hA_hom : A.IsHomogeneous (n - 1) := by
    simpa [A] using isHomogeneous_finset_prod (Finset.range (n - 1))
      (fun i ↦ meridianPlanePoly 1 (i : ℝ)) (fun _ ↦ 1) fun i _ ↦
        isHomogeneous_meridianPlanePoly 1 (i : ℝ)
  have hA_ne : A ≠ 0 := Finset.prod_ne_zero_iff.mpr fun _ _ ↦
    meridianPlanePoly_ne_zero (Or.inl one_ne_zero)
  let χ : Fin 3 → Poly3 := ![A * X 1, -A * X 0, 0]
  have hpt := isPseudoType_axialRotational hn hA_hom hA_ne
  have htorus := isVecFieldOnTorus_iff.mpr ⟨0, hasCofactor_axialRotational_torusPoly a A⟩
  obtain ⟨hfinM, hle, _⟩ := pseudoType_invariantMeridians_bound_and_singular ha hpt htorus
  have hfinP := (finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero χ).mpr
    ((finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero ha χ).mp hfinM)
  refine ⟨χ, hpt, htorus, hfinM, le_antisymm hle ?_⟩
  rw [ncard_invariantMeridians_eq_two_mul_planes ha hfinP]
  have hf_inj : Function.Injective (fun i : ℕ ↦ meridianPlaneSet 1 (i : ℝ)) :=
    injective_meridianPlaneSet_one.comp Nat.cast_injective
  have hsub : (fun i : ℕ ↦ meridianPlaneSet 1 (i : ℝ)) '' ↑(Finset.range (n - 1)) ⊆
      {H | IsInvariantMeridianPlaneSet χ H} := by
    rintro _ ⟨i, hi, rfl⟩
    exact isInvariantMeridianPlaneSet_iff.mpr ⟨1, (i : ℝ),
      isInvariantMeridianPlane_axialRotational_iff.mpr
        ⟨Or.inl one_ne_zero, Finset.dvd_prod_of_mem _ hi⟩, rfl⟩
  have hcard := Set.ncard_le_ncard hsub hfinP
  rw [Set.ncard_image_of_injective _ hf_inj, Set.ncard_coe_finset, Finset.card_range] at hcard
  omega

/-- No invariant meridian of a pseudo-type-`n` vector field on `torusSet a` (`1 < a`) is a
periodic orbit. -/
theorem not_isPeriodicOrbitIn_of_isPseudoType_invariantMeridian {a : ℝ} (ha : 1 < a) {n : ℕ}
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} {M : Set (EuclideanSpace ℝ (Fin 3))}
    (hpt : IsPseudoType n χ) (htorus : IsVecFieldOnTorus a χ) (hM : IsInvariantMeridian a χ M) :
    ¬ IsPeriodicOrbitIn (realPolyVecField χ) (torusSet a) M := fun hper ↦ by
  obtain ⟨_, x₀, _, _, _, hvx₀, γ, hγ, _, hrange⟩ := isPeriodicOrbitIn_iff.mp hper
  have hx₀_M : x₀ ∈ M := hrange ▸ ⟨0, (isGlobalIntegralCurveIn_iff.mp hγ).1⟩
  exact hvx₀ (mem_singularPtSet_iff.mp
    ((pseudoType_invariantMeridians_bound_and_singular ha hpt htorus).2.2 M hM hx₀_M))

/-! ### 6. Invariant Meridians of Lie Brackets of Pseudo-Type-2 Vector Fields -/

private lemma meridianPlanePoly_isRelPrime_X_two {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    IsRelPrime (meridianPlanePoly u v) (X 2) := by
  rw [(meridianPlanePoly_irreducible huv).isRelPrime_iff_not_dvd]; rintro ⟨Q, hQ⟩
  have hev := congr_arg (eval ![0, 0, 1]) hQ; simp [meridianPlanePoly_def] at hev

/-- For `1 < a`, any non-zero Lie bracket of two pseudo-type-2 vector fields on `torusSet a` has
finitely many invariant meridians and at most two invariant meridians. -/
theorem polyLieBracket_pseudoType_two_invariantMeridians_le_two {a : ℝ} (ha : 1 < a)
    {F G : Fin 3 → MvPolynomial (Fin 3) ℝ} (hF : IsPseudoType 2 F) (hG : IsPseudoType 2 G)
    (hFt : IsVecFieldOnTorus a F) (hGt : IsVecFieldOnTorus a G)
    (hne : polyLieBracket F G ≠ 0) :
    {M | IsInvariantMeridian a (polyLieBracket F G) M}.Finite ∧
      {M | IsInvariantMeridian a (polyLieBracket F G) M}.ncard ≤ 2 := by
  obtain ⟨A, hA_hom, _, rfl⟩ := (isVecFieldOnTorus_pseudoType_iff ha hF).mp hFt
  obtain ⟨B, hB_hom, _, rfl⟩ := (isVecFieldOnTorus_pseudoType_iff ha hG).mp hGt
  set a₁ := A.coeff (Finsupp.single 0 1); set a₂ := A.coeff (Finsupp.single 1 1)
  set a₃ := A.coeff (Finsupp.single 2 1); set b₁ := B.coeff (Finsupp.single 0 1)
  set b₂ := B.coeff (Finsupp.single 1 1); set b₃ := B.coeff (Finsupp.single 2 1)
  set C_poly : Poly3 :=
    mkDerivation ℝ ![A * X 1, -A * X 0, 0] B - mkDerivation ℝ ![B * X 1, -B * X 0, 0] A
  have hbr : polyLieBracket ![A * X 1, -A * X 0, 0] ![B * X 1, -B * X 0, 0] =
      ![C_poly * X 1, -C_poly * X 0, 0] := polyLieBracket_axialRotational A B
  have hC_ne : C_poly ≠ 0 := fun h0 ↦ hne (by rw [hbr, h0]; funext i; fin_cases i <;> simp)
  have hC_formula : C_poly = C (a₂ * b₁ - a₁ * b₂) * (X 0 ^ 2 + X 1 ^ 2) +
      meridianPlanePoly (a₂ * b₃ - a₃ * b₂) (a₃ * b₁ - a₁ * b₃) * X 2 :=
    axialRotational_commutator_linear hA_hom hB_hom
  rw [hbr]
  have hE_ne : meridianExtacticPoly ![C_poly * X 1, -C_poly * X 0, 0] ≠ 0 := by
    rw [meridianExtacticPoly_axialRotational]
    exact mul_ne_zero (neg_ne_zero.mpr hC_ne) radSq_ne_zero
  have hfinP := (finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero _).mpr hE_ne
  refine ⟨(finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero ha _).mpr hE_ne, ?_⟩
  rw [ncard_invariantMeridians_eq_two_mul_planes ha hfinP]
  have hP_le_one :
      {H | IsInvariantMeridianPlaneSet ![C_poly * X 1, -C_poly * X 0, 0] H}.ncard ≤ 1 := by
    rw [Set.ncard_le_one_iff hfinP]; intro H₁ H₂ hH₁ hH₂
    obtain ⟨u₁, v₁, hinv₁, rfl⟩ := isInvariantMeridianPlaneSet_iff.mp hH₁
    obtain ⟨u₂, v₂, hinv₂, rfl⟩ := isInvariantMeridianPlaneSet_iff.mp hH₂
    obtain ⟨huv₁, hdvd₁⟩ := isInvariantMeridianPlane_axialRotational_iff.mp hinv₁
    obtain ⟨huv₂, hdvd₂⟩ := isInvariantMeridianPlane_axialRotational_iff.mp hinv₂
    have hdet0 : a₂ * b₁ - a₁ * b₂ = 0 := by
      obtain ⟨Q₁, hQ₁⟩ := hdvd₁
      have hev := congr_arg (eval ![-v₁, u₁, 0]) (hC_formula.symm.trans hQ₁)
      simp only [meridianPlanePoly_def, map_add, map_mul, eval_X, eval_C, pow_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, mul_zero, add_zero] at hev
      rw [show u₁ * -v₁ + v₁ * u₁ = 0 by ring, zero_mul] at hev
      exact (mul_eq_zero.mp hev).resolve_right (by nlinarith [sq_add_sq_pos huv₁])
    set p₀ := a₂ * b₃ - a₃ * b₂; set q₀ := a₃ * b₁ - a₁ * b₃
    have hC_red : C_poly = meridianPlanePoly p₀ q₀ * X 2 := by
      rw [hC_formula, hdet0, map_zero, zero_mul, zero_add]
    have hpq_ne : p₀ ≠ 0 ∨ q₀ ≠ 0 := by
      by_contra! hpq0; apply hC_ne; simp [hC_red, meridianPlanePoly_def, hpq0.1, hpq0.2]
    have heq_base : ∀ {u v : ℝ}, (u ≠ 0 ∨ v ≠ 0) → meridianPlanePoly u v ∣ C_poly →
        meridianPlaneSet u v = meridianPlaneSet p₀ q₀ := fun huv hdvd ↦ by
      rw [hC_red] at hdvd
      have hdvd_lin := (meridianPlanePoly_isRelPrime_X_two huv).dvd_of_dvd_mul_right hdvd
      by_contra hne_set
      exact ((meridianPlanePoly_irreducible huv).isRelPrime_iff_not_dvd.mp
        (meridianPlanePoly_isRelPrime_of_ne huv hpq_ne hne_set)) hdvd_lin
    exact (heq_base huv₁ hdvd₁).trans (heq_base huv₂ hdvd₂).symm
  omega

end Papers.arxiv_2401_07843
