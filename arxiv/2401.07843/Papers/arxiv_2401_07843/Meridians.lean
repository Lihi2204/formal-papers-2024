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
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2401_07843.Defs
public import Papers.arxiv_2401_07843.InvariantCurves

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Papers.arxiv_2401_07843.Classification
import Papers.arxiv_2401_07843.PseudoType

/-!
# Sharp Invariant-Meridian Bounds and Four-Meridian Cubic Torus Characterization

Sharp upper bounds on the number of invariant meridians of polynomial vector fields on the torus
$\mathbb{T}^2_a \subset \mathbb{R}^3$ ($a > 1$), algebraic characterization of cubic vector fields
attaining four invariant meridians, and canonical meridian-ray utilities for Supriyo Jana,
*"Characterization and dynamics of certain classes of polynomial vector fields on the torus"*
(`arXiv:2401.07843`, `manuscript_rev2.tex`).

## Main declarations

* `Papers.arxiv_2401_07843.meridianExtacticPoly_cubicTorusField`,
  `Papers.arxiv_2401_07843.not_radSq_dvd_meridianExtacticPoly_cubicTorusField`: explicit meridian
  extactic polynomial of `cubicTorusField` and non-divisibility by `x² + y²`.
* `Papers.arxiv_2401_07843.sum_meridianPlaneMult_le_pred_of_isVecFieldOnTorus`,
  `Papers.arxiv_2401_07843.invariantMeridians_bound_of_vecFieldDegree_le`,
  `Papers.arxiv_2401_07843.invariantMeridians_bound_of_vecFieldDegree_eq`,
  `Papers.arxiv_2401_07843.exists_vecFieldDegree_eq_invariantMeridians_eq`: sharp `2 * (n - 1)`
  multiplicity and cardinality bounds on invariant meridians.
* `Papers.arxiv_2401_07843.isInvariantMeridianPlane_cubicTorusField_zero_zero_iff`,
  `Papers.arxiv_2401_07843.invariantMeridianPlaneSets_cubicTorusField_eq_pair_iff`,
  `Papers.arxiv_2401_07843.four_invariantMeridians_cubicTorusField_iff`: characterization of cubic
  vector fields on `torusSet a` admitting four invariant meridians.
* `Papers.arxiv_2401_07843.extract_four_meridian_data`,
  `Papers.arxiv_2401_07843.unit_of_isInvariantMeridian`,
  `Papers.arxiv_2401_07843.rayMeridian_closed_and_nonempty`,
  `Papers.arxiv_2401_07843.disjoint_rayMeridian_of_ne`: canonical extraction and closedness /
  disjointness properties of unit ray meridians.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843`,
Sections 2 and 5): L506, Theorem 5.1 (`\label{thm:bound-mer}`, L507–536), and Theorem 5.4
(`\label{4-mer}`, L553–572).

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

/-! ### 1. Meridian Extactic Polynomial of Cubic Torus Vector Fields -/

private lemma deg_add {p q : Poly3} {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p + q).totalDegree ≤ d := (totalDegree_add p q).trans (max_le hp hq)
private lemma deg_sub {p q : Poly3} {d : ℕ} (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) :
    (p - q).totalDegree ≤ d := (totalDegree_sub p q).trans (max_le hp hq)
private lemma deg_mul {p q : Poly3} {dp dq d : ℕ} (hp : p.totalDegree ≤ dp)
    (hq : q.totalDegree ≤ dq) (hd : dp + dq ≤ d) : (p * q).totalDegree ≤ d :=
  (totalDegree_mul p q).trans ((Nat.add_le_add hp hq).trans hd)
private lemma deg_C_mul (c : ℝ) {p : Poly3} {d : ℕ} (hp : p.totalDegree ≤ d) :
    (C c * p).totalDegree ≤ d := deg_mul (totalDegree_C c).le hp (Nat.zero_add d).le
private lemma radSq_isHomogeneous : (X 0 ^ 2 + X 1 ^ 2 : Poly3).IsHomogeneous 2 :=
  ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).add ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)
private lemma radSq_ne_zero : (X 0 ^ 2 + X 1 ^ 2 : Poly3) ≠ 0 := by
  intro h0; have hev := congr_arg (eval ![1, 0, 0]) h0; simp at hev
private lemma sq_add_sq_pos {u v : ℝ} (h : u ≠ 0 ∨ v ≠ 0) : 0 < u ^ 2 + v ^ 2 :=
  h.elim (fun hu ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hu) (sq_nonneg v))
    (fun hv ↦ add_pos_of_nonneg_of_pos (sq_nonneg u) (sq_pos_of_ne_zero hv))
private lemma meridianPlanePoly_isRelPrime_radSq {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    IsRelPrime (meridianPlanePoly u v) (X 0 ^ 2 + X 1 ^ 2) := by
  rw [(meridianPlanePoly_irreducible huv).isRelPrime_iff_not_dvd]; rintro ⟨Q, hQ⟩
  have hev := congr_arg (eval ![-v, u, 0]) hQ
  simp only [meridianPlanePoly_def, map_add, map_mul, eval_X, eval_C, pow_two,
    Matrix.cons_val_zero, Matrix.cons_val_one] at hev
  rw [show u * -v + v * u = 0 by ring, zero_mul] at hev; nlinarith [sq_add_sq_pos huv]

/-- Explicit meridian extactic polynomial `ℰ_{⟨x, y⟩}(χ)` of `cubicTorusField a f K' β γ`. -/
theorem meridianExtacticPoly_cubicTorusField (a : ℝ) (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ) :
    meridianExtacticPoly (cubicTorusField a f K' β γ) =
      -f * (X 0 ^ 2 + X 1 ^ 2) + X 2 * (C γ * X 0 - C β * X 1) := by
  rw [meridianExtacticPoly_eq, cubicTorusField_zero, cubicTorusField_one]; ring

/-- When `β ≠ 0 ∨ γ ≠ 0`, `x² + y²` does not divide `meridianExtacticPoly` of
`cubicTorusField a f K' β γ`. -/
theorem not_radSq_dvd_meridianExtacticPoly_cubicTorusField (a : ℝ)
    (f K' : MvPolynomial (Fin 3) ℝ) {β γ : ℝ} (hβγ : β ≠ 0 ∨ γ ≠ 0) :
    ¬ (X 0 ^ 2 + X 1 ^ 2) ∣ meridianExtacticPoly (cubicTorusField a f K' β γ) := by
  rintro ⟨Q, hQ⟩; rw [meridianExtacticPoly_cubicTorusField] at hQ
  let ev1 : Poly3 →+* Poly3 := eval₂Hom C ![X 0, X 1, 1]
  have hev := congr_arg ev1 (by linear_combination hQ :
    X 2 * (C γ * X 0 - C β * X 1) = (X 0 ^ 2 + X 1 ^ 2) * (Q + f))
  have hlhs : ev1 (X 2 * (C γ * X 0 - C β * X 1)) = meridianPlanePoly γ (-β) := by
    simp [ev1, meridianPlanePoly_def, sub_eq_add_neg]
  have hrhs : ev1 ((X 0 ^ 2 + X 1 ^ 2) * (Q + f)) = (X 0 ^ 2 + X 1 ^ 2) * ev1 (Q + f) := by
    simp [ev1]
  rw [hlhs, hrhs] at hev
  have hlin_ne := meridianPlanePoly_ne_zero (hβγ.symm.imp id neg_ne_zero.mpr)
  have hG_ne : ev1 (Q + f) ≠ 0 := fun h0 ↦ hlin_ne (by rw [hev, h0, mul_zero])
  have hdeg := congr_arg totalDegree hev
  rw [(isHomogeneous_meridianPlanePoly γ (-β)).totalDegree hlin_ne,
    totalDegree_mul_of_isDomain radSq_ne_zero hG_ne,
    radSq_isHomogeneous.totalDegree radSq_ne_zero] at hdeg; omega

/-! ### 2. Sharp Upper Bound on Invariant Meridians -/

private lemma homogeneousComponent_mul_hom_right {B v : Poly3} {k dv : ℕ}
    (hv : v.IsHomogeneous dv) :
    homogeneousComponent (k + dv) (B * v) = homogeneousComponent k B * v := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent B]; rw [Finset.sum_mul, map_sum]
  by_cases hk : k ∈ Finset.range (B.totalDegree + 1)
  · rw [Finset.sum_eq_single k (fun i _ _ ↦ ?_) (fun hk' ↦ absurd hk hk')]
    · exact homogeneousComponent_eq_self ((homogeneousComponent_isHomogeneous k B).mul hv)
    · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i B).mul hv),
        ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
  · have hk_gt : B.totalDegree < k := by rw [Finset.mem_range, not_lt] at hk; omega
    rw [homogeneousComponent_eq_zero k B hk_gt, zero_mul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_; rw [Finset.mem_range] at hi
    rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous i B).mul hv),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

private lemma extactic_top_component_radSq {a : ℝ} {χ : Fin 3 → Poly3} {K : Poly3} {n d : ℕ}
    (hχ : vecFieldDegree χ ≤ n) (hcof : HasCofactor χ (torusPoly a) K)
    (hd1 : 1 ≤ d) (hdn : n + 2 ≤ d + 3) :
    ∃ A : Poly3, A.IsHomogeneous (d - 1) ∧
      homogeneousComponent (d + 1) (meridianExtacticPoly χ) = -A * (X 0 ^ 2 + X 1 ^ 2) := by
  have hK_deg : K.totalDegree ≤ n - 1 := degree_cofactor_torusPoly_le hχ hcof
  have hχi := vecFieldDegree_le_iff.mp hχ
  set R2 : Poly3 := X 0 ^ 2 + X 1 ^ 2; let Lxy : Poly3 := χ 0 * X 0 + χ 1 * X 1
  let Llo : Poly3 := C (-4 * a ^ 2) * Lxy + C 2 * χ 2 * X 2
  let Tlo : Poly3 := C (-2 * a ^ 2) * R2 + X 2 ^ 2 + C (a ^ 4 - 1)
  have hLxy_deg : Lxy.totalDegree ≤ n + 1 := deg_add
    (deg_mul (hχi 0) (totalDegree_X 0).le le_rfl) (deg_mul (hχi 1) (totalDegree_X 1).le le_rfl)
  have hLlo_deg : Llo.totalDegree ≤ n + 1 := deg_add (deg_C_mul _ hLxy_deg)
    (deg_mul (deg_C_mul 2 (hχi 2)) (totalDegree_X 2).le le_rfl)
  have hTlo_deg : Tlo.totalDegree ≤ 2 := deg_add
    (deg_add (deg_C_mul _ radSq_isHomogeneous.totalDegree_le) (totalDegree_X_pow 2 2).le)
    (by rw [totalDegree_C]; decide)
  have hcof_split : C 4 * (Lxy * R2) + Llo = K * R2 ^ 2 + K * Tlo := by
    have h := hasCofactor_iff.mp hcof; rw [mkDerivation_torusPoly, torusPoly_def] at h
    simp only [Lxy, Llo, Tlo, R2, map_mul, map_neg, map_ofNat, map_pow, map_sub, map_one] at h ⊢
    linear_combination h
  have hlhs : homogeneousComponent (d + 3) (C 4 * (Lxy * R2) + Llo) =
      C 4 * ((homogeneousComponent d (χ 0) * X 0 + homogeneousComponent d (χ 1) * X 1) * R2) := by
    rw [map_add, homogeneousComponent_eq_zero _ Llo (hLlo_deg.trans_lt (by omega)), add_zero,
      C_mul', LinearMap.map_smul, ← C_mul', show d + 3 = (d + 1) + 2 by omega,
      homogeneousComponent_mul_hom_right radSq_isHomogeneous]
    simp only [Lxy, R2, map_add, homogeneousComponent_mul_hom_right (isHomogeneous_X ℝ (0 : Fin 3)),
      homogeneousComponent_mul_hom_right (isHomogeneous_X ℝ (1 : Fin 3))]
  have hrhs : homogeneousComponent (d + 3) (K * R2 ^ 2 + K * Tlo) =
      homogeneousComponent (d - 1) K * R2 ^ 2 := by
    have hKT_lt : (K * Tlo).totalDegree < d + 3 :=
      (deg_mul hK_deg hTlo_deg (show (n - 1) + 2 ≤ d + 2 by omega)).trans_lt (by omega)
    rw [map_add, homogeneousComponent_eq_zero _ (K * Tlo) hKT_lt, add_zero,
      show d + 3 = (d - 1) + 4 by omega,
      homogeneousComponent_mul_hom_right (radSq_isHomogeneous.pow 2)]
  have hcomp := hlhs.symm.trans (by rw [hcof_split, hrhs])
  have h4inv : (C (4 : ℝ) * C (1 / 4 : ℝ) : Poly3) = 1 := by rw [← map_mul]; norm_num
  set Kd := homogeneousComponent (d - 1) K
  set Q₀ : Poly3 := homogeneousComponent d (χ 0) - C (1 / 4 : ℝ) * Kd * X 0
  set Q₁ : Poly3 := homogeneousComponent d (χ 1) - C (1 / 4 : ℝ) * Kd * X 1
  have hsyz : Q₀ * X 0 + Q₁ * X 1 = 0 :=
    mul_left_cancel₀ (C_ne_zero.mpr (by norm_num : (4 : ℝ) ≠ 0))
      (mul_right_cancel₀ radSq_ne_zero (by
        simp only [Q₀, Q₁, mul_zero, zero_mul]; linear_combination hcomp - Kd * R2 ^ 2 * h4inv))
  have hKd_X (i : Fin 3) : (C (1 / 4 : ℝ) * Kd * X i).IsHomogeneous d := by
    rw [show d = (d - 1) + 1 by omega]
    exact ((homogeneousComponent_isHomogeneous (d - 1) K).C_mul _).mul (isHomogeneous_X ℝ i)
  have hd_eq : d = (d - 1) + 1 := by omega
  have hQ₀_hom : Q₀.IsHomogeneous ((d - 1) + 1) :=
    hd_eq ▸ (homogeneousComponent_isHomogeneous d (χ 0)).sub (hKd_X 0)
  have hQ₁_hom : Q₁.IsHomogeneous ((d - 1) + 1) :=
    hd_eq ▸ (homogeneousComponent_isHomogeneous d (χ 1)).sub (hKd_X 1)
  obtain ⟨A, hA_hom, hQ₀, hQ₁⟩ := exists_isHomogeneous_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero
    hQ₀_hom hQ₁_hom hsyz
  refine ⟨A, hA_hom, ?_⟩
  rw [meridianExtacticPoly_eq, map_sub, mul_comm (X 0) (χ 1), mul_comm (X 1) (χ 0),
    homogeneousComponent_mul_hom_right (isHomogeneous_X ℝ (0 : Fin 3)),
    homogeneousComponent_mul_hom_right (isHomogeneous_X ℝ (1 : Fin 3)),
    show homogeneousComponent d (χ 0) = C (1 / 4 : ℝ) * Kd * X 0 + A * X 1 by
      linear_combination hQ₀,
    show homogeneousComponent d (χ 1) = C (1 / 4 : ℝ) * Kd * X 1 - A * X 0 by
      linear_combination hQ₁]
  simp only [R2]; ring

private noncomputable def mCoords (H : Set ℝ³) : ℝ × ℝ := by
  classical
  exact if h : IsMeridianPlaneSet H then
    ((isMeridianPlaneSet_iff.mp h).choose, (isMeridianPlaneSet_iff.mp h).choose_spec.choose)
  else (0, 0)
private lemma mCoords_spec {H : Set ℝ³} (hH : IsMeridianPlaneSet H) :
    ((mCoords H).1 ≠ 0 ∨ (mCoords H).2 ≠ 0) ∧ H = meridianPlaneSet (mCoords H).1 (mCoords H).2 := by
  classical
  dsimp [mCoords]; split_ifs; exact (isMeridianPlaneSet_iff.mp hH).choose_spec.choose_spec

private lemma prod_meridianPlaneMult_props {χ : Fin 3 → Poly3}
    (S : Finset (Set ℝ³)) (hS : ∀ H ∈ S, IsMeridianPlaneSet H) :
    ∃ P : Poly3, P.IsHomogeneous (∑ H ∈ S, meridianPlaneMult χ H) ∧
      P ∣ meridianExtacticPoly χ ∧ IsRelPrime P (X 0 ^ 2 + X 1 ^ 2) := by
  let f : Set ℝ³ → Poly3 := fun H ↦
    meridianPlanePoly (mCoords H).1 (mCoords H).2 ^ meridianPlaneMult χ H
  have hhom_rel : ∀ (T : Finset (Set ℝ³)), (∀ H ∈ T, IsMeridianPlaneSet H) →
      (∏ H ∈ T, f H).IsHomogeneous (∑ H ∈ T, meridianPlaneMult χ H) ∧
        IsRelPrime (∏ H ∈ T, f H) (X 0 ^ 2 + X 1 ^ 2) := by
    classical
    intro T; induction T using Finset.induction_on with
    | empty => intro _; exact ⟨by simp [isHomogeneous_one], isRelPrime_one_left⟩
    | @insert H s hHs ih =>
      intro hTs; obtain ⟨hhom_s, hrel_s⟩ := ih fun H' hH' ↦ hTs H' (Finset.mem_insert_of_mem hH')
      obtain ⟨huv, _⟩ := mCoords_spec (hTs H (Finset.mem_insert_self H s))
      have hfh : (f H).IsHomogeneous (meridianPlaneMult χ H) := by
        simpa [Nat.one_mul, f] using (isHomogeneous_meridianPlanePoly (mCoords H).1
          (mCoords H).2).pow (meridianPlaneMult χ H)
      rw [Finset.prod_insert hHs, Finset.sum_insert hHs]
      exact ⟨hfh.mul hhom_s, ((meridianPlanePoly_isRelPrime_radSq huv).pow_left).mul_left hrel_s⟩
  have hcop : (S : Set (Set ℝ³)).Pairwise (Function.onFun IsRelPrime f) := fun H₁ h₁ H₂ h₂ hne ↦ by
    obtain ⟨huv₁, heq₁⟩ := mCoords_spec (hS H₁ h₁); obtain ⟨huv₂, heq₂⟩ := mCoords_spec (hS H₂ h₂)
    exact (meridianPlanePoly_isRelPrime_of_ne huv₁ huv₂ fun h ↦
      hne (heq₁.trans (h.trans heq₂.symm))).pow
  have hdvd : ∏ H ∈ S, f H ∣ meridianExtacticPoly χ :=
    Finset.prod_dvd_of_isRelPrime hcop fun H hH ↦ by
      obtain ⟨huv, hHeq⟩ := mCoords_spec (hS H hH)
      have hm : meridianPlaneMult χ H =
          meridianFactorMult (mCoords H).1 (mCoords H).2 (meridianExtacticPoly χ) := by
        conv_lhs => rw [hHeq]; exact meridianPlaneMult_meridianPlaneSet huv
      dsimp [f]; rw [hm]; exact pow_meridianFactorMult_dvd _ _ _
  exact ⟨∏ H ∈ S, f H, (hhom_rel S hS).1, hdvd, (hhom_rel S hS).2⟩

/-- For any polynomial vector field `χ` of degree at most `n` on `torusSet a` (`1 < a`) with
`meridianExtacticPoly χ ≠ 0`, `1 ≤ n` and the multiplicity sum over any finite set `S` of meridian
planes is at most `n - 1`. -/
theorem sum_meridianPlaneMult_le_pred_of_isVecFieldOnTorus {a : ℝ} (ha : 1 < a) {n : ℕ}
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ ≤ n)
    (htorus : IsVecFieldOnTorus a χ) (hE : meridianExtacticPoly χ ≠ 0)
    (S : Finset (Set (EuclideanSpace ℝ (Fin 3)))) (hS : ∀ H ∈ S, IsMeridianPlaneSet H) :
    1 ≤ n ∧ ∑ H ∈ S, meridianPlaneMult χ H ≤ n - 1 := by
  have hdeg_pos : 1 ≤ vecFieldDegree χ := by
    by_contra! hd_lt
    have hd0 : vecFieldDegree χ ≤ 0 := by omega
    have hc (i : Fin 3) : χ i = C ((χ i).coeff 0) :=
      totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp ((vecFieldDegree_le_iff.mp hd0) i))
    have hhom0 (i : Fin 3) : (χ i).IsHomogeneous 0 := by rw [hc i]; exact isHomogeneous_C _ _
    obtain ⟨_, hrad⟩ := chi_two_and_radial_eq_zero_of_isHomogeneous_le ha htorus
      (hhom0 0) (hhom0 1) (hhom0 2) le_rfl
    have h0 : χ 0 = 0 := by
      have hev := congr_arg (eval ![1, 0, 0]) hrad; rw [hc 0] at hev ⊢; simp at hev; simp [hev]
    have h1 : χ 1 = 0 := by
      have hev := congr_arg (eval ![0, 1, 0]) hrad; rw [hc 1] at hev ⊢; simp at hev; simp [hev]
    exact hE (by rw [meridianExtacticPoly_eq, h0, h1]; ring)
  have hn_pos : 1 ≤ n := hdeg_pos.trans hχ
  refine ⟨hn_pos, ?_⟩
  obtain ⟨P, hP_hom, hP_dvd, hP_rel⟩ := prod_meridianPlaneMult_props S hS
  by_contra! hgt
  rcases eq_or_lt_of_le hn_pos with rfl | hn2
  · obtain ⟨_, c, _, hform⟩ := isPseudoType_one_of_vecFieldDegree_eq_one ha (by omega) htorus
    have hE_eq : meridianExtacticPoly χ = -C c * (X 0 ^ 2 + X 1 ^ 2) := by
      rw [hform, meridianExtacticPoly_eq]; simp; ring
    have hP_c : P ∣ -C c := hP_rel.dvd_of_dvd_mul_right (hE_eq ▸ hP_dvd)
    have hc0 := homogeneousComponent_eq_zero_of_isHomogeneous_dvd hP_hom hP_c (k := 0) (by omega)
    rw [← map_neg, homogeneousComponent_eq_self (isHomogeneous_C _ _)] at hc0
    exact hE (by rw [hE_eq, ← map_neg, hc0, zero_mul])
  · obtain ⟨K, hcof⟩ := isVecFieldOnTorus_iff.mp htorus
    obtain ⟨A, hA_hom, hE_top⟩ := extactic_top_component_radSq hχ hcof (by omega) (by omega)
    obtain ⟨B, hB_hom, hE_sub⟩ := extactic_top_component_radSq (d := n - 1) hχ hcof
      (by omega) (by omega)
    rw [show (n - 1) + 1 = n by omega] at hE_sub
    have hE_deg : (meridianExtacticPoly χ).totalDegree ≤ n + 1 := by
      rw [meridianExtacticPoly_eq]; exact deg_sub
        (deg_mul (totalDegree_X 0).le (vecFieldDegree_le_iff.mp hχ 1) (by omega))
        (deg_mul (totalDegree_X 1).le (vecFieldDegree_le_iff.mp hχ 0) (by omega))
    have hE_sum : meridianExtacticPoly χ = -(A + B) * (X 0 ^ 2 + X 1 ^ 2) := by
      classical
      conv_lhs => rw [← sum_homogeneousComponent (meridianExtacticPoly χ)]
      have hsub : ∑ i ∈ Finset.range ((meridianExtacticPoly χ).totalDegree + 1),
          homogeneousComponent i (meridianExtacticPoly χ) =
          ∑ i ∈ Finset.range (n + 2), homogeneousComponent i (meridianExtacticPoly χ) :=
        Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦
          homogeneousComponent_eq_zero i _ (by rw [Finset.mem_range, not_lt] at hnot; omega)
      rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero (fun k hk ↦
        homogeneousComponent_eq_zero_of_isHomogeneous_dvd hP_hom hP_dvd
          (by rw [Finset.mem_range] at hk; omega)), zero_add, hE_sub, hE_top]; ring
    have hP_AB : P ∣ -(A + B) := hP_rel.dvd_of_dvd_mul_right (hE_sum ▸ hP_dvd)
    have hAB_deg : (-(A + B)).totalDegree ≤ n - 1 := (totalDegree_neg _).le.trans
      (deg_add hA_hom.totalDegree_le (hB_hom.totalDegree_le.trans (by omega)))
    have hAB_zero : -(A + B) = 0 := by
      rw [← sum_homogeneousComponent (-(A + B))]
      exact Finset.sum_eq_zero fun k hk ↦ homogeneousComponent_eq_zero_of_isHomogeneous_dvd
        hP_hom hP_AB (by rw [Finset.mem_range] at hk; omega)
    exact hE (by rw [hE_sum, hAB_zero, zero_mul])

/-- Sharp upper bound on invariant meridians (with and without multiplicities) for polynomial vector
fields of degree at most `n` on `torusSet a` (`1 < a`). -/
theorem invariantMeridians_bound_of_vecFieldDegree_le {a : ℝ} (ha : 1 < a) {n : ℕ}
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ ≤ n)
    (htorus : IsVecFieldOnTorus a χ) (hfin : {M | IsInvariantMeridian a χ M}.Finite) :
    1 ≤ n ∧
      (∃ hfinP : {H | IsInvariantMeridianPlaneSet χ H}.Finite,
        ∑ H ∈ hfinP.toFinset, meridianPlaneMult χ H ≤ n - 1 ∧
        2 * ∑ H ∈ hfinP.toFinset, meridianPlaneMult χ H ≤ 2 * (n - 1)) ∧
      {M | IsInvariantMeridian a χ M}.ncard ≤ 2 * (n - 1) := by
  have hE := (finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero ha χ).mp hfin
  have hfinP := (finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero χ).mpr hE
  obtain ⟨hn1, hsum⟩ := sum_meridianPlaneMult_le_pred_of_isVecFieldOnTorus ha hχ htorus hE
    hfinP.toFinset fun H hH ↦ by
      obtain ⟨u, v, hinv, rfl⟩ := isInvariantMeridianPlaneSet_iff.mp (hfinP.mem_toFinset.mp hH)
      exact isMeridianPlaneSet_iff.mpr ⟨u, v, (isInvariantMeridianPlane_iff.mp hinv).1, rfl⟩
  have hnc : {H | IsInvariantMeridianPlaneSet χ H}.ncard = hfinP.toFinset.card := by
    conv_lhs => rw [← hfinP.coe_toFinset, Set.ncard_coe_finset]
  have hcardP : hfinP.toFinset.card ≤ ∑ H ∈ hfinP.toFinset, meridianPlaneMult χ H := by
    have h1 : ∀ H ∈ hfinP.toFinset, 1 ≤ meridianPlaneMult χ H := fun H hH ↦ by
      obtain ⟨u, v, hinv, rfl⟩ := isInvariantMeridianPlaneSet_iff.mp (hfinP.mem_toFinset.mp hH)
      exact one_le_meridianPlaneMult_of_isInvariant hE hinv
    simpa using Finset.sum_le_sum h1
  refine ⟨hn1, ⟨hfinP, hsum, by omega⟩, ?_⟩
  rw [ncard_invariantMeridians_eq_two_mul_planes ha hfinP, hnc]; omega

/-- Exact-degree specialization of the invariant-meridian bound for polynomial vector fields of
degree `n` on `torusSet a` (`1 < a`). -/
theorem invariantMeridians_bound_of_vecFieldDegree_eq {a : ℝ} (ha : 1 < a) {n : ℕ}
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ = n)
    (htorus : IsVecFieldOnTorus a χ) (hfin : {M | IsInvariantMeridian a χ M}.Finite) :
    1 ≤ n ∧
      (∃ hfinP : {H | IsInvariantMeridianPlaneSet χ H}.Finite,
        ∑ H ∈ hfinP.toFinset, meridianPlaneMult χ H ≤ n - 1) ∧
      {M | IsInvariantMeridian a χ M}.ncard ≤ 2 * (n - 1) := by
  obtain ⟨hn1, ⟨hfinP, hsum, _⟩, hcard⟩ :=
    invariantMeridians_bound_of_vecFieldDegree_le ha hχ.le htorus hfin
  exact ⟨hn1, ⟨hfinP, hsum⟩, hcard⟩

/-- Sharpness of the `2 * (n - 1)` invariant-meridian bound: for every `1 < a` and `1 ≤ n`, there
exists a polynomial vector field `χ` of exact degree `n` on `torusSet a` with `2 * (n - 1)`
invariant meridians. -/
theorem exists_vecFieldDegree_eq_invariantMeridians_eq {a : ℝ} (ha : 1 < a) {n : ℕ} (hn : 1 ≤ n) :
    ∃ χ : Fin 3 → MvPolynomial (Fin 3) ℝ,
      MvPolynomial.vecFieldDegree χ = n ∧ IsVecFieldOnTorus a χ ∧
        {M | IsInvariantMeridian a χ M}.Finite ∧
        {M | IsInvariantMeridian a χ M}.ncard = 2 * (n - 1) := by
  obtain ⟨χ, hpt, htorus, hfin, hcard⟩ := exists_pseudoType_invariantMeridians_eq ha hn
  exact ⟨χ, hpt.vecFieldDegree_eq, htorus, hfin, hcard⟩

/-! ### 3. Cubic Vector Fields on the Torus with Four Invariant Meridians -/

/-- For `β = γ = 0` and `(u, v) ≠ (0, 0)`, `{u x + v y = 0}` is an invariant meridian plane of
`cubicTorusField a f K' 0 0` if and only if `meridianPlanePoly u v` divides `f`. -/
theorem isInvariantMeridianPlane_cubicTorusField_zero_zero_iff (a : ℝ)
    (f K' : MvPolynomial (Fin 3) ℝ) {u v : ℝ} (huv : u ≠ 0 ∨ v ≠ 0) :
    IsInvariantMeridianPlane (cubicTorusField a f K' 0 0) u v ↔
      meridianPlanePoly u v ∣ f := by
  constructor
  · intro hinv
    have hdvd := meridianPlanePoly_dvd_meridianExtacticPoly hinv
    rw [meridianExtacticPoly_cubicTorusField,
      show X 2 * (C (0 : ℝ) * X 0 - C (0 : ℝ) * X 1 : Poly3) = 0 by simp, add_zero] at hdvd
    exact dvd_neg.mp ((meridianPlanePoly_isRelPrime_radSq huv).dvd_of_dvd_mul_right hdvd)
  · rintro ⟨Q, rfl⟩
    refine isInvariantMeridianPlane_iff.mpr
      ⟨huv, C (1 / 4 : ℝ) * (K' * X 2) + Q * (C u * X 1 - C v * X 0), ?_⟩
    rw [hasCofactor_iff]
    conv_lhs => rw [meridianPlanePoly_def, C_mul', C_mul', map_add, Derivation.map_smul,
      Derivation.map_smul, mkDerivation_X, mkDerivation_X]
    rw [meridianPlanePoly_def, cubicTorusField_zero, cubicTorusField_one]
    simp only [Algebra.smul_def, algebraMap_eq, map_zero, zero_mul, add_zero]; ring

private lemma four_meridians_forward {f K' : Poly3} {a β γ u₁ v₁ u₂ v₂ : ℝ}
    (hf : f.totalDegree ≤ 2) (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0)
    (hne : meridianPlaneSet u₁ v₁ ≠ meridianPlaneSet u₂ v₂)
    (hE_ne : meridianExtacticPoly (cubicTorusField a f K' β γ) ≠ 0)
    (hinv₁ : IsInvariantMeridianPlane (cubicTorusField a f K' β γ) u₁ v₁)
    (hinv₂ : IsInvariantMeridianPlane (cubicTorusField a f K' β γ) u₂ v₂) :
    (∃ c : ℝ, c ≠ 0 ∧ f = C c * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂) ∧
      β = 0 ∧ γ = 0 := by
  set L := meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂
  set R2 : Poly3 := X 0 ^ 2 + X 1 ^ 2
  set E := meridianExtacticPoly (cubicTorusField a f K' β γ)
  have hL_hom : L.IsHomogeneous 2 :=
    (isHomogeneous_meridianPlanePoly u₁ v₁).mul (isHomogeneous_meridianPlanePoly u₂ v₂)
  have hL_ne : L ≠ 0 := mul_ne_zero (meridianPlanePoly_ne_zero h₁) (meridianPlanePoly_ne_zero h₂)
  have hL_dvd : L ∣ E := (meridianPlanePoly_isRelPrime_of_ne h₁ h₂ hne).mul_dvd
    (meridianPlanePoly_dvd_meridianExtacticPoly hinv₁)
    (meridianPlanePoly_dvd_meridianExtacticPoly hinv₂)
  have hL_rel : IsRelPrime L R2 :=
    (meridianPlanePoly_isRelPrime_radSq h₁).mul_left (meridianPlanePoly_isRelPrime_radSq h₂)
  set Zlin : Poly3 := X 2 * (C γ * X 0 - C β * X 1)
  have hZ_hom : Zlin.IsHomogeneous 2 := (isHomogeneous_X ℝ (2 : Fin 3)).mul
    (((isHomogeneous_X ℝ (0 : Fin 3)).C_mul γ).sub ((isHomogeneous_X ℝ (1 : Fin 3)).C_mul β))
  have hE_eq : E = (-f) * R2 + Zlin := by
    rw [show E = _ from meridianExtacticPoly_cubicTorusField a f K' β γ]
  have hcomp_gt (k : ℕ) (hk : 1 ≤ k) :
      homogeneousComponent (k + 2) E = -homogeneousComponent k f * R2 := by
    rw [hE_eq, map_add, homogeneousComponent_mul_hom_right radSq_isHomogeneous,
      homogeneousComponent_eq_zero _ Zlin (hZ_hom.totalDegree_le.trans_lt (by omega)), add_zero,
      map_neg, neg_mul]
  have hd4 := dvd_homogeneousComponent_of_isHomogeneous hL_hom hL_dvd (2 + 2)
  rw [hcomp_gt 2 (by decide)] at hd4
  obtain ⟨Q₂, hQ₂⟩ := dvd_neg.mp (hL_rel.dvd_of_dvd_mul_right hd4)
  have hQ₂_deg : Q₂.totalDegree = 0 := by
    by_cases hQ0 : Q₂ = 0; · simp [hQ0]
    · have hle := (homogeneousComponent_isHomogeneous 2 f).totalDegree_le
      rw [hQ₂, totalDegree_mul_of_isDomain hL_ne hQ0, hL_hom.totalDegree hL_ne] at hle; omega
  have hQ₂_c : Q₂ = C (Q₂.coeff 0) := totalDegree_eq_zero_iff_eq_C.mp hQ₂_deg
  have hf₂_eq : homogeneousComponent 2 f = C (Q₂.coeff 0) * L := by
    rw [hQ₂]; conv_lhs => rw [hQ₂_c]; rw [mul_comm]
  have hd3 := dvd_homogeneousComponent_of_isHomogeneous hL_hom hL_dvd (1 + 2)
  rw [hcomp_gt 1 (by decide)] at hd3
  have hf₁_dvd : L ∣ homogeneousComponent 1 f := dvd_neg.mp (hL_rel.dvd_of_dvd_mul_right hd3)
  have hf₁_zero : homogeneousComponent 1 f = 0 := by
    rw [← homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous 1 f)]
    exact homogeneousComponent_eq_zero_of_isHomogeneous_dvd hL_hom hf₁_dvd (by decide)
  obtain ⟨Q₀, hQ₀_hom, hQ₀_eq⟩ := exists_isHomogeneous_of_isHomogeneous_dvd hL_hom hL_dvd
    (le_rfl : 2 ≤ 2)
  rw [hE_eq, map_add, show (2 : ℕ) = 0 + 2 from rfl,
    homogeneousComponent_mul_hom_right radSq_isHomogeneous, map_neg, neg_mul,
    homogeneousComponent_eq_self hZ_hom] at hQ₀_eq
  have hQ₀_c : Q₀ = C (Q₀.coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hQ₀_hom.totalDegree_le)
  have hf₀_c : homogeneousComponent 0 f = C ((homogeneousComponent 0 f).coeff 0) :=
    totalDegree_eq_zero_iff_eq_C.mp
      (Nat.le_zero.mp (homogeneousComponent_isHomogeneous 0 f).totalDegree_le)
  have hγ : γ = 0 := by
    have he1 := congr_arg (eval ![1, 0, 1]) hQ₀_eq; have he0 := congr_arg (eval ![1, 0, 0]) hQ₀_eq
    rw [hQ₀_c, hf₀_c] at he1 he0
    simp only [Zlin, L, meridianPlanePoly_def, map_add, map_sub, map_neg, map_mul, map_pow,
      eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at he1 he0; linarith
  have hβ : β = 0 := by
    have he1 := congr_arg (eval ![0, 1, 1]) hQ₀_eq; have he0 := congr_arg (eval ![0, 1, 0]) hQ₀_eq
    rw [hQ₀_c, hf₀_c] at he1 he0
    simp only [Zlin, L, meridianPlanePoly_def, map_add, map_sub, map_neg, map_mul, map_pow,
      eval_C, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons] at he1 he0; linarith
  have hf₀_dvd : L ∣ homogeneousComponent 0 f := by
    rw [show Zlin = 0 by simp [Zlin, hβ, hγ], add_zero] at hQ₀_eq
    exact dvd_neg.mp (hL_rel.dvd_of_dvd_mul_right ⟨Q₀, by dsimp [R2]; linear_combination hQ₀_eq⟩)
  have hf₀_zero : homogeneousComponent 0 f = 0 := by
    rw [← homogeneousComponent_eq_self (homogeneousComponent_isHomogeneous 0 f)]
    exact homogeneousComponent_eq_zero_of_isHomogeneous_dvd hL_hom hf₀_dvd (by decide)
  have hf_eq : f = C (Q₂.coeff 0) * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂ := by
    classical
    conv_lhs => rw [← sum_homogeneousComponent f]
    have hsub : ∑ i ∈ Finset.range (f.totalDegree + 1), homogeneousComponent i f =
        ∑ i ∈ Finset.range 3, homogeneousComponent i f :=
      Finset.sum_subset (Finset.range_mono (by omega)) fun i _ hnot ↦
        homogeneousComponent_eq_zero i f (by rw [Finset.mem_range, not_lt] at hnot; omega)
    rw [hsub, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hf₀_zero, hf₁_zero, hf₂_eq]; simp only [L]; ring
  refine ⟨⟨Q₂.coeff 0, fun hc0 ↦ hE_ne ?_, hf_eq⟩, hβ, hγ⟩
  rw [hE_eq, hf_eq, hc0]; simp [Zlin, hβ, hγ]

/-- Set-level characterization of when `cubicTorusField a f K' β γ` (`deg f ≤ 2`) has invariant
meridian plane set `{meridianPlaneSet u₁ v₁, meridianPlaneSet u₂ v₂}`. -/
theorem invariantMeridianPlaneSets_cubicTorusField_eq_pair_iff (a : ℝ)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f.totalDegree ≤ 2) (K' : MvPolynomial (Fin 3) ℝ)
    (β γ : ℝ) {u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0)
    (hne : meridianPlaneSet u₁ v₁ ≠ meridianPlaneSet u₂ v₂) :
    {H | IsInvariantMeridianPlaneSet (cubicTorusField a f K' β γ) H} =
        {meridianPlaneSet u₁ v₁, meridianPlaneSet u₂ v₂} ↔
      (∃ c : ℝ, c ≠ 0 ∧ f = C c * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂) ∧
        β = 0 ∧ γ = 0 := by
  constructor
  · intro hset
    have hfinP : {H | IsInvariantMeridianPlaneSet (cubicTorusField a f K' β γ) H}.Finite := by
      rw [hset]; exact Set.toFinite _
    have hE_ne := (finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero _).mp hfinP
    have hmem₁ : meridianPlaneSet u₁ v₁ ∈
        {H | IsInvariantMeridianPlaneSet (cubicTorusField a f K' β γ) H} := by rw [hset]; simp
    have hmem₂ : meridianPlaneSet u₂ v₂ ∈
        {H | IsInvariantMeridianPlaneSet (cubicTorusField a f K' β γ) H} := by rw [hset]; simp
    exact four_meridians_forward hf h₁ h₂ hne hE_ne
      ((isInvariantMeridianPlaneSet_meridianPlaneSet_iff h₁).mp hmem₁)
      ((isInvariantMeridianPlaneSet_meridianPlaneSet_iff h₂).mp hmem₂)
  · rintro ⟨⟨c, hc, rfl⟩, rfl, rfl⟩
    ext H; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · intro hH
      obtain ⟨u, v, hinv, rfl⟩ := isInvariantMeridianPlaneSet_iff.mp hH
      have huv := (isInvariantMeridianPlane_iff.mp hinv).1
      have hdvd := (isInvariantMeridianPlane_cubicTorusField_zero_zero_iff a _ K' huv).mp hinv
      have hprim := UniqueFactorizationMonoid.irreducible_iff_prime.mp
        (meridianPlanePoly_irreducible huv)
      have hdvd12 : meridianPlanePoly u v ∣ meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂ := by
        rw [mul_assoc] at hdvd
        refine (hprim.dvd_or_dvd hdvd).resolve_left fun ⟨w, hw⟩ ↦ ?_
        have hw_ne : w ≠ 0 := fun h0 ↦ C_ne_zero.mpr hc (by rw [hw, h0, mul_zero])
        have hdeg := congr_arg totalDegree hw
        rw [totalDegree_C, totalDegree_mul_of_isDomain (meridianPlanePoly_ne_zero huv) hw_ne,
          (isHomogeneous_meridianPlanePoly u v).totalDegree (meridianPlanePoly_ne_zero huv)] at hdeg
        omega
      rcases hprim.dvd_or_dvd hdvd12 with hd1 | hd2
      · left; by_contra hne1
        exact ((meridianPlanePoly_irreducible huv).isRelPrime_iff_not_dvd.mp
          (meridianPlanePoly_isRelPrime_of_ne huv h₁ hne1)) hd1
      · right; by_contra hne2
        exact ((meridianPlanePoly_irreducible huv).isRelPrime_iff_not_dvd.mp
          (meridianPlanePoly_isRelPrime_of_ne huv h₂ hne2)) hd2
    · rintro (rfl | rfl)
      · rw [isInvariantMeridianPlaneSet_meridianPlaneSet_iff h₁,
          isInvariantMeridianPlane_cubicTorusField_zero_zero_iff a _ K' h₁]
        exact ⟨C c * meridianPlanePoly u₂ v₂, by ring⟩
      · rw [isInvariantMeridianPlaneSet_meridianPlaneSet_iff h₂,
          isInvariantMeridianPlane_cubicTorusField_zero_zero_iff a _ K' h₂]
        exact ⟨C c * meridianPlanePoly u₁ v₁, by ring⟩

/-- Necessary and sufficient condition for `cubicTorusField a f K' β γ` (`1 < a`, `deg f ≤ 2`) to
have four invariant meridians generated by two distinct meridian planes `meridianPlaneSet u₁ v₁` and
`meridianPlaneSet u₂ v₂`. -/
theorem four_invariantMeridians_cubicTorusField_iff {a : ℝ} (ha : 1 < a)
    {f : MvPolynomial (Fin 3) ℝ} (hf : f.totalDegree ≤ 2) (K' : MvPolynomial (Fin 3) ℝ)
    (β γ : ℝ) {u₁ v₁ u₂ v₂ : ℝ} (h₁ : u₁ ≠ 0 ∨ v₁ ≠ 0) (h₂ : u₂ ≠ 0 ∨ v₂ ≠ 0)
    (hne : meridianPlaneSet u₁ v₁ ≠ meridianPlaneSet u₂ v₂) :
    ({M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.Finite ∧
      {M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.ncard = 4 ∧
      IsInvariantMeridianPlane (cubicTorusField a f K' β γ) u₁ v₁ ∧
      IsInvariantMeridianPlane (cubicTorusField a f K' β γ) u₂ v₂) ↔
      (∃ c : ℝ, c ≠ 0 ∧ f = C c * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂) ∧
        β = 0 ∧ γ = 0 := by
  rw [← invariantMeridianPlaneSets_cubicTorusField_eq_pair_iff a hf K' β γ h₁ h₂ hne]
  set χ := cubicTorusField a f K' β γ
  constructor
  · rintro ⟨hfinM, hcardM, hinv₁, hinv₂⟩
    have hfinP := (finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero χ).mpr
      ((finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero ha χ).mp hfinM)
    have hcardP : {H | IsInvariantMeridianPlaneSet χ H}.ncard = 2 := by
      have h2 := ncard_invariantMeridians_eq_two_mul_planes ha hfinP; omega
    have hsub : {meridianPlaneSet u₁ v₁, meridianPlaneSet u₂ v₂} ⊆
        {H | IsInvariantMeridianPlaneSet χ H} := by
      rintro H (rfl | rfl)
      · exact (isInvariantMeridianPlaneSet_meridianPlaneSet_iff h₁).mpr hinv₁
      · exact (isInvariantMeridianPlaneSet_meridianPlaneSet_iff h₂).mpr hinv₂
    exact (Set.eq_of_subset_of_ncard_le hsub (by rw [Set.ncard_pair hne, hcardP]) hfinP).symm
  · intro hset
    have hfinP : {H | IsInvariantMeridianPlaneSet χ H}.Finite := by rw [hset]; exact Set.toFinite _
    have hfinM := (finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero ha χ).mpr
      ((finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero χ).mp hfinP)
    have hcardM : {M | IsInvariantMeridian a χ M}.ncard = 4 := by
      rw [ncard_invariantMeridians_eq_two_mul_planes ha hfinP, hset, Set.ncard_pair hne]
    refine ⟨hfinM, hcardM, (isInvariantMeridianPlaneSet_meridianPlaneSet_iff h₁).mp ?_,
      (isInvariantMeridianPlaneSet_meridianPlaneSet_iff h₂).mp ?_⟩
    · change meridianPlaneSet u₁ v₁ ∈ {H | IsInvariantMeridianPlaneSet χ H}; rw [hset]; simp
    · change meridianPlaneSet u₂ v₂ ∈ {H | IsInvariantMeridianPlaneSet χ H}; rw [hset]; simp

/-! ### 4. Shared Helpers for Meridian Orbit and Stability Analysis -/

/-- Canonical extraction of defining planes and factored quadratic `f` when `cubicTorusField`
admits four invariant meridians. -/
theorem extract_four_meridian_data {a : ℝ} (ha : 1 < a) {f K' : Poly3} {β γ : ℝ}
    (hf : f.totalDegree ≤ 2)
    (hfin : {M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.Finite)
    (hcard : {M | IsInvariantMeridian a (cubicTorusField a f K' β γ) M}.ncard = 4) :
    ∃ (u₁ v₁ u₂ v₂ c : ℝ), (u₁ ≠ 0 ∨ v₁ ≠ 0) ∧ (u₂ ≠ 0 ∨ v₂ ≠ 0) ∧
      meridianPlaneSet u₁ v₁ ≠ meridianPlaneSet u₂ v₂ ∧ c ≠ 0 ∧
      f = C c * meridianPlanePoly u₁ v₁ * meridianPlanePoly u₂ v₂ ∧ β = 0 ∧ γ = 0 ∧
      {H | IsInvariantMeridianPlaneSet (cubicTorusField a f K' β γ) H} =
        {meridianPlaneSet u₁ v₁, meridianPlaneSet u₂ v₂} := by
  set χ := cubicTorusField a f K' β γ
  have hfinP := (finite_invariantMeridianPlanes_iff_meridianExtacticPoly_ne_zero χ).mpr
    ((finite_invariantMeridians_iff_meridianExtacticPoly_ne_zero ha χ).mp hfin)
  have hcardP : {H | IsInvariantMeridianPlaneSet χ H}.ncard = 2 := by
    have h2 := ncard_invariantMeridians_eq_two_mul_planes ha hfinP; omega
  obtain ⟨H₁, H₂, hneH, hH_eq⟩ := Set.ncard_eq_two.mp hcardP
  have hmem₁ : IsInvariantMeridianPlaneSet χ H₁ := by
    change H₁ ∈ {H | IsInvariantMeridianPlaneSet χ H}; rw [hH_eq]; simp
  have hmem₂ : IsInvariantMeridianPlaneSet χ H₂ := by
    change H₂ ∈ {H | IsInvariantMeridianPlaneSet χ H}; rw [hH_eq]; simp
  obtain ⟨u₁, v₁, hinv₁, rfl⟩ := isInvariantMeridianPlaneSet_iff.mp hmem₁
  obtain ⟨u₂, v₂, hinv₂, rfl⟩ := isInvariantMeridianPlaneSet_iff.mp hmem₂
  have h₁ := (isInvariantMeridianPlane_iff.mp hinv₁).1
  have h₂ := (isInvariantMeridianPlane_iff.mp hinv₂).1
  obtain ⟨⟨c, hc, hf_eq⟩, hβ, hγ⟩ :=
    (four_invariantMeridians_cubicTorusField_iff ha hf K' β γ h₁ h₂ hneH).mp
      ⟨hfin, hcard, hinv₁, hinv₂⟩
  exact ⟨u₁, v₁, u₂, v₂, c, h₁, h₂, hneH, hc, hf_eq, hβ, hγ, hH_eq⟩

/-- Every invariant meridian of `χ` on `torusSet a` is a unit-direction `rayMeridian`. -/
theorem unit_of_isInvariantMeridian {a : ℝ} {χ : Fin 3 → Poly3} {M : Set ℝ³}
    (hM : IsInvariantMeridian a χ M) :
    ∃ c₀ s₀ : ℝ, c₀ ^ 2 + s₀ ^ 2 = 1 ∧ M = rayMeridian a c₀ s₀ := by
  obtain ⟨u, v, hinv, hM_or⟩ := isInvariantMeridian_iff.mp hM
  have hpos := sq_add_sq_pos (isInvariantMeridianPlane_iff.mp hinv).1
  set d := Real.sqrt (u ^ 2 + v ^ 2)
  have hd : d ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hu1 : (-v / d) ^ 2 + (u / d) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, Real.sq_sqrt hpos.le,
      show (-v) ^ 2 + u ^ 2 = u ^ 2 + v ^ 2 by ring, div_self hpos.ne']
  exact hM_or.elim (fun h ↦ ⟨_, _, hu1, h⟩) (fun h ↦ ⟨_, _, by linear_combination hu1, h⟩)

/-- Every unit-direction `rayMeridian a c₀ s₀` (`1 < a`) is closed and nonempty. -/
theorem rayMeridian_closed_and_nonempty {a c₀ s₀ : ℝ} (ha : 1 < a) (hcs : c₀ ^ 2 + s₀ ^ 2 = 1) :
    IsClosed (rayMeridian a c₀ s₀) ∧ (rayMeridian a c₀ s₀).Nonempty := by
  have heq : rayMeridian a c₀ s₀ =
      torusSet a ∩ ({p : ℝ³ | -s₀ * p 0 + c₀ * p 1 = 0} ∩ {p : ℝ³ | 0 ≤ c₀ * p 0 + s₀ * p 1}) := by
    ext p; simp only [mem_rayMeridian_iff, Set.mem_inter_iff, Set.mem_ofPred_eq]
    refine ⟨fun ⟨hp, r, hr, h0, h1⟩ ↦ ⟨hp, by rw [h0, h1]; ring, ?_⟩, fun ⟨hp, hlin, hnn⟩ ↦ ?_⟩
    · have : c₀ * p 0 + s₀ * p 1 = r := by rw [h0, h1]; linear_combination r * hcs
      linarith
    · set r := c₀ * p 0 + s₀ * p 1
      have hr2 : r ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        calc r ^ 2 = r ^ 2 + (-s₀ * p 0 + c₀ * p 1) ^ 2 := by rw [hlin]; ring
          _ = (c₀ ^ 2 + s₀ ^ 2) * (p 0 ^ 2 + p 1 ^ 2) := by dsimp [r]; ring
          _ = p 0 ^ 2 + p 1 ^ 2 := by rw [hcs, one_mul]
      have hr : 0 < r := lt_of_le_of_ne hnn fun h0 ↦
        (radSq_pos_of_mem_torusSet ha hp).ne' (by rw [← hr2, ← h0]; ring)
      refine ⟨hp, r, hr, ?_, ?_⟩
      · calc p 0 = (c₀ ^ 2 + s₀ ^ 2) * p 0 := by rw [hcs, one_mul]
          _ = r * c₀ - s₀ * (-s₀ * p 0 + c₀ * p 1) := by dsimp [r]; ring
          _ = r * c₀ := by rw [hlin]; ring
      · calc p 1 = (c₀ ^ 2 + s₀ ^ 2) * p 1 := by rw [hcs, one_mul]
          _ = r * s₀ + c₀ * (-s₀ * p 0 + c₀ * p 1) := by dsimp [r]; ring
          _ = r * s₀ := by rw [hlin]; ring
  have hpr (i : Fin 3) : Continuous (fun p : ℝ³ ↦ p i) :=
    PiLp.continuous_apply 2 (fun _ : Fin 3 ↦ ℝ) i
  have hcl : IsClosed (rayMeridian a c₀ s₀) := by
    rw [heq]
    exact (isCompact_torusSet a).isClosed.inter
      ((isClosed_eq ((continuous_const.mul (hpr 0)).add (continuous_const.mul (hpr 1)))
        continuous_const).inter
       (isClosed_le continuous_const
        ((continuous_const.mul (hpr 0)).add (continuous_const.mul (hpr 1)))))
  refine ⟨hcl, !₂[a * c₀, a * s₀, 1], mem_rayMeridian_iff.mpr ⟨?_, a, by linarith, rfl, rfl⟩⟩
  rw [mem_torusSet_iff]
  change ((a * c₀) ^ 2 + (a * s₀) ^ 2 - a ^ 2) ^ 2 + (1 : ℝ) ^ 2 - 1 = 0
  rw [show (a * c₀) ^ 2 + (a * s₀) ^ 2 = a ^ 2 by linear_combination a ^ 2 * hcs]; norm_num

/-- Distinct unit-direction ray meridians are disjoint. -/
theorem disjoint_rayMeridian_of_ne {a c₁ s₁ c₂ s₂ : ℝ} (h₁ : c₁ ^ 2 + s₁ ^ 2 = 1)
    (h₂ : c₂ ^ 2 + s₂ ^ 2 = 1) (hne : rayMeridian a c₁ s₁ ≠ rayMeridian a c₂ s₂) :
    Disjoint (rayMeridian a c₁ s₁) (rayMeridian a c₂ s₂) := by
  rw [Set.disjoint_left]
  intro p hp₁ hp₂
  obtain ⟨_, r₁, hr₁, hp0₁, hp1₁⟩ := mem_rayMeridian_iff.mp hp₁
  obtain ⟨_, r₂, hr₂, hp0₂, hp1₂⟩ := mem_rayMeridian_iff.mp hp₂
  have hr_sq : r₁ ^ 2 = r₂ ^ 2 := by
    calc r₁ ^ 2 = (r₁ * c₁) ^ 2 + (r₁ * s₁) ^ 2 := by linear_combination -r₁ ^ 2 * h₁
      _ = (r₂ * c₂) ^ 2 + (r₂ * s₂) ^ 2 := by rw [← hp0₁, ← hp1₁, hp0₂, hp1₂]
      _ = r₂ ^ 2 := by linear_combination r₂ ^ 2 * h₂
  have hr : r₁ = r₂ := (sq_eq_sq₀ hr₁.le hr₂.le).mp hr_sq
  have hc : c₁ = c₂ := mul_left_cancel₀ hr₁.ne' (hp0₁.symm.trans (hr ▸ hp0₂))
  have hs : s₁ = s₂ := mul_left_cancel₀ hr₁.ne' (hp1₁.symm.trans (hr ▸ hp1₂))
  exact hne (by rw [hc, hs])

end Papers.arxiv_2401_07843
