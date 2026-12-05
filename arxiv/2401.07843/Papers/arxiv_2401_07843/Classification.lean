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
public import PaperLib.Dynamics.Flow.DarbouxIntegrability.FirstIntegrals
public import Papers.arxiv_2401_07843.Defs

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Papers.arxiv_2401_07843.InvariantCurves

/-!
# Classification, Rational First Integrals, and Lie Brackets of Torus Vector Fields

Normal-form classification of cubic, cubic Kolmogorov, quadratic, and degree-one polynomial vector
fields tangent to $\mathbb{T}^2_a \subset \mathbb{R}^3$ ($a > 1$), rational Darboux first integrals,
Lie-bracket complete integrability, and a cubic Lie-bracket counterexample for Supriyo Jana,
*"Characterization and dynamics of certain classes of polynomial vector fields on the torus"*
(`arXiv:2401.07843v2`, `manuscript_rev2.tex`).

## Main declarations

* `Papers.arxiv_2401_07843.isVecFieldOnTorus_cubic_iff`,
  `Papers.arxiv_2401_07843.isVecFieldOnTorus_cubic_of_vecFieldDegree_eq_three`,
  `Papers.arxiv_2401_07843.cubicTorusField_two_eq_zero_iff`: cubic classification.
* `Papers.arxiv_2401_07843.isVecFieldOnTorus_cubic_kolmogorov_iff`,
  `Papers.arxiv_2401_07843.isVecFieldOnTorus_quadratic_iff`,
  `Papers.arxiv_2401_07843.isPseudoType_one_of_vecFieldDegree_eq_one`: specialized normal forms.
* `Papers.arxiv_2401_07843.isRationalFirstIntegral_cubicTorusField_zero_zero`,
  `Papers.arxiv_2401_07843.isRationalFirstIntegral_cubic_kolmogorov`,
  `Papers.arxiv_2401_07843.isRationalFirstIntegral_quadratic`: rational first integrals.
* `Papers.arxiv_2401_07843.isVecFieldOnTorus_polyLieBracket`,
  `Papers.arxiv_2401_07843.isAnalyticFirstIntegralOn_polyLieBracket`,
  `Papers.arxiv_2401_07843.polyLieBracket_quadratic_on_torus`,
  `Papers.arxiv_2401_07843.exampleCubicFieldX`, `Papers.arxiv_2401_07843.exampleCubicFieldY`,
  `Papers.arxiv_2401_07843.polyLieBracket_exampleCubicField_two_ne_zero`: Lie brackets.

## Source correspondence

Corresponds to `manuscript_rev2.tex` (`arXiv:2401.07843v2`, Sections 2
and 4): Theorem 2.1 (L172–182, L299–388), Corollaries 4.1–4.3 (L389–427),
Proposition 4.4 (L429–437), Proposition 4.6, Remark 4.7, and Theorem 2.2 (L184–186, L438–467),
and Example 4.9 (L493–499).

Developed under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2401_07843

open MvPolynomial
open PaperLib
open PaperLib.MvPolynomial

private lemma deg_add {p q : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p + q).totalDegree ≤ d :=
  (totalDegree_add p q).trans (max_le hp hq)
private lemma deg_sub {p q : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hp : p.totalDegree ≤ d) (hq : q.totalDegree ≤ d) : (p - q).totalDegree ≤ d :=
  (totalDegree_sub p q).trans (max_le hp hq)
private lemma deg_mul {p q : MvPolynomial (Fin 3) ℝ} {dp dq d : ℕ}
    (hp : p.totalDegree ≤ dp) (hq : q.totalDegree ≤ dq) (hd : dp + dq ≤ d) :
    (p * q).totalDegree ≤ d := (totalDegree_mul p q).trans ((Nat.add_le_add hp hq).trans hd)
private lemma deg_C_mul (c : ℝ) {p : MvPolynomial (Fin 3) ℝ} {d : ℕ} (hp : p.totalDegree ≤ d) :
    (C c * p).totalDegree ≤ d := deg_mul (totalDegree_C c).le hp (Nat.zero_add d).le
private lemma deg_mul_X {p : MvPolynomial (Fin 3) ℝ} (i : Fin 3) {dp d : ℕ}
    (hp : p.totalDegree ≤ dp) (hd : dp + 1 ≤ d) : (p * X i).totalDegree ≤ d :=
  deg_mul hp (totalDegree_X i).le hd
private lemma C_ne_zero_of_ne {c : ℝ} (hc : c ≠ 0) : (C c : MvPolynomial (Fin 3) ℝ) ≠ 0 :=
  fun h ↦ hc (by simpa using congr_arg constantCoeff h)
private noncomputable def evZ (t : ℝ) : MvPolynomial (Fin 3) ℝ →+* MvPolynomial (Fin 3) ℝ :=
  eval₂Hom C ![X 0, X 1, C t]
@[simp] private lemma evZ_C (t r : ℝ) : evZ t (C r) = C r := eval₂Hom_C C ![X 0, X 1, C t] r
@[simp] private lemma evZ_X_zero (t : ℝ) : evZ t (X 0) = X 0 := by simp [evZ]
@[simp] private lemma evZ_X_one (t : ℝ) : evZ t (X 1) = X 1 := by simp [evZ]
@[simp] private lemma evZ_X_two (t : ℝ) : evZ t (X 2) = C t := by simp [evZ]
@[simp] private lemma evZ_X_pow (t : ℝ) (i : Fin 3) (k : ℕ) :
    evZ t (X i ^ k) = (evZ t (X i)) ^ k := map_pow (evZ t) (X i) k
private lemma evZ_evZ_zero (t : ℝ) (F : MvPolynomial (Fin 3) ℝ) : evZ t (evZ 0 F) = evZ 0 F := by
  induction F using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ i hp => fin_cases i <;> simp [map_mul, hp]
private lemma eval_zAxis_evZ_zero (t : ℝ) (F : MvPolynomial (Fin 3) ℝ) :
    eval ![0, 0, t] (evZ 0 F) = eval 0 F := by
  induction F using MvPolynomial.induction_on with
  | C _ => simp
  | add _ _ hp hq => simp [map_add, hp, hq]
  | mul_X _ i hp => fin_cases i <;> simp [map_mul, hp]
private lemma totalDegree_evZ_le (t : ℝ) (F : MvPolynomial (Fin 3) ℝ) :
    (evZ t F).totalDegree ≤ F.totalDegree := by
  classical
  conv_lhs => rw [F.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [evZ, eval₂Hom_monomial]; let v : Fin 3 → MvPolynomial (Fin 3) ℝ := ![X 0, X 1, C t]
  change (C (F.coeff s) * s.prod fun i e ↦ v i ^ e).totalDegree ≤ F.totalDegree
  refine (deg_C_mul _ ?_).trans (le_totalDegree hs)
  rw [Finsupp.prod_fintype _ _ (fun _ ↦ by simp), Finsupp.sum_fintype _ _ (fun _ ↦ rfl),
    Fin.prod_univ_three, Fin.sum_univ_three]
  exact deg_mul (deg_mul ((totalDegree_pow _ _).trans (by simp [v, totalDegree_X]))
    ((totalDegree_pow _ _).trans (by simp [v, totalDegree_X])) le_rfl)
    ((totalDegree_pow _ _).trans (by simp [v, totalDegree_C])) le_rfl
private lemma exists_eq_evZ_zero_add_mul_X_two (F : MvPolynomial (Fin 3) ℝ) :
    ∃ G : MvPolynomial (Fin 3) ℝ, F = evZ 0 F + G * X 2 := by
  induction F using MvPolynomial.induction_on with
  | C _ => exact ⟨0, by simp⟩
  | add _ _ hp hq =>
    obtain ⟨Gp, hp⟩ := hp; obtain ⟨Gq, hq⟩ := hq
    exact ⟨Gp + Gq, by rw [map_add]; linear_combination hp + hq⟩
  | mul_X p i hp =>
    obtain ⟨Gp, hp⟩ := hp; fin_cases i <;> dsimp
    · exact ⟨Gp * X 0, by rw [map_mul, evZ_X_zero]; linear_combination hp * X 0⟩
    · exact ⟨Gp * X 1, by rw [map_mul, evZ_X_one]; linear_combination hp * X 1⟩
    · exact ⟨p, by simp [map_mul]⟩
private lemma totalDegree_le_of_mul_X_le {G : MvPolynomial (Fin 3) ℝ} {i : Fin 3} {d : ℕ}
    (h : (G * X i).totalDegree ≤ d + 1) : G.totalDegree ≤ d := by
  by_cases hG : G = 0
  · subst hG; simp
  · rw [totalDegree_mul_of_isDomain hG (X_ne_zero i), totalDegree_X] at h; omega
private lemma exists_eq_evZ_zero_add_mul_X_two_deg {F : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hF : F.totalDegree ≤ d + 1) :
    ∃ G : MvPolynomial (Fin 3) ℝ, G.totalDegree ≤ d ∧ F = evZ 0 F + G * X 2 := by
  obtain ⟨G, hG⟩ := exists_eq_evZ_zero_add_mul_X_two F
  refine ⟨G, totalDegree_le_of_mul_X_le (i := 2) ?_, hG⟩
  rw [show G * X 2 = F - evZ 0 F by linear_combination -hG]
  exact deg_sub hF ((totalDegree_evZ_le 0 F).trans hF)
private lemma radShift_ne_zero_and_totalDegree (a : ℝ) :
    (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2) : MvPolynomial (Fin 3) ℝ) ≠ 0 ∧
      (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2) : MvPolynomial (Fin 3) ℝ).totalDegree = 2 := by
  set U : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)
  have hhom2 : homogeneousComponent 2 U = X 0 ^ 2 + X 1 ^ 2 := by
    have hxy := ((isHomogeneous_X ℝ (0 : Fin 3)).pow 2).add ((isHomogeneous_X ℝ (1 : Fin 3)).pow 2)
    have hc := homogeneousComponent_eq_zero 2 (C (a ^ 2) : MvPolynomial (Fin 3) ℝ)
      (by rw [totalDegree_C]; decide)
    rw [show U = (X 0 ^ 2 + X 1 ^ 2) - C (a ^ 2) from rfl, map_sub,
      homogeneousComponent_eq_self hxy, hc, sub_zero]
  have hne2 : homogeneousComponent 2 U ≠ 0 := by
    rw [hhom2]; intro h0; have hev := congr_arg (eval ![1, 0, 0]) h0; simp at hev
  have hle := deg_sub (deg_add (totalDegree_X_pow (0 : Fin 3) 2).le (totalDegree_X_pow 1 2).le)
    (by rw [totalDegree_C (a ^ 2)]; decide)
  exact ⟨fun h0 ↦ hne2 (by simp [h0]), le_antisymm hle (by
    by_contra! hlt; exact hne2 (homogeneousComponent_eq_zero 2 U hlt))⟩
private lemma totalDegree_torusAuxW_le (a : ℝ) :
    (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1) :
      MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 :=
  deg_add (deg_add ((totalDegree_neg _).le.trans (deg_C_mul (a ^ 2)
    (deg_add (totalDegree_X_pow 0 2).le (totalDegree_X_pow 1 2).le)))
    (totalDegree_X_pow 2 2).le) (by rw [totalDegree_C]; decide)
private lemma homogeneousComponent_one_mul_X_eq_zero_of_constantCoeff_eq_zero
    {P : MvPolynomial (Fin 3) ℝ} (hP : constantCoeff P = 0) (i : Fin 3) :
    homogeneousComponent 1 (P * X i) = 0 := by
  classical
  conv_lhs => rw [← sum_homogeneousComponent P, Finset.sum_mul, map_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rcases j with _ | j
  · rw [homogeneousComponent_zero, ← constantCoeff_eq, hP, map_zero, zero_mul, map_zero]
  · rw [homogeneousComponent_of_mem ((homogeneousComponent_isHomogeneous (j + 1) P).mul
      (isHomogeneous_X ℝ i)), ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]

/-- Multiplying `K'` by `z` (`X 2`) has total degree at most `2` iff `deg K' ≤ 1`. -/
theorem totalDegree_mul_X_two_le_two_iff (K' : MvPolynomial (Fin 3) ℝ) :
    (K' * X 2).totalDegree ≤ 2 ↔ K'.totalDegree ≤ 1 :=
  ⟨totalDegree_le_of_mul_X_le, fun hK' ↦ deg_mul_X 2 hK' (by omega)⟩

/-- Any `cubicTorusField a f K' β γ` with `deg f ≤ 2` and `deg K' ≤ 1` has degree at most `3`. -/
theorem vecFieldDegree_cubicTorusField_le (a : ℝ) {f K' : MvPolynomial (Fin 3) ℝ}
    (hf : f.totalDegree ≤ 2) (hK' : K'.totalDegree ≤ 1) (β γ : ℝ) :
    MvPolynomial.vecFieldDegree (cubicTorusField a f K' β γ) ≤ 3 := by
  rw [MvPolynomial.vecFieldDegree_le_iff]
  have hKX (j : Fin 3) := deg_mul_X j (deg_C_mul (1 / 4)
    ((totalDegree_mul_X_two_le_two_iff K').mpr hK')) le_rfl
  intro i; fin_cases i <;> dsimp
  · rw [cubicTorusField_zero]; exact deg_add (deg_add (hKX 0) (deg_mul_X 1 hf le_rfl))
      (deg_mul_X 2 (totalDegree_C β).le (by decide))
  · rw [cubicTorusField_one]; exact deg_add (deg_sub (hKX 1) (deg_mul_X 0 hf le_rfl))
      (deg_mul_X 2 (totalDegree_C γ).le (by decide))
  · rw [cubicTorusField_two]
    have h2lin : (2 * (C β * X 0 + C γ * X 1) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 := by
      rw [← map_ofNat C 2]; exact deg_C_mul 2 (deg_add (deg_mul_X 0 (totalDegree_C β).le le_rfl)
        (deg_mul_X 1 (totalDegree_C γ).le le_rfl))
    exact deg_sub (deg_mul (deg_C_mul _ hK') (totalDegree_torusAuxW_le a) le_rfl)
      (deg_mul h2lin (radShift_ne_zero_and_totalDegree a).2.le le_rfl)

/-- Cubic classification on `torusSet a` (`1 < a`): `χ` of degree `≤ 3` is on `torusSet a` iff
`χ = cubicTorusField a f K' β γ` with `deg f ≤ 2`, `deg (K' z) ≤ 2`, and cofactor `K' z`. -/
theorem isVecFieldOnTorus_cubic_iff {a : ℝ} (ha : 1 < a) {χ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (hχ : MvPolynomial.vecFieldDegree χ ≤ 3) :
    IsVecFieldOnTorus a χ ↔ ∃ (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ),
      f.totalDegree ≤ 2 ∧ (K' * X 2).totalDegree ≤ 2 ∧ χ = cubicTorusField a f K' β γ ∧
        MvPolynomial.HasCofactor χ (torusPoly a) (K' * X 2) := by
  refine ⟨fun htorus ↦ ?_, fun ⟨_, K', _, _, _, _, _, hcof⟩ ↦ isVecFieldOnTorus_iff.mpr ⟨_, hcof⟩⟩
  obtain ⟨K, hcof⟩ := isVecFieldOnTorus_iff.mp htorus
  have hK_deg : K.totalDegree ≤ 2 := degree_cofactor_torusPoly_le hχ hcof
  have hχi := MvPolynomial.vecFieldDegree_le_iff.mp hχ
  set U : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)
  obtain ⟨hU_ne, hU_deg⟩ := radShift_ne_zero_and_totalDegree a
  have hcof_eq : 4 * U * (χ 0 * X 0 + χ 1 * X 1) + 2 * χ 2 * X 2 = K * (U ^ 2 + X 2 ^ 2 - 1) := by
    have h := MvPolynomial.hasCofactor_iff.mp hcof; rwa [mkDerivation_torusPoly, torusPoly_def] at h
  have hev0 := congr_arg (evZ 0) hcof_eq; have hU_ev0 : evZ 0 U = U := by
    simp [U, map_sub, map_add, evZ_X_pow]
  simp only [map_add, map_mul, map_sub, map_ofNat, map_one, hU_ev0, evZ_X_zero, evZ_X_one,
    evZ_X_two, map_pow, map_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero] at hev0
  set QK : MvPolynomial (Fin 3) ℝ := evZ 0 K * U - 4 * (evZ 0 (χ 0) * X 0 + evZ 0 (χ 1) * X 1)
  have hK0_fac : evZ 0 K = U * QK := by simp only [QK]; linear_combination hev0
  have hQK_deg : QK.totalDegree = 0 := by
    by_cases hQK : QK = 0
    · simp [hQK]
    · have hle := (totalDegree_evZ_le 0 K).trans hK_deg
      rw [hK0_fac, totalDegree_mul_of_isDomain hU_ne hQK, hU_deg] at hle; omega
  set cK : ℝ := QK.coeff 0; have hQK_eq : QK = C cK := totalDegree_eq_zero_iff_eq_C.mp hQK_deg
  have hcancel : 4 * (evZ 0 (χ 0) * X 0 + evZ 0 (χ 1) * X 1) = C cK * (U ^ 2 - 1) :=
    mul_left_cancel₀ hU_ne (by
      linear_combination hev0 + (U ^ 2 - 1) * (hK0_fac.trans (by rw [hQK_eq, mul_comm])))
  have hcK_zero : cK = 0 := by
    have hev := congr_arg (eval 0) hcancel
    simp only [U, map_mul, map_add, map_sub, map_pow, map_ofNat, map_one, eval_X, eval_C,
      Pi.zero_apply, mul_zero, add_zero, zero_pow (by decide : 2 ≠ 0), zero_sub, neg_sq] at hev
    have ha2 : 1 < a ^ 2 := by nlinarith
    exact (mul_eq_zero.mp (by linear_combination -hev : cK * ((a ^ 2) ^ 2 - 1) = 0)).resolve_right
      (by nlinarith)
  have hK0_zero : evZ 0 K = 0 := by rw [hK0_fac, hQK_eq, hcK_zero, map_zero, mul_zero]
  have hsyz0 : evZ 0 (χ 0) * X 0 + evZ 0 (χ 1) * X 1 = 0 := by
    rw [hcK_zero, map_zero, zero_mul] at hcancel
    have h4 : (4 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
      rw [← map_ofNat C 4]; exact C_ne_zero_of_ne (by norm_num)
    exact mul_left_cancel₀ h4 (by rw [hcancel, mul_zero])
  obtain ⟨K', hK'_deg, hK_eq⟩ := exists_eq_evZ_zero_add_mul_X_two_deg (d := 1) hK_deg
  rw [hK0_zero, zero_add] at hK_eq
  obtain ⟨f₀, hf₀_deg, hP0, hQ0⟩ :=
    exists_totalDegree_le_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero (d := 2)
      ((totalDegree_evZ_le 0 _).trans (hχi 0)) ((totalDegree_evZ_le 0 _).trans (hχi 1)) hsyz0
  obtain ⟨P₁, hP₁_deg, hχ0_eq⟩ := exists_eq_evZ_zero_add_mul_X_two_deg (d := 2) (hχi 0)
  obtain ⟨Q₁, hQ₁_deg, hχ1_eq⟩ := exists_eq_evZ_zero_add_mul_X_two_deg (d := 2) (hχi 1)
  rw [hP0] at hχ0_eq; rw [hQ0] at hχ1_eq
  have hcof_div : 4 * U * (P₁ * X 0 + Q₁ * X 1) + 2 * χ 2 = K' * (U ^ 2 + X 2 ^ 2 - 1) :=
    mul_right_cancel₀ (X_ne_zero (2 : Fin 3)) (by
      linear_combination hcof_eq - 4 * U * X 0 * hχ0_eq - 4 * U * X 1 * hχ1_eq +
        (U ^ 2 + X 2 ^ 2 - 1) * hK_eq)
  set W : MvPolynomial (Fin 3) ℝ := -(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)
  have hUW : U ^ 2 + X 2 ^ 2 - 1 = U * (X 0 ^ 2 + X 1 ^ 2) + W := by
    have ha4 : (C (a ^ 4 - 1) : MvPolynomial (Fin 3) ℝ) = C (a ^ 2) ^ 2 - 1 := by
      rw [← map_pow, ← C_1]; change C (a ^ 4 - 1) = C ((a ^ 2) ^ 2) - C (1 : ℝ)
      rw [← map_sub]; congr 1; ring
    simp only [U, W, ha4]; ring
  set P₁' : MvPolynomial (Fin 3) ℝ := P₁ - C (1 / 4 : ℝ) * K' * X 0
  set Q₁' : MvPolynomial (Fin 3) ℝ := Q₁ - C (1 / 4 : ℝ) * K' * X 1
  have h4inv : (4 : MvPolynomial (Fin 3) ℝ) * C (1 / 4 : ℝ) = 1 := by
    rw [← map_ofNat C 4, ← map_mul]; norm_num
  have h2inv : (2 : MvPolynomial (Fin 3) ℝ) * C (1 / 2 : ℝ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hc2_ne : (C (2 : ℝ) : MvPolynomial (Fin 3) ℝ) ≠ 0 := C_ne_zero_of_ne (by norm_num)
  have h2_ne : (2 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by rw [← map_ofNat C 2]; exact hc2_ne
  have hR_eq : 2 * U * (P₁' * X 0 + Q₁' * X 1) + χ 2 = C (1 / 2 : ℝ) * K' * W :=
    mul_left_cancel₀ h2_ne (by
      simp only [P₁', Q₁']
      linear_combination hcof_div + K' * hUW - U * K' * (X 0 ^ 2 + X 1 ^ 2) * h4inv -
        K' * W * h2inv)
  have hP₁'_deg := deg_sub hP₁_deg (deg_mul_X 0 (deg_C_mul (1 / 4) hK'_deg) le_rfl)
  have hQ₁'_deg := deg_sub hQ₁_deg (deg_mul_X 1 (deg_C_mul (1 / 4) hK'_deg) le_rfl)
  have hS_deg : (P₁' * X 0 + Q₁' * X 1).totalDegree ≤ 1 := by
    by_cases hS : P₁' * X 0 + Q₁' * X 1 = 0
    · simp [hS]
    · have hprod_deg : (2 * U * (P₁' * X 0 + Q₁' * X 1)).totalDegree ≤ 3 := by
        rw [show 2 * U * (P₁' * X 0 + Q₁' * X 1) = C (1 / 2 : ℝ) * K' * W - χ 2 by
          linear_combination hR_eq]
        exact deg_sub (deg_mul (deg_C_mul _ hK'_deg) (totalDegree_torusAuxW_le a) le_rfl) (hχi 2)
      rw [totalDegree_mul_of_isDomain (mul_ne_zero h2_ne hU_ne) hS, ← map_ofNat C 2,
        totalDegree_mul_of_isDomain hc2_ne hU_ne, totalDegree_C, zero_add, hU_deg] at hprod_deg
      omega
  set β : ℝ := constantCoeff P₁'; set γ : ℝ := constantCoeff Q₁'
  set P_hi : MvPolynomial (Fin 3) ℝ := P₁' - C β; set Q_hi : MvPolynomial (Fin 3) ℝ := Q₁' - C γ
  have hhi_syz : P_hi * X 0 + Q_hi * X 1 = 0 := by
    classical
    set E : MvPolynomial (Fin 3) ℝ := P_hi * X 0 + Q_hi * X 1
    have hE_deg : E.totalDegree ≤ 1 := by
      rw [show E = (P₁' * X 0 + Q₁' * X 1) - (C β * X 0 + C γ * X 1) by
        simp only [E, P_hi, Q_hi]; ring]
      exact deg_sub hS_deg (deg_add (deg_mul_X 0 (totalDegree_C β).le le_rfl)
        (deg_mul_X 1 (totalDegree_C γ).le le_rfl))
    rw [← sum_homogeneousComponent E]; refine Finset.sum_eq_zero fun k hk ↦ ?_
    rw [Finset.mem_range] at hk; rcases k with _ | _ | k
    · rw [homogeneousComponent_zero, ← constantCoeff_eq, show constantCoeff E = 0 by simp [E],
        map_zero]
    · simp only [E, map_add]
      rw [homogeneousComponent_one_mul_X_eq_zero_of_constantCoeff_eq_zero (by simp [P_hi, β]) 0,
        homogeneousComponent_one_mul_X_eq_zero_of_constantCoeff_eq_zero (by simp [Q_hi, γ]) 1,
        add_zero]
    · exact homogeneousComponent_eq_zero _ E (by omega)
  obtain ⟨g, hg_deg, hP_hi_eq, hQ_hi_eq⟩ :=
    MvPolynomial.exists_totalDegree_le_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero (d := 1)
      (deg_sub hP₁'_deg (by rw [totalDegree_C]; decide))
      (deg_sub hQ₁'_deg (by rw [totalDegree_C]; decide)) hhi_syz
  set f : MvPolynomial (Fin 3) ℝ := f₀ + g * X 2
  refine ⟨f, K', β, γ, deg_add hf₀_deg (deg_mul_X 2 hg_deg le_rfl),
    (totalDegree_mul_X_two_le_two_iff K').mpr hK'_deg, ?_, hK_eq ▸ hcof⟩
  funext i; fin_cases i <;> dsimp
  · rw [cubicTorusField_zero, hχ0_eq,
      show P₁ = C (1 / 4 : ℝ) * K' * X 0 + g * X 1 + C β by linear_combination hP_hi_eq]
    simp only [f]; ring
  · rw [cubicTorusField_one, hχ1_eq,
      show Q₁ = C (1 / 4 : ℝ) * K' * X 1 - g * X 0 + C γ by linear_combination hQ_hi_eq]
    simp only [f]; ring
  · rw [cubicTorusField_two]
    have hP₁'_f : P₁' = g * X 1 + C β := by linear_combination hP_hi_eq
    have hQ₁'_f : Q₁' = -g * X 0 + C γ := by linear_combination hQ_hi_eq
    linear_combination hR_eq - 2 * U * X 0 * hP₁'_f - 2 * U * X 1 * hQ₁'_f

/-- Exact-degree cubic classification on `torusSet a` (`1 < a`) for `vecFieldDegree χ = 3`. -/
theorem isVecFieldOnTorus_cubic_of_vecFieldDegree_eq_three {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ = 3) :
    IsVecFieldOnTorus a χ ↔ ∃ (f K' : MvPolynomial (Fin 3) ℝ) (β γ : ℝ),
      f.totalDegree ≤ 2 ∧ (K' * X 2).totalDegree ≤ 2 ∧ χ = cubicTorusField a f K' β γ ∧
        MvPolynomial.HasCofactor χ (torusPoly a) (K' * X 2) :=
  isVecFieldOnTorus_cubic_iff ha hχ.le

/-- For `1 < a` and `deg K' ≤ 1`, `cubicTorusField a f K' β γ 2 = 0` iff `K' = 0 ∧ β = 0 ∧ γ = 0`.
-/
theorem cubicTorusField_two_eq_zero_iff {a : ℝ} (ha : 1 < a) {f K' : MvPolynomial (Fin 3) ℝ}
    (hK' : K'.totalDegree ≤ 1) {β γ : ℝ} :
    cubicTorusField a f K' β γ 2 = 0 ↔ K' = 0 ∧ β = 0 ∧ γ = 0 := by
  refine ⟨fun h2 ↦ ?_, fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; simp [cubicTorusField_two]⟩
  rw [cubicTorusField_two] at h2
  set W : MvPolynomial (Fin 3) ℝ := -(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)
  set U : MvPolynomial (Fin 3) ℝ := X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)
  have hbal : C (1 / 2 : ℝ) * K' * W = 2 * (C β * X 0 + C γ * X 1) * U := sub_eq_zero.mp h2
  obtain ⟨G, hG_deg, hK'_split⟩ := exists_eq_evZ_zero_add_mul_X_two_deg (d := 0) hK'
  set cz : ℝ := G.coeff 0
  have hG_eq : G = C cz := totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hG_deg)
  rw [hG_eq] at hK'_split
  have hcz : cz = 0 := by
    have hp1 := congr_arg (eval ![0, 0, 1]) hbal; have hm1 := congr_arg (eval ![0, 0, -1]) hbal
    rw [hK'_split] at hp1 hm1
    simp only [W, U, map_mul, map_add, map_sub, map_neg, map_pow, map_ofNat, eval_C, eval_X,
      eval_zAxis_evZ_zero, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero, zero_mul] at hp1 hm1
    have ha2 : 1 < a ^ 2 := by nlinarith
    have ha4 : 0 < a ^ 4 := by nlinarith [show a ^ 4 = a ^ 2 * a ^ 2 by ring]
    nlinarith
  have hK'_ev0 : K' = evZ 0 K' := by
    conv_lhs => rw [hK'_split]
    rw [hcz, map_zero, zero_mul, add_zero]
  have hRHS_ev (t : ℝ) : evZ t (2 * (C β * X 0 + C γ * X 1) * U) =
      2 * (C β * X 0 + C γ * X 1) * U := by
    simp only [U, map_mul, map_add, map_sub, map_ofNat, evZ_C, evZ_X_pow, evZ_X_zero, evZ_X_one]
  have hK'_ev (t : ℝ) : evZ t K' = evZ 0 K' := by conv_lhs => rw [hK'_ev0]; exact evZ_evZ_zero t K'
  have hdiff : evZ 1 (C (1 / 2 : ℝ) * K' * W) - evZ 0 (C (1 / 2 : ℝ) * K' * W) = 0 := by
    rw [hbal, hRHS_ev 1, hRHS_ev 0, sub_self]
  simp only [map_mul, evZ_C, hK'_ev] at hdiff
  have hW_diff : evZ 1 W - evZ 0 W = 1 := by
    simp only [W, map_add, map_neg, map_mul, evZ_C, evZ_X_pow, evZ_X_zero, evZ_X_one, evZ_X_two]
    rw [← map_pow, ← map_pow]; norm_num
  have hK0_zero : C (1 / 2 : ℝ) * evZ 0 K' = 0 := by
    have h : C (1 / 2 : ℝ) * evZ 0 K' * (evZ 1 W - evZ 0 W) = 0 := by linear_combination hdiff
    rwa [hW_diff, mul_one] at h
  have hK'_zero : K' = 0 :=
    hK'_ev0.trans ((mul_eq_zero.mp hK0_zero).resolve_left (C_ne_zero_of_ne (by norm_num)))
  rw [hK'_zero, mul_zero, zero_mul] at hbal
  have h2_ne : (2 : MvPolynomial (Fin 3) ℝ) ≠ 0 := by
    rw [← map_ofNat C 2]; exact C_ne_zero_of_ne (by norm_num)
  have hlin_zero : (C β * X 0 + C γ * X 1 : MvPolynomial (Fin 3) ℝ) = 0 :=
    (mul_eq_zero.mp (by linear_combination -hbal :
      2 * U * (C β * X 0 + C γ * X 1) = 0)).resolve_left
      (mul_ne_zero h2_ne (radShift_ne_zero_and_totalDegree a).1)
  exact ⟨hK'_zero, by simpa using congr_arg (eval ![1, 0, 0]) hlin_zero,
    by simpa using congr_arg (eval ![0, 1, 0]) hlin_zero⟩

/-- Every `cubicKolmogorovTorusField a c₁ c₂` has cofactor `c₂ z²` on `torusPoly a`. -/
theorem hasCofactor_cubicKolmogorovTorusField (a c₁ c₂ : ℝ) :
    MvPolynomial.HasCofactor (cubicKolmogorovTorusField a c₁ c₂) (torusPoly a)
      (C c₂ * X 2 ^ 2) := by
  rw [cubicKolmogorovTorusField_eq_cubicTorusField,
    show C c₂ * (X 2 : MvPolynomial (Fin 3) ℝ) ^ 2 = (C c₂ * X 2) * X 2 by ring]
  exact hasCofactor_cubicTorusField a (C c₁ * X 0 * X 1) (C c₂ * X 2) 0 0

/-- Cubic Kolmogorov classification on `torusSet a` (`1 < a`): `χ` of degree `≤ 3` is on
`torusSet a` iff `χ = cubicKolmogorovTorusField a c₁ c₂` with cofactor `c₂ z²`. -/
theorem isVecFieldOnTorus_cubic_kolmogorov_iff {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ ≤ 3)
    (hkolm : MvPolynomial.IsKolmogorovField χ) :
    IsVecFieldOnTorus a χ ↔ ∃ c₁ c₂ : ℝ, χ = cubicKolmogorovTorusField a c₁ c₂ ∧
      MvPolynomial.HasCofactor χ (torusPoly a) (C c₂ * X 2 ^ 2) := by
  refine ⟨fun htorus ↦ ?_, fun ⟨_, _, _, hcof⟩ ↦ isVecFieldOnTorus_iff.mpr ⟨_, hcof⟩⟩
  obtain ⟨f, K', β, γ, hf_deg, hK_deg, rfl, _⟩ := (isVecFieldOnTorus_cubic_iff ha hχ).mp htorus
  have hK'_deg : K'.totalDegree ≤ 1 := (totalDegree_mul_X_two_le_two_iff K').mp hK_deg
  have hk := MvPolynomial.isKolmogorovField_iff.mp hkolm
  obtain ⟨P₀, h0⟩ := hk 0; obtain ⟨P₁, h1⟩ := hk 1; obtain ⟨P₂, h2⟩ := hk 2
  rw [cubicTorusField_zero] at h0; rw [cubicTorusField_one] at h1; rw [cubicTorusField_two] at h2
  have hβ : β = 0 := by simpa using congr_arg (eval ![0, 0, 1]) h0
  have hγ : γ = 0 := by simpa using congr_arg (eval ![0, 0, 1]) h1
  subst hβ hγ; simp only [map_zero, zero_mul, add_zero, mul_zero, sub_zero] at h0 h1 h2
  obtain ⟨A, _, hfA⟩ := MvPolynomial.exists_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero
    (by linear_combination h0 : (C (1 / 4 : ℝ) * (K' * X 2) - P₀) * X 0 + f * X 1 = 0)
  obtain ⟨B, hnfB, _⟩ := MvPolynomial.exists_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero
    (by linear_combination h1 : (-f) * X 0 + (C (1 / 4 : ℝ) * (K' * X 2) - P₁) * X 1 = 0)
  obtain ⟨Q, hAQ, _⟩ := MvPolynomial.exists_eq_mul_X_of_mul_X_zero_add_mul_X_one_eq_zero
    (by linear_combination -hfA - hnfB : (-A) * X 0 + B * X 1 = 0)
  have hf_fac : f = Q * (X 0 * X 1) := by linear_combination hfA + X 0 * hAQ
  have hQ_deg : Q.totalDegree = 0 := by
    by_cases hQ : Q = 0
    · simp [hQ]
    · rw [hf_fac, totalDegree_mul_of_isDomain hQ (mul_ne_zero (X_ne_zero 0) (X_ne_zero 1)),
        totalDegree_mul_of_isDomain (X_ne_zero 0) (X_ne_zero 1), totalDegree_X, totalDegree_X]
        at hf_deg; omega
  set c₁ : ℝ := Q.coeff 0
  have hf_eq : f = C c₁ * X 0 * X 1 := by
    rw [hf_fac, totalDegree_eq_zero_iff_eq_C.mp hQ_deg, mul_assoc]
  have hev2 := congr_arg (evZ 0) h2
  simp only [map_mul, map_add, map_neg, evZ_C, evZ_X_pow, evZ_X_zero, evZ_X_one, evZ_X_two,
    map_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero] at hev2
  set W₀ : MvPolynomial (Fin 3) ℝ := -(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + C (a ^ 4 - 1)
  have hW0_ne : W₀ ≠ 0 := fun h0_W ↦ by
    have hev := congr_arg (eval 0) h0_W
    simp only [W₀, map_add, map_neg, map_mul, map_pow, map_zero, eval_C, eval_X, Pi.zero_apply,
      zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero, neg_zero, zero_add] at hev
    have ha2 : 1 < a ^ 2 := by nlinarith
    nlinarith [show a ^ 4 = a ^ 2 * a ^ 2 by ring]
  have hK'0 : evZ 0 K' = 0 :=
    (mul_eq_zero.mp (mul_right_cancel₀ hW0_ne (by rw [hev2, zero_mul]))).resolve_left
      (C_ne_zero_of_ne (by norm_num))
  obtain ⟨GK, hGK_deg, hK'_eq⟩ := exists_eq_evZ_zero_add_mul_X_two_deg (d := 0) hK'_deg
  set c₂ : ℝ := GK.coeff 0
  rw [hK'0, zero_add, totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hGK_deg)] at hK'_eq
  refine ⟨c₁, c₂, ?_, ?_⟩ <;> rw [hf_eq, hK'_eq, ← cubicKolmogorovTorusField_eq_cubicTorusField]
  exact hasCofactor_cubicKolmogorovTorusField a c₁ c₂

/-- Quadratic classification on `torusSet a` (`1 < a`): `χ` of degree `≤ 2` is on `torusSet a` iff
`χ = quadTorusField a α f` with `deg f ≤ 1` and cofactor `α z`. -/
theorem isVecFieldOnTorus_quadratic_iff {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ ≤ 2) :
    IsVecFieldOnTorus a χ ↔ ∃ (α : ℝ) (f : MvPolynomial (Fin 3) ℝ),
      f.totalDegree ≤ 1 ∧ χ = quadTorusField a α f ∧
        MvPolynomial.HasCofactor χ (torusPoly a) (C α * X 2) := by
  refine ⟨fun htorus ↦ ?_, fun ⟨_, _, _, _, hcof⟩ ↦ isVecFieldOnTorus_iff.mpr ⟨_, hcof⟩⟩
  obtain ⟨f, K', β, γ, _, _, hχ_eq, hcof⟩ :=
    (isVecFieldOnTorus_cubic_iff ha (hχ.trans (by decide))).mp htorus
  have hK_deg : (K' * X 2).totalDegree ≤ 1 := degree_cofactor_torusPoly_le hχ hcof
  set α : ℝ := K'.coeff 0; have hK'_eq : K' = C α :=
    totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp (totalDegree_le_of_mul_X_le (d := 0) hK_deg))
  have hχi := MvPolynomial.vecFieldDegree_le_iff.mp hχ
  have hf_deg : f.totalDegree ≤ 1 := by
    refine totalDegree_le_of_mul_X_le (i := 1) (d := 1) ?_
    rw [show f * X 1 = χ 0 - C (1 / 4 : ℝ) * (C α * X 2) * X 0 - C β * X 2 by
      rw [hχ_eq, cubicTorusField_zero, hK'_eq]; ring]
    exact deg_sub (deg_sub (hχi 0)
      (deg_mul_X 0 (deg_C_mul _ (deg_mul_X 2 (totalDegree_C α).le le_rfl)) le_rfl))
      (deg_mul_X 2 (totalDegree_C β).le (by decide))
  have hβγ : β = 0 ∧ γ = 0 := by
    by_contra! hne
    have hlin_ne : meridianPlanePoly β γ ≠ 0 := meridianPlanePoly_ne_zero (by tauto)
    have hlin_deg := (isHomogeneous_meridianPlanePoly β γ).totalDegree hlin_ne
    obtain ⟨hU_ne, hU_deg⟩ := radShift_ne_zero_and_totalDegree a
    have h2_ne : (C (2 : ℝ) : MvPolynomial (Fin 3) ℝ) ≠ 0 := C_ne_zero_of_ne (by norm_num)
    have hprod_deg :
        (2 * meridianPlanePoly β γ * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2))).totalDegree = 3 := by
      rw [← map_ofNat C 2, totalDegree_mul_of_isDomain (mul_ne_zero h2_ne hlin_ne) hU_ne,
        totalDegree_mul_of_isDomain h2_ne hlin_ne, totalDegree_C, zero_add, hlin_deg, hU_deg]
    have hprod_le :
        (2 * meridianPlanePoly β γ * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2))).totalDegree ≤ 2 := by
      rw [show 2 * meridianPlanePoly β γ * (X 0 ^ 2 + X 1 ^ 2 - C (a ^ 2)) =
        C (1 / 2 : ℝ) * (C α * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))) -
          χ 2 by rw [hχ_eq, cubicTorusField_two, hK'_eq, meridianPlanePoly_def]; ring]
      exact deg_sub (deg_C_mul _ (deg_C_mul _ (totalDegree_torusAuxW_le a))) (hχi 2)
    omega
  exact ⟨α, f, hf_deg, by rw [hχ_eq, hK'_eq, hβγ.1, hβγ.2, ← quadTorusField_eq_cubicTorusField],
    hK'_eq ▸ hcof⟩

/-- Normal-form projection for polynomial vector fields of degree at most `2` on `torusSet a`. -/
theorem isVecFieldOnTorus_quadratic {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ ≤ 2)
    (htorus : IsVecFieldOnTorus a χ) :
    ∃ (α : ℝ) (f : MvPolynomial (Fin 3) ℝ), f.totalDegree ≤ 1 ∧ χ = quadTorusField a α f :=
  let ⟨α, f, hf, h, _⟩ := (isVecFieldOnTorus_quadratic_iff ha hχ).mp htorus; ⟨α, f, hf, h⟩

/-- Degree-`1` vector fields on `torusSet a` (`1 < a`) equal `(c y, -c x, 0)` (`c ≠ 0`). -/
theorem isPseudoType_one_of_vecFieldDegree_eq_one {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ = 1)
    (htorus : IsVecFieldOnTorus a χ) :
    IsPseudoType 1 χ ∧ ∃ c : ℝ, c ≠ 0 ∧ χ = ![C c * X 1, -C c * X 0, 0] := by
  obtain ⟨α, f, _, hχ_eq, hcof⟩ :=
    (isVecFieldOnTorus_quadratic_iff ha (hχ.le.trans (by decide))).mp htorus
  have hK_deg : (C α * X 2 : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 0 :=
    degree_cofactor_torusPoly_le hχ.le hcof
  have hα : α = 0 := by
    by_contra hα; rw [totalDegree_mul_of_isDomain (C_ne_zero_of_ne hα) (X_ne_zero 2),
      totalDegree_C, totalDegree_X] at hK_deg; omega
  have hfX_eq : χ 0 = f * X 1 := by
    rw [hχ_eq, quadTorusField_zero, hα, zero_div, map_zero, zero_mul, zero_mul, zero_add]
  have hf_deg0 := Nat.le_zero.mp (totalDegree_le_of_mul_X_le (i := 1) (d := 0)
    (hfX_eq ▸ (MvPolynomial.vecFieldDegree_le_iff.mp hχ.le) 0))
  set c : ℝ := f.coeff 0; have hf_eq : f = C c := totalDegree_eq_zero_iff_eq_C.mp hf_deg0
  have hform : χ = ![C c * X 1, -C c * X 0, 0] := by
    funext i; fin_cases i <;>
      simp [hχ_eq, quadTorusField_zero, quadTorusField_one, quadTorusField_two, hα, hf_eq]
  have hχ_ne : χ ≠ 0 := fun h0 ↦ by rw [h0, MvPolynomial.vecFieldDegree_zero] at hχ; norm_num at hχ
  refine ⟨isPseudoType_iff.mpr ⟨le_rfl, ?_, ?_, by simp [hform], hχ_ne⟩,
    c, fun hc0 ↦ hχ_ne (by simp [hform, hc0]), hform⟩
  · rw [hform]; exact (isHomogeneous_X ℝ (1 : Fin 3)).C_mul c
  · rw [hform]; simpa [map_neg] using (isHomogeneous_X ℝ (0 : Fin 3)).C_mul (-c)

/-- `torusPoly a / (x² + y²)²` is a rational first integral of `cubicTorusField a f K' 0 0`. -/
theorem isRationalFirstIntegral_cubicTorusField_zero_zero (a : ℝ) (f K' : MvPolynomial (Fin 3) ℝ) :
    MvPolynomial.IsRationalFirstIntegral (cubicTorusField a f K' 0 0) (torusPoly a)
      ((X 0 ^ 2 + X 1 ^ 2) ^ 2) := by
  set D : MvPolynomial (Fin 3) ℝ := (X 0 ^ 2 + X 1 ^ 2) ^ 2
  have hD_ne : D ≠ 0 := fun h0 ↦ by have hev := congr_arg (eval ![1, 0, 0]) h0; simp [D] at hev
  rw [MvPolynomial.isRationalFirstIntegral_iff hD_ne]; refine ⟨?_, fun ⟨c, hc⟩ ↦ ?_⟩
  · have hN := MvPolynomial.hasCofactor_iff.mp (hasCofactor_cubicTorusField a f K' 0 0)
    have hD_cof : MvPolynomial.mkDerivation ℝ (cubicTorusField a f K' 0 0) D = (K' * X 2) * D := by
      simp only [D, pow_two, map_add, Derivation.leibniz, smul_eq_mul, mkDerivation_X,
        cubicTorusField_zero, cubicTorusField_one, map_zero, zero_mul, add_zero]
      have h4 : (4 : MvPolynomial (Fin 3) ℝ) * C (1 / 4 : ℝ) = 1 := by
        rw [← map_ofNat C 4, ← map_mul]; norm_num
      linear_combination (K' * X 2) * (X 0 * X 0 + X 1 * X 1) * (X 0 * X 0 + X 1 * X 1) * h4
    rw [hN, hD_cof]; ring
  · have hev := congr_arg (eval ![0, 0, 2]) hc; rw [torusPoly_def] at hev
    simp only [D, map_sub, map_add, map_pow, map_mul, map_one, eval_X, eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons] at hev
    nlinarith [sq_nonneg (a ^ 2)]

/-- Every cubic Kolmogorov vector field on `torusSet a` (`1 < a`) has `torusPoly a / (x² + y²)²` as
a rational first integral. -/
theorem isRationalFirstIntegral_cubic_kolmogorov {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ ≤ 3)
    (hkolm : MvPolynomial.IsKolmogorovField χ) (htorus : IsVecFieldOnTorus a χ) :
    MvPolynomial.IsRationalFirstIntegral χ (torusPoly a) ((X 0 ^ 2 + X 1 ^ 2) ^ 2) := by
  obtain ⟨c₁, c₂, rfl, _⟩ := (isVecFieldOnTorus_cubic_kolmogorov_iff ha hχ hkolm).mp htorus
  rw [cubicKolmogorovTorusField_eq_cubicTorusField]
  exact isRationalFirstIntegral_cubicTorusField_zero_zero a (C c₁ * X 0 * X 1) (C c₂ * X 2)

/-- Every cubic Kolmogorov field on `torusSet a` (`1 < a`) admits a rational first integral. -/
theorem exists_isRationalFirstIntegral_cubic_kolmogorov {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ ≤ 3)
    (hkolm : MvPolynomial.IsKolmogorovField χ) (htorus : IsVecFieldOnTorus a χ) :
    ∃ N D : MvPolynomial (Fin 3) ℝ, MvPolynomial.IsRationalFirstIntegral χ N D :=
  ⟨torusPoly a, _, isRationalFirstIntegral_cubic_kolmogorov ha hχ hkolm htorus⟩

/-- Every quadratic vector field on `torusSet a` (`1 < a`) has `torusPoly a / (x² + y²)²` as a
rational first integral. -/
theorem isRationalFirstIntegral_quadratic {a : ℝ} (ha : 1 < a)
    {χ : Fin 3 → MvPolynomial (Fin 3) ℝ} (hχ : MvPolynomial.vecFieldDegree χ ≤ 2)
    (htorus : IsVecFieldOnTorus a χ) :
    MvPolynomial.IsRationalFirstIntegral χ (torusPoly a) ((X 0 ^ 2 + X 1 ^ 2) ^ 2) := by
  obtain ⟨α, f, _, rfl, _⟩ := (isVecFieldOnTorus_quadratic_iff ha hχ).mp htorus
  rw [quadTorusField_eq_cubicTorusField]
  exact isRationalFirstIntegral_cubicTorusField_zero_zero a f (C α)

/-- Any algebraic hypersurface invariant under `χ₁` and `χ₂` is invariant under `[χ₁, χ₂]`. -/
theorem isInvariantHypersurface_polyLieBracket {n : ℕ}
    {χ₁ χ₂ : Fin n → MvPolynomial (Fin n) ℝ} {f : MvPolynomial (Fin n) ℝ}
    (h₁ : MvPolynomial.IsInvariantAlgHypersurface χ₁ f)
    (h₂ : MvPolynomial.IsInvariantAlgHypersurface χ₂ f) :
    MvPolynomial.IsInvariantAlgHypersurface (MvPolynomial.polyLieBracket χ₁ χ₂) f :=
  h₁.polyLieBracket h₂

/-- The polynomial Lie bracket of any two vector fields on `torusSet a` is again on `torusSet a`. -/
theorem isVecFieldOnTorus_polyLieBracket {a : ℝ} {χ₁ χ₂ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (h₁ : IsVecFieldOnTorus a χ₁) (h₂ : IsVecFieldOnTorus a χ₂) :
    IsVecFieldOnTorus a (MvPolynomial.polyLieBracket χ₁ χ₂) :=
  let ⟨_, hK₁⟩ := isVecFieldOnTorus_iff.mp h₁; let ⟨_, hK₂⟩ := isVecFieldOnTorus_iff.mp h₂
  isVecFieldOnTorus_iff.mpr ⟨_, hK₁.polyLieBracket hK₂⟩

/-- Any common analytic first integral of `χ₁` and `χ₂` on open `U` is one of `[χ₁, χ₂]` on `U`. -/
theorem isAnalyticFirstIntegralOn_polyLieBracket {n : ℕ} {χ₁ χ₂ : Fin n → MvPolynomial (Fin n) ℝ}
    {U : Set (EuclideanSpace ℝ (Fin n))} {H : EuclideanSpace ℝ (Fin n) → ℝ} (hU : IsOpen U)
    (h₁ : Dynamics.IsAnalyticFirstIntegralOn (MvPolynomial.realPolyVecField χ₁) U H)
    (h₂ : Dynamics.IsAnalyticFirstIntegralOn (MvPolynomial.realPolyVecField χ₂) U H) :
    Dynamics.IsAnalyticFirstIntegralOn
      (MvPolynomial.realPolyVecField (MvPolynomial.polyLieBracket χ₁ χ₂)) U H :=
  MvPolynomial.isAnalyticFirstIntegralOn_realPolyVecField_polyLieBracket hU h₁ h₂

/-- For `1 < a` and `χ₁, χ₂` of degree `≤ 2` on `torusSet a`, `[χ₁, χ₂] = (A y, -A x, 0)` (`deg A ≤
2`) and `[χ₁, χ₂]` is completely integrable on `ℝ³`. -/
theorem polyLieBracket_quadratic_on_torus {a : ℝ} (ha : 1 < a)
    {χ₁ χ₂ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (h₁_deg : MvPolynomial.vecFieldDegree χ₁ ≤ 2) (h₂_deg : MvPolynomial.vecFieldDegree χ₂ ≤ 2)
    (h₁ : IsVecFieldOnTorus a χ₁) (h₂ : IsVecFieldOnTorus a χ₂) :
    (∃ A : MvPolynomial (Fin 3) ℝ, A.totalDegree ≤ 2 ∧
      MvPolynomial.polyLieBracket χ₁ χ₂ = ![A * X 1, -A * X 0, 0]) ∧
    Dynamics.IsCompletelyIntegrable
      (MvPolynomial.realPolyVecField (MvPolynomial.polyLieBracket χ₁ χ₂)) := by
  obtain ⟨α₀, f₀, _, h₁_eq, _⟩ := (isVecFieldOnTorus_quadratic_iff ha h₁_deg).mp h₁
  obtain ⟨α₁, f₁, _, h₂_eq, _⟩ := (isVecFieldOnTorus_quadratic_iff ha h₂_deg).mp h₂
  set Z : Fin 3 → MvPolynomial (Fin 3) ℝ := MvPolynomial.polyLieBracket χ₁ χ₂
  have hZ_deg : MvPolynomial.vecFieldDegree Z ≤ 3 :=
    MvPolynomial.vecFieldDegree_polyLieBracket_le h₁_deg h₂_deg (by decide)
  have hZ2 : Z 2 = 0 := by
    set W : MvPolynomial (Fin 3) ℝ := -(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)
    have hderivW (α : ℝ) (f : MvPolynomial (Fin 3) ℝ) :
        MvPolynomial.mkDerivation ℝ (quadTorusField a α f) W =
          -2 * C (a ^ 2) * C (α / 4 : ℝ) * (X 0 ^ 2 + X 1 ^ 2) * X 2 +
            2 * C (α / 2 : ℝ) * X 2 * W := by
      simp only [W, map_add, map_neg, pow_two, Derivation.leibniz, smul_eq_mul, ← algebraMap_eq,
        Derivation.map_algebraMap, mkDerivation_X, quadTorusField_zero, quadTorusField_one,
        quadTorusField_two]; ring
    change MvPolynomial.polyLieBracket χ₁ χ₂ 2 = 0
    rw [MvPolynomial.polyLieBracket_apply, h₁_eq, h₂_eq, quadTorusField_two, quadTorusField_two]
    change MvPolynomial.mkDerivation ℝ (quadTorusField a α₀ f₀) (C (α₁ / 2) * W) -
      MvPolynomial.mkDerivation ℝ (quadTorusField a α₁ f₁) (C (α₀ / 2) * W) = 0
    rw [show C (α₁ / 2) * W = (α₁ / 2) • W from C_mul',
      show C (α₀ / 2) * W = (α₀ / 2) • W from C_mul', Derivation.map_smul, Derivation.map_smul,
      hderivW, hderivW]; simp only [Algebra.smul_def, algebraMap_eq]
    have hc1 : C (α₁ / 2) * C (α₀ / 4) = (C (α₀ / 2) * C (α₁ / 4) : MvPolynomial (Fin 3) ℝ) := by
      rw [← map_mul, ← map_mul]; congr 1; ring
    linear_combination -2 * C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2) * X 2 * hc1 +
      2 * X 2 * W * (mul_comm (C (α₁ / 2) : MvPolynomial (Fin 3) ℝ) (C (α₀ / 2)))
  obtain ⟨A, K', β, γ, hA_deg, hK_deg, hZ_eq, _⟩ :=
    (isVecFieldOnTorus_cubic_iff ha hZ_deg).mp (isVecFieldOnTorus_polyLieBracket h₁ h₂)
  obtain ⟨hK'0, hβ0, hγ0⟩ :=
    (cubicTorusField_two_eq_zero_iff ha ((totalDegree_mul_X_two_le_two_iff K').mp hK_deg)).mp
      (hZ_eq ▸ hZ2)
  have hZ_rot : Z = ![A * X 1, -A * X 0, 0] := by
    rw [hZ_eq, hK'0, hβ0, hγ0]
    funext i; fin_cases i <;> simp [cubicTorusField_zero, cubicTorusField_one, cubicTorusField_two]
  exact ⟨⟨A, hA_deg, hZ_rot⟩, hZ_rot ▸ MvPolynomial.isCompletelyIntegrable_axialRotationalField A⟩

/-- The Lie bracket of any two degree-`1` vector fields on `torusSet a` (`1 < a`) vanishes. -/
theorem polyLieBracket_vecFieldDegree_eq_one_eq_zero {a : ℝ} (ha : 1 < a)
    {χ₁ χ₂ : Fin 3 → MvPolynomial (Fin 3) ℝ}
    (h₁_deg : MvPolynomial.vecFieldDegree χ₁ = 1) (h₂_deg : MvPolynomial.vecFieldDegree χ₂ = 1)
    (h₁ : IsVecFieldOnTorus a χ₁) (h₂ : IsVecFieldOnTorus a χ₂) :
    MvPolynomial.polyLieBracket χ₁ χ₂ = 0 := by
  obtain ⟨_, c₁, _, rfl⟩ := isPseudoType_one_of_vecFieldDegree_eq_one ha h₁_deg h₁
  obtain ⟨_, c₂, _, rfl⟩ := isPseudoType_one_of_vecFieldDegree_eq_one ha h₂_deg h₂
  funext i; fin_cases i <;> dsimp <;>
    simp only [MvPolynomial.polyLieBracket_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, map_neg, Derivation.leibniz,
      smul_eq_mul, ← algebraMap_eq, Derivation.map_algebraMap, mkDerivation_X, map_zero] <;> ring

/-- First cubic torus vector field `(x² z, x y z, 2 x (-a²(x² + y²) + z² + a⁴ - 1))`. -/
noncomputable def exampleCubicFieldX (a : ℝ) : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![X 0 ^ 2 * X 2, X 0 * X 1 * X 2,
    2 * X 0 * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))]
/-- Definitional expansion of `exampleCubicFieldX`. -/
theorem exampleCubicFieldX_def (a : ℝ) : exampleCubicFieldX a = ![X 0 ^ 2 * X 2, X 0 * X 1 * X 2,
    2 * X 0 * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1))] := by rfl
/-- First coordinate of `exampleCubicFieldX a`. -/
@[simp, grind =] theorem exampleCubicFieldX_zero (a : ℝ) :
    exampleCubicFieldX a 0 = X 0 ^ 2 * X 2 := by rfl
/-- Second coordinate of `exampleCubicFieldX a`. -/
@[simp, grind =] theorem exampleCubicFieldX_one (a : ℝ) :
    exampleCubicFieldX a 1 = X 0 * X 1 * X 2 := by rfl
/-- Third coordinate of `exampleCubicFieldX a`. -/
@[simp, grind =] theorem exampleCubicFieldX_two (a : ℝ) : exampleCubicFieldX a 2 =
    2 * X 0 * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) := by rfl
/-- `exampleCubicFieldX a` equals `cubicTorusField a 0 (4 * X 0) 0 0`. -/
theorem exampleCubicFieldX_eq_cubicTorusField (a : ℝ) :
    exampleCubicFieldX a = cubicTorusField a 0 (4 * X 0) 0 0 := by
  have h4 : (C (1 / 4 : ℝ) * 4 : MvPolynomial (Fin 3) ℝ) = 1 := by
    rw [← map_ofNat C 4, ← map_mul]; norm_num
  have h2 : (C (1 / 2 : ℝ) * 4 : MvPolynomial (Fin 3) ℝ) = 2 := by
    rw [← map_ofNat C 4, ← map_ofNat C 2, ← map_mul]; norm_num
  funext i; fin_cases i <;> dsimp
  · simp only [exampleCubicFieldX_zero, cubicTorusField_zero, zero_mul, map_zero, add_zero]
    linear_combination -X 0 ^ 2 * X 2 * h4
  · simp only [exampleCubicFieldX_one, cubicTorusField_one, zero_mul, map_zero, sub_zero, add_zero]
    linear_combination -X 0 * X 1 * X 2 * h4
  · simp only [exampleCubicFieldX_two, cubicTorusField_two, map_zero, zero_mul, add_zero, mul_zero,
      sub_zero]
    linear_combination -X 0 * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) * h2

/-- Second cubic torus vector field `(y³, -x y², 0)` paired with `exampleCubicFieldX a`. -/
noncomputable def exampleCubicFieldY : Fin 3 → MvPolynomial (Fin 3) ℝ :=
  ![X 1 ^ 3, -X 0 * X 1 ^ 2, 0]
/-- Definitional expansion of `exampleCubicFieldY`. -/
theorem exampleCubicFieldY_def : exampleCubicFieldY = ![X 1 ^ 3, -X 0 * X 1 ^ 2, 0] := by rfl
/-- First coordinate of `exampleCubicFieldY`. -/
@[simp, grind =] theorem exampleCubicFieldY_zero : exampleCubicFieldY 0 = X 1 ^ 3 := by rfl
/-- Second coordinate of `exampleCubicFieldY`. -/
@[simp, grind =] theorem exampleCubicFieldY_one : exampleCubicFieldY 1 = -X 0 * X 1 ^ 2 := by rfl
/-- Third coordinate of `exampleCubicFieldY`. -/
@[simp, grind =] theorem exampleCubicFieldY_two : exampleCubicFieldY 2 = 0 := by rfl
/-- `exampleCubicFieldY` equals `cubicTorusField a (X 1 ^ 2) 0 0 0`. -/
theorem exampleCubicFieldY_eq_cubicTorusField (a : ℝ) :
    exampleCubicFieldY = cubicTorusField a (X 1 ^ 2) 0 0 0 := by
  funext i; fin_cases i <;> simp [exampleCubicFieldY_zero, exampleCubicFieldY_one,
    exampleCubicFieldY_two, cubicTorusField_zero, cubicTorusField_one, cubicTorusField_two] <;> ring

/-- `exampleCubicFieldX a` has vector-field degree `3` for every `a : ℝ`. -/
theorem vecFieldDegree_exampleCubicFieldX (a : ℝ) :
    MvPolynomial.vecFieldDegree (exampleCubicFieldX a) = 3 := by
  refine le_antisymm ?_ ?_
  · rw [exampleCubicFieldX_eq_cubicTorusField]; refine vecFieldDegree_cubicTorusField_le a
      (by simp) ?_ 0 0; rw [← map_ofNat C 4]; exact deg_mul_X 0 (totalDegree_C 4).le le_rfl
  · have hdeg0 : (exampleCubicFieldX a 0).totalDegree = 3 := by
      rw [exampleCubicFieldX_zero,
        totalDegree_mul_of_isDomain (pow_ne_zero 2 (X_ne_zero 0)) (X_ne_zero 2),
        totalDegree_X_pow, totalDegree_X]
    exact le_of_eq_of_le hdeg0.symm (MvPolynomial.totalDegree_le_vecFieldDegree _ 0)

/-- `exampleCubicFieldY` has vector-field degree `3`. -/
theorem vecFieldDegree_exampleCubicFieldY : MvPolynomial.vecFieldDegree exampleCubicFieldY = 3 := by
  refine le_antisymm ?_ ?_
  · rw [exampleCubicFieldY_eq_cubicTorusField 0]
    exact vecFieldDegree_cubicTorusField_le 0 (totalDegree_X_pow 1 2).le (by simp) 0 0
  · have hdeg0 : (exampleCubicFieldY 0).totalDegree = 3 := by
      rw [exampleCubicFieldY_zero, totalDegree_X_pow]
    exact le_of_eq_of_le hdeg0.symm (MvPolynomial.totalDegree_le_vecFieldDegree _ 0)

/-- `exampleCubicFieldX a` is tangent to `torusSet a` for every `a : ℝ`. -/
theorem isVecFieldOnTorus_exampleCubicFieldX (a : ℝ) :
    IsVecFieldOnTorus a (exampleCubicFieldX a) := by
  rw [exampleCubicFieldX_eq_cubicTorusField]
  exact isVecFieldOnTorus_cubicTorusField a 0 (4 * X 0) 0 0
/-- `exampleCubicFieldY` is tangent to `torusSet a` for every `a : ℝ`. -/
theorem isVecFieldOnTorus_exampleCubicFieldY (a : ℝ) : IsVecFieldOnTorus a exampleCubicFieldY := by
  rw [exampleCubicFieldY_eq_cubicTorusField a]
  exact isVecFieldOnTorus_cubicTorusField a (X 1 ^ 2) 0 0 0
/-- Vertical (`z`) component of `[exampleCubicFieldX a, exampleCubicFieldY]`. -/
theorem polyLieBracket_exampleCubicField_two (a : ℝ) :
    MvPolynomial.polyLieBracket (exampleCubicFieldX a) exampleCubicFieldY 2 =
      -2 * X 1 ^ 3 * (-(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)) := by
  set W : MvPolynomial (Fin 3) ℝ := -(C (a ^ 2) * (X 0 ^ 2 + X 1 ^ 2)) + X 2 ^ 2 + C (a ^ 4 - 1)
  have hW : MvPolynomial.mkDerivation ℝ exampleCubicFieldY W = 0 := by
    simp only [W, map_add, map_neg, pow_two, Derivation.leibniz, smul_eq_mul, ← algebraMap_eq,
      Derivation.map_algebraMap, mkDerivation_X, exampleCubicFieldY_zero, exampleCubicFieldY_one,
      exampleCubicFieldY_two]; ring
  have h2X : MvPolynomial.mkDerivation ℝ exampleCubicFieldY (2 * X 0) = 2 * X 1 ^ 3 := by
    rw [← map_ofNat C 2, C_mul', Derivation.map_smul, mkDerivation_X, exampleCubicFieldY_zero,
      Algebra.smul_def, algebraMap_eq, map_ofNat]
  rw [MvPolynomial.polyLieBracket_apply, exampleCubicFieldY_two, map_zero, zero_sub,
    exampleCubicFieldX_two]
  change -MvPolynomial.mkDerivation ℝ exampleCubicFieldY ((2 * X 0) * W) = -2 * X 1 ^ 3 * W
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hW, h2X]; ring
/-- The vertical (`z`) component of `[exampleCubicFieldX a, exampleCubicFieldY]` is nonzero. -/
theorem polyLieBracket_exampleCubicField_two_ne_zero (a : ℝ) :
    MvPolynomial.polyLieBracket (exampleCubicFieldX a) exampleCubicFieldY 2 ≠ 0 := by
  intro h0
  have hev := congr_arg (eval ![0, 1, 2]) (polyLieBracket_exampleCubicField_two a |>.symm.trans h0)
  simp only [map_mul, map_neg, map_add, map_pow, map_ofNat, map_zero, eval_X, eval_C,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons] at hev
  nlinarith [sq_nonneg (a ^ 2 - 1 / 2), show a ^ 4 = a ^ 2 * a ^ 2 by ring]

end Papers.arxiv_2401_07843
