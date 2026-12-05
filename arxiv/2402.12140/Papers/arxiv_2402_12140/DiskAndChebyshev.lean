module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Doehring, Gregor J. Gassner, Manuel
   Torrilhon, "Many-Stage Optimal Stabilized Runge-Kutta Methods for Hyperbolic Partial
   Differential Equations", arXiv:2402.12140 (v1), https://arxiv.org/abs/2402.12140, DOI:
   https://doi.org/10.1007/s10915-024-02478-5. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.Polynomial.Chebyshev
public import Papers.arxiv_2402_12140.StabilityPolynomial

import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema

/-!
# Disk-Optimal Stability Polynomials and Pseudo-Extrema

Formalization of Section 3.1 (`\label{sec:PEProvenOptimalStabPolys}`) of *Many-Stage Optimal
Stabilized Runge-Kutta Methods for Hyperbolic Partial Differential Equations* (`arXiv:2402.12140v1`,
`manuscript.tex`).

## Main declarations

- `Papers.«arxiv-2402.12140».NumericalAnalysis`:
  - `diskClosedBall`, `chebyPosRealPart`, `diskArcPoint`, `diskPseudoExtrema`,
    `eval_T_one_add_chebyPosRealPart_div`, `diskArcPoint_im_eq_sqrt`, `norm_diskArcPoint_add`,
    `card_diskPseudoExtrema`, `nodup_diskPseudoExtrema`, `map_star_diskPseudoExtrema`,
    `factorizedStabilityPoly_diskPseudoExtrema`, `realFactorizedStabilityPoly_diskPseudoExtrema`.
  - `diskStabilityPolyOne`, `natDegree_diskStabilityPolyOne`,
    `hasExpAccuracyOrder_diskStabilityPolyOne`, `stabilityRegionPoly_diskStabilityPolyOne`,
    `diskClosedBall_subset_stabilityRegionPoly_diskStabilityPolyOne`,
    `realFactorizedStabilityPoly_diskPseudoExtrema_one`,
    `isAdmissiblePseudoExtrema_diskPseudoExtrema_one`,
    `mem_roots_lowerDegreePoly_diskPseudoExtrema_one_mem_stabilityBoundaryPoly`,
    `erratum_remarkOne_even_diskStabilityPolyOne`.
  - `diskStabilityPolyTwo`, `natDegree_diskStabilityPolyTwo`,
    `hasExpAccuracyOrder_diskStabilityPolyTwo`,
    `diskClosedBall_subset_stabilityRegionPoly_diskStabilityPolyTwo`,
    `realFactorizedStabilityPoly_diskPseudoExtrema_two`,
    `isAdmissiblePseudoExtrema_diskPseudoExtrema_two`,
    `mem_roots_lowerDegreePoly_diskPseudoExtrema_two_mem_stabilityBoundaryPoly`,
    `diskPseudoExtrema_two_equal_angle_spacing`, `erratum_remarkTwo_even_diskStabilityPolyTwo`,
    `witness_diskStabilityPolyTwo_twelve`, `witness_diskStabilityPolyTwo_thirteen`.

## Source correspondence & errata

- Sec. 3.1 (`\label{sec:PEProvenOptimalStabPolys}`): `\label{eq:StabilityPolynomialDisk}`,
  `D_S`, `\label{eq:ChebyExtremrePointsReal}`, `\label{eq:ImagPartChebyExtremePoints}`,
  `\label{thm:thm1}` (`\label{thm:Proof1}`), Remark 1,
  `\label{eq:StabPolyCircleSecondOrderAccurate}`, Theorem 2, Remark 2, `\label{fig:CircleEven}`,
  `\label{fig:CircleOdd}`.
- Erratum 1 (Sec. 3.1, Remark 1, lines 414, 466): claims for even `S` that the real
  pseudo-extremum of `P^{Disk}_{S,1}` is `\widetilde{r}_0 = -S`; actually `-S` is the disk center
  (`P^{Disk}_{S,1}(-S) = 0`), while `j = 0` gives `0` and `j = S / 2` gives `-2 * S`
  (`erratum_remarkOne_even_diskStabilityPolyOne`).
- Erratum 2 (Sec. 3.1, Remark 2, line 499): claims for even `S` that the real pseudo-extremum of
  `P^{Disk}_{S,2}` is `\widetilde{r}_0 = -(S - 1)`; actually `-(S - 1)` is the disk center with
  `|P^{Disk}_{S,2}(-(S - 1))| = 1 / S ≠ 1`, while the unique real pseudo-extremum is `-2 * (S - 1)`
  (`erratum_remarkTwo_even_diskStabilityPolyTwo`).
-/

@[expose] public section

namespace Papers.arxiv_2402_12140

open Papers.arxiv_2402_12140.Polynomial

namespace NumericalAnalysis

section Helpers

private lemma coeff_one_eq_eval_derivative_zero {R : Type*} [CommRing R] (P : Polynomial R) :
    P.coeff 1 = (Polynomial.derivative P).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative]; simp

private lemma two_mul_coeff_two_eq_eval_derivative_two_zero {R : Type*} [CommRing R]
    (P : Polynomial R) :
    2 * P.coeff 2 = (Polynomial.derivative (Polynomial.derivative P)).eval 0 := by
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_derivative,
    Polynomial.coeff_derivative]
  simp only [zero_add, Nat.cast_one]; ring

private lemma eval_map_ofReal_apply (P : Polynomial ℝ) (x : ℝ) :
    (P.map Complex.ofRealHom).eval (x : ℂ) = ((P.eval x : ℝ) : ℂ) := by
  rw [Polynomial.eval_map]; exact Polynomial.eval₂_hom Complex.ofRealHom x

private lemma sub_one_pos {S : ℕ} (hS : 2 ≤ S) : (0 : ℝ) < (S : ℝ) - 1 := by
  have h2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
  linarith

private lemma deriv_one_add_C_mul_X_pow {R : Type*} [CommRing R] (a : R) (S : ℕ) :
    Polynomial.derivative ((1 + Polynomial.C a * Polynomial.X) ^ S) =
      Polynomial.C ((S : R) * a) * (1 + Polynomial.C a * Polynomial.X) ^ (S - 1) := by
  rw [Polynomial.derivative_pow, Polynomial.derivative_add, Polynomial.derivative_one, zero_add,
    Polynomial.derivative_C_mul_X, mul_right_comm, ← Polynomial.C_mul]

/-- For `a ≠ 0`, `1 + C a * X` has degree `1`. -/
lemma natDegree_one_add_C_mul_X {R : Type*} [Field R] {a : R} (ha : a ≠ 0) :
    (1 + Polynomial.C a * Polynomial.X).natDegree = 1 := by
  have h1 : (1 : Polynomial R).natDegree < (Polynomial.C a * Polynomial.X).natDegree := by
    rw [Polynomial.natDegree_one, Polynomial.natDegree_C_mul_X a ha]; exact Nat.zero_lt_one
  rw [Polynomial.natDegree_add_eq_right_of_natDegree_lt h1, Polynomial.natDegree_C_mul_X a ha]

private lemma natDegree_one_add_C_mul_X_pow {R : Type*} [Field R] {a : R} (ha : a ≠ 0) (S : ℕ) :
    ((1 + Polynomial.C a * Polynomial.X) ^ S).natDegree = S := by
  rw [Polynomial.natDegree_pow, natDegree_one_add_C_mul_X ha, mul_one]

private lemma two_mul_half_pi_div {S : ℕ} (hS : 1 ≤ S) (hEven : Even S) :
    2 * ((S / 2 : ℕ) : ℝ) * Real.pi / S = Real.pi := by
  obtain ⟨k, rfl⟩ := hEven; have hkR : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show (k + k) / 2 = k by omega]; push_cast; field_simp [hkR]; ring

/-- Index bound `1 ≤ j` and `2 * j < S` for `j ∈ Finset.Icc 1 ((S - 1) / 2)`. -/
lemma two_mul_lt_of_mem_Icc {S j : ℕ} (hj : j ∈ Finset.Icc 1 ((S - 1) / 2)) :
    1 ≤ j ∧ 2 * j < S := by
  have h := Finset.mem_Icc.mp hj; have hdiv := Nat.div_mul_le_self (S - 1) 2; omega

/-- Cardinality `S - 1` of paired multisets over `Finset.Icc 1 ((S - 1) / 2)` plus an optional
even-stage singleton. -/
lemma card_pairBind_add (f g : ℕ → ℂ) (c : ℂ) (S : ℕ) :
    ((Finset.Icc 1 ((S - 1) / 2)).val.bind (fun j ↦ ({f j, g j} : Multiset ℂ)) +
      if 1 ≤ S ∧ Even S then {c} else 0).card = S - 1 := by
  rw [Multiset.card_add, Multiset.card_bind]
  have hsum : ((Finset.Icc 1 ((S - 1) / 2)).val.map
      (Multiset.card ∘ fun j ↦ ({f j, g j} : Multiset ℂ))).sum = 2 * ((S - 1) / 2) := by
    simp only [Function.comp_apply, Multiset.insert_eq_cons, Multiset.card_cons,
      Multiset.card_singleton]
    rw [Multiset.map_const', Multiset.sum_replicate, Finset.card_val, Nat.card_Icc,
      Nat.add_sub_cancel, smul_eq_mul, mul_comm]
  rw [hsum]; split_ifs with h
  · obtain ⟨_, k, rfl⟩ := h; simp only [Multiset.card_singleton]; omega
  · rcases Nat.eq_zero_or_pos S with rfl | hS
    · simp
    · simp only [Multiset.card_zero, add_zero]
      obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp fun he ↦ h ⟨hS, he⟩; omega

private lemma filter_im_eq_zero_pairBind (f g : ℕ → ℂ) (S : ℕ)
    (hIm : ∀ j ∈ Finset.Icc 1 ((S - 1) / 2), (f j).im ≠ 0 ∧ (g j).im ≠ 0) :
    Multiset.filter (fun w : ℂ ↦ w.im = 0)
      ((Finset.Icc 1 ((S - 1) / 2)).val.bind (fun j ↦ ({f j, g j} : Multiset ℂ))) = 0 := by
  classical
  rw [Multiset.filter_bind, Multiset.eq_zero_iff_forall_notMem]; intro w hw
  obtain ⟨j, hj, hw'⟩ := Multiset.mem_bind.mp hw
  have ⟨hf, hg⟩ := hIm j (Finset.mem_val.mp hj)
  simp only [Multiset.mem_filter, Multiset.insert_eq_cons, Multiset.mem_cons,
    Multiset.mem_singleton] at hw'
  rcases hw' with ⟨rfl | rfl, him⟩ <;> exact absurd him (by assumption)

/-- Uniqueness of complex factorized stability polynomials: if `P : Polynomial ℂ` has degree
`m.card + 1`, `P.eval 0 = 0`, `P.coeff 1 = 1`, and `m ≤ P.roots` with nonzero elements, then
`factorizedStabilityPoly m = 1 + P`. -/
theorem factorizedStabilityPoly_eq_one_add_of_roots {P : Polynomial ℂ} {m : Multiset ℂ}
    (hP_ne : P ≠ 0) (hP_deg : P.natDegree = m.card + 1) (hP_eval0 : P.eval 0 = 0)
    (hP_coeff1 : P.coeff 1 = 1) (hm_nz : ∀ w ∈ m, w ≠ 0) (hm_le : m ≤ P.roots) :
    Polynomial.factorizedStabilityPoly m = 1 + P := by
  classical
  have h0_mem : (0 : ℂ) ∈ P.roots := (Polynomial.mem_roots hP_ne).mpr hP_eval0
  have h0_not_mem : (0 : ℂ) ∉ m := fun h ↦ hm_nz 0 h rfl
  have hle : 0 ::ₘ m ≤ P.roots := (Multiset.le_iff_count).mpr fun a ↦ by
    by_cases ha : a = 0
    · subst ha; rw [Multiset.count_cons_self, Multiset.count_eq_zero.mpr h0_not_mem, zero_add]
      exact Multiset.count_pos.mpr h0_mem
    · rw [Multiset.count_cons_of_ne ha]; exact Multiset.le_iff_count.mp hm_le a
  have hroots_eq : P.roots = 0 ::ₘ m := (Multiset.eq_of_le_of_card_le hle
    (by rw [Multiset.card_cons, ← hP_deg]; exact P.card_roots')).symm
  have hcard_roots : P.roots.card = P.natDegree := by rw [hroots_eq, Multiset.card_cons, hP_deg]
  let R : Polynomial ℂ := (m.map fun a ↦ Polynomial.X - Polynomial.C a).prod
  have hR_eval0 : R.eval 0 ≠ 0 := by
    dsimp [R]; rw [Polynomial.eval_multiset_prod]; refine Multiset.prod_ne_zero fun h ↦ ?_
    obtain ⟨w, hw, hweq⟩ := Multiset.mem_map.mp h
    obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hw
    rw [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hweq
    exact hm_nz a ha hweq.symm
  have hP_fact : P = Polynomial.C P.leadingCoeff * (Polynomial.X * R) := by
    have h := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C hcard_roots
    rw [hroots_eq, Multiset.map_cons, Multiset.prod_cons, map_zero, sub_zero] at h
    simpa [R, mul_assoc] using h.symm
  let c₀ : ℂ := (m.map fun w ↦ -w⁻¹).prod
  have hlow_fact : Polynomial.X * Polynomial.lowerDegreePoly m =
      Polynomial.C c₀ * (Polynomial.X * R) := by
    rw [Polynomial.lowerDegreePoly_eq_C_mul_prod_X_sub_C hm_nz]; dsimp [c₀, R]; ring
  have hXR1 : (Polynomial.X * R).coeff 1 = R.eval 0 := by
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_zero_eq_eval_zero]
  have hc_eq : P.leadingCoeff = c₀ := by
    have h1 : P.coeff 1 = P.leadingCoeff * R.eval 0 := by
      conv_lhs => rw [hP_fact, Polynomial.coeff_C_mul, hXR1]
    have h2 : (Polynomial.X * Polynomial.lowerDegreePoly m).coeff 1 = c₀ * R.eval 0 := by
      conv_lhs => rw [hlow_fact, Polynomial.coeff_C_mul, hXR1]
    have h3 : (Polynomial.X * Polynomial.lowerDegreePoly m).coeff 1 = 1 := by
      rw [Polynomial.coeff_X_mul, Polynomial.lowerDegreePoly_coeff_zero]
    rw [hP_coeff1] at h1; rw [h3] at h2; exact mul_right_cancel₀ hR_eval0 (h1.symm.trans h2)
  rw [Polynomial.factorizedStabilityPoly_def, hlow_fact, ← hc_eq, ← hP_fact]

private lemma mem_roots_lowerDegreePoly_boundary_of_eq {Q : Polynomial ℝ} {m : Multiset ℂ}
    (hm_nz : ∀ w ∈ m, w ≠ 0) (hm_conj : m.map star = m)
    (hQ : Polynomial.realFactorizedStabilityPoly m = Q) :
    (Polynomial.lowerDegreePoly m).roots = m ∧
      ∀ z ∈ (Polynomial.lowerDegreePoly m).roots,
        (Q.map Complex.ofRealHom).eval z = 1 ∧ z ∈ stabilityBoundaryPoly Q := by
  have hroots : (Polynomial.lowerDegreePoly m).roots = m := Polynomial.roots_lowerDegreePoly hm_nz
  refine ⟨hroots, fun z hz ↦ ?_⟩; rw [hroots] at hz
  have heval : (Q.map Complex.ofRealHom).eval z = 1 := by
    rw [← hQ, Polynomial.map_ofReal_realFactorizedStabilityPoly hm_conj]
    exact Polynomial.factorizedStabilityPoly_eval_eq_one_of_mem hz (hm_nz z hz)
  exact ⟨heval, by rw [mem_stabilityBoundaryPoly_iff, heval, norm_one]⟩

private lemma strictAntiOn_cos_two_mul_pi_div (S : ℕ) (hS : 1 ≤ S) :
    StrictAntiOn (fun j : ℕ ↦ Real.cos (2 * (j : ℝ) * Real.pi / S)) {j : ℕ | 2 * j ≤ S} := by
  intro a _ b hb hab
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hpi : 2 * (b : ℝ) * Real.pi / S ≤ Real.pi := by
    rw [div_le_iff₀ hS0]; have hb' : (2 * (b : ℝ)) ≤ S := by exact_mod_cast hb
    nlinarith [Real.pi_pos]
  have hlt : 2 * (a : ℝ) * Real.pi / S < 2 * (b : ℝ) * Real.pi / S := by
    have hab' : (a : ℝ) < b := by exact_mod_cast hab
    have hpi0 : 0 < Real.pi := Real.pi_pos; gcongr
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hpi hlt

end Helpers

section DiskAndChebyshevExtrema

/-- Closed disk `D_r := {z ∈ ℂ | ‖z + r‖ ≤ r}` centered at `(-r, 0)` of radius `r`. -/
def diskClosedBall (r : ℝ) : Set ℂ := {z : ℂ | ‖z + (r : ℂ)‖ ≤ r}
/-- Definitional equality for `diskClosedBall`. -/
lemma diskClosedBall_def (r : ℝ) : diskClosedBall r = {z : ℂ | ‖z + (r : ℂ)‖ ≤ r} := rfl
/-- Membership characterization for `diskClosedBall`. -/
@[simp, grind =] lemma mem_diskClosedBall_iff {r : ℝ} {z : ℂ} :
    z ∈ diskClosedBall r ↔ ‖z + (r : ℂ)‖ ≤ r := Iff.rfl

/-- `diskClosedBall r` equals `Metric.closedBall (-(r : ℂ)) r`. -/
theorem diskClosedBall_eq_closedBall (r : ℝ) :
    diskClosedBall r = Metric.closedBall (-(r : ℂ)) r := by
  ext z; simp [Metric.mem_closedBall, dist_eq_norm, sub_neg_eq_add]

/-- For `0 ≤ r`, the origin `0` belongs to `diskClosedBall r`. -/
theorem zero_mem_diskClosedBall {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ∈ diskClosedBall r := by
  simp [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]

/-- For `0 < r`, `‖1 + z / r‖ ≤ 1` characterizes `z ∈ diskClosedBall r`. -/
theorem norm_one_add_inv_mul_le_one_iff {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖1 + ((r⁻¹ : ℝ) : ℂ) * z‖ ≤ 1 ↔ z ∈ diskClosedBall r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heq : 1 + ((r⁻¹ : ℝ) : ℂ) * z = ((r⁻¹ : ℝ) : ℂ) * (z + (r : ℂ)) := by
    push_cast; field_simp [hrC]; ring
  rw [mem_diskClosedBall_iff, heq, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]

/-- For `0 < r`, `‖1 + z / r‖ = 1` characterizes `‖z + r‖ = r`. -/
theorem norm_one_add_inv_mul_eq_one_iff {r : ℝ} (hr : 0 < r) (z : ℂ) :
    ‖1 + ((r⁻¹ : ℝ) : ℂ) * z‖ = 1 ↔ ‖z + (r : ℂ)‖ = r := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have heq : 1 + ((r⁻¹ : ℝ) : ℂ) * z = ((r⁻¹ : ℝ) : ℂ) * (z + (r : ℂ)) := by
    push_cast; field_simp [hrC]; ring
  rw [heq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr),
    inv_mul_eq_one₀ hr.ne']
  exact eq_comm

/-- Shifted Chebyshev positive extreme real part `L * (cos (2 * j * π / S) - 1)`. -/
noncomputable def chebyPosRealPart (L : ℝ) (S j : ℕ) : ℝ :=
  L * (Real.cos (2 * (j : ℝ) * Real.pi / S) - 1)
/-- Definitional equality for `chebyPosRealPart`. -/
lemma chebyPosRealPart_def (L : ℝ) (S j : ℕ) :
    chebyPosRealPart L S j = L * (Real.cos (2 * (j : ℝ) * Real.pi / S) - 1) := rfl
/-- At `j = 0`, `chebyPosRealPart L S 0 = 0`. -/
@[simp, grind =] lemma chebyPosRealPart_zero (L : ℝ) (S : ℕ) : chebyPosRealPart L S 0 = 0 := by
  simp [chebyPosRealPart_def]

/-- For even `S` with `1 ≤ S`, at `j = S / 2`, `chebyPosRealPart L S (S / 2) = -2 * L`. -/
theorem chebyPosRealPart_half (L : ℝ) {S : ℕ} (hS : 1 ≤ S) (hEven : Even S) :
    chebyPosRealPart L S (S / 2) = -2 * L := by
  rw [chebyPosRealPart_def, two_mul_half_pi_div hS hEven, Real.cos_pi]; ring

/-- For `0 ≤ L`, `chebyPosRealPart L S j` lies in `[-2 * L, 0]`. -/
theorem chebyPosRealPart_mem_Icc {L : ℝ} (hL : 0 ≤ L) (S j : ℕ) :
    chebyPosRealPart L S j ∈ Set.Icc (-2 * L) 0 := by
  have hcos := Real.cos_mem_Icc (2 * (j : ℝ) * Real.pi / S)
  rw [Set.mem_Icc] at hcos ⊢; rw [chebyPosRealPart_def]; constructor <;> nlinarith

/-- For `0 < L`, `1 ≤ j`, and `2 * j < S`, `chebyPosRealPart L S j ∈ Set.Ioo (-2 * L) 0`. -/
theorem chebyPosRealPart_mem_Ioo {L : ℝ} (hL : 0 < L) {S j : ℕ} (hj1 : 1 ≤ j) (hjS : 2 * j < S) :
    chebyPosRealPart L S j ∈ Set.Ioo (-2 * L) 0 := by
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hlt0 : 0 < 2 * (j : ℝ) * Real.pi / S := by positivity
  have hltpi : 2 * (j : ℝ) * Real.pi / S < Real.pi := by
    rw [div_lt_iff₀ hS0]; have hjR : (2 * (j : ℝ)) < S := by exact_mod_cast hjS
    nlinarith [Real.pi_pos]
  have hlt1 : Real.cos (2 * (j : ℝ) * Real.pi / S) < 1 := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi le_rfl hltpi.le hlt0
  have hgt : -1 < Real.cos (2 * (j : ℝ) * Real.pi / S) := by
    simpa using Real.cos_lt_cos_of_nonneg_of_le_pi hlt0.le le_rfl hltpi
  rw [Set.mem_Ioo, chebyPosRealPart_def]; constructor <;> nlinarith

/-- For `L ≠ 0` and `1 ≤ S`, `chebyPosRealPart L S` is injective on `{j | 2 * j ≤ S}`. -/
theorem chebyPosRealPart_injOn {L : ℝ} (hL : L ≠ 0) {S : ℕ} (hS : 1 ≤ S) :
    Set.InjOn (chebyPosRealPart L S) {j : ℕ | 2 * j ≤ S} := by
  intro a ha b hb hab
  have hcos : Real.cos (2 * (a : ℝ) * Real.pi / S) = Real.cos (2 * (b : ℝ) * Real.pi / S) := by
    have := mul_left_cancel₀ hL hab; linarith
  exact (strictAntiOn_cos_two_mul_pi_div S hS).injOn ha hb hcos

/-- Chebyshev identity at `chebyPosRealPart L S j`: for `L ≠ 0` and `1 ≤ S`,
`T_S(1 + x_j / L) = 1`. -/
theorem eval_T_one_add_chebyPosRealPart_div {L : ℝ} (hL : L ≠ 0) {S : ℕ} (hS : 1 ≤ S) (j : ℕ) :
    (Polynomial.Chebyshev.T ℝ S).eval (1 + chebyPosRealPart L S j / L) = 1 := by
  have harg : 1 + chebyPosRealPart L S j / L = Real.cos (((2 * j : ℕ) : ℝ) * Real.pi / S) := by
    rw [chebyPosRealPart_def, mul_div_cancel_left₀ _ hL]; push_cast; ring
  rw [harg, Polynomial.Chebyshev.eval_T_real_cos_int_mul_pi_div (by omega),
    Int.negOnePow_even _ (by simp)]
  norm_cast

/-- Projection of `chebyPosRealPart r S j` onto the upper (`sgn = true`) or lower
(`sgn = false`) arc of the circle centered at `(-r, 0)` of radius `r`. -/
noncomputable def diskArcPoint (r : ℝ) (S j : ℕ) (sgn : Bool) : ℂ :=
  ⟨chebyPosRealPart r S j, (if sgn then 1 else -1) * r * Real.sin (2 * (j : ℝ) * Real.pi / S)⟩
/-- Definitional equality for `diskArcPoint`. -/
lemma diskArcPoint_def (r : ℝ) (S j : ℕ) (sgn : Bool) : diskArcPoint r S j sgn =
    ⟨chebyPosRealPart r S j, (if sgn then 1 else -1) * r * Real.sin (2 * (j : ℝ) * Real.pi / S)⟩ :=
  rfl
/-- Real part of `diskArcPoint r S j sgn`. -/
@[simp, grind =] lemma diskArcPoint_re (r : ℝ) (S j : ℕ) (sgn : Bool) :
    (diskArcPoint r S j sgn).re = chebyPosRealPart r S j := rfl
/-- Imaginary part of `diskArcPoint r S j sgn`. -/
@[simp, grind =] lemma diskArcPoint_im (r : ℝ) (S j : ℕ) (sgn : Bool) :
    (diskArcPoint r S j sgn).im =
      (if sgn then 1 else -1) * r * Real.sin (2 * (j : ℝ) * Real.pi / S) := rfl
/-- Complex conjugation flips the sign bit of `diskArcPoint`. -/
@[simp, grind =] lemma star_diskArcPoint (r : ℝ) (S j : ℕ) (sgn : Bool) :
    star (diskArcPoint r S j sgn) = diskArcPoint r S j (!sgn) := by
  cases sgn <;> apply Complex.ext <;> simp
/-- At `j = 0`, `diskArcPoint r S 0 sgn = 0`. -/
@[simp, grind =] lemma diskArcPoint_zero_idx (r : ℝ) (S : ℕ) (sgn : Bool) :
    diskArcPoint r S 0 sgn = 0 := by
  apply Complex.ext <;> simp

/-- For even `S` with `1 ≤ S`, at `j = S / 2`, `diskArcPoint r S (S / 2) sgn = -2 * r`. -/
theorem diskArcPoint_half (r : ℝ) {S : ℕ} (hS : 1 ≤ S) (hEven : Even S) (sgn : Bool) :
    diskArcPoint r S (S / 2) sgn = (-2 * r : ℂ) := by
  apply Complex.ext
  · simp [chebyPosRealPart_half r hS hEven]
  · simp [two_mul_half_pi_div hS hEven]

/-- Imaginary-part formula: for `0 ≤ r`, `1 ≤ S`, and `2 * j ≤ S`,
`y_j = ± √(r^2 - (x_j + r)^2) = ± r √(1 - cos^2(2 j π / S)) = ± r sin(2 j π / S)`. -/
theorem diskArcPoint_im_eq_sqrt {r : ℝ} (hr : 0 ≤ r) {S : ℕ} (hS : 1 ≤ S) {j : ℕ}
    (hj : 2 * j ≤ S) (sgn : Bool) :
    (diskArcPoint r S j sgn).im =
        (if sgn then 1 else -1) * Real.sqrt (r ^ 2 - (chebyPosRealPart r S j + r) ^ 2) ∧
      Real.sqrt (r ^ 2 - (chebyPosRealPart r S j + r) ^ 2) =
        r * Real.sqrt (1 - Real.cos (2 * (j : ℝ) * Real.pi / S) ^ 2) ∧
      r * Real.sqrt (1 - Real.cos (2 * (j : ℝ) * Real.pi / S) ^ 2) =
        r * Real.sin (2 * (j : ℝ) * Real.pi / S) := by
  have hS0 : (0 : ℝ) < S := by positivity
  have hpi : 2 * (j : ℝ) * Real.pi / S ≤ Real.pi := by
    rw [div_le_iff₀ hS0]; have hjR : (2 * (j : ℝ)) ≤ S := by exact_mod_cast hj
    nlinarith [Real.pi_pos]
  have hsin_nonneg := Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) hpi
  have h1 : 1 - Real.cos (2 * (j : ℝ) * Real.pi / S) ^ 2 =
      Real.sin (2 * (j : ℝ) * Real.pi / S) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (2 * (j : ℝ) * Real.pi / S)]
  have h2 : r ^ 2 - (chebyPosRealPart r S j + r) ^ 2 =
      (r * Real.sin (2 * (j : ℝ) * Real.pi / S)) ^ 2 := by
    rw [chebyPosRealPart_def]
    calc r ^ 2 - (r * (Real.cos (2 * (j : ℝ) * Real.pi / S) - 1) + r) ^ 2
        = r ^ 2 * (1 - Real.cos (2 * (j : ℝ) * Real.pi / S) ^ 2) := by ring
      _ = (r * Real.sin (2 * (j : ℝ) * Real.pi / S)) ^ 2 := by rw [h1]; ring
  have hs1 : Real.sqrt (r ^ 2 - (chebyPosRealPart r S j + r) ^ 2) =
      r * Real.sin (2 * (j : ℝ) * Real.pi / S) := by
    rw [h2, Real.sqrt_sq (mul_nonneg hr hsin_nonneg)]
  have hs2 : r * Real.sqrt (1 - Real.cos (2 * (j : ℝ) * Real.pi / S) ^ 2) =
      r * Real.sin (2 * (j : ℝ) * Real.pi / S) := by rw [h1, Real.sqrt_sq hsin_nonneg]
  exact ⟨by rw [diskArcPoint_im, hs1, mul_assoc], hs1.trans hs2.symm, hs2⟩

/-- Exact circle membership: for `0 ≤ r`, `‖diskArcPoint r S j sgn + r‖ = r`. -/
theorem norm_diskArcPoint_add {r : ℝ} (hr : 0 ≤ r) (S j : ℕ) (sgn : Bool) :
    ‖diskArcPoint r S j sgn + (r : ℂ)‖ = r := by
  have hsq : ‖diskArcPoint r S j sgn + (r : ℂ)‖ ^ 2 = r ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, diskArcPoint_re, Complex.ofReal_re, Complex.add_im, diskArcPoint_im,
      Complex.ofReal_im, add_zero, chebyPosRealPart_def]
    have htrig := Real.sin_sq_add_cos_sq (2 * (j : ℝ) * Real.pi / S)
    cases sgn <;> simp <;> nlinarith [htrig]
  nlinarith [norm_nonneg (diskArcPoint r S j sgn + (r : ℂ)), hr]

/-- For `0 ≤ r`, `diskArcPoint r S j sgn` lies in `diskClosedBall r`. -/
theorem diskArcPoint_mem_diskClosedBall {r : ℝ} (hr : 0 ≤ r) (S j : ℕ) (sgn : Bool) :
    diskArcPoint r S j sgn ∈ diskClosedBall r := by
  rw [mem_diskClosedBall_iff, norm_diskArcPoint_add hr]

/-- Polar representation of `diskArcPoint r S j sgn + r` on the circle centered at `(-r, 0)`. -/
theorem diskArcPoint_add_eq_mul_exp (r : ℝ) (S j : ℕ) (sgn : Bool) :
    diskArcPoint r S j sgn + (r : ℂ) = (r : ℂ) * Complex.exp
      ((if sgn then 1 else -1) * Complex.I * ((2 * (j : ℝ) * Real.pi / S : ℝ) : ℂ)) := by
  let θ : ℝ := (if sgn then 1 else -1) * (2 * (j : ℝ) * Real.pi / S)
  have he : ((if sgn then 1 else -1 : ℂ) * Complex.I * ((2 * (j : ℝ) * Real.pi / S : ℝ) : ℂ)) =
      (θ : ℂ) * Complex.I := by cases sgn <;> dsimp [θ] <;> simp <;> ring
  rw [he, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, diskArcPoint_re, chebyPosRealPart_def]
    cases sgn <;> dsimp [θ] <;> simp [Real.cos_neg] <;> ring
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_one, zero_mul, add_zero, zero_add, diskArcPoint_im]
    cases sgn <;> dsimp [θ] <;> simp [Real.sin_neg]

/-- For `r ≠ 0` and `1 ≤ S`, `(1 + diskArcPoint r S j sgn / r) ^ S = 1`. -/
theorem one_add_inv_mul_diskArcPoint_pow {r : ℝ} (hr : r ≠ 0) {S : ℕ} (hS : 1 ≤ S) (j : ℕ)
    (sgn : Bool) : (1 + ((r⁻¹ : ℝ) : ℂ) * diskArcPoint r S j sgn) ^ S = 1 := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  have h1 : 1 + ((r⁻¹ : ℝ) : ℂ) * diskArcPoint r S j sgn =
      ((r⁻¹ : ℝ) : ℂ) * (diskArcPoint r S j sgn + (r : ℂ)) := by push_cast; field_simp [hrC]; ring
  rw [h1, diskArcPoint_add_eq_mul_exp, ← mul_assoc,
    show ((r⁻¹ : ℝ) : ℂ) * (r : ℂ) = 1 from by push_cast; exact inv_mul_cancel₀ hrC,
    one_mul, ← Complex.exp_nat_mul]
  have hS0 : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul : (S : ℂ) *
      ((if sgn then 1 else -1) * Complex.I * ((2 * (j : ℝ) * Real.pi / S : ℝ) : ℂ)) =
      (((if sgn then (j : ℤ) else -(j : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    cases sgn <;> simp <;> field_simp [hS0]
  rw [hmul, Complex.exp_int_mul_two_pi_mul_I]

/-- Equal angular spacing `2 * π / S` between consecutive arc points `j` and `j + 1` on the
circle centered at `(-r, 0)`. -/
theorem diskArcPoint_succ_add_eq (r : ℝ) {S : ℕ} (hS : 1 ≤ S) (j : ℕ) :
    diskArcPoint r S (j + 1) true + (r : ℂ) =
      (diskArcPoint r S j true + (r : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / S : ℝ) : ℂ)) := by
  rw [diskArcPoint_add_eq_mul_exp, diskArcPoint_add_eq_mul_exp, mul_assoc (r : ℂ),
    ← Complex.exp_add]
  congr 2; have hS0 : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ite_true, one_mul]; push_cast; field_simp [hS0]

/-- Constant chord length `2 * r * sin (π / S)` between consecutive arc points `j` and `j + 1`
(for `0 ≤ r` and `1 ≤ S`). -/
theorem dist_diskArcPoint_succ {r : ℝ} (hr : 0 ≤ r) {S : ℕ} (hS : 1 ≤ S) (j : ℕ) :
    ‖diskArcPoint r S (j + 1) true - diskArcPoint r S j true‖ = 2 * r * Real.sin (Real.pi / S) := by
  have hdiff : diskArcPoint r S (j + 1) true - diskArcPoint r S j true =
      (diskArcPoint r S (j + 1) true + (r : ℂ)) - (diskArcPoint r S j true + (r : ℂ)) := by ring
  rw [hdiff, diskArcPoint_succ_add_eq r hS j,
    show (diskArcPoint r S j true + (r : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / S : ℝ) : ℂ)) -
      (diskArcPoint r S j true + (r : ℂ)) = (diskArcPoint r S j true + (r : ℂ)) *
        (Complex.exp (Complex.I * ((2 * Real.pi / S : ℝ) : ℂ)) - 1) by ring,
    norm_mul, norm_diskArcPoint_add hr]
  let α : ℝ := Real.pi / S
  have he : Complex.exp (Complex.I * ((2 * Real.pi / S : ℝ) : ℂ)) - 1 =
      Complex.exp ((α : ℂ) * Complex.I) *
        (Complex.exp ((α : ℂ) * Complex.I) - Complex.exp (((-α : ℝ) : ℂ) * Complex.I)) := by
    rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    rw [show (α : ℂ) * Complex.I + (α : ℂ) * Complex.I =
        Complex.I * ((2 * Real.pi / S : ℝ) : ℂ) by dsimp [α]; push_cast; ring,
      show (α : ℂ) * Complex.I + ((-α : ℝ) : ℂ) * Complex.I = 0 by push_cast; ring,
      Complex.exp_zero]
  rw [he, norm_mul, Complex.norm_exp_ofReal_mul_I α, one_mul, Complex.exp_mul_I,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
  have hsub : ((Real.cos α : ℝ) : ℂ) + ((Real.sin α : ℝ) : ℂ) * Complex.I -
      (((Real.cos α : ℝ) : ℂ) + ((-(Real.sin α) : ℝ) : ℂ) * Complex.I) =
      (((2 * Real.sin α : ℝ) : ℂ) * Complex.I) := by push_cast; ring
  have hsin0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi
    (by positivity) (div_le_self Real.pi_pos.le (by exact_mod_cast hS))
  rw [hsub, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)]; dsimp [α]; ring

/-- The `S - 1` pseudo-extrema of a disk-optimal stability polynomial of degree `S` and radius
`r`: conjugate pairs `{diskArcPoint r S j true, diskArcPoint r S j false}` for
`1 ≤ j ≤ (S - 1) / 2`, plus `-2 * r` when `1 ≤ S` and `S` is even. -/
noncomputable def diskPseudoExtrema (r : ℝ) (S : ℕ) : Multiset ℂ :=
  (Finset.Icc 1 ((S - 1) / 2)).val.bind
      (fun j ↦ ({diskArcPoint r S j true, diskArcPoint r S j false} : Multiset ℂ)) +
    if 1 ≤ S ∧ Even S then {(-2 * r : ℂ)} else 0
/-- Definitional equality for `diskPseudoExtrema`. -/
lemma diskPseudoExtrema_def (r : ℝ) (S : ℕ) : diskPseudoExtrema r S =
    (Finset.Icc 1 ((S - 1) / 2)).val.bind
        (fun j ↦ ({diskArcPoint r S j true, diskArcPoint r S j false} : Multiset ℂ)) +
      if 1 ≤ S ∧ Even S then {(-2 * r : ℂ)} else 0 := rfl

/-- Membership characterization for `diskPseudoExtrema`. -/
theorem mem_diskPseudoExtrema_iff (r : ℝ) (S : ℕ) (w : ℂ) :
    w ∈ diskPseudoExtrema r S ↔
      (∃ j ∈ Finset.Icc 1 ((S - 1) / 2),
        w = diskArcPoint r S j true ∨ w = diskArcPoint r S j false) ∨
      (1 ≤ S ∧ Even S ∧ w = (-2 * r : ℂ)) := by
  rw [diskPseudoExtrema_def, Multiset.mem_add, Multiset.mem_bind]
  by_cases h1 : 1 ≤ S <;> by_cases h2 : Even S <;> simp [h1, h2]

/-- Exact cardinality `(diskPseudoExtrema r S).card = S - 1`. -/
theorem card_diskPseudoExtrema (r : ℝ) (S : ℕ) : (diskPseudoExtrema r S).card = S - 1 :=
  card_pairBind_add (fun j ↦ diskArcPoint r S j true) (fun j ↦ diskArcPoint r S j false)
    (-2 * r : ℂ) S

/-- Conjugation invariance of `diskPseudoExtrema r S`. -/
theorem map_star_diskPseudoExtrema (r : ℝ) (S : ℕ) :
    (diskPseudoExtrema r S).map star = diskPseudoExtrema r S := by
  rw [diskPseudoExtrema_def, Multiset.map_add, Multiset.map_bind]
  congr 1
  · refine Multiset.bind_congr fun j _ ↦ ?_
    rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, star_diskArcPoint,
      star_diskArcPoint, Bool.not_true, Bool.not_false]
    exact Multiset.cons_swap _ _ 0
  · split_ifs
    · rw [Multiset.map_singleton]
      exact congrArg (fun z : ℂ ↦ ({z} : Multiset ℂ)) (by apply Complex.ext <;> simp)
    · simp

private lemma diskArcPoint_im_pos {r : ℝ} (hr : 0 < r) {S j : ℕ} (hj1 : 1 ≤ j) (hjS : 2 * j < S) :
    0 < (diskArcPoint r S j true).im := by
  have hS0 : (0 : ℝ) < S := Nat.cast_pos.mpr (by omega)
  have hpi : 2 * (j : ℝ) * Real.pi / S < Real.pi := by
    rw [div_lt_iff₀ hS0]; have hjR : (2 * (j : ℝ)) < S := by exact_mod_cast hjS
    nlinarith [Real.pi_pos]
  simp only [diskArcPoint_im, ite_true, one_mul]
  exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi (by positivity) hpi)

private lemma diskArcPoint_im_neg {r : ℝ} (hr : 0 < r) {S j : ℕ} (hj1 : 1 ≤ j) (hjS : 2 * j < S) :
    (diskArcPoint r S j false).im < 0 := by
  have h := diskArcPoint_im_pos hr hj1 hjS
  simp only [diskArcPoint_im, ite_true, one_mul] at h
  simp only [diskArcPoint_im, Bool.false_eq_true, ite_false]; linarith

private lemma count_diskPseudoExtrema_pair_bind {r : ℝ} (hr : 0 < r) {S : ℕ} (hS : 1 ≤ S)
    (w : ℂ) :
    ((Finset.Icc 1 ((S - 1) / 2)).val.bind
      (fun j ↦ ({diskArcPoint r S j true, diskArcPoint r S j false} : Multiset ℂ))).count w ≤
        if w.im = 0 then 0 else 1 := by
  classical
  rw [Multiset.count_bind]
  change ∑ j ∈ Finset.Icc 1 ((S - 1) / 2),
    ({diskArcPoint r S j true, diskArcPoint r S j false} : Multiset ℂ).count w ≤
      if w.im = 0 then 0 else 1
  by_cases hw0 : w.im = 0
  · simp only [hw0, ite_true]
    exact (Finset.sum_eq_zero fun j hj ↦ by
      obtain ⟨hj1, hjS⟩ := two_mul_lt_of_mem_Icc hj
      have hne1 : diskArcPoint r S j true ≠ w := fun h ↦ by
        have := diskArcPoint_im_pos hr hj1 hjS; linarith [congrArg Complex.im h]
      have hne2 : diskArcPoint r S j false ≠ w := fun h ↦ by
        have := diskArcPoint_im_neg hr hj1 hjS; linarith [congrArg Complex.im h]
      simp [Multiset.insert_eq_cons, hne1.symm, hne2.symm]).le
  · simp only [hw0, ite_false]
    by_cases hex : ∃ j₀ ∈ Finset.Icc 1 ((S - 1) / 2),
        w = diskArcPoint r S j₀ true ∨ w = diskArcPoint r S j₀ false
    · obtain ⟨j₀, hj₀, hwhich⟩ := hex; obtain ⟨hj₀1, hj₀S⟩ := two_mul_lt_of_mem_Icc hj₀
      have hsingle : ∀ j ∈ Finset.Icc 1 ((S - 1) / 2), j ≠ j₀ →
          ({diskArcPoint r S j true, diskArcPoint r S j false} : Multiset ℂ).count w = 0 := by
        intro j hj hne; obtain ⟨_, hjS⟩ := two_mul_lt_of_mem_Icc hj
        have hre_ne : chebyPosRealPart r S j ≠ chebyPosRealPart r S j₀ :=
          fun hre ↦ hne (chebyPosRealPart_injOn hr.ne' hS hjS.le hj₀S.le hre)
        have hre_w : w.re = chebyPosRealPart r S j₀ := by rcases hwhich with rfl | rfl <;> simp
        have hne1 : diskArcPoint r S j true ≠ w :=
          fun h ↦ hre_ne (by simpa [hre_w] using congrArg Complex.re h)
        have hne2 : diskArcPoint r S j false ≠ w :=
          fun h ↦ hre_ne (by simpa [hre_w] using congrArg Complex.re h)
        simp [Multiset.insert_eq_cons, hne1.symm, hne2.symm]
      have hne_pair : diskArcPoint r S j₀ true ≠ diskArcPoint r S j₀ false := fun h ↦ by
        have := diskArcPoint_im_pos hr hj₀1 hj₀S; have := diskArcPoint_im_neg hr hj₀1 hj₀S
        linarith [congrArg Complex.im h]
      rw [Finset.sum_eq_single j₀ hsingle (fun h ↦ absurd hj₀ h)]
      rcases hwhich with rfl | rfl <;> simp [Multiset.insert_eq_cons, hne_pair, hne_pair.symm]
    · push Not at hex
      exact (Finset.sum_eq_zero fun j hj ↦ by
        have hne := hex j hj; simp [Multiset.insert_eq_cons, hne.1, hne.2]).trans_le (Nat.zero_le 1)

/-- For `0 < r` and `1 ≤ S`, `diskPseudoExtrema r S` has no duplicate elements. -/
theorem nodup_diskPseudoExtrema {r : ℝ} (hr : 0 < r) {S : ℕ} (hS : 1 ≤ S) :
    (diskPseudoExtrema r S).Nodup := by
  classical
  rw [Multiset.nodup_iff_count_le_one]; intro w; rw [diskPseudoExtrema_def, Multiset.count_add]
  have hbind := count_diskPseudoExtrema_pair_bind hr hS w
  split_ifs with hEven
  · by_cases hw0 : w.im = 0
    · simp only [hw0, ite_true] at hbind
      have hle : ({(-2 * r : ℂ)} : Multiset ℂ).count w ≤ 1 := by
        rw [Multiset.count_singleton]; split_ifs <;> omega
      omega
    · simp only [hw0, ite_false] at hbind
      have hne : (-2 * r : ℂ) ≠ w := fun h ↦ hw0 (by simpa using congrArg Complex.im h.symm)
      have hc0 : ({(-2 * r : ℂ)} : Multiset ℂ).count w = 0 :=
        Multiset.count_eq_zero.mpr (by simpa using hne.symm)
      rw [hc0, add_zero]; exact hbind
  · simp only [Multiset.count_zero, add_zero]; split_ifs at hbind <;> omega

/-- For `0 < r`, every pseudo-extremum in `diskPseudoExtrema r S` is nonzero. -/
theorem ne_zero_of_mem_diskPseudoExtrema {r : ℝ} (hr : 0 < r) {S : ℕ} {w : ℂ}
    (hw : w ∈ diskPseudoExtrema r S) : w ≠ 0 := by
  rw [mem_diskPseudoExtrema_iff] at hw
  rcases hw with ⟨j, hj, rfl | rfl⟩ | ⟨_, _, rfl⟩
  · obtain ⟨hj1, hjS⟩ := two_mul_lt_of_mem_Icc hj
    have him := diskArcPoint_im_pos hr hj1 hjS; intro h0; simp [h0] at him
  · obtain ⟨hj1, hjS⟩ := two_mul_lt_of_mem_Icc hj
    have him := diskArcPoint_im_neg hr hj1 hjS; intro h0; simp [h0] at him
  · intro h0; have hre := congrArg Complex.re h0
    simp only [Complex.mul_re, Complex.neg_re, Complex.re_ofNat, Complex.ofReal_re,
      Complex.neg_im, Complex.im_ofNat, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.zero_re] at hre
    linarith

/-- For `0 ≤ r`, every `w ∈ diskPseudoExtrema r S` satisfies `‖w + r‖ = r`. -/
theorem norm_add_eq_of_mem_diskPseudoExtrema {r : ℝ} (hr : 0 ≤ r) {S : ℕ} {w : ℂ}
    (hw : w ∈ diskPseudoExtrema r S) : ‖w + (r : ℂ)‖ = r := by
  rw [mem_diskPseudoExtrema_iff] at hw
  rcases hw with ⟨j, _, rfl | rfl⟩ | ⟨_, _, rfl⟩
  · exact norm_diskArcPoint_add hr S j true
  · exact norm_diskArcPoint_add hr S j false
  · rw [show (-2 * (r : ℂ)) + (r : ℂ) = (-r : ℂ) by ring, norm_neg, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hr]

/-- For `r ≠ 0` and `1 ≤ S`, every `w ∈ diskPseudoExtrema r S` satisfies `(1 + w / r) ^ S = 1`. -/
theorem one_add_inv_mul_pow_eq_one_of_mem_diskPseudoExtrema {r : ℝ} (hr : r ≠ 0) {S : ℕ}
    (hS : 1 ≤ S) {w : ℂ} (hw : w ∈ diskPseudoExtrema r S) :
    (1 + ((r⁻¹ : ℝ) : ℂ) * w) ^ S = 1 := by
  rw [mem_diskPseudoExtrema_iff] at hw
  rcases hw with ⟨j, _, rfl | rfl⟩ | ⟨_, hEven, rfl⟩
  · exact one_add_inv_mul_diskArcPoint_pow hr hS j true
  · exact one_add_inv_mul_diskArcPoint_pow hr hS j false
  · have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr
    have h1 : 1 + ((r⁻¹ : ℝ) : ℂ) * (-2 * (r : ℂ)) = -1 := by push_cast; field_simp [hrC]; ring
    rw [h1, hEven.neg_one_pow]

/-- For `0 < r` and even `S ≥ 1`, the unique real element of `diskPseudoExtrema r S` is `-2 * r`. -/
theorem filter_im_eq_zero_diskPseudoExtrema_even {r : ℝ} (hr : 0 < r) {S : ℕ} (hS : 1 ≤ S)
    (hEven : Even S) :
    (diskPseudoExtrema r S).filter (fun w : ℂ ↦ w.im = 0) = {(-2 * r : ℂ)} := by
  rw [diskPseudoExtrema_def, Multiset.filter_add]; simp only [hS, hEven, and_self, ite_true]
  rw [filter_im_eq_zero_pairBind _ _ S fun j hj ↦ by
    obtain ⟨hj1, hjS⟩ := two_mul_lt_of_mem_Icc hj
    exact ⟨(diskArcPoint_im_pos hr hj1 hjS).ne', (diskArcPoint_im_neg hr hj1 hjS).ne⟩]
  simp

/-- For `0 < r` and even `S ≥ 1`, `diskPseudoExtrema r S` has `S - 2` non-real elements. -/
theorem card_filter_im_ne_zero_diskPseudoExtrema_even {r : ℝ} (hr : 0 < r) {S : ℕ} (hS : 1 ≤ S)
    (hEven : Even S) :
    ((diskPseudoExtrema r S).filter (fun w : ℂ ↦ w.im ≠ 0)).card = S - 2 := by
  change ((diskPseudoExtrema r S).filter (fun w : ℂ ↦ ¬ w.im = 0)).card = S - 2
  have hsplit := congrArg Multiset.card
    (Multiset.filter_add_not (p := fun w : ℂ ↦ w.im = 0) (diskPseudoExtrema r S))
  rw [Multiset.card_add, filter_im_eq_zero_diskPseudoExtrema_even hr hS hEven,
    Multiset.card_singleton, card_diskPseudoExtrema] at hsplit
  obtain ⟨k, rfl⟩ := hEven; omega

/-- For `0 < r` and odd `S`, `diskPseudoExtrema r S` has no purely real elements. -/
theorem filter_im_eq_zero_diskPseudoExtrema_odd {r : ℝ} (hr : 0 < r) {S : ℕ} (hOdd : Odd S) :
    (diskPseudoExtrema r S).filter (fun w : ℂ ↦ w.im = 0) = 0 := by
  have hnot : ¬ (1 ≤ S ∧ Even S) := fun ⟨_, he⟩ ↦ (Nat.not_even_iff_odd.mpr hOdd) he
  rw [diskPseudoExtrema_def, Multiset.filter_add]
  simp only [hnot, ite_false, Multiset.filter_zero, add_zero]
  exact filter_im_eq_zero_pairBind _ _ S fun j hj ↦ by
    obtain ⟨hj1, hjS⟩ := two_mul_lt_of_mem_Icc hj
    exact ⟨(diskArcPoint_im_pos hr hj1 hjS).ne', (diskArcPoint_im_neg hr hj1 hjS).ne⟩

/-- For `0 < r` and odd `S`, all `S - 1` elements of `diskPseudoExtrema r S` are non-real. -/
theorem card_filter_im_ne_zero_diskPseudoExtrema_odd {r : ℝ} (hr : 0 < r) {S : ℕ} (hOdd : Odd S) :
    ((diskPseudoExtrema r S).filter (fun w : ℂ ↦ w.im ≠ 0)).card = S - 1 := by
  change ((diskPseudoExtrema r S).filter (fun w : ℂ ↦ ¬ w.im = 0)).card = S - 1
  have hsplit := congrArg Multiset.card
    (Multiset.filter_add_not (p := fun w : ℂ ↦ w.im = 0) (diskPseudoExtrema r S))
  rw [Multiset.card_add, filter_im_eq_zero_diskPseudoExtrema_odd hr hOdd, Multiset.card_zero,
    zero_add, card_diskPseudoExtrema] at hsplit
  exact hsplit

/-- Master complex factorization theorem for `diskPseudoExtrema r S` (`0 < r`, `1 ≤ S`). -/
theorem factorizedStabilityPoly_diskPseudoExtrema {r : ℝ} (hr : 0 < r) {S : ℕ} (hS : 1 ≤ S) :
    Polynomial.factorizedStabilityPoly (diskPseudoExtrema r S) =
      Polynomial.C ((r : ℂ) / S) *
          (1 + Polynomial.C ((r⁻¹ : ℝ) : ℂ) * Polynomial.X) ^ S +
        Polynomial.C (1 - (r : ℂ) / S) := by
  have hrC : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  have hrInvC : ((r⁻¹ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero hr.ne')
  have hS0 : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let P : Polynomial ℂ := Polynomial.C ((r : ℂ) / S) *
    ((1 + Polynomial.C ((r⁻¹ : ℝ) : ℂ) * Polynomial.X) ^ S - 1)
  have hpow_deg : ((1 + Polynomial.C ((r⁻¹ : ℝ) : ℂ) * Polynomial.X) ^ S).natDegree = S :=
    natDegree_one_add_C_mul_X_pow hrInvC S
  have hsub_deg : ((1 + Polynomial.C ((r⁻¹ : ℝ) : ℂ) * Polynomial.X) ^ S - 1).natDegree = S := by
    rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt]
    · exact hpow_deg
    · rw [Polynomial.natDegree_one, hpow_deg]; omega
  have hP_deg : P.natDegree = S := by
    dsimp [P]; rw [Polynomial.natDegree_C_mul (div_ne_zero hrC hS0), hsub_deg]
  have hP_ne : P ≠ 0 := fun h ↦ by
    have hdeg0 : P.natDegree = 0 := by simp [h]
    omega
  have hP_eval0 : P.eval 0 = 0 := by simp [P]
  have hP_coeff1 : P.coeff 1 = 1 := by
    rw [coeff_one_eq_eval_derivative_zero]; dsimp [P]
    rw [Polynomial.derivative_C_mul, Polynomial.derivative_sub, Polynomial.derivative_one,
      sub_zero, deriv_one_add_C_mul_X_pow]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, mul_zero, add_zero, one_pow, mul_one]
    push_cast; field_simp [hrC, hS0]
  have hm_le : diskPseudoExtrema r S ≤ P.roots := (Multiset.le_iff_count).mpr fun w ↦ by
    by_cases hw : w ∈ diskPseudoExtrema r S
    · have hnodup := (Multiset.nodup_iff_count_le_one.mp (nodup_diskPseudoExtrema hr hS)) w
      have hw_root : w ∈ P.roots := by
        rw [Polynomial.mem_roots hP_ne, Polynomial.IsRoot.def]; dsimp [P]
        simp only [Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_C, Polynomial.eval_X]
        rw [one_add_inv_mul_pow_eq_one_of_mem_diskPseudoExtrema hr.ne' hS hw, sub_self, mul_zero]
      exact hnodup.trans (Multiset.count_pos.mpr hw_root)
    · rw [Multiset.count_eq_zero.mpr hw]; exact Nat.zero_le _
  have hfact := factorizedStabilityPoly_eq_one_add_of_roots hP_ne
    (by rw [hP_deg, card_diskPseudoExtrema]; omega) hP_eval0 hP_coeff1
    (fun w hw ↦ ne_zero_of_mem_diskPseudoExtrema hr hw) hm_le
  rw [hfact]; dsimp [P]; simp only [mul_sub, mul_one, map_sub, map_one]; ring

/-- Master real factorization theorem for `diskPseudoExtrema r S` (`0 < r`, `1 ≤ S`). -/
theorem realFactorizedStabilityPoly_diskPseudoExtrema {r : ℝ} (hr : 0 < r) {S : ℕ} (hS : 1 ≤ S) :
    Polynomial.realFactorizedStabilityPoly (diskPseudoExtrema r S) =
      Polynomial.C (r / S) * (1 + Polynomial.C r⁻¹ * Polynomial.X) ^ S +
        Polynomial.C (1 - r / S) := by
  apply Polynomial.map_injective Complex.ofRealHom Complex.ofRealHom.injective
  rw [Polynomial.map_ofReal_realFactorizedStabilityPoly (map_star_diskPseudoExtrema r S),
    factorizedStabilityPoly_diskPseudoExtrema hr hS]
  simp [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C,
    Polynomial.map_X, Polynomial.map_sub, Polynomial.map_one]

end DiskAndChebyshevExtrema

section FirstOrderDisk

/-- First-order disk-optimal stability polynomial `(1 + z / S) ^ S`. -/
noncomputable def diskStabilityPolyOne (S : ℕ) : Polynomial ℝ :=
  (1 + Polynomial.C ((S : ℝ)⁻¹) * Polynomial.X) ^ S
/-- Definitional equality for `diskStabilityPolyOne`. -/
lemma diskStabilityPolyOne_def (S : ℕ) :
    diskStabilityPolyOne S = (1 + Polynomial.C ((S : ℝ)⁻¹) * Polynomial.X) ^ S := rfl

/-- Complex evaluation formula for `diskStabilityPolyOne S`. -/
theorem eval_map_diskStabilityPolyOne (S : ℕ) (z : ℂ) :
    ((diskStabilityPolyOne S).map Complex.ofRealHom).eval z =
      (1 + (((S : ℝ)⁻¹ : ℝ) : ℂ) * z) ^ S := by simp [diskStabilityPolyOne_def]

/-- For `1 ≤ S`, `diskStabilityPolyOne S` has degree `S`. -/
theorem natDegree_diskStabilityPolyOne {S : ℕ} (hS : 1 ≤ S) :
    (diskStabilityPolyOne S).natDegree = S :=
  natDegree_one_add_C_mul_X_pow (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega))) S

/-- For `1 ≤ S`, `diskStabilityPolyOne S` has exponential accuracy order `1`. -/
theorem hasExpAccuracyOrder_diskStabilityPolyOne {S : ℕ} (hS : 1 ≤ S) :
    HasExpAccuracyOrder (diskStabilityPolyOne S) 1 := by
  intro j hj; have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hj with rfl | rfl
  · rw [Polynomial.coeff_zero_eq_eval_zero, diskStabilityPolyOne_def]; simp
  · rw [coeff_one_eq_eval_derivative_zero, diskStabilityPolyOne_def, deriv_one_add_C_mul_X_pow]
    simp [hS0]

/-- For `1 ≤ S`, `diskStabilityPolyOne S` belongs to `stabilityPolynomialFamily S 1`. -/
theorem mem_stabilityPolynomialFamily_diskStabilityPolyOne {S : ℕ} (hS : 1 ≤ S) :
    diskStabilityPolyOne S ∈ stabilityPolynomialFamily S 1 :=
  (mem_stabilityPolynomialFamily_iff).mpr
    ⟨natDegree_diskStabilityPolyOne hS, hasExpAccuracyOrder_diskStabilityPolyOne hS⟩

/-- Exact stability region `stabilityRegionPoly (diskStabilityPolyOne S) = diskClosedBall S`
for `1 ≤ S`. -/
theorem stabilityRegionPoly_diskStabilityPolyOne {S : ℕ} (hS : 1 ≤ S) :
    stabilityRegionPoly (diskStabilityPolyOne S) = diskClosedBall (S : ℝ) := by
  ext z; have hS0 : S ≠ 0 := by omega
  rw [mem_stabilityRegionPoly_iff, eval_map_diskStabilityPolyOne, norm_pow,
    ← norm_one_add_inv_mul_le_one_iff (by positivity : (0 : ℝ) < S)]
  exact ⟨fun h ↦ by by_contra hlt; push Not at hlt; linarith [one_lt_pow₀ hlt hS0],
    fun h ↦ pow_le_one₀ (norm_nonneg _) h⟩

/-- For `1 ≤ S`, `diskClosedBall (S : ℝ) ⊆ stabilityRegionPoly (diskStabilityPolyOne S)`. -/
theorem diskClosedBall_subset_stabilityRegionPoly_diskStabilityPolyOne {S : ℕ} (hS : 1 ≤ S) :
    diskClosedBall (S : ℝ) ⊆ stabilityRegionPoly (diskStabilityPolyOne S) := by
  rw [stabilityRegionPoly_diskStabilityPolyOne hS]

/-- For `1 ≤ S`, `diskArcPoint (S : ℝ) S j sgn` lies on
`stabilityBoundaryPoly (diskStabilityPolyOne S)`. -/
theorem diskArcPoint_mem_stabilityBoundaryPoly_diskStabilityPolyOne {S : ℕ} (hS : 1 ≤ S)
    (j : ℕ) (sgn : Bool) :
    diskArcPoint (S : ℝ) S j sgn ∈ stabilityBoundaryPoly (diskStabilityPolyOne S) := by
  rw [mem_stabilityBoundaryPoly_iff, eval_map_diskStabilityPolyOne,
    one_add_inv_mul_diskArcPoint_pow (Nat.cast_ne_zero.mpr (by omega)) hS j sgn, norm_one]

/-- Factorization of `diskStabilityPolyOne S` via `diskPseudoExtrema (S : ℝ) S` for `1 ≤ S`. -/
theorem realFactorizedStabilityPoly_diskPseudoExtrema_one {S : ℕ} (hS : 1 ≤ S) :
    Polynomial.realFactorizedStabilityPoly (diskPseudoExtrema (S : ℝ) S) =
      diskStabilityPolyOne S := by
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [realFactorizedStabilityPoly_diskPseudoExtrema (by positivity) hS,
    div_self hS0, sub_self, map_one, one_mul, map_zero, add_zero, diskStabilityPolyOne_def]

/-- For `1 ≤ S`, `diskPseudoExtrema (S : ℝ) S` is admissible for `(S, 1)`. -/
theorem isAdmissiblePseudoExtrema_diskPseudoExtrema_one {S : ℕ} (hS : 1 ≤ S) :
    IsAdmissiblePseudoExtrema S 1 (diskPseudoExtrema (S : ℝ) S) :=
  (isAdmissiblePseudoExtrema_iff_realFactorized hS le_rfl).mpr
    ⟨card_diskPseudoExtrema (S : ℝ) S,
      fun _ hw ↦ ne_zero_of_mem_diskPseudoExtrema (by positivity) hw,
      map_star_diskPseudoExtrema (S : ℝ) S,
      by rw [realFactorizedStabilityPoly_diskPseudoExtrema_one hS]
         exact mem_stabilityPolynomialFamily_diskStabilityPolyOne hS⟩

/-- Root-boundary characterization for `diskStabilityPolyOne S` (`1 ≤ S`): the roots of
`lowerDegreePoly (diskPseudoExtrema (S : ℝ) S)` are `diskPseudoExtrema (S : ℝ) S`, all evaluate
to `1`, and all lie on `stabilityBoundaryPoly (diskStabilityPolyOne S)`. -/
theorem mem_roots_lowerDegreePoly_diskPseudoExtrema_one_mem_stabilityBoundaryPoly {S : ℕ}
    (hS : 1 ≤ S) :
    (Polynomial.lowerDegreePoly (diskPseudoExtrema (S : ℝ) S)).roots =
        diskPseudoExtrema (S : ℝ) S ∧
      ∀ z ∈ (Polynomial.lowerDegreePoly (diskPseudoExtrema (S : ℝ) S)).roots,
        ((diskStabilityPolyOne S).map Complex.ofRealHom).eval z = 1 ∧
          z ∈ stabilityBoundaryPoly (diskStabilityPolyOne S) :=
  mem_roots_lowerDegreePoly_boundary_of_eq
    (fun _ hw ↦ ne_zero_of_mem_diskPseudoExtrema (by positivity) hw)
    (map_star_diskPseudoExtrema (S : ℝ) S)
    (realFactorizedStabilityPoly_diskPseudoExtrema_one hS)

/-- For even `S ≥ 2`, the unique purely real pseudo-extremum of `diskStabilityPolyOne S` is
`-2 * S`, whereas `-S` is neither a root of `lowerDegreePoly` nor on `stabilityBoundaryPoly`
(it evaluates to `0`), and `chebyPosRealPart S S 0 = 0`,
`chebyPosRealPart S S (S / 2) = -2 * S`. -/
theorem erratum_remarkOne_even_diskStabilityPolyOne {S : ℕ} (hS : 2 ≤ S) (hEven : Even S) :
    (-2 * (S : ℂ)) ∈ diskPseudoExtrema (S : ℝ) S ∧
      (diskPseudoExtrema (S : ℝ) S).filter (fun w : ℂ ↦ w.im = 0) = {(-2 * (S : ℂ))} ∧
      (-(S : ℂ)) ∉ (Polynomial.lowerDegreePoly (diskPseudoExtrema (S : ℝ) S)).roots ∧
      (-(S : ℂ)) ∉ stabilityBoundaryPoly (diskStabilityPolyOne S) ∧
      ((diskStabilityPolyOne S).map Complex.ofRealHom).eval (-(S : ℂ)) = 0 ∧
      chebyPosRealPart (S : ℝ) S 0 = 0 ∧
      chebyPosRealPart (S : ℝ) S (S / 2) = -2 * (S : ℝ) := by
  have hS1 : 1 ≤ S := by omega
  have hS0 : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmem : (-2 * (S : ℂ)) ∈ diskPseudoExtrema (S : ℝ) S := by
    rw [mem_diskPseudoExtrema_iff]; exact Or.inr ⟨hS1, hEven, by push_cast; ring⟩
  have hflt : (diskPseudoExtrema (S : ℝ) S).filter (fun w : ℂ ↦ w.im = 0) = {(-2 * (S : ℂ))} := by
    simpa [mul_comm] using
      filter_im_eq_zero_diskPseudoExtrema_even (by positivity : (0 : ℝ) < S) hS1 hEven
  have heval : ((diskStabilityPolyOne S).map Complex.ofRealHom).eval (-(S : ℂ)) = 0 := by
    rw [eval_map_diskStabilityPolyOne, show (1 : ℂ) + (((S : ℝ)⁻¹ : ℝ) : ℂ) * (-(S : ℂ)) = 0
      from by push_cast; field_simp [hS0]; ring, zero_pow (by omega)]
  have hnot_bnd : (-(S : ℂ)) ∉ stabilityBoundaryPoly (diskStabilityPolyOne S) := by
    rw [mem_stabilityBoundaryPoly_iff, heval, norm_zero]; norm_num
  have hnot_root : (-(S : ℂ)) ∉ (Polynomial.lowerDegreePoly (diskPseudoExtrema (S : ℝ) S)).roots :=
    fun hr ↦ hnot_bnd
      ((mem_roots_lowerDegreePoly_diskPseudoExtrema_one_mem_stabilityBoundaryPoly hS1).2 _ hr).2
  exact ⟨hmem, hflt, hnot_root, hnot_bnd, heval, chebyPosRealPart_zero (S : ℝ) S,
    chebyPosRealPart_half (S : ℝ) hS1 hEven⟩

end FirstOrderDisk

section SecondOrderDisk

/-- Second-order disk-optimal stability polynomial
`((S - 1) / S) * (1 + z / (S - 1)) ^ S + 1 / S`. -/
noncomputable def diskStabilityPolyTwo (S : ℕ) : Polynomial ℝ :=
  Polynomial.C (((S : ℝ) - 1) / S) * (1 + Polynomial.C (((S : ℝ) - 1)⁻¹) * Polynomial.X) ^ S +
    Polynomial.C ((S : ℝ)⁻¹)
/-- Definitional equality for `diskStabilityPolyTwo`. -/
lemma diskStabilityPolyTwo_def (S : ℕ) : diskStabilityPolyTwo S =
    Polynomial.C (((S : ℝ) - 1) / S) * (1 + Polynomial.C (((S : ℝ) - 1)⁻¹) * Polynomial.X) ^ S +
      Polynomial.C ((S : ℝ)⁻¹) := rfl

/-- Complex evaluation formula for `diskStabilityPolyTwo S`. -/
theorem eval_map_diskStabilityPolyTwo (S : ℕ) (z : ℂ) :
    ((diskStabilityPolyTwo S).map Complex.ofRealHom).eval z =
      ((((S : ℝ) - 1) / S : ℝ) : ℂ) * (1 + ((((S : ℝ) - 1)⁻¹ : ℝ) : ℂ) * z) ^ S +
        (((S : ℝ)⁻¹ : ℝ) : ℂ) := by
  simp [diskStabilityPolyTwo_def]

/-- For `2 ≤ S`, `diskStabilityPolyTwo S` has degree `S`. -/
theorem natDegree_diskStabilityPolyTwo {S : ℕ} (hS : 2 ≤ S) :
    (diskStabilityPolyTwo S).natDegree = S := by
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSm1 : (S : ℝ) - 1 ≠ 0 := (sub_one_pos hS).ne'
  have hmul_deg : (Polynomial.C (((S : ℝ) - 1) / S) *
      (1 + Polynomial.C (((S : ℝ) - 1)⁻¹) * Polynomial.X) ^ S).natDegree = S := by
    rw [Polynomial.natDegree_C_mul (div_ne_zero hSm1 hS0),
      natDegree_one_add_C_mul_X_pow (inv_ne_zero hSm1) S]
  rw [diskStabilityPolyTwo_def, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact hmul_deg
  · rw [Polynomial.natDegree_C, hmul_deg]; omega

/-- For `2 ≤ S`, `diskStabilityPolyTwo S` has exponential accuracy order `2`. -/
theorem hasExpAccuracyOrder_diskStabilityPolyTwo {S : ℕ} (hS : 2 ≤ S) :
    HasExpAccuracyOrder (diskStabilityPolyTwo S) 2 := by
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hSm1 : (S : ℝ) - 1 ≠ 0 := (sub_one_pos hS).ne'
  have hd1 : Polynomial.derivative (diskStabilityPolyTwo S) =
      Polynomial.C (((S : ℝ) - 1) / S * ((S : ℝ) * ((S : ℝ) - 1)⁻¹)) *
        (1 + Polynomial.C (((S : ℝ) - 1)⁻¹) * Polynomial.X) ^ (S - 1) := by
    rw [diskStabilityPolyTwo_def, Polynomial.derivative_add, Polynomial.derivative_C, add_zero,
      Polynomial.derivative_C_mul, deriv_one_add_C_mul_X_pow, ← mul_assoc, ← map_mul]
  intro j hj
  rcases show j = 0 ∨ j = 1 ∨ j = 2 by omega with rfl | rfl | rfl
  · rw [Polynomial.coeff_zero_eq_eval_zero, diskStabilityPolyTwo_def]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_one, Polynomial.eval_X, mul_zero, add_zero, one_pow, mul_one,
      Nat.factorial_zero, Nat.cast_one, div_one]; field_simp [hS0]; ring
  · rw [coeff_one_eq_eval_derivative_zero, hd1]
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
      Polynomial.eval_one, Polynomial.eval_X, mul_zero, add_zero, one_pow, mul_one,
      Nat.factorial_one, Nat.cast_one, div_one]; field_simp [hS0, hSm1]
  · have h2 : 2 * (diskStabilityPolyTwo S).coeff 2 = 1 := by
      rw [two_mul_coeff_two_eq_eval_derivative_two_zero, hd1, Polynomial.derivative_C_mul,
        deriv_one_add_C_mul_X_pow]
      simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_add,
        Polynomial.eval_one, Polynomial.eval_X, mul_zero, add_zero, one_pow, mul_one]
      rw [Nat.cast_sub (by omega), Nat.cast_one]; field_simp [hS0, hSm1]
    rw [show (2 : ℕ).factorial = 2 by decide]; linarith

/-- For `2 ≤ S`, `diskStabilityPolyTwo S` belongs to `stabilityPolynomialFamily S 2`. -/
theorem mem_stabilityPolynomialFamily_diskStabilityPolyTwo {S : ℕ} (hS : 2 ≤ S) :
    diskStabilityPolyTwo S ∈ stabilityPolynomialFamily S 2 :=
  (mem_stabilityPolynomialFamily_iff).mpr
    ⟨natDegree_diskStabilityPolyTwo hS, hasExpAccuracyOrder_diskStabilityPolyTwo hS⟩

/-- For `2 ≤ S`, `diskClosedBall ((S : ℝ) - 1) ⊆ stabilityRegionPoly (diskStabilityPolyTwo S)`. -/
theorem diskClosedBall_subset_stabilityRegionPoly_diskStabilityPolyTwo {S : ℕ} (hS : 2 ≤ S) :
    diskClosedBall ((S : ℝ) - 1) ⊆ stabilityRegionPoly (diskStabilityPolyTwo S) := by
  intro z hz; have hSpos : (0 : ℝ) < S := by positivity
  have hSm1 := sub_one_pos hS
  have hnorm : ‖1 + ((((S : ℝ) - 1)⁻¹ : ℝ) : ℂ) * z‖ ≤ 1 :=
    (norm_one_add_inv_mul_le_one_iff hSm1 z).mpr hz
  rw [mem_stabilityRegionPoly_iff, eval_map_diskStabilityPolyTwo]
  have htri := norm_add_le
    (((((S : ℝ) - 1) / S : ℝ) : ℂ) * (1 + ((((S : ℝ) - 1)⁻¹ : ℝ) : ℂ) * z) ^ S)
    (((S : ℝ)⁻¹ : ℝ) : ℂ)
  have h1 : ‖((((S : ℝ) - 1) / S : ℝ) : ℂ) * (1 + ((((S : ℝ) - 1)⁻¹ : ℝ) : ℂ) * z) ^ S‖ ≤
      ((S : ℝ) - 1) / S := by
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg hSm1.le hSpos.le)]
    exact mul_le_of_le_one_right (div_nonneg hSm1.le hSpos.le) (pow_le_one₀ (norm_nonneg _) hnorm)
  have h2 : ‖(((S : ℝ)⁻¹ : ℝ) : ℂ)‖ = (S : ℝ)⁻¹ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hSpos.le)]
  have hsum : ((S : ℝ) - 1) / S + (S : ℝ)⁻¹ = 1 := by field_simp [hSpos.ne']; ring
  linarith

/-- For `2 ≤ S`, `diskArcPoint ((S : ℝ) - 1) S j sgn` lies on
`stabilityBoundaryPoly (diskStabilityPolyTwo S)`. -/
theorem diskArcPoint_mem_stabilityBoundaryPoly_diskStabilityPolyTwo {S : ℕ} (hS : 2 ≤ S)
    (j : ℕ) (sgn : Bool) :
    diskArcPoint ((S : ℝ) - 1) S j sgn ∈ stabilityBoundaryPoly (diskStabilityPolyTwo S) := by
  have hS0 : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [mem_stabilityBoundaryPoly_iff, eval_map_diskStabilityPolyTwo,
    one_add_inv_mul_diskArcPoint_pow (sub_one_pos hS).ne' (by omega) j sgn, mul_one]
  have heq : ((((S : ℝ) - 1) / S : ℝ) : ℂ) + (((S : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
    push_cast; field_simp [hS0]; ring
  rw [heq, norm_one]

/-- Factorization of `diskStabilityPolyTwo S` via `diskPseudoExtrema ((S : ℝ) - 1) S` (`2 ≤ S`). -/
theorem realFactorizedStabilityPoly_diskPseudoExtrema_two {S : ℕ} (hS : 2 ≤ S) :
    Polynomial.realFactorizedStabilityPoly (diskPseudoExtrema ((S : ℝ) - 1) S) =
      diskStabilityPolyTwo S := by
  have hS0 : (S : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [realFactorizedStabilityPoly_diskPseudoExtrema (sub_one_pos hS) (by omega),
    show 1 - ((S : ℝ) - 1) / S = (S : ℝ)⁻¹ from by field_simp [hS0]; ring,
    diskStabilityPolyTwo_def]

/-- For `2 ≤ S`, `diskPseudoExtrema ((S : ℝ) - 1) S` is admissible for `(S, 2)`. -/
theorem isAdmissiblePseudoExtrema_diskPseudoExtrema_two {S : ℕ} (hS : 2 ≤ S) :
    IsAdmissiblePseudoExtrema S 2 (diskPseudoExtrema ((S : ℝ) - 1) S) :=
  (isAdmissiblePseudoExtrema_iff_realFactorized (by omega) (by decide)).mpr
    ⟨card_diskPseudoExtrema ((S : ℝ) - 1) S,
      fun _ hw ↦ ne_zero_of_mem_diskPseudoExtrema (sub_one_pos hS) hw,
      map_star_diskPseudoExtrema ((S : ℝ) - 1) S,
      by rw [realFactorizedStabilityPoly_diskPseudoExtrema_two hS]
         exact mem_stabilityPolynomialFamily_diskStabilityPolyTwo hS⟩

/-- Root-boundary characterization for `diskStabilityPolyTwo S` (`2 ≤ S`): the roots of
`lowerDegreePoly (diskPseudoExtrema ((S : ℝ) - 1) S)` are `diskPseudoExtrema ((S : ℝ) - 1) S`,
all evaluate to `1`, and all lie on `stabilityBoundaryPoly (diskStabilityPolyTwo S)`. -/
theorem mem_roots_lowerDegreePoly_diskPseudoExtrema_two_mem_stabilityBoundaryPoly {S : ℕ}
    (hS : 2 ≤ S) :
    (Polynomial.lowerDegreePoly (diskPseudoExtrema ((S : ℝ) - 1) S)).roots =
        diskPseudoExtrema ((S : ℝ) - 1) S ∧
      ∀ z ∈ (Polynomial.lowerDegreePoly (diskPseudoExtrema ((S : ℝ) - 1) S)).roots,
        ((diskStabilityPolyTwo S).map Complex.ofRealHom).eval z = 1 ∧
          z ∈ stabilityBoundaryPoly (diskStabilityPolyTwo S) :=
  mem_roots_lowerDegreePoly_boundary_of_eq
    (fun _ hw ↦ ne_zero_of_mem_diskPseudoExtrema (sub_one_pos hS) hw)
    (map_star_diskPseudoExtrema ((S : ℝ) - 1) S)
    (realFactorizedStabilityPoly_diskPseudoExtrema_two hS)

/-- Equal arc-length angle spacing `2 * π / S` on the circle centered at `(-(S - 1), 0)` for
`diskStabilityPolyTwo S` (`2 ≤ S`), with the `0`-crossing gap having double angle `4 * π / S`. -/
theorem diskPseudoExtrema_two_equal_angle_spacing {S : ℕ} (hS : 2 ≤ S) :
    (∀ j : ℕ, diskArcPoint ((S : ℝ) - 1) S (j + 1) true + (((S : ℝ) - 1 : ℝ) : ℂ) =
      (diskArcPoint ((S : ℝ) - 1) S j true + (((S : ℝ) - 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((2 * Real.pi / S : ℝ) : ℂ))) ∧
    (∀ j : ℕ, ‖diskArcPoint ((S : ℝ) - 1) S (j + 1) true - diskArcPoint ((S : ℝ) - 1) S j true‖ =
      2 * ((S : ℝ) - 1) * Real.sin (Real.pi / S)) ∧
    (diskArcPoint ((S : ℝ) - 1) S 1 true + (((S : ℝ) - 1 : ℝ) : ℂ) =
      (diskArcPoint ((S : ℝ) - 1) S 1 false + (((S : ℝ) - 1 : ℝ) : ℂ)) *
        Complex.exp (Complex.I * ((4 * Real.pi / S : ℝ) : ℂ))) := by
  refine ⟨fun j ↦ diskArcPoint_succ_add_eq ((S : ℝ) - 1) (by omega) j,
    fun j ↦ dist_diskArcPoint_succ (sub_one_pos hS).le (by omega) j, ?_⟩
  rw [diskArcPoint_add_eq_mul_exp, diskArcPoint_add_eq_mul_exp,
    mul_assoc (((S : ℝ) - 1 : ℝ) : ℂ), ← Complex.exp_add]
  congr 2; have hS0 : (S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [ite_true, Bool.false_eq_true, ite_false, one_mul, Nat.cast_one, mul_one]
  push_cast; field_simp [hS0]; ring

/-- For even `S ≥ 2`, the unique purely real pseudo-extremum of `diskStabilityPolyTwo S` is
`-2 * (S - 1)`, whereas `-(S - 1)` is not a root of `lowerDegreePoly` and evaluates under
`diskStabilityPolyTwo S` to `1 / S` (norm `1 / S ≠ 1`), so
`-(S - 1) ∉ stabilityBoundaryPoly (diskStabilityPolyTwo S)`. -/
theorem erratum_remarkTwo_even_diskStabilityPolyTwo {S : ℕ} (hS : 2 ≤ S) (hEven : Even S) :
    (-2 * (((S : ℝ) - 1 : ℝ) : ℂ)) ∈ diskPseudoExtrema ((S : ℝ) - 1) S ∧
      (diskPseudoExtrema ((S : ℝ) - 1) S).filter (fun w : ℂ ↦ w.im = 0) =
        {(-2 * (((S : ℝ) - 1 : ℝ) : ℂ))} ∧
      (-(((S : ℝ) - 1 : ℝ) : ℂ)) ∉
        (Polynomial.lowerDegreePoly (diskPseudoExtrema ((S : ℝ) - 1) S)).roots ∧
      ((diskStabilityPolyTwo S).map Complex.ofRealHom).eval (-(((S : ℝ) - 1 : ℝ) : ℂ)) =
        (((S : ℝ)⁻¹ : ℝ) : ℂ) ∧
      ‖((diskStabilityPolyTwo S).map Complex.ofRealHom).eval
        (-(((S : ℝ) - 1 : ℝ) : ℂ))‖ = (S : ℝ)⁻¹ ∧
      ‖((diskStabilityPolyTwo S).map Complex.ofRealHom).eval
        (-(((S : ℝ) - 1 : ℝ) : ℂ))‖ ≠ 1 ∧
      (-(((S : ℝ) - 1 : ℝ) : ℂ)) ∉ stabilityBoundaryPoly (diskStabilityPolyTwo S) := by
  have hS1 : 1 ≤ S := by omega
  have hSpos : (0 : ℝ) < S := by positivity
  have hSm1 := sub_one_pos hS
  have hmem : (-2 * (((S : ℝ) - 1 : ℝ) : ℂ)) ∈ diskPseudoExtrema ((S : ℝ) - 1) S := by
    rw [mem_diskPseudoExtrema_iff]; exact Or.inr ⟨hS1, hEven, by push_cast; ring⟩
  have hflt : (diskPseudoExtrema ((S : ℝ) - 1) S).filter (fun w : ℂ ↦ w.im = 0) =
      {(-2 * (((S : ℝ) - 1 : ℝ) : ℂ))} := by
    simpa [mul_comm] using filter_im_eq_zero_diskPseudoExtrema_even hSm1 hS1 hEven
  have heval : ((diskStabilityPolyTwo S).map Complex.ofRealHom).eval
      (-(((S : ℝ) - 1 : ℝ) : ℂ)) = (((S : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [eval_map_diskStabilityPolyTwo]
    have h1 : (1 : ℂ) + ((((S : ℝ) - 1)⁻¹ : ℝ) : ℂ) * (-(((S : ℝ) - 1 : ℝ) : ℂ)) = 0 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, mul_neg, inv_mul_cancel₀ hSm1.ne',
        Complex.ofReal_neg, Complex.ofReal_one]; norm_num
    rw [h1, zero_pow (by omega), mul_zero, zero_add]
  have hnorm : ‖((diskStabilityPolyTwo S).map Complex.ofRealHom).eval
      (-(((S : ℝ) - 1 : ℝ) : ℂ))‖ = (S : ℝ)⁻¹ := by
    rw [heval, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hSpos)]
  have hne1 : ‖((diskStabilityPolyTwo S).map Complex.ofRealHom).eval
      (-(((S : ℝ) - 1 : ℝ) : ℂ))‖ ≠ 1 := by
    rw [hnorm]; have h2 : (2 : ℝ) ≤ S := by exact_mod_cast hS
    exact (inv_lt_one_of_one_lt₀ (by linarith)).ne
  have hnot_bnd : (-(((S : ℝ) - 1 : ℝ) : ℂ)) ∉ stabilityBoundaryPoly (diskStabilityPolyTwo S) := by
    rw [mem_stabilityBoundaryPoly_iff]; exact hne1
  have hnot_root : (-(((S : ℝ) - 1 : ℝ) : ℂ)) ∉
      (Polynomial.lowerDegreePoly (diskPseudoExtrema ((S : ℝ) - 1) S)).roots :=
    fun hr ↦ hnot_bnd
      ((mem_roots_lowerDegreePoly_diskPseudoExtrema_two_mem_stabilityBoundaryPoly hS).2 _ hr).2
  exact ⟨hmem, hflt, hnot_root, heval, hnorm, hne1, hnot_bnd⟩

/-- Concrete even-degree witness (`S = 12`, radius `11`) for `diskStabilityPolyTwo`. -/
theorem witness_diskStabilityPolyTwo_twelve :
    (diskPseudoExtrema 11 12).card = 11 ∧ (diskPseudoExtrema 11 12).Nodup ∧
      IsAdmissiblePseudoExtrema 12 2 (diskPseudoExtrema 11 12) ∧
      Polynomial.realFactorizedStabilityPoly (diskPseudoExtrema 11 12) =
        diskStabilityPolyTwo 12 ∧
      diskClosedBall 11 ⊆ stabilityRegionPoly (diskStabilityPolyTwo 12) ∧
      (diskPseudoExtrema 11 12).filter (fun w : ℂ ↦ w.im = 0) = {(-22 : ℂ)} ∧
      ((diskPseudoExtrema 11 12).filter (fun w : ℂ ↦ w.im ≠ 0)).card = 10 ∧
      (Finset.Icc 1 ((12 - 1) / 2)).card = 5 := by
  have hr : ((12 : ℕ) : ℝ) - 1 = 11 := by norm_num
  have hreal : (diskPseudoExtrema 11 12).filter (fun w : ℂ ↦ w.im = 0) = {(-22 : ℂ)} := by
    simpa using (filter_im_eq_zero_diskPseudoExtrema_even (r := 11) (S := 12) (by norm_num)
      (by decide) (by decide)).trans (by norm_num)
  exact ⟨card_diskPseudoExtrema 11 12, nodup_diskPseudoExtrema (by norm_num) (by decide),
    hr ▸ isAdmissiblePseudoExtrema_diskPseudoExtrema_two (S := 12) (by decide),
    hr ▸ realFactorizedStabilityPoly_diskPseudoExtrema_two (S := 12) (by decide),
    hr ▸ diskClosedBall_subset_stabilityRegionPoly_diskStabilityPolyTwo (S := 12) (by decide),
    hreal, card_filter_im_ne_zero_diskPseudoExtrema_even (r := 11) (by norm_num) (by decide)
      (by decide), by decide⟩

/-- Concrete odd-degree witness (`S = 13`, radius `12`) for `diskStabilityPolyTwo`. -/
theorem witness_diskStabilityPolyTwo_thirteen :
    (diskPseudoExtrema 12 13).card = 12 ∧ (diskPseudoExtrema 12 13).Nodup ∧
      IsAdmissiblePseudoExtrema 13 2 (diskPseudoExtrema 12 13) ∧
      Polynomial.realFactorizedStabilityPoly (diskPseudoExtrema 12 13) =
        diskStabilityPolyTwo 13 ∧
      diskClosedBall 12 ⊆ stabilityRegionPoly (diskStabilityPolyTwo 13) ∧
      (diskPseudoExtrema 12 13).filter (fun w : ℂ ↦ w.im = 0) = 0 ∧
      ((diskPseudoExtrema 12 13).filter (fun w : ℂ ↦ w.im ≠ 0)).card = 12 ∧
      (Finset.Icc 1 ((13 - 1) / 2)).card = 6 := by
  have hr : ((13 : ℕ) : ℝ) - 1 = 12 := by norm_num
  exact ⟨card_diskPseudoExtrema 12 13, nodup_diskPseudoExtrema (by norm_num) (by decide),
    hr ▸ isAdmissiblePseudoExtrema_diskPseudoExtrema_two (S := 13) (by decide),
    hr ▸ realFactorizedStabilityPoly_diskPseudoExtrema_two (S := 13) (by decide),
    hr ▸ diskClosedBall_subset_stabilityRegionPoly_diskStabilityPolyTwo (S := 13) (by decide),
    filter_im_eq_zero_diskPseudoExtrema_odd (r := 12) (by norm_num) (by decide),
    card_filter_im_ne_zero_diskPseudoExtrema_odd (r := 12) (by norm_num) (by decide), by decide⟩

end SecondOrderDisk

end NumericalAnalysis

end Papers.arxiv_2402_12140
