module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-François Marckert, Ludovic Morin, "The
   Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor", arXiv:2411.08456 (v2),
   https://arxiv.org/abs/2411.08456. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Prod
public import Papers.arxiv_2411_08456.Defs

/-!
# Standard Tetrahedron Geometry, Dirichlet Integrals, and Measure Parameterization

This module establishes the geometric and measure-theoretic preliminaries for Section 4.2 of
Marckert and Morin, *The Sylvester question in $\mathbb{R}^d$: convex sets with a flat floor*
(`arXiv:2411.08456v2`, `arkiv_version.tex:955-1109`):

- Coordinate characterizations `stdTetra_eq_set` and `stdTetraFloor_eq_set` of `stdTetra` and
  `stdTetraFloor`.
- Beta and 2D simplex Dirichlet integrals `beta_nat_integral`, `simplex_integral_pow`, and
  `setIntegral_tetraBase2D_pow`.
- The parameterization `tetraParam : Δ_2 × [0, 1] → stdTetra`, its pushforward identity
  `map_tetraParam`, and `volume_stdTetra : volume stdTetra = 1`.
- Interior-measure invariance `volume_interior_of_isCompact_convex`,
  `uniformMeasureOn_interior_eq`, and `Q_interior_eq` for compact convex sets.
-/

namespace Papers.arxiv_2411_08456

open MeasureTheory Set Filter Topology
open scoped ENNReal BigOperators RealInnerProductSpace

public section

/-! ### Top height, floor-to-top projection, and coordinate characterizations -/

/-- Height `h(x, y) = 6 (1 - (x + y))` of the top face `BCD` of `stdTetra` above `(x, y, 0)`. -/
def tetraTopHeight (x y : ℝ) : ℝ :=
  6 * (1 - (x + y))

theorem tetraTopHeight_def (x y : ℝ) :
    tetraTopHeight x y = 6 * (1 - (x + y)) := by rfl

/-- Floor-to-top projection `π_t(x, y, 0) = (x, y, h(x, y))` onto the top triangle `BCD`. -/
noncomputable def tetraTopProj (x y : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x, y, tetraTopHeight x y]

theorem tetraTopProj_def (x y : ℝ) :
    tetraTopProj x y = WithLp.toLp 2 ![x, y, tetraTopHeight x y] := by rfl

@[simp]
theorem tetraTopProj_zero (x y : ℝ) : tetraTopProj x y 0 = x := by
  simp [tetraTopProj]

@[simp]
theorem tetraTopProj_one (x y : ℝ) : tetraTopProj x y 1 = y := by
  simp [tetraTopProj]

@[simp]
theorem tetraTopProj_two (x y : ℝ) : tetraTopProj x y 2 = tetraTopHeight x y := by
  simp [tetraTopProj]

/-- The 2D triangular base `Δ_2 = {(x, y) : 0 ≤ x, 0 ≤ y, x + y ≤ 1}`. -/
def tetraBase2D : Set (ℝ × ℝ) :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1}

@[simp]
theorem mem_tetraBase2D_iff (p : ℝ × ℝ) :
    p ∈ tetraBase2D ↔ 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 1 := by rfl

/-- The open 2D triangular base `{(x, y) : 0 < x, 0 < y, x + y < 1}`. -/
def tetraBase2DInterior : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

@[simp]
theorem mem_tetraBase2DInterior_iff (p : ℝ × ℝ) :
    p ∈ tetraBase2DInterior ↔ 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1 := by rfl

private theorem mem_convexHull_four {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c d : E} {w0 w1 w2 w3 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2) (hw3 : 0 ≤ w3)
    (hsum : w0 + w1 + w2 + w3 = 1) :
    w0 • a + w1 • b + w2 • c + w3 • d ∈ convexHull ℝ ({a, b, c, d} : Set E) := by
  let w : Fin 4 → ℝ := ![w0, w1, w2, w3]
  let pts : Fin 4 → E := ![a, b, c, d]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> simpa [w]
  have h2 : ∑ i ∈ (Finset.univ : Finset (Fin 4)), w i = 1 := by
    simp [Fin.sum_univ_four, w]
    linarith
  have h3 : ∀ i ∈ (Finset.univ : Finset (Fin 4)),
      pts i ∈ convexHull ℝ ({a, b, c, d} : Set E) := by
    intro i _
    apply subset_convexHull ℝ
    fin_cases i <;> simp [pts]
  have hmem := (convex_convexHull ℝ ({a, b, c, d} : Set E)).sum_mem h1 h2 h3
  simpa [Fin.sum_univ_four, w, pts, add_assoc] using hmem

private theorem mem_convexHull_three {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a b c : E} {w0 w1 w2 : ℝ}
    (hw0 : 0 ≤ w0) (hw1 : 0 ≤ w1) (hw2 : 0 ≤ w2)
    (hsum : w0 + w1 + w2 = 1) :
    w0 • a + w1 • b + w2 • c ∈ convexHull ℝ ({a, b, c} : Set E) := by
  let w : Fin 3 → ℝ := ![w0, w1, w2]
  let pts : Fin 3 → E := ![a, b, c]
  have h1 : ∀ i ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ w i := by
    intro i _
    fin_cases i <;> simpa [w]
  have h2 : ∑ i ∈ (Finset.univ : Finset (Fin 3)), w i = 1 := by
    simp [Fin.sum_univ_three, w]
    linarith
  have h3 : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
      pts i ∈ convexHull ℝ ({a, b, c} : Set E) := by
    intro i _
    apply subset_convexHull ℝ
    fin_cases i <;> simp [pts]
  have hmem := (convex_convexHull ℝ ({a, b, c} : Set E)).sum_mem h1 h2 h3
  simpa [Fin.sum_univ_three, w, pts, add_assoc] using hmem

/-- Explicit coordinate characterization of `stdTetra` (`arkiv_version.tex:957-960`). -/
theorem stdTetra_eq_set :
    stdTetra = {p : EuclideanSpace ℝ (Fin 3) |
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 ∧ 0 ≤ p 2 ∧ p 2 ≤ tetraTopHeight (p 0) (p 1)} := by
  apply Set.Subset.antisymm
  · rw [stdTetra_def]
    refine convexHull_min ?_ ?_
    · rintro p (rfl | rfl | rfl | rfl) <;>
        simp [tetraA_def, tetraB_def, tetraC_def, tetraD_def, tetraTopHeight]
    · intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        tetraTopHeight] at hp hq ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · intro p hp
    simp only [Set.mem_ofPred_eq, tetraTopHeight] at hp
    rcases hp with ⟨hp0, hp1, hp01, hp2, hp2h⟩
    rw [stdTetra_def]
    have hw0 : 0 ≤ 1 - p 0 - p 1 - p 2 / 6 := by linarith
    have hw3 : 0 ≤ p 2 / 6 := by linarith
    have hsum : (1 - p 0 - p 1 - p 2 / 6) + p 0 + p 1 + p 2 / 6 = 1 := by ring
    have hcomb := mem_convexHull_four (a := tetraA) (b := tetraB) (c := tetraC) (d := tetraD)
      hw0 hp0 hp1 hw3 hsum
    have heq : (1 - p 0 - p 1 - p 2 / 6) • tetraA + p 0 • tetraB + p 1 • tetraC +
        (p 2 / 6) • tetraD = p := by
      ext i
      fin_cases i <;> simp [tetraA_def, tetraB_def, tetraC_def, tetraD_def]
    rwa [heq] at hcomb

/-- Explicit coordinate characterization of `stdTetraFloor` (`arkiv_version.tex:958`). -/
theorem stdTetraFloor_eq_set :
    stdTetraFloor = {p : EuclideanSpace ℝ (Fin 3) |
      0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 1 ∧ p 2 = 0} := by
  apply Set.Subset.antisymm
  · rw [stdTetraFloor_def]
    refine convexHull_min ?_ ?_
    · rintro p (rfl | rfl | rfl) <;> simp [tetraA_def, tetraB_def, tetraC_def]
    · intro p hp q hq a b ha hb hab
      simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hp hq ⊢
      refine ⟨by nlinarith, by nlinarith, by nlinarith, by rw [hp.2.2.2, hq.2.2.2]; ring⟩
  · intro p hp
    simp only [Set.mem_ofPred_eq] at hp
    rcases hp with ⟨hp0, hp1, hp01, hp2⟩
    rw [stdTetraFloor_def]
    have hw0 : 0 ≤ 1 - p 0 - p 1 := by linarith
    have hsum : (1 - p 0 - p 1) + p 0 + p 1 = 1 := by ring
    have hcomb := mem_convexHull_three (a := tetraA) (b := tetraB) (c := tetraC)
      hw0 hp0 hp1 hsum
    have heq : (1 - p 0 - p 1) • tetraA + p 0 • tetraB + p 1 • tetraC = p := by
      ext i
      fin_cases i <;> simp [tetraA_def, tetraB_def, tetraC_def, hp2]
    rwa [heq] at hcomb

theorem isCompact_stdTetra : IsCompact stdTetra := by
  rw [stdTetra_def]
  exact isCompact_convexHull_of_isCompact (by simp)

theorem isCompact_stdTetraFloor : IsCompact stdTetraFloor := by
  rw [stdTetraFloor_def]
  exact isCompact_convexHull_of_isCompact (by simp)

theorem measurableSet_stdTetra : MeasurableSet stdTetra :=
  isCompact_stdTetra.isClosed.measurableSet

theorem isCompact_tetraBase2D : IsCompact tetraBase2D := by
  have hcl : IsClosed tetraBase2D := by
    have h1 : IsClosed {p : ℝ × ℝ | 0 ≤ p.1} := isClosed_le continuous_const continuous_fst
    have h2 : IsClosed {p : ℝ × ℝ | 0 ≤ p.2} := isClosed_le continuous_const continuous_snd
    have h3 : IsClosed {p : ℝ × ℝ | p.1 + p.2 ≤ 1} :=
      isClosed_le (continuous_fst.add continuous_snd) continuous_const
    exact h1.inter (h2.inter h3)
  have hsub : tetraBase2D ⊆ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 := by
    intro p hp
    exact ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  exact (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hcl hsub

theorem measurableSet_tetraBase2D : MeasurableSet tetraBase2D :=
  isCompact_tetraBase2D.isClosed.measurableSet

theorem isOpen_tetraBase2DInterior : IsOpen tetraBase2DInterior := by
  have h1 : IsOpen {p : ℝ × ℝ | 0 < p.1} := isOpen_lt continuous_const continuous_fst
  have h2 : IsOpen {p : ℝ × ℝ | 0 < p.2} := isOpen_lt continuous_const continuous_snd
  have h3 : IsOpen {p : ℝ × ℝ | p.1 + p.2 < 1} :=
    isOpen_lt (continuous_fst.add continuous_snd) continuous_const
  exact h1.inter (h2.inter h3)

theorem tetraBase2DInterior_subset : tetraBase2DInterior ⊆ tetraBase2D := by
  intro p hp
  exact ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩

theorem volume_tetraBase2D_sdiff_interior :
    volume (tetraBase2D \ tetraBase2DInterior) = 0 := by
  have hsub : tetraBase2D \ tetraBase2DInterior ⊆
      ({p : ℝ × ℝ | p.1 = 0} ∪ {p : ℝ × ℝ | p.2 = 0}) ∪ {p : ℝ × ℝ | p.1 + p.2 = 1} := by
    intro p ⟨hp, hnot⟩
    simp only [mem_tetraBase2D_iff] at hp
    simp only [mem_tetraBase2DInterior_iff] at hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    by_cases h1 : p.1 = 0
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : p.2 = 0
      · exact Or.inl (Or.inr h2)
      · right
        have h1' : 0 < p.1 := lt_of_le_of_ne hp.1 (Ne.symm h1)
        have h2' : 0 < p.2 := lt_of_le_of_ne hp.2.1 (Ne.symm h2)
        have h3 : ¬ p.1 + p.2 < 1 := fun h => hnot ⟨h1', h2', h⟩
        linarith [hp.2.2]
  refine measure_mono_null hsub ?_
  have hz1 : volume ({p : ℝ × ℝ | p.1 = 0} : Set (ℝ × ℝ)) = 0 := by
    have heq : ({p : ℝ × ℝ | p.1 = 0} : Set (ℝ × ℝ)) = ({0} : Set ℝ) ×ˢ Set.univ := by
      ext p; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hz2 : volume ({p : ℝ × ℝ | p.2 = 0} : Set (ℝ × ℝ)) = 0 := by
    have heq : ({p : ℝ × ℝ | p.2 = 0} : Set (ℝ × ℝ)) = Set.univ ×ˢ ({0} : Set ℝ) := by
      ext p; simp
    rw [heq, Measure.volume_eq_prod, Measure.prod_prod]
    simp
  have hz3 : volume ({p : ℝ × ℝ | p.1 + p.2 = 1} : Set (ℝ × ℝ)) = 0 := by
    have hm : MeasurableSet ({p : ℝ × ℝ | p.1 + p.2 = 1} : Set (ℝ × ℝ)) :=
      (isClosed_eq (continuous_fst.add continuous_snd) continuous_const).measurableSet
    rw [Measure.volume_eq_prod, Measure.prod_apply hm]
    have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 1}) = 0 := by
      intro x
      have hset : Prod.mk x ⁻¹' {p : ℝ × ℝ | p.1 + p.2 = 1} = ({1 - x} : Set ℝ) := by
        ext y
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor <;> intro h <;> linarith
      rw [hset]
      simp
    simp_rw [hslice]
    simp
  exact measure_union_null (measure_union_null hz1 hz2) hz3

/-! ### Beta and 2D simplex Dirichlet integrals (`arkiv_version.tex:1034-1040, 1084-1096`) -/

/-- Beta integral for natural exponents: `∫_0^1 t^m (1 - t)^n dt = m! n! / (m + n + 1)!`. -/
theorem beta_nat_integral (m n : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ n =
      ((Nat.factorial m : ℝ) * (Nat.factorial n : ℝ)) / (Nat.factorial (m + n + 1) : ℝ) := by
  induction n generalizing m with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, add_zero,
      Nat.factorial_succ, Nat.cast_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m),
      sub_zero]
    have hm : (Nat.factorial m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hm]
    push_cast
    ring
  | succ n ih =>
    let u : ℝ → ℝ := fun t => (1 - t) ^ (n + 1)
    let u' : ℝ → ℝ := fun t => -(((n + 1 : ℕ) : ℝ) * (1 - t) ^ n)
    let v : ℝ → ℝ := fun t => t ^ (m + 1) / ((m + 1 : ℕ) : ℝ)
    let v' : ℝ → ℝ := fun t => t ^ m
    have hu : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt u (u' t) t := by
      intro t _
      have h1 : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      have h2 := h1.pow (n + 1)
      convert h2 using 1
      dsimp only [u']
      push_cast
      ring
    have hv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt v (v' t) t := by
      intro t _
      have h1 := (hasDerivAt_pow (m + 1) t).div_const ((m + 1 : ℕ) : ℝ)
      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      convert h1 using 1
      dsimp only [v']
      rw [Nat.add_sub_cancel]
      field_simp [hm1]
    have hu'_int : IntervalIntegrable u' volume 0 1 :=
      (by fun_prop : Continuous u').intervalIntegrable 0 1
    have hv'_int : IntervalIntegrable v' volume 0 1 :=
      (by fun_prop : Continuous v').intervalIntegrable 0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul hu hv hu'_int hv'_int
    have hlhs : ∫ t in (0 : ℝ)..1, t ^ m * (1 - t) ^ (n + 1) =
        ∫ t in (0 : ℝ)..1, u t * v' t := by
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [u, v']
      ring
    rw [hlhs, hibp]
    have hbnd : u 1 * v 1 - u 0 * v 0 = 0 := by
      simp [u, v, zero_pow (Nat.succ_ne_zero _)]
    rw [hbnd, zero_sub]
    have hrhs : ∫ t in (0 : ℝ)..1, u' t * v t =
        -(((n + 1 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) *
          ∫ t in (0 : ℝ)..1, t ^ (m + 1) * (1 - t) ^ n := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun t _ => ?_
      dsimp only [u', v]
      ring
    rw [hrhs, neg_mul, neg_neg, ih (m + 1)]
    have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hfac : (Nat.factorial (m + 1 + n + 1) : ℝ) =
        (Nat.factorial (m + (n + 1) + 1) : ℝ) := by
      congr 2; omega
    rw [hfac, Nat.factorial_succ m, Nat.factorial_succ n]
    push_cast
    field_simp [hm1]

/-- Dirichlet integral on the 2D standard simplex:
`∫_0^1 ∫_0^{1-x} x^a y^b (1 - x - y)^c dy dx = a! b! c! / (a + b + c + 2)!`. -/
theorem simplex_integral_pow (a b c : ℕ) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b * (1 - x - y) ^ c =
      ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial c : ℝ)) /
        (Nat.factorial (a + b + c + 2) : ℝ) := by
  have hinner : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b * (1 - x - y) ^ c =
        x ^ a * (1 - x) ^ (b + c + 1) *
          (((Nat.factorial b : ℝ) * (Nat.factorial c : ℝ)) /
            (Nat.factorial (b + c + 1) : ℝ)) := by
    intro x hx
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
    have hpull : ∫ y in (0 : ℝ)..(1 - x), x ^ a * y ^ b * (1 - x - y) ^ c =
        x ^ a * ∫ y in (0 : ℝ)..(1 - x), y ^ b * (1 - x - y) ^ c := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun y _ => ?_
      ring
    rw [hpull]
    by_cases h1x : 1 - x = 0
    · rw [h1x, intervalIntegral.integral_same, zero_pow (Nat.succ_ne_zero _)]
      ring
    · have hsub := intervalIntegral.integral_comp_mul_left
        (f := fun y : ℝ => y ^ b * (1 - x - y) ^ c) (a := 0) (b := 1) h1x
      simp only [mul_zero, mul_one] at hsub
      have hsub' : ∫ y in (0 : ℝ)..(1 - x), y ^ b * (1 - x - y) ^ c =
          (1 - x) * ∫ s in (0 : ℝ)..1, ((1 - x) * s) ^ b * (1 - x - (1 - x) * s) ^ c := by
        have h := congrArg ((1 - x) * ·) hsub
        simpa [← mul_assoc, mul_inv_cancel₀ h1x] using h.symm
      rw [hsub']
      have hfactor : ∫ s in (0 : ℝ)..1, ((1 - x) * s) ^ b * (1 - x - (1 - x) * s) ^ c =
          (1 - x) ^ (b + c) * ∫ s in (0 : ℝ)..1, s ^ b * (1 - s) ^ c := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun s _ => ?_
        have h1 : 1 - x - (1 - x) * s = (1 - x) * (1 - s) := by ring
        rw [h1, mul_pow, mul_pow, pow_add]
        ring
      rw [hfactor, beta_nat_integral b c]
      rw [show b + c + 1 = (b + c) + 1 by omega, pow_succ]
      ring
  rw [intervalIntegral.integral_congr hinner, intervalIntegral.integral_mul_const,
    beta_nat_integral a (b + c + 1)]
  have hbc : (Nat.factorial (b + c + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsum : a + (b + c + 1) + 1 = a + b + c + 2 := by omega
  rw [hsum]
  field_simp [hbc]

/-- Fubini conversion from a set integral over `tetraBase2D` to an iterated interval integral. -/
theorem setIntegral_tetraBase2D_eq_iterated (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    ∫ p in tetraBase2D, f p = ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..(1 - x), f (x, y) := by
  have hint : IntegrableOn f tetraBase2D volume :=
    hf.continuousOn.integrableOn_compact isCompact_tetraBase2D
  rw [← integral_indicator measurableSet_tetraBase2D]
  have hint_ind : Integrable (tetraBase2D.indicator f) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hint.integrable_indicator measurableSet_tetraBase2D
  rw [Measure.volume_eq_prod, integral_prod _ hint_ind]
  have houter : ∀ x : ℝ, (∫ y : ℝ, tetraBase2D.indicator f (x, y)) =
      (Set.Icc (0 : ℝ) 1).indicator (fun x => ∫ y in (0 : ℝ)..(1 - x), f (x, y)) x := by
    intro x
    by_cases hx : x ∈ Set.Icc (0 : ℝ) 1
    · rw [Set.indicator_of_mem hx]
      have hx1 : 0 ≤ 1 - x := by linarith [hx.2]
      have hslice : (fun y : ℝ => tetraBase2D.indicator f (x, y)) =
          (Set.Icc (0 : ℝ) (1 - x)).indicator (fun y => f (x, y)) := by
        funext y
        by_cases hy : y ∈ Set.Icc (0 : ℝ) (1 - x)
        · have hmem : (x, y) ∈ tetraBase2D := ⟨hx.1, hy.1, by linarith [hy.2]⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hy]
        · have hmem : (x, y) ∉ tetraBase2D := by
            intro hm; exact hy ⟨hm.2.1, by linarith [hm.2.2]⟩
          rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hy]
      rw [hslice, integral_indicator measurableSet_Icc,
        setIntegral_congr_set Ioc_ae_eq_Icc.symm, ← intervalIntegral.integral_of_le hx1]
    · rw [Set.indicator_of_notMem hx]
      have hzero : (fun y : ℝ => tetraBase2D.indicator f (x, y)) = 0 := by
        funext y
        have hmem : (x, y) ∉ tetraBase2D := by
          intro hm
          exact hx ⟨hm.1, by linarith [hm.2.1, hm.2.2]⟩
        simp [Set.indicator_of_notMem hmem]
      simp [hzero]
  simp_rw [houter]
  rw [integral_indicator measurableSet_Icc, setIntegral_congr_set Ioc_ae_eq_Icc.symm,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]

/-- Set-integral form of `simplex_integral_pow` over `tetraBase2D`. -/
theorem setIntegral_tetraBase2D_pow (a b c : ℕ) :
    ∫ p in tetraBase2D, p.1 ^ a * p.2 ^ b * (1 - p.1 - p.2) ^ c =
      ((Nat.factorial a : ℝ) * (Nat.factorial b : ℝ) * (Nat.factorial c : ℝ)) /
        (Nat.factorial (a + b + c + 2) : ℝ) := by
  rw [setIntegral_tetraBase2D_eq_iterated _ (by fun_prop)]
  exact simplex_integral_pow a b c

/-! ### Measure-preserving splitting of `ℝ^3`, parameterization, and `volume stdTetra = 1` -/

private noncomputable def coord3LinearEquiv :
    EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] (ℝ × ℝ) × ℝ where
  toFun p := ((p 0, p 1), p 2)
  invFun q := WithLp.toLp 2 ![q.1.1, q.1.2, q.2]
  left_inv p := by
    ext i
    fin_cases i <;> rfl
  right_inv q := by rfl
  map_add' p q := by
    apply Prod.ext
    · apply Prod.ext <;> simp
    · simp
  map_smul' c p := by
    apply Prod.ext
    · apply Prod.ext <;> simp
    · simp

/-- Measure-preserving continuous linear equivalence `ℝ^3 ≃L[ℝ] (ℝ × ℝ) × ℝ`. -/
noncomputable def coord3Equiv : EuclideanSpace ℝ (Fin 3) ≃L[ℝ] (ℝ × ℝ) × ℝ :=
  coord3LinearEquiv.toContinuousLinearEquiv

@[simp]
theorem coord3Equiv_apply (p : EuclideanSpace ℝ (Fin 3)) :
    coord3Equiv p = ((p 0, p 1), p 2) := by rfl

@[simp]
theorem coord3Equiv_symm_apply (q : (ℝ × ℝ) × ℝ) :
    coord3Equiv.symm q = WithLp.toLp 2 ![q.1.1, q.1.2, q.2] := by rfl

theorem volume_preserving_coord3Equiv :
    MeasurePreserving coord3Equiv volume volume := by
  have h1 := volume_preserving_splitLastEquiv (d := 3) (by decide)
  have h2 : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin 2) => (z 0, z 1)) volume volume := by
    have ha := PiLp.volume_preserving_ofLp (Fin 2)
    have hb := volume_preserving_finTwoArrow ℝ
    exact hb.comp ha
  have h3 := (h2.prod (MeasurePreserving.id (volume : Measure ℝ))).comp h1
  have hfun : (Prod.map (fun z : EuclideanSpace ℝ (Fin 2) => (z 0, z 1)) id ∘
      (splitLastEquiv (d := 3) (by decide))) = coord3Equiv := by
    funext x
    simp only [Function.comp_apply, splitLastEquiv_apply, Prod.map_apply, id_eq,
      initCoords_apply, lastCoord_apply, coord3Equiv_apply]
    rfl
  rw [← hfun, Measure.volume_eq_prod]
  exact h3

/-- Parameterization `((x, y), v) ↦ (x, y, v * h(x, y))` of `stdTetra` from `Δ_2 × [0, 1]`. -/
noncomputable def tetraParam (qv : (ℝ × ℝ) × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![qv.1.1, qv.1.2, qv.2 * tetraTopHeight qv.1.1 qv.1.2]

theorem tetraParam_def (qv : (ℝ × ℝ) × ℝ) :
    tetraParam qv = WithLp.toLp 2 ![qv.1.1, qv.1.2, qv.2 * tetraTopHeight qv.1.1 qv.1.2] := by
  rfl

theorem continuous_tetraParam : Continuous tetraParam := by
  have h : tetraParam = fun qv =>
      coord3Equiv.symm (qv.1, qv.2 * tetraTopHeight qv.1.1 qv.1.2) := by
    funext qv; rfl
  rw [h]
  refine coord3Equiv.symm.continuous.comp ?_
  refine continuous_fst.prodMk ?_
  unfold tetraTopHeight
  fun_prop

/-- The base probability measure `h(x, y) dx dy` on `tetraBase2D`. -/
noncomputable def tetraBaseMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict tetraBase2D).withDensity (fun p => ENNReal.ofReal (tetraTopHeight p.1 p.2))

theorem tetraBaseMeasure_def :
    tetraBaseMeasure =
      (volume.restrict tetraBase2D).withDensity
        (fun p => ENNReal.ofReal (tetraTopHeight p.1 p.2)) := by
  rfl

/-- The uniform probability measure on `[0, 1]`. -/
noncomputable def unitIntervalMeasure : Measure ℝ :=
  volume.restrict (Set.Icc (0 : ℝ) 1)

theorem unitIntervalMeasure_def :
    unitIntervalMeasure = volume.restrict (Set.Icc (0 : ℝ) 1) := by rfl

theorem isProbabilityMeasure_unitIntervalMeasure :
    IsProbabilityMeasure unitIntervalMeasure := by
  constructor
  simp [unitIntervalMeasure]

private theorem smul_map_mul_unitInterval {c : ℝ} (hc : 0 < c) :
    ENNReal.ofReal c • Measure.map (fun v : ℝ => v * c) unitIntervalMeasure =
      volume.restrict (Set.Icc (0 : ℝ) c) := by
  ext s hs
  have hm : Measurable fun v : ℝ => v * c := by fun_prop
  rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, unitIntervalMeasure,
    Measure.map_apply hm hs, Measure.restrict_apply (hm hs), Measure.restrict_apply hs]
  have hpre : (fun v : ℝ => v * c) ⁻¹' s ∩ Set.Icc (0 : ℝ) 1 =
      (fun v : ℝ => c • v) ⁻¹' (s ∩ Set.Icc (0 : ℝ) c) := by
    ext v
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Icc, smul_eq_mul, mul_comm c v]
    constructor
    · rintro ⟨hv1, hv0, hv2⟩
      exact ⟨hv1, by nlinarith, by nlinarith⟩
    · rintro ⟨hv1, hv0, hv2⟩
      exact ⟨hv1, by nlinarith, by nlinarith⟩
  rw [hpre, Measure.addHaar_preimage_smul volume (ne_of_gt hc)]
  simp only [Module.finrank_self, pow_one, abs_of_pos (inv_pos.mpr hc),
    ← mul_assoc, ← ENNReal.ofReal_mul (le_of_lt hc), mul_inv_cancel₀ (ne_of_gt hc),
    ENNReal.ofReal_one, one_mul]

/-- The pushforward of `tetraBaseMeasure ⊗ unitIntervalMeasure` under `tetraParam` is
`volume.restrict stdTetra` (`arkiv_version.tex:1003`). -/
theorem map_tetraParam :
    Measure.map tetraParam (tetraBaseMeasure.prod unitIntervalMeasure) =
      volume.restrict stdTetra := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  have hbase_fin : IsFiniteMeasure tetraBaseMeasure := by
    constructor
    rw [tetraBaseMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hle : ∀ p ∈ tetraBase2D, ENNReal.ofReal (tetraTopHeight p.1 p.2) ≤ ENNReal.ofReal 6 := by
      intro p hp
      apply ENNReal.ofReal_le_ofReal
      simp only [tetraTopHeight]
      linarith [hp.1, hp.2.1]
    calc ∫⁻ p in tetraBase2D, ENNReal.ofReal (tetraTopHeight p.1 p.2)
        ≤ ∫⁻ _ in tetraBase2D, ENNReal.ofReal 6 := setLIntegral_mono' measurableSet_tetraBase2D hle
      _ = ENNReal.ofReal 6 * volume tetraBase2D := by simp
      _ < ∞ := ENNReal.mul_lt_top (by simp) isCompact_tetraBase2D.measure_lt_top
  ext s hs
  rw [Measure.map_apply continuous_tetraParam.measurable hs]
  have hpre_meas : MeasurableSet (tetraParam ⁻¹' s) := continuous_tetraParam.measurable hs
  rw [Measure.prod_apply hpre_meas, tetraBaseMeasure,
    lintegral_withDensity_eq_lintegral_mul₀
      (by unfold tetraTopHeight; fun_prop :
        Measurable fun p : ℝ × ℝ => ENNReal.ofReal (tetraTopHeight p.1 p.2)).aemeasurable
      (Measurable.aemeasurable (measurable_measure_prodMk_left hpre_meas))]
  have hvol_eq : (volume.restrict stdTetra) s =
      ∫⁻ p in tetraBase2D,
        (volume.restrict (Set.Icc (0 : ℝ) (tetraTopHeight p.1 p.2)))
          {z : ℝ | coord3Equiv.symm (p, z) ∈ s} := by
    rw [Measure.restrict_apply hs]
    have himg : volume (s ∩ stdTetra) =
        (volume.prod volume) (coord3Equiv.symm ⁻¹' (s ∩ stdTetra)) := by
      have hmp := volume_preserving_coord3Equiv.symm coord3Equiv.toHomeomorph.toMeasurableEquiv
      rw [← Measure.volume_eq_prod,
        ← hmp.measure_preimage (hs.inter measurableSet_stdTetra).nullMeasurableSet]
      rfl
    rw [himg, Measure.prod_apply
      (coord3Equiv.symm.continuous.measurable (hs.inter measurableSet_stdTetra))]
    have hslice : ∀ p : ℝ × ℝ,
        volume (Prod.mk p ⁻¹' (coord3Equiv.symm ⁻¹' (s ∩ stdTetra))) =
          tetraBase2D.indicator (fun p =>
            (volume.restrict (Set.Icc (0 : ℝ) (tetraTopHeight p.1 p.2)))
              {z : ℝ | coord3Equiv.symm (p, z) ∈ s}) p := by
      intro p
      by_cases hp : p ∈ tetraBase2D
      · rw [Set.indicator_of_mem hp]
        have hms : MeasurableSet {z : ℝ | coord3Equiv.symm (p, z) ∈ s} :=
          (coord3Equiv.symm.continuous.measurable.comp measurable_prodMk_left) hs
        rw [Measure.restrict_apply hms]
        congr 1
        ext z
        simp only [Set.mem_preimage, Set.mem_inter_iff, stdTetra_eq_set, Set.mem_ofPred_eq,
          coord3Equiv_symm_apply, Set.mem_Icc]
        simp only [mem_tetraBase2D_iff] at hp
        constructor
        · rintro ⟨h1, _, _, _, hz0, hzh⟩
          exact ⟨h1, hz0, hzh⟩
        · rintro ⟨h1, hz0, hzh⟩
          exact ⟨h1, hp.1, hp.2.1, hp.2.2, hz0, hzh⟩
      · rw [Set.indicator_of_notMem hp]
        have hemp : Prod.mk p ⁻¹' (coord3Equiv.symm ⁻¹' (s ∩ stdTetra)) = ∅ := by
          ext z
          simp only [Set.mem_preimage, Set.mem_inter_iff, stdTetra_eq_set, Set.mem_ofPred_eq,
            coord3Equiv_symm_apply, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, h0, h1, h01, _, _⟩
          exact hp ⟨h0, h1, h01⟩
        rw [hemp, measure_empty]
    simp_rw [hslice]
    rw [lintegral_indicator measurableSet_tetraBase2D]
  rw [hvol_eq]
  refine setLIntegral_congr_fun measurableSet_tetraBase2D fun p hp => ?_
  simp only [Pi.mul_apply]
  have hh_nonneg : 0 ≤ tetraTopHeight p.1 p.2 := by
    simp only [tetraTopHeight]; linarith [hp.2.2]
  rcases eq_or_lt_of_le hh_nonneg with hh0 | hhpos
  · rw [← hh0, ENNReal.ofReal_zero, zero_mul]
    have hms : MeasurableSet {z : ℝ | coord3Equiv.symm (p, z) ∈ s} :=
      (coord3Equiv.symm.continuous.measurable.comp measurable_prodMk_left) hs
    rw [Measure.restrict_apply hms]
    have hsub : {z : ℝ | coord3Equiv.symm (p, z) ∈ s} ∩ Set.Icc (0 : ℝ) 0 ⊆ {0} := by
      intro z hz
      simp only [Set.mem_inter_iff, Set.mem_Icc] at hz
      simp [le_antisymm hz.2.2 hz.2.1]
    exact (measure_mono_null hsub (by simp)).symm
  · have hscale := smul_map_mul_unitInterval hhpos
    have hms : MeasurableSet {z : ℝ | coord3Equiv.symm (p, z) ∈ s} :=
      (coord3Equiv.symm.continuous.measurable.comp measurable_prodMk_left) hs
    have hm : Measurable fun v : ℝ => v * tetraTopHeight p.1 p.2 := by fun_prop
    have heval := congrArg (fun μ : Measure ℝ => μ {z : ℝ | coord3Equiv.symm (p, z) ∈ s}) hscale
    rw [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.map_apply hm hms] at heval
    rw [← heval]
    congr 2

/-- The standard tetrahedron `stdTetra` has Lebesgue volume `1` (`arkiv_version.tex:957-960`). -/
theorem volume_stdTetra : volume stdTetra = 1 := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 3)) => μ Set.univ) map_tetraParam
  rw [Measure.map_apply continuous_tetraParam.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter] at h1
  have hprod : (tetraBaseMeasure.prod unitIntervalMeasure) Set.univ =
      tetraBaseMeasure Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := unitIntervalMeasure), mul_one]
  rw [hprod] at h1
  rw [← h1, tetraBaseMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint : IntegrableOn (fun p : ℝ × ℝ => tetraTopHeight p.1 p.2) tetraBase2D volume :=
    (by unfold tetraTopHeight; fun_prop :
      Continuous fun p : ℝ × ℝ => tetraTopHeight p.1 p.2).continuousOn.integrableOn_compact
      isCompact_tetraBase2D
  have hnn : ∀ p ∈ tetraBase2D, 0 ≤ tetraTopHeight p.1 p.2 := by
    intro p hp; simp only [tetraTopHeight]; linarith [hp.2.2]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    ((ae_restrict_iff' measurableSet_tetraBase2D).mpr (Filter.Eventually.of_forall hnn))]
  have hval : ∫ p in tetraBase2D, tetraTopHeight p.1 p.2 = 1 := by
    have heq : (fun p : ℝ × ℝ => tetraTopHeight p.1 p.2) =
        fun p => 6 * (p.1 ^ 0 * p.2 ^ 0 * (1 - p.1 - p.2) ^ 1) := by
      funext p; simp [tetraTopHeight]; ring
    rw [heq, integral_const_mul, setIntegral_tetraBase2D_pow 0 0 1]
    norm_num [Nat.factorial]
  rw [hval, ENNReal.ofReal_one]

theorem isProbabilityMeasure_tetraBaseMeasure :
    IsProbabilityMeasure tetraBaseMeasure := by
  have : IsProbabilityMeasure unitIntervalMeasure := isProbabilityMeasure_unitIntervalMeasure
  constructor
  have h1 := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin 3)) => μ Set.univ) map_tetraParam
  rw [Measure.map_apply continuous_tetraParam.measurable MeasurableSet.univ,
    Set.preimage_univ, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
    volume_stdTetra] at h1
  have hprod : (tetraBaseMeasure.prod unitIntervalMeasure) Set.univ =
      tetraBaseMeasure Set.univ := by
    rw [← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := unitIntervalMeasure), mul_one]
  rwa [hprod] at h1

/-! ### Convex interior measure invariance -/

/-- For a compact convex set `K ⊆ ℝ^d`, replacing `K` by `interior K` does not change its
Lebesgue volume. -/
theorem volume_interior_of_isCompact_convex {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    volume (interior K) = volume K := by
  have hdiff : K \ interior K = frontier K := by
    rw [frontier, hK_comp.isClosed.closure_eq]
  have hnull : volume (K \ interior K) = 0 := by
    rw [hdiff]
    exact hK_conv.addHaar_frontier volume
  have hae : interior K =ᵐ[volume] K := by
    rw [ae_eq_set]
    exact ⟨by simp [Set.sdiff_eq_empty.mpr interior_subset], hnull⟩
  exact measure_congr hae

theorem uniformMeasureOn_interior_eq {d : ℕ}
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    uniformMeasureOn (interior K) = uniformMeasureOn K := by
  rw [uniformMeasureOn_def, uniformMeasureOn_def,
    volume_interior_of_isCompact_convex hK_comp hK_conv]
  congr 1
  have hdiff : K \ interior K = frontier K := by
    rw [frontier, hK_comp.isClosed.closure_eq]
  have hnull : volume (K \ interior K) = 0 := by
    rw [hdiff]
    exact hK_conv.addHaar_frontier volume
  have hae : interior K =ᵐ[volume] K := by
    rw [ae_eq_set]
    exact ⟨by simp [Set.sdiff_eq_empty.mpr interior_subset], hnull⟩
  exact Measure.restrict_congr_set hae

theorem Q_interior_eq {d n : ℕ}
    {K F_emb : Set (EuclideanSpace ℝ (Fin d))} (hK_comp : IsCompact K) (hK_conv : Convex ℝ K) :
    Q (interior K) F_emb n = Q K F_emb n := by
  simp only [Q_def, uniformMeasureOn_interior_eq hK_comp hK_conv]

end

end Papers.arxiv_2411_08456
