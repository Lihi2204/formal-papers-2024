module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "The spanning number and the
   independence number of a subset of an abelian group", arXiv:2406.04011 (v1),
   https://arxiv.org/abs/2406.04011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04011.SphereNineObstruction
public import Papers.arxiv_2406_04011.TorusDesigns

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Extremal `25`-Point Configuration and Complete $S^9$ Spherical $3$-Design Classification

Formalization of Example 2 (`main.tex:66–71`) and the closing $S^9$ $3$-design classification
(`main.tex:587`) of Béla Bajnok, *"The spanning number and the independence number of a subset of
an abelian group"* (`arXiv:2406.04011v1`), under standard Lean axioms:

1. **The $25$-point $3$-design `ex2Set = X_{25}({1,4,6,9,11})` on $S^9$**:
   `ex2Point`, `ex2Set`, `card_ex2Set`, `isSphericalDesign_ex2Point`, and
   `isSphericalDesignSet_ex2`.
2. **Optimality of `ex2Set`**: `no_higher_design_s9_twenty_five` (no $25$-point $t$-design on
   $S^9$ for $t > 3$) and `no_three_design_twenty_five_of_nine_lt` (no $25$-point $3$-design on
   $S^d$ for $d > 9$).
3. **Explicit odd $n \ge 27$ $3$-designs on $S^9$ and complete classification**: `s9OddDesignVec`,
   `s9OddDesignPoint`, `s9OddDesignSet`, `exists_three_design_s9_iff`,
   `exists_isSphericalDesign_s9_iff`, and `ex2_min_odd_s9`.

## Main declarations

* `Papers.«arxiv-2406.04011».ex2Point`, `Papers.«arxiv-2406.04011».ex2Set`,
  `Papers.«arxiv-2406.04011».isSphericalDesignSet_ex2`: $25$-point torus spherical $3$-design on
  $S^9$.
* `Papers.«arxiv-2406.04011».no_higher_design_s9_twenty_five`,
  `Papers.«arxiv-2406.04011».no_three_design_twenty_five_of_nine_lt`: degree and dimension
  optimality of $25$-point designs on $S^9$.
* `Papers.«arxiv-2406.04011».s9OddDesignSet`,
  `Papers.«arxiv-2406.04011».exists_three_design_s9_iff`,
  `Papers.«arxiv-2406.04011».ex2_min_odd_s9`: odd $n \ge 27$ constructions and complete existence
  classification of $n$-point spherical $3$-designs on $S^9$.

## Source correspondence

* Section 1 Example 2 (`main.tex:66–71`): `ex2Point`, `ex2Set`, `card_ex2Set`,
  `isSphericalDesign_ex2Point`, `isSphericalDesignSet_ex2`, `no_higher_design_s9_twenty_five`,
  `no_three_design_twenty_five_of_nine_lt`, `ex2_min_odd_s9`.
* Section 4 closing classification (`main.tex:587`): `s9OddDesignPoint`, `s9OddDesignSet`,
  `isSphericalDesign_s9OddDesignPoint`, `exists_three_design_s9_iff`,
  `exists_isSphericalDesign_s9_iff`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2406_04011

/-! ### 1. Extremal `25`-Point Configuration `X_{25}({1, 4, 6, 9, 11})` on `S^9` -/

/-- The `j`-th point of the $25$-point torus spherical $3$-design `X_{25}(![1, 4, 6, 9, 11])` on
$S^9$. -/
def ex2Point : Fin 25 → Quadrature.UnitSphere 9 :=
  torusDesignPoint (by decide : Odd 9) 25 ![1, 4, 6, 9, 11]

/-- Definitional unfolding of `ex2Point`. -/
theorem ex2Point_def :
    ex2Point = torusDesignPoint (by decide : Odd 9) 25 ![1, 4, 6, 9, 11] := rfl

/-- The $25$-point spherical $3$-design `ex2Set = X_{25}({1, 4, 6, 9, 11})` on $S^9$. -/
def ex2Set : Finset (Quadrature.UnitSphere 9) :=
  torusDesignSet (by decide : Odd 9) 25 ![1, 4, 6, 9, 11]

/-- Definitional unfolding of `ex2Set`. -/
theorem ex2Set_def :
    ex2Set = torusDesignSet (by decide : Odd 9) 25 ![1, 4, 6, 9, 11] := rfl

/-- `ex2Point` is injective and `#ex2Set = 25`. -/
theorem ex2Point_injective_and_card :
    Function.Injective ex2Point ∧ #ex2Set = 25 :=
  torusDesignPoint_injective_of_isUnit (by decide : Odd 9) 25 (by omega)
    ![1, 4, 6, 9, 11] 0 (by decide)

/-- `#ex2Set = 25`. -/
theorem card_ex2Set : #ex2Set = 25 := ex2Point_injective_and_card.2

/-- `ex2Point` is a spherical $3$-design on $S^9$. -/
theorem isSphericalDesign_ex2Point : Quadrature.IsSphericalDesign 9 3 ex2Point := by
  let a : Fin ((9 + 1) / 2) → ℤ := ![1, 4, 6, 9, 11]
  have himg : (Finset.univ.image fun i : Fin ((9 + 1) / 2) ↦ (a i : ZMod 25)) = ex1Set := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, ex1Set_def,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [a]
    · rintro (rfl | rfl | rfl | rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨3, rfl⟩
      · exact ⟨4, rfl⟩
  have hind : IsIndependent (ZMod 25) 3
      (Finset.univ.image fun i : Fin ((9 + 1) / 2) ↦ (a i : ZMod 25)) :=
    himg ▸ isIndependent_ex1
  have hinj : Function.Injective fun i : Fin ((9 + 1) / 2) ↦ (a i : ZMod 25) := fun i j hij ↦ by
    by_contra hne
    revert hij hne
    fin_cases i <;> fin_cases j <;> decide
  exact isSphericalDesign_torusDesignPoint_of_le_three (t := 3) (d := 9) (n := 25)
    (by omega) le_rfl (by decide : Odd 9) (by omega) a hind (fun _ ↦ hinj)

/-- `ex2Set` is a $25$-point spherical $3$-design on $S^9$. -/
theorem isSphericalDesignSet_ex2 : IsSphericalDesignSet 9 3 ex2Set :=
  (isSphericalDesignSet_torusDesignSet_iff (by decide : Odd 9) (by omega)
    ![1, 4, 6, 9, 11]).mpr isSphericalDesign_ex2Point

/-! ### 2. Optimality of `ex2Set` (`t > 3` and `d > 9`) -/

/-- No $25$-point configuration on $S^9$ is a spherical $t$-design for $t > 3$. -/
theorem no_higher_design_s9_twenty_five {t : ℕ} (ht : 3 < t) :
    (¬ ∃ x : Fin 25 → Quadrature.UnitSphere 9, Quadrature.IsSphericalDesign 9 t x) ∧
      (¬ ∃ X : Finset (Quadrature.UnitSphere 9), IsSphericalDesignSet 9 t X ∧ #X = 25) := by
  have h4 : 65 ≤ dgsBound 9 t := by
    have hm := dgsBound_mono_right (d := 9) (show 4 ≤ t by omega)
    rw [show (4 : ℕ) = 2 * 2 by rfl, dgsBound_even 9 (by omega)] at hm
    norm_num at hm; exact hm
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨X, hX, hc⟩ ↦ ?_⟩
  · have hb := card_ge_dgsBound_of_isSphericalDesign 9 t 25 hx; omega
  · have hb := card_ge_dgsBound_of_isSphericalDesignSet 9 t hX; rw [hc] at hb; omega

/-- No $25$-point configuration is a spherical $3$-design on $S^d$ for $d > 9$. -/
theorem no_three_design_twenty_five_of_nine_lt {d : ℕ} (hd : 9 < d) :
    (¬ ∃ x : Fin 25 → Quadrature.UnitSphere d, Quadrature.IsSphericalDesign d 3 x) ∧
      (¬ ∃ X : Finset (Quadrature.UnitSphere d), IsSphericalDesignSet d 3 X ∧ #X = 25) := by
  have hno_idx : ¬ ∃ x : Fin 25 → Quadrature.UnitSphere d,
      Quadrature.IsSphericalDesign d 3 x := by
    rintro ⟨x, hx⟩
    rcases (by omega : d = 10 ∨ d = 11 ∨ 12 ≤ d) with rfl | rfl | hd12
    · exact no_three_design_s10_twenty_five ⟨x, hx⟩
    · exact no_three_design_s11_twenty_five ⟨x, hx⟩
    · have hb := card_ge_dgsBound_of_isSphericalDesign d 3 25 hx
      rw [dgsBound_three] at hb; omega
  refine ⟨hno_idx, fun ⟨X, hX, hc⟩ ↦ hno_idx ?_⟩
  have hdes := (isSphericalDesignSet_iff_isSphericalDesign d 3).mp hX
  exact ⟨fun i ↦ X.equivFin.symm (finCongr hc.symm i),
    (Quadrature.isSphericalDesign_iff d 3 _).mpr ⟨by omega, fun P hP ↦ by
      have heq := (Quadrature.isSphericalDesign_iff d 3 _).mp hdes |>.2 P hP
      have hsum : ∑ i : Fin 25, sphereEval P (X.equivFin.symm (finCongr hc.symm i)) =
          ∑ i : Fin #X, sphereEval P (X.equivFin.symm i) :=
        Equiv.sum_comp (finCongr hc.symm) (fun i ↦ sphereEval P (X.equivFin.symm i))
      have hcard : ((25 : ℕ) : ℝ) = (#X : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hc.symm
      rw [hsum, hcard]
      exact heq⟩⟩

/-! ### 3. Explicit Odd `n ≥ 27` Spherical `3`-Designs on `S^9` and Complete Classification -/

/-- Explicit `(5 + 2 * K)`-vector family on `S^9 ⊂ ℝ^{10}` (`K ≥ 11`): a regular pentagon in
coordinates `(0, 1)` together with `K` antipodal pairs `±u_k` having frequency `m + 1` in
plane `m` (`0 ≤ m < 5`). -/
def s9OddDesignVec (K : ℕ) (idx : Fin (5 + 2 * K)) : EuclideanSpace ℝ (Fin 10) :=
  WithLp.toLp 2 fun r : Fin 10 ↦
    if idx.1 < 5 then
      if r.1 = 0 then Real.cos (2 * Real.pi * (idx.1 : ℝ) / 5)
      else if r.1 = 1 then Real.sin (2 * Real.pi * (idx.1 : ℝ) / 5)
      else 0
    else
      let k : ℕ := (idx.1 - 5) / 2
      let sgn : ℝ := if (idx.1 - 5) % 2 = 0 then 1 else -1
      let m : ℕ := r.1 / 2
      let amp : ℝ :=
        if m = 0 then Real.sqrt (((K : ℝ) - 10) / (5 * (K : ℝ)))
        else Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ)))
      let θ : ℝ := 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (k : ℝ) / (K : ℝ)
      sgn * amp * (if r.1 % 2 = 0 then Real.cos θ else Real.sin θ)

/-- Coordinate evaluation of `s9OddDesignVec`. -/
@[simp, grind =]
theorem s9OddDesignVec_apply (K : ℕ) (idx : Fin (5 + 2 * K)) (r : Fin 10) :
    s9OddDesignVec K idx r =
      if idx.1 < 5 then
        if r.1 = 0 then Real.cos (2 * Real.pi * (idx.1 : ℝ) / 5)
        else if r.1 = 1 then Real.sin (2 * Real.pi * (idx.1 : ℝ) / 5)
        else 0
      else
        let k : ℕ := (idx.1 - 5) / 2
        let sgn : ℝ := if (idx.1 - 5) % 2 = 0 then 1 else -1
        let m : ℕ := r.1 / 2
        let amp : ℝ :=
          if m = 0 then Real.sqrt (((K : ℝ) - 10) / (5 * (K : ℝ)))
          else Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ)))
        let θ : ℝ := 2 * Real.pi * ((m + 1 : ℕ) : ℝ) * (k : ℝ) / (K : ℝ)
        sgn * amp * (if r.1 % 2 = 0 then Real.cos θ else Real.sin θ) := rfl

/-- Every vector `s9OddDesignVec K idx` (`11 ≤ K`) has unit Euclidean norm. -/
theorem norm_s9OddDesignVec {K : ℕ} (hK : 11 ≤ K) (idx : Fin (5 + 2 * K)) :
    ‖s9OddDesignVec K idx‖ = 1 := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h0_nn : 0 ≤ ((K : ℝ) - 10) / (5 * (K : ℝ)) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ K))) (by positivity)
  have h1_nn : 0 ≤ (5 + 2 * (K : ℝ)) / (10 * (K : ℝ)) := by positivity
  let e : Fin 5 × Fin 2 ≃ Fin 10 :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun r ↦ (⟨r.1 / 2, by omega⟩, ⟨r.1 % 2, by omega⟩)
      left_inv := fun ⟨⟨i, hi⟩, ⟨b, hb⟩⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun ⟨r, hr⟩ ↦ by ext; simp; omega }
  have hsq : ‖s9OddDesignVec K idx‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [← Equiv.sum_comp e (fun r ↦ s9OddDesignVec K idx r ^ 2), Fintype.sum_prod_type]
    by_cases h5 : idx.1 < 5
    · have hpair (m : Fin 5) :
          ∑ b : Fin 2, s9OddDesignVec K idx (e (m, b)) ^ 2 = if m = 0 then 1 else 0 := by
        rw [Fin.sum_univ_two]
        by_cases hm0 : m = 0
        · subst hm0
          have hv0 : (e (0, 0)).1 = 0 := rfl
          have hv1 : (e (0, 1)).1 = 1 := rfl
          simp only [s9OddDesignVec_apply, h5, ↓reduceIte, hv0, hv1, one_ne_zero]
          rw [Real.cos_sq_add_sin_sq]
        · have hv0a : (e (m, 0)).1 ≠ 0 := by dsimp [e]; omega
          have hv0b : (e (m, 0)).1 ≠ 1 := by dsimp [e]; omega
          have hv1a : (e (m, 1)).1 ≠ 0 := by dsimp [e]; omega
          have hv1b : (e (m, 1)).1 ≠ 1 := by dsimp [e]; omega
          simp only [s9OddDesignVec_apply, h5, ↓reduceIte, hm0, hv0a, hv0b, hv1a, hv1b]
          ring
      simp_rw [hpair]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · have hpair (m : Fin 5) :
          ∑ b : Fin 2, s9OddDesignVec K idx (e (m, b)) ^ 2 =
            if m = 0 then ((K : ℝ) - 10) / (5 * (K : ℝ))
            else (5 + 2 * (K : ℝ)) / (10 * (K : ℝ)) := by
        rw [Fin.sum_univ_two]
        have hd0 : (e (m, 0)).1 / 2 = m.1 := by dsimp [e]; omega
        have hm0 : (e (m, 0)).1 % 2 = 0 := by dsimp [e]; omega
        have hd1 : (e (m, 1)).1 / 2 = m.1 := by dsimp [e]; omega
        have hm1 : (e (m, 1)).1 % 2 = 1 := by dsimp [e]; omega
        rw [s9OddDesignVec_apply, s9OddDesignVec_apply]
        simp only [h5, ↓reduceIte, hd0, hm0, hd1, hm1, one_ne_zero]
        have hsgn : (if (idx.1 - 5) % 2 = 0 then (1 : ℝ) else -1) ^ 2 = 1 := by
          split_ifs <;> norm_num
        have hcs (s a θ : ℝ) :
            (s * a * Real.cos θ) ^ 2 + (s * a * Real.sin θ) ^ 2 = s ^ 2 * a ^ 2 := by
          calc
            (s * a * Real.cos θ) ^ 2 + (s * a * Real.sin θ) ^ 2
                = (s * a) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
            _ = s ^ 2 * a ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]; ring
        rw [hcs, hsgn, one_mul]
        by_cases hmz : m = 0
        · simp only [hmz, Fin.val_zero, ↓reduceIte, Real.sq_sqrt h0_nn]
        · have hmz' : m.1 ≠ 0 := fun h ↦ hmz (Fin.ext h)
          simp only [hmz, hmz', ↓reduceIte, Real.sq_sqrt h1_nn]
      simp_rw [hpair, Fin.sum_univ_five]
      norm_num
      field_simp [hK_pos.ne']
      ring
  nlinarith [norm_nonneg (s9OddDesignVec K idx)]

/-- The `(5 + 2 * K)`-point family `s9OddDesignPoint K hK` on `S^9` (`11 ≤ K`). -/
def s9OddDesignPoint (K : ℕ) (hK : 11 ≤ K) (idx : Fin (5 + 2 * K)) :
    Quadrature.UnitSphere 9 :=
  ⟨s9OddDesignVec K idx, mem_sphere_zero_iff_norm.mpr (norm_s9OddDesignVec hK idx)⟩

/-- Coordinate evaluation of `s9OddDesignPoint`. -/
@[simp, grind =]
theorem coe_s9OddDesignPoint_apply (K : ℕ) (hK : 11 ≤ K) (idx : Fin (5 + 2 * K))
    (r : Fin 10) :
    (s9OddDesignPoint K hK idx : EuclideanSpace ℝ (Fin 10)) r = s9OddDesignVec K idx r := rfl

/-- The `(5 + 2 * K)`-element subset `s9OddDesignSet K hK` on `S^9`. -/
def s9OddDesignSet (K : ℕ) (hK : 11 ≤ K) : Finset (Quadrature.UnitSphere 9) :=
  Finset.univ.image (s9OddDesignPoint K hK)

private lemma s9OddDesignPoint_inl (K : ℕ) (hK : 11 ≤ K) (j : Fin 5) (r : Fin 10) :
    (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r =
      if r.1 = 0 then Real.cos (2 * Real.pi * (j : ℝ) / 5)
      else if r.1 = 1 then Real.sin (2 * Real.pi * (j : ℝ) / 5)
      else 0 := by
  simp only [coe_s9OddDesignPoint_apply, s9OddDesignVec_apply, j.isLt, ↓reduceIte]

private lemma s9OddDesignPoint_inr_pos (K : ℕ) (hK : 11 ≤ K) (k : Fin K) (r : Fin 10) :
    (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r =
      (if r.1 / 2 = 0 then Real.sqrt (((K : ℝ) - 10) / (5 * (K : ℝ)))
        else Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ)))) *
      (if r.1 % 2 = 0 then
          Real.cos (2 * Real.pi * ((r.1 / 2 + 1 : ℕ) : ℝ) * (k : ℝ) / (K : ℝ))
        else
          Real.sin (2 * Real.pi * ((r.1 / 2 + 1 : ℕ) : ℝ) * (k : ℝ) / (K : ℝ))) := by
  have h5 : ¬ (5 + 2 * k.1 < 5) := by omega
  have hdiv : (5 + 2 * k.1 - 5) / 2 = k.1 := by omega
  have hmod : (5 + 2 * k.1 - 5) % 2 = 0 := by omega
  simp only [coe_s9OddDesignPoint_apply, s9OddDesignVec_apply, h5, ↓reduceIte, hdiv, hmod,
    one_mul]

private lemma s9OddDesignPoint_inr_neg (K : ℕ) (hK : 11 ≤ K) (k : Fin K) :
    (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) =
      -(s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) := by
  ext r
  have h5p : ¬ (5 + 2 * k.1 < 5) := by omega
  have h5n : ¬ (5 + 2 * k.1 + 1 < 5) := by omega
  have hdivp : (5 + 2 * k.1 - 5) / 2 = k.1 := by omega
  have hdivn : (5 + 2 * k.1 + 1 - 5) / 2 = k.1 := by omega
  have hmodp : (5 + 2 * k.1 - 5) % 2 = 0 := by omega
  have hmodn : (5 + 2 * k.1 + 1 - 5) % 2 = 1 := by omega
  simp only [coe_s9OddDesignPoint_apply, PiLp.neg_apply, s9OddDesignVec_apply,
    h5p, h5n, ↓reduceIte, hdivp, hdivn, hmodp, hmodn, one_ne_zero, one_mul, neg_mul]

private lemma sum_fin_five_add_two_mul {K : ℕ} (f : Fin (5 + 2 * K) → ℝ) :
    ∑ idx : Fin (5 + 2 * K), f idx =
      (∑ j : Fin 5, f ⟨j.1, by omega⟩) +
        ∑ k : Fin K, (f ⟨5 + 2 * k.1, by omega⟩ + f ⟨5 + 2 * k.1 + 1, by omega⟩) := by
  let e : Fin (5 + 2 * K) ≃ Fin 5 ⊕ (Fin K × Bool) :=
    { toFun := fun idx ↦
        if h : idx.1 < 5 then Sum.inl ⟨idx.1, h⟩
        else Sum.inr (⟨(idx.1 - 5) / 2, by omega⟩, decide ((idx.1 - 5) % 2 = 0))
      invFun := fun s ↦ match s with
        | Sum.inl j => ⟨j.1, by omega⟩
        | Sum.inr (k, true) => ⟨5 + 2 * k.1, by omega⟩
        | Sum.inr (k, false) => ⟨5 + 2 * k.1 + 1, by omega⟩
      left_inv := fun ⟨idx, hidx⟩ ↦ by
        by_cases h5 : idx < 5
        · simp [h5]
        · by_cases hm : (idx - 5) % 2 = 0
          · ext; simp [h5, hm]; omega
          · ext; simp [h5, hm]; omega
      right_inv := fun s ↦ by
        rcases s with j | ⟨k, false | true⟩
        · simp [j.isLt]
        · have h5 : ¬ 5 + 2 * k.1 + 1 < 5 := by omega
          have hm : (5 + 2 * k.1 + 1 - 5) % 2 ≠ 0 := by omega
          have hd : (5 + 2 * k.1 + 1 - 5) / 2 = k.1 := by omega
          dsimp only
          rw [dite_eq_right h5]
          simp only [hd, hm, Fin.eta, decide_false]
        · have h5 : ¬ 5 + 2 * k.1 < 5 := by omega
          have hm : (5 + 2 * k.1 - 5) % 2 = 0 := by omega
          have hd : (5 + 2 * k.1 - 5) / 2 = k.1 := by omega
          dsimp only
          rw [dite_eq_right h5]
          simp only [hd, hm, Fin.eta, decide_true] }
  rw [← Equiv.sum_comp e.symm f, Fintype.sum_sum_type, Fintype.sum_prod_type]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Fintype.sum_bool]
  rfl

private lemma s9OddDesignPoint_inr_pair_sq {K : ℕ} (hK : 11 ≤ K) (k : Fin K) :
    ((s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) 2) ^ 2 +
      ((s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) 3) ^ 2 =
      (5 + 2 * (K : ℝ)) / (10 * (K : ℝ)) := by
  have hc1_nn : 0 ≤ (5 + 2 * (K : ℝ)) / (10 * (K : ℝ)) := by positivity
  rw [s9OddDesignPoint_inr_pos, s9OddDesignPoint_inr_pos]
  have h2d : (2 : Fin 10).1 / 2 = 1 := rfl
  have h2m : (2 : Fin 10).1 % 2 = 0 := rfl
  have h3d : (3 : Fin 10).1 / 2 = 1 := rfl
  have h3m : (3 : Fin 10).1 % 2 = 1 := rfl
  simp only [h2d, h2m, h3d, h3m, one_ne_zero, ↓reduceIte]
  calc
    (Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ))) * Real.cos _) ^ 2 +
        (Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ))) * Real.sin _) ^ 2
        = Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ))) ^ 2 *
            (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
    _ = (5 + 2 * (K : ℝ)) / (10 * (K : ℝ)) := by
      rw [Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hc1_nn]

/-- `s9OddDesignPoint K hK` is injective for every `K ≥ 11`. -/
theorem s9OddDesignPoint_injective {K : ℕ} (hK : 11 ≤ K) :
    Function.Injective (s9OddDesignPoint K hK) := by
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
  have h2pi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  have hc1_pos : 0 < (5 + 2 * (K : ℝ)) / (10 * (K : ℝ)) := by positivity
  have ha1_ne : Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ))) ≠ 0 :=
    (Real.sqrt_pos.mpr hc1_pos).ne'
  have inr_ne_inl (j : Fin 5) (k : Fin K) (b : Bool) :
      s9OddDesignPoint K hK ⟨j.1, by omega⟩ ≠
        s9OddDesignPoint K hK
          (if b then ⟨5 + 2 * k.1, by omega⟩ else ⟨5 + 2 * k.1 + 1, by omega⟩) := by
    intro heq
    have h2 := congrArg (fun p : Quadrature.UnitSphere 9 ↦
      (p : EuclideanSpace ℝ (Fin 10)) 2) heq
    have h3 := congrArg (fun p : Quadrature.UnitSphere 9 ↦
      (p : EuclideanSpace ℝ (Fin 10)) 3) heq
    rw [s9OddDesignPoint_inl K hK j 2] at h2
    rw [s9OddDesignPoint_inl K hK j 3] at h3
    have h2a : (2 : Fin 10).1 ≠ 0 := by decide
    have h2b : (2 : Fin 10).1 ≠ 1 := by decide
    have h3a : (3 : Fin 10).1 ≠ 0 := by decide
    have h3b : (3 : Fin 10).1 ≠ 1 := by decide
    simp only [h2a, h2b, h3a, h3b, ↓reduceIte] at h2 h3
    have hsq :
        ((s9OddDesignPoint K hK
            (if b then ⟨5 + 2 * k.1, by omega⟩ else ⟨5 + 2 * k.1 + 1, by omega⟩) :
          EuclideanSpace ℝ (Fin 10)) 2) ^ 2 +
        ((s9OddDesignPoint K hK
            (if b then ⟨5 + 2 * k.1, by omega⟩ else ⟨5 + 2 * k.1 + 1, by omega⟩) :
          EuclideanSpace ℝ (Fin 10)) 3) ^ 2 = (5 + 2 * (K : ℝ)) / (10 * (K : ℝ)) := by
      rcases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have he2 := congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k)) 2
        have he3 := congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k)) 3
        rw [he2, he3, PiLp.neg_apply, PiLp.neg_apply, neg_sq, neg_sq]
        exact s9OddDesignPoint_inr_pair_sq hK k
      · simp only [↓reduceIte]
        exact s9OddDesignPoint_inr_pair_sq hK k
    rw [← h2, ← h3] at hsq
    linarith
  have inr_same_sgn (k₁ k₂ : Fin K)
      (heq : s9OddDesignPoint K hK ⟨5 + 2 * k₁.1, by omega⟩ =
        s9OddDesignPoint K hK ⟨5 + 2 * k₂.1, by omega⟩) : k₁ = k₂ := by
    have plane_dvd (m : Fin 5) (hm : 1 ≤ m.1) :
        (K : ℤ) ∣ ((m.1 + 1 : ℕ) : ℤ) * ((k₁ : ℤ) - k₂) := by
      have hc := congrArg (fun p : Quadrature.UnitSphere 9 ↦
        (p : EuclideanSpace ℝ (Fin 10)) ⟨2 * m.1, by omega⟩) heq
      have hs := congrArg (fun p : Quadrature.UnitSphere 9 ↦
        (p : EuclideanSpace ℝ (Fin 10)) ⟨2 * m.1 + 1, by omega⟩) heq
      rw [s9OddDesignPoint_inr_pos, s9OddDesignPoint_inr_pos] at hc hs
      have hdiv0 : (2 * m.1) / 2 = m.1 := by omega
      have hdiv1 : (2 * m.1 + 1) / 2 = m.1 := by omega
      have hmod0 : (2 * m.1) % 2 = 0 := by omega
      have hmod1 : (2 * m.1 + 1) % 2 = 1 := by omega
      have hmnz : m.1 ≠ 0 := by omega
      simp only [hdiv0, hdiv1, hmod0, hmod1, ↓reduceIte, one_ne_zero, hmnz] at hc hs
      have hcos := mul_left_cancel₀ ha1_ne hc
      have hsin := mul_left_cancel₀ ha1_ne hs
      have hexp : Complex.exp (((2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * (k₁ : ℝ) / K : ℝ) : ℂ) *
            Complex.I) =
          Complex.exp (((2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * (k₂ : ℝ) / K : ℝ) : ℂ) *
            Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ext_iff]
        simp only [Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
        exact ⟨hcos, hsin⟩
      obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hre : 2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * (k₁ : ℝ) / K =
          2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * (k₂ : ℝ) / K + (q : ℝ) * (2 * Real.pi) := by
        simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hq
      refine ⟨q, ?_⟩
      have hmul : 2 * Real.pi * (((m.1 + 1 : ℕ) : ℤ) * ((k₁ : ℤ) - k₂) : ℤ) =
          2 * Real.pi * ((K : ℤ) * q) := by
        have hm_n := congrArg (· * (K : ℝ)) hre
        rw [add_mul, div_mul_cancel₀ _ hK_pos.ne', div_mul_cancel₀ _ hK_pos.ne'] at hm_n
        push_cast at hm_n ⊢
        linear_combination hm_n
      exact_mod_cast mul_left_cancel₀ h2pi_ne hmul
    have hd2 := plane_dvd 1 (by decide)
    have hd3 := plane_dvd 2 (by decide)
    have hd2' : (K : ℤ) ∣ 2 * ((k₁ : ℤ) - k₂) := by simpa using hd2
    have hd3' : (K : ℤ) ∣ 3 * ((k₁ : ℤ) - k₂) := by simpa using hd3
    have hd1 : (K : ℤ) ∣ ((k₁ : ℤ) - k₂) := by
      simpa [show (3 : ℤ) * ((k₁ : ℤ) - k₂) - 2 * ((k₁ : ℤ) - k₂) = (k₁ : ℤ) - k₂ by ring] using
        dvd_sub hd3' hd2'
    obtain ⟨q, hq⟩ := hd1
    have hlt1 : (k₁ : ℤ) < K := Int.ofNat_lt.mpr k₁.isLt
    have hlt2 : (k₂ : ℤ) < K := Int.ofNat_lt.mpr k₂.isLt
    have hK1 : (11 : ℤ) ≤ K := by omega
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    exact Fin.ext (by omega)
  have inr_opp_sgn (k₁ k₂ : Fin K)
      (heq : s9OddDesignPoint K hK ⟨5 + 2 * k₁.1, by omega⟩ =
        s9OddDesignPoint K hK ⟨5 + 2 * k₂.1 + 1, by omega⟩) : False := by
    have plane_half (m : Fin 5) (hm : 1 ≤ m.1) :
        ∃ q : ℤ, 2 * (((m.1 + 1 : ℕ) : ℤ) * ((k₁ : ℤ) - k₂)) = (K : ℤ) * (2 * q + 1) := by
      have hc := congrArg (fun p : Quadrature.UnitSphere 9 ↦
        (p : EuclideanSpace ℝ (Fin 10)) ⟨2 * m.1, by omega⟩) heq
      have hs := congrArg (fun p : Quadrature.UnitSphere 9 ↦
        (p : EuclideanSpace ℝ (Fin 10)) ⟨2 * m.1 + 1, by omega⟩) heq
      have hneg2 : (s9OddDesignPoint K hK ⟨5 + 2 * k₂.1 + 1, by omega⟩ :
          EuclideanSpace ℝ (Fin 10)) ⟨2 * m.1, by omega⟩ =
          -(s9OddDesignPoint K hK ⟨5 + 2 * k₂.1, by omega⟩ :
            EuclideanSpace ℝ (Fin 10)) ⟨2 * m.1, by omega⟩ :=
        congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k₂)) _
      have hneg3 : (s9OddDesignPoint K hK ⟨5 + 2 * k₂.1 + 1, by omega⟩ :
          EuclideanSpace ℝ (Fin 10)) ⟨2 * m.1 + 1, by omega⟩ =
          -(s9OddDesignPoint K hK ⟨5 + 2 * k₂.1, by omega⟩ :
            EuclideanSpace ℝ (Fin 10)) ⟨2 * m.1 + 1, by omega⟩ :=
        congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k₂)) _
      rw [hneg2] at hc
      rw [hneg3] at hs
      rw [s9OddDesignPoint_inr_pos, s9OddDesignPoint_inr_pos] at hc hs
      have hdiv0 : (2 * m.1) / 2 = m.1 := by omega
      have hdiv1 : (2 * m.1 + 1) / 2 = m.1 := by omega
      have hmod0 : (2 * m.1) % 2 = 0 := by omega
      have hmod1 : (2 * m.1 + 1) % 2 = 1 := by omega
      have hmnz : m.1 ≠ 0 := by omega
      simp only [hdiv0, hdiv1, hmod0, hmod1, ↓reduceIte, one_ne_zero, hmnz, ← mul_neg] at hc hs
      have hcos := mul_left_cancel₀ ha1_ne hc
      have hsin := mul_left_cancel₀ ha1_ne hs
      rw [← Real.cos_add_pi] at hcos
      rw [← Real.sin_add_pi] at hsin
      have hexp : Complex.exp (((2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * (k₁ : ℝ) / K : ℝ) : ℂ) *
            Complex.I) =
          Complex.exp (((2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * (k₂ : ℝ) / K + Real.pi : ℝ) : ℂ) *
            Complex.I) := by
        rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ext_iff]
        simp only [Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
          Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.mul_re, Complex.mul_im,
          Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
        exact ⟨hcos, hsin⟩
      obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
      have hre : 2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * (k₁ : ℝ) / K =
          2 * Real.pi * ((m.1 + 1 : ℕ) : ℝ) * (k₂ : ℝ) / K + Real.pi + (q : ℝ) * (2 * Real.pi) := by
        simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hq
      refine ⟨q, ?_⟩
      have hmul : 2 * Real.pi * (2 * (((m.1 + 1 : ℕ) : ℤ) * ((k₁ : ℤ) - k₂)) : ℤ) =
          2 * Real.pi * ((K : ℤ) * (2 * q + 1)) := by
        have hm_n := congrArg (· * (K : ℝ)) hre
        rw [add_mul, add_mul, div_mul_cancel₀ _ hK_pos.ne', div_mul_cancel₀ _ hK_pos.ne'] at hm_n
        push_cast at hm_n ⊢
        linear_combination 2 * hm_n
      exact_mod_cast mul_left_cancel₀ h2pi_ne hmul
    obtain ⟨q₁, hq1⟩ := plane_half 1 (by decide)
    obtain ⟨q₂, hq2⟩ := plane_half 2 (by decide)
    norm_num at hq1 hq2
    have hsub : 2 * ((k₁ : ℤ) - k₂) = (K : ℤ) * (2 * (q₂ - q₁)) := by
      calc
        2 * ((k₁ : ℤ) - k₂) = 2 * (3 * ((k₁ : ℤ) - k₂)) - 2 * (2 * ((k₁ : ℤ) - k₂)) := by ring
        _ = (K : ℤ) * (2 * q₂ + 1) - (K : ℤ) * (2 * q₁ + 1) := by linarith
        _ = (K : ℤ) * (2 * (q₂ - q₁)) := by ring
    have hdiff : (k₁ : ℤ) - k₂ = (K : ℤ) * (q₂ - q₁) := by linarith
    have h4 : (K : ℤ) * (4 * (q₂ - q₁)) = (K : ℤ) * (2 * q₁ + 1) := by
      calc
        (K : ℤ) * (4 * (q₂ - q₁)) = 2 * (2 * ((K : ℤ) * (q₂ - q₁))) := by ring
        _ = 2 * (2 * ((k₁ : ℤ) - k₂)) := by rw [← hdiff]
        _ = (K : ℤ) * (2 * q₁ + 1) := hq1
    have hpar : 4 * (q₂ - q₁) = 2 * q₁ + 1 := mul_left_cancel₀ (by omega : (K : ℤ) ≠ 0) h4
    omega
  intro idx₁ idx₂ heq
  by_cases h1 : idx₁.1 < 5 <;> by_cases h2 : idx₂.1 < 5
  · have hc0 := congrArg (fun p : Quadrature.UnitSphere 9 ↦
      (p : EuclideanSpace ℝ (Fin 10)) 0) heq
    have hc1 := congrArg (fun p : Quadrature.UnitSphere 9 ↦
      (p : EuclideanSpace ℝ (Fin 10)) 1) heq
    rw [coe_s9OddDesignPoint_apply, s9OddDesignVec_apply,
      coe_s9OddDesignPoint_apply, s9OddDesignVec_apply] at hc0 hc1
    simp only [h1, h2, ↓reduceIte, Fin.val_zero, Fin.val_one, one_ne_zero] at hc0 hc1
    have hcirc : circleDesignPoint 5 ⟨idx₁.1, h1⟩ = circleDesignPoint 5 ⟨idx₂.1, h2⟩ := by
      apply Subtype.ext; ext r
      rw [circleDesignPoint_def, circleDesignPoint_def,
        TauCeti.circleSphereHomeomorph_coe, TauCeti.circleSphereHomeomorph_coe]
      fin_cases r
      · simpa using hc0
      · simpa using hc1
    have hij := congrArg Fin.val (circleDesignPoint_injective 5 hcirc)
    exact Fin.ext hij
  · let k₂ : Fin K := ⟨(idx₂.1 - 5) / 2, by omega⟩
    let j₁ : Fin 5 := ⟨idx₁.1, h1⟩
    have hj₁ : idx₁ = ⟨j₁.1, by omega⟩ := Fin.ext rfl
    by_cases hm2 : (idx₂.1 - 5) % 2 = 0
    · have e2 : idx₂ = ⟨5 + 2 * k₂.1, by omega⟩ := Fin.ext (by dsimp [k₂]; omega)
      have heq' : s9OddDesignPoint K hK ⟨j₁.1, by omega⟩ =
          s9OddDesignPoint K hK ⟨5 + 2 * k₂.1, by omega⟩ :=
        (congrArg (s9OddDesignPoint K hK) hj₁).symm.trans
          (heq.trans (congrArg (s9OddDesignPoint K hK) e2))
      exact absurd heq' (by simpa using inr_ne_inl j₁ k₂ true)
    · have e2 : idx₂ = ⟨5 + 2 * k₂.1 + 1, by omega⟩ := Fin.ext (by dsimp [k₂]; omega)
      have heq' : s9OddDesignPoint K hK ⟨j₁.1, by omega⟩ =
          s9OddDesignPoint K hK ⟨5 + 2 * k₂.1 + 1, by omega⟩ :=
        (congrArg (s9OddDesignPoint K hK) hj₁).symm.trans
          (heq.trans (congrArg (s9OddDesignPoint K hK) e2))
      exact absurd heq' (by simpa using inr_ne_inl j₁ k₂ false)
  · let k₁ : Fin K := ⟨(idx₁.1 - 5) / 2, by omega⟩
    let j₂ : Fin 5 := ⟨idx₂.1, h2⟩
    have hj₂ : idx₂ = ⟨j₂.1, by omega⟩ := Fin.ext rfl
    by_cases hm1 : (idx₁.1 - 5) % 2 = 0
    · have e1 : idx₁ = ⟨5 + 2 * k₁.1, by omega⟩ := Fin.ext (by dsimp [k₁]; omega)
      have heq' : s9OddDesignPoint K hK ⟨5 + 2 * k₁.1, by omega⟩ =
          s9OddDesignPoint K hK ⟨j₂.1, by omega⟩ :=
        (congrArg (s9OddDesignPoint K hK) e1).symm.trans
          (heq.trans (congrArg (s9OddDesignPoint K hK) hj₂))
      exact absurd heq'.symm (by simpa using inr_ne_inl j₂ k₁ true)
    · have e1 : idx₁ = ⟨5 + 2 * k₁.1 + 1, by omega⟩ := Fin.ext (by dsimp [k₁]; omega)
      have heq' : s9OddDesignPoint K hK ⟨5 + 2 * k₁.1 + 1, by omega⟩ =
          s9OddDesignPoint K hK ⟨j₂.1, by omega⟩ :=
        (congrArg (s9OddDesignPoint K hK) e1).symm.trans
          (heq.trans (congrArg (s9OddDesignPoint K hK) hj₂))
      exact absurd heq'.symm (by simpa using inr_ne_inl j₂ k₁ false)
  · let k₁ : Fin K := ⟨(idx₁.1 - 5) / 2, by omega⟩
    let k₂ : Fin K := ⟨(idx₂.1 - 5) / 2, by omega⟩
    by_cases m1 : (idx₁.1 - 5) % 2 = 0 <;> by_cases m2 : (idx₂.1 - 5) % 2 = 0
    · have hv1 : idx₁.1 = 5 + 2 * k₁.1 := by dsimp [k₁]; omega
      have hv2 : idx₂.1 = 5 + 2 * k₂.1 := by dsimp [k₂]; omega
      have e1 : idx₁ = ⟨5 + 2 * k₁.1, by omega⟩ := Fin.ext hv1
      have e2 : idx₂ = ⟨5 + 2 * k₂.1, by omega⟩ := Fin.ext hv2
      have heq' : s9OddDesignPoint K hK ⟨5 + 2 * k₁.1, by omega⟩ =
          s9OddDesignPoint K hK ⟨5 + 2 * k₂.1, by omega⟩ :=
        (congrArg (s9OddDesignPoint K hK) e1).symm.trans
          (heq.trans (congrArg (s9OddDesignPoint K hK) e2))
      have hk12 := inr_same_sgn k₁ k₂ heq'
      exact Fin.ext (by rw [hv1, hv2, hk12])
    · have e1 : idx₁ = ⟨5 + 2 * k₁.1, by omega⟩ := Fin.ext (by dsimp [k₁]; omega)
      have e2 : idx₂ = ⟨5 + 2 * k₂.1 + 1, by omega⟩ := Fin.ext (by dsimp [k₂]; omega)
      have heq' : s9OddDesignPoint K hK ⟨5 + 2 * k₁.1, by omega⟩ =
          s9OddDesignPoint K hK ⟨5 + 2 * k₂.1 + 1, by omega⟩ :=
        (congrArg (s9OddDesignPoint K hK) e1).symm.trans
          (heq.trans (congrArg (s9OddDesignPoint K hK) e2))
      exact absurd heq' (inr_opp_sgn k₁ k₂)
    · have e1 : idx₁ = ⟨5 + 2 * k₁.1 + 1, by omega⟩ := Fin.ext (by dsimp [k₁]; omega)
      have e2 : idx₂ = ⟨5 + 2 * k₂.1, by omega⟩ := Fin.ext (by dsimp [k₂]; omega)
      have heq' : s9OddDesignPoint K hK ⟨5 + 2 * k₁.1 + 1, by omega⟩ =
          s9OddDesignPoint K hK ⟨5 + 2 * k₂.1, by omega⟩ :=
        (congrArg (s9OddDesignPoint K hK) e1).symm.trans
          (heq.trans (congrArg (s9OddDesignPoint K hK) e2))
      exact absurd heq'.symm (inr_opp_sgn k₂ k₁)
    · have hv1 : idx₁.1 = 5 + 2 * k₁.1 + 1 := by dsimp [k₁]; omega
      have hv2 : idx₂.1 = 5 + 2 * k₂.1 + 1 := by dsimp [k₂]; omega
      have e1 : idx₁ = ⟨5 + 2 * k₁.1 + 1, by omega⟩ := Fin.ext hv1
      have e2 : idx₂ = ⟨5 + 2 * k₂.1 + 1, by omega⟩ := Fin.ext hv2
      have heq' : s9OddDesignPoint K hK ⟨5 + 2 * k₁.1 + 1, by omega⟩ =
          s9OddDesignPoint K hK ⟨5 + 2 * k₂.1 + 1, by omega⟩ :=
        (congrArg (s9OddDesignPoint K hK) e1).symm.trans
          (heq.trans (congrArg (s9OddDesignPoint K hK) e2))
      have heq_neg : s9OddDesignPoint K hK ⟨5 + 2 * k₁.1, by omega⟩ =
          s9OddDesignPoint K hK ⟨5 + 2 * k₂.1, by omega⟩ := by
        apply Subtype.ext
        have h1n := s9OddDesignPoint_inr_neg K hK k₁
        have h2n := s9OddDesignPoint_inr_neg K hK k₂
        have heq_v := congrArg (fun p : Quadrature.UnitSphere 9 ↦
          (p : EuclideanSpace ℝ (Fin 10))) heq'
        rw [h1n, h2n, neg_inj] at heq_v
        exact heq_v
      have hk12 := inr_same_sgn k₁ k₂ heq_neg
      exact Fin.ext (by rw [hv1, hv2, hk12])

private noncomputable def s9OmegaExp (n : ℕ) (c : ℤ) (j : Fin n) : ℂ :=
  Complex.exp (((2 * Real.pi * (c : ℝ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I)

private lemma s9OmegaExp_add (n : ℕ) (c₁ c₂ : ℤ) (j : Fin n) :
    s9OmegaExp n (c₁ + c₂) j = s9OmegaExp n c₁ j * s9OmegaExp n c₂ j := by
  dsimp only [s9OmegaExp]; rw [← Complex.exp_add]; congr 1; push_cast; ring

private lemma sum_s9OmegaExp {n : ℕ} (hn : 1 ≤ n) (c : ℤ) :
    ∑ j : Fin n, s9OmegaExp n c j = if (c : ZMod n) = 0 then (n : ℂ) else 0 := by
  have hterm (j : Fin n) : s9OmegaExp n c j =
      (Real.cos (2 * Real.pi * (c : ℤ) * (j : ℝ) / n) : ℂ) +
        (Real.sin (2 * Real.pi * (c : ℤ) * (j : ℝ) / n) : ℂ) * Complex.I := by
    dsimp only [s9OmegaExp]; rw [Complex.exp_mul_I]; push_cast; rfl
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
    sum_cos_two_pi_div_eq_zero n hn c, sum_sin_two_pi_div_eq_zero n hn c]
  split_ifs <;> simp

private noncomputable def s9TrigCoeff (b : ℕ) (s : ℤ) : ℂ :=
  if b = 0 then (1 / 2 : ℂ) else (s : ℂ) / (2 * Complex.I)

private lemma ofReal_cos_sin (b : ℕ) {n : ℕ} (c : ℤ) (j : Fin n) :
    ((if b = 0 then Real.cos (2 * Real.pi * (c : ℝ) * (j : ℝ) / n)
      else Real.sin (2 * Real.pi * (c : ℝ) * (j : ℝ) / n) : ℝ) : ℂ) =
      s9TrigCoeff b 1 * s9OmegaExp n c j + s9TrigCoeff b (-1) * s9OmegaExp n (-c) j := by
  set θ : ℝ := 2 * Real.pi * (c : ℝ) * (j : ℝ) / n
  have h1 : s9OmegaExp n c j = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [s9OmegaExp, θ]; rw [Complex.exp_mul_I]; push_cast; rfl
  have h2 : s9OmegaExp n (-c) j = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [s9OmegaExp]
    rw [show (((2 * Real.pi * ((-c : ℤ) : ℝ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I) =
      ((-θ : ℝ) : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  by_cases hb : b = 0
  · simp only [hb, ↓reduceIte, s9TrigCoeff, h1, h2]; ring
  · simp only [hb, ↓reduceIte, s9TrigCoeff, h1, h2, Int.cast_one, Int.cast_neg]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]; ring

private lemma zmod_ne_zero_of_abs_lt {n : ℕ} {c : ℤ} (hcz : c ≠ 0)
    (hlt : c.natAbs < n) : (c : ZMod n) ≠ 0 := by
  intro h0
  obtain ⟨q, hq⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd c n).mp h0
  have hna : c.natAbs = n * q.natAbs := by rw [hq, Int.natAbs_mul, Int.natAbs_natCast]
  have hqnz : q.natAbs ≠ 0 := fun hq0 ↦ hcz (by rw [hq, Int.natAbs_eq_zero.mp hq0, mul_zero])
  have : n ≤ c.natAbs := by
    rw [hna]; exact Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hqnz)
  omega

private lemma s9Finsupp_eq_list_sum {σ : Type*} (s : σ →₀ ℕ) :
    ∃ l : List σ, l.length = s.sum (fun _ e ↦ e) ∧ s = (l.map fun i ↦ Finsupp.single i 1).sum := by
  classical
  induction s using Finsupp.induction with
  | zero => exact ⟨[], by simp, by simp⟩
  | single_add i e s hi he ih =>
    obtain ⟨l, hlen, hsum⟩ := ih
    refine ⟨List.replicate e i ++ l, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, hlen]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    · simp only [List.map_append, List.sum_append, ← hsum, List.map_replicate, List.sum_replicate]
      have hrep : e • Finsupp.single i 1 = Finsupp.single i e := by
        ext j; simp [Finsupp.single_apply]
      rw [hrep]

private lemma s9_neg_integral_odd {g : Quadrature.UnitSphere 9 → ℝ} (hg_cont : Continuous g)
    (hg_neg : ∀ y : Quadrature.UnitSphere 9,
      g ⟨-(y : EuclideanSpace ℝ (Fin 10)),
        mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩ = -g y) :
    ∫ y, g y ∂(Quadrature.sphereProbMeasure 9) = 0 := by
  let negS : Quadrature.UnitSphere 9 → Quadrature.UnitSphere 9 := fun y ↦
    ⟨-(y : EuclideanSpace ℝ (Fin 10)),
      mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩
  have hmap : (Quadrature.sphereProbMeasure 9).map negS = Quadrature.sphereProbMeasure 9 := by
    rw [Quadrature.sphereProbMeasure_def]
    exact (LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin 10))).map_uniformSphereMeasure
  have hmeas : AEMeasurable negS (Quadrature.sphereProbMeasure 9) :=
    (continuous_subtype_val.neg.subtype_mk _).measurable.aemeasurable
  have hint : Integrable g ((Quadrature.sphereProbMeasure 9).map negS) := by
    rw [hmap]; exact hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : ∫ y, g y ∂(Quadrature.sphereProbMeasure 9) =
      ∫ y, g (negS y) ∂(Quadrature.sphereProbMeasure 9) := by
    have hm := integral_map hmeas hint.aestronglyMeasurable; rwa [hmap] at hm
  have hneg : ∫ y, g (negS y) ∂(Quadrature.sphereProbMeasure 9) =
      -∫ y, g y ∂(Quadrature.sphereProbMeasure 9) := by
    dsimp only [negS]; simp_rw [hg_neg, integral_neg]
  linarith

/-- `s9OddDesignPoint K hK` is a `(5 + 2 * K)`-point spherical `3`-design on `S^9` for all
`11 ≤ K`, giving explicit odd-size `3`-designs on `S^9` for every odd `n ≥ 27`. -/
theorem isSphericalDesign_s9OddDesignPoint {K : ℕ} (hK : 11 ≤ K) :
    Quadrature.IsSphericalDesign 9 3 (s9OddDesignPoint K hK) ∧
      IsSphericalDesignSet 9 3 (s9OddDesignSet K hK) ∧
      Function.Injective (s9OddDesignPoint K hK) ∧
      #(s9OddDesignSet K hK) = 5 + 2 * K := by
  classical
  have hinj := s9OddDesignPoint_injective hK
  have hcard : #(s9OddDesignSet K hK) = 5 + 2 * K := by
    rw [s9OddDesignSet, Finset.card_image_of_injective _ hinj, Finset.card_fin]
  have hK1 : 1 ≤ K := by omega
  have hK_pos : (0 : ℝ) < K := by exact_mod_cast hK1
  have h0_nn : 0 ≤ ((K : ℝ) - 10) / (5 * (K : ℝ)) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast (by omega : 10 ≤ K))) (by positivity)
  have h1_nn : 0 ≤ (5 + 2 * (K : ℝ)) / (10 * (K : ℝ)) := by positivity
  have hN_ne : (5 + 2 * (K : ℝ)) ≠ 0 := by positivity
  have hdes : Quadrature.IsSphericalDesign 9 3 (s9OddDesignPoint K hK) := by
    rw [Quadrature.isSphericalDesign_iff]
    refine ⟨by omega, fun P hP ↦ ?_⟩
    have has : P = ∑ s ∈ P.support, P.coeff s • monomial s (1 : ℝ) := by
      conv_lhs => rw [P.as_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [smul_monomial]
    have hterm (s : Fin 10 →₀ ℕ) (hs : s ∈ P.support) :
        ∫ y, sphereEval (monomial s (1 : ℝ)) y ∂(Quadrature.sphereProbMeasure 9) =
          ((5 + 2 * K : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (5 + 2 * K),
            sphereEval (monomial s (1 : ℝ)) (s9OddDesignPoint K hK idx) := by
      have hs_le : s.sum (fun _ e ↦ e) ≤ 3 := (le_totalDegree hs).trans hP
      obtain ⟨l, hlen, hsum⟩ := s9Finsupp_eq_list_sum s
      have hlen_le : l.length ≤ 3 := hlen ▸ hs_le
      have hX_mon (r : Fin 10) : monomial (Finsupp.single r 1) (1 : ℝ) = X r := rfl
      rcases l with _ | ⟨r₁, _ | ⟨r₂, _ | ⟨r₃, _ | ⟨r₄, l'⟩⟩⟩⟩
      · have hs0 : s = 0 := by simpa using hsum
        rw [hs0, monomial_zero', map_one]
        simp [integral_const, hN_ne]
      · have hs1 : s = Finsupp.single r₁ 1 := by simpa using hsum
        rw [hs1, hX_mon]
        have hLHS : ∫ y, sphereEval (X r₁) y ∂(Quadrature.sphereProbMeasure 9) = 0 := by
          refine s9_neg_integral_odd (sphereEval (X r₁)).continuous fun y ↦ ?_
          simp [sphereEval_apply]
        have hRHS : ∑ idx : Fin (5 + 2 * K), sphereEval (X r₁) (s9OddDesignPoint K hK idx) = 0 := by
          simp_rw [sphereEval_apply, eval_X, sum_fin_five_add_two_mul]
          have hpair (k : Fin K) :
              (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₁ +
                (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ :
                  EuclideanSpace ℝ (Fin 10)) r₁ = 0 := by
            have hn := congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k)) r₁
            change _ + (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ :
              EuclideanSpace ℝ (Fin 10)) r₁ = 0
            rw [hn, PiLp.neg_apply, add_neg_cancel]
          rw [Finset.sum_eq_zero fun k _ ↦ hpair k, add_zero]
          by_cases hr0 : r₁.1 = 0
          · have hpt (j : Fin 5) :
                (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₁ =
                  Real.cos (2 * Real.pi * ((1 : ℤ) : ℝ) * (j : ℝ) / 5) := by
              rw [s9OddDesignPoint_inl]; simp only [hr0, ↓reduceIte]; congr 1; push_cast; ring
            simp_rw [hpt]
            have hsum_c := sum_cos_two_pi_div_eq_zero 5 (by omega) 1
            have hnz : ((1 : ℤ) : ZMod 5) ≠ 0 := by decide
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnz] at hsum_c
            exact hsum_c
          · by_cases hr1 : r₁.1 = 1
            · have hpt (j : Fin 5) :
                  (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₁ =
                    Real.sin (2 * Real.pi * ((1 : ℤ) : ℝ) * (j : ℝ) / 5) := by
                rw [s9OddDesignPoint_inl]; simp only [hr1, one_ne_zero, ↓reduceIte]; congr 1
                push_cast; ring
              simp_rw [hpt]
              exact sum_sin_two_pi_div_eq_zero 5 (by omega) 1
            · refine Finset.sum_eq_zero fun j _ ↦ ?_
              rw [s9OddDesignPoint_inl]; simp only [hr0, hr1, ↓reduceIte]
        rw [hLHS, hRHS, mul_zero]
      · have hs2 : s = Finsupp.single r₁ 1 + Finsupp.single r₂ 1 := by simpa [add_assoc] using hsum
        have hmon : monomial s (1 : ℝ) = X r₁ * X r₂ := by
          rw [hs2, ← one_mul (1 : ℝ), ← monomial_mul_monomial, hX_mon, hX_mon]
        rw [hmon]
        let E := EuclideanSpace ℝ (Fin 10)
        have hLHS : ∫ y, sphereEval (X r₁ * X r₂) y ∂(Quadrature.sphereProbMeasure 9) =
            if r₁ = r₂ then (10 : ℝ)⁻¹ else 0 := by
          have heval (y : Quadrature.UnitSphere 9) : sphereEval (X r₁ * X r₂) y =
              ⟪EuclideanSpace.single r₁ (1 : ℝ), (y : E)⟫ *
                ⟪EuclideanSpace.single r₂ (1 : ℝ), (y : E)⟫ := by
            simp [sphereEval_apply, EuclideanSpace.inner_single_left]
          simp_rw [heval, Quadrature.sphereProbMeasure_def,
            TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
            EuclideanSpace.inner_single_left, PiLp.single_apply, finrank_euclideanSpace_fin]
          split_ifs <;> norm_num
        have hsum5 : ∑ j : Fin 5,
            (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : E) r₁ *
              (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : E) r₂ =
            if r₁ = r₂ ∧ r₁.1 < 2 then (5 : ℝ) / 2 else 0 := by
          by_cases h12 : r₁.1 < 2 ∧ r₂.1 < 2
          · have h5c : ∑ j : Fin 5,
                (((s9OddDesignPoint K hK ⟨j.1, by omega⟩ : E) r₁ *
                  (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : E) r₂ : ℝ) : ℂ) =
                if r₁ = r₂ then (5 : ℂ) / 2 else 0 := by
              have hpt (j : Fin 5) :
                  (((s9OddDesignPoint K hK ⟨j.1, by omega⟩ : E) r₁ *
                    (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : E) r₂ : ℝ) : ℂ) =
                    s9TrigCoeff (r₁.1 % 2) 1 * s9TrigCoeff (r₂.1 % 2) 1 *
                        s9OmegaExp 5 (1 + 1) j +
                      s9TrigCoeff (r₁.1 % 2) 1 * s9TrigCoeff (r₂.1 % 2) (-1) *
                        s9OmegaExp 5 (1 + -1) j +
                      s9TrigCoeff (r₁.1 % 2) (-1) * s9TrigCoeff (r₂.1 % 2) 1 *
                        s9OmegaExp 5 (-1 + 1) j +
                      s9TrigCoeff (r₁.1 % 2) (-1) * s9TrigCoeff (r₂.1 % 2) (-1) *
                        s9OmegaExp 5 (-1 + -1) j := by
                rw [s9OddDesignPoint_inl, s9OddDesignPoint_inl]
                have hf (r : Fin 10) (hr : r.1 < 2) :
                    (((if r.1 = 0 then Real.cos (2 * Real.pi * (j : ℝ) / 5)
                      else if r.1 = 1 then Real.sin (2 * Real.pi * (j : ℝ) / 5)
                      else 0 : ℝ)) : ℂ) =
                      s9TrigCoeff (r.1 % 2) 1 * s9OmegaExp 5 1 j +
                        s9TrigCoeff (r.1 % 2) (-1) * s9OmegaExp 5 (-1) j := by
                  rcases (by omega : r.1 = 0 ∨ r.1 = 1) with h0 | h1
                  · simpa [h0, mul_comm] using ofReal_cos_sin 0 (n := 5) 1 j
                  · simpa [h1, mul_comm] using ofReal_cos_sin 1 (n := 5) 1 j
                rw [Complex.ofReal_mul, hf r₁ h12.1, hf r₂ h12.2]
                simp_rw [s9OmegaExp_add]
                ring
              simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
                sum_s9OmegaExp (by omega : 1 ≤ 5)]
              have hp2 : (((1 + 1 : ℤ) : ZMod 5)) ≠ 0 := by decide
              have hm2 : (((-1 + -1 : ℤ) : ZMod 5)) ≠ 0 := by decide
              have hz1 : ((1 + -1 : ℤ) : ZMod 5) = 0 := by decide
              have hz2 : ((-1 + 1 : ℤ) : ZMod 5) = 0 := by decide
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp2,
                ite_eq_right_iff.mpr fun h ↦ absurd h hm2,
                ite_eq_left_iff.mpr fun h ↦ absurd hz1 h,
                ite_eq_left_iff.mpr fun h ↦ absurd hz2 h]
              simp only [mul_zero, zero_add, add_zero]
              by_cases hr : r₁ = r₂
              · subst hr; simp only [↓reduceIte]
                rcases (by omega : r₁.1 % 2 = 0 ∨ r₁.1 % 2 = 1) with hb | hb
                · simp [s9TrigCoeff, hb]; ring
                · simp only [s9TrigCoeff, hb, one_ne_zero, ↓reduceIte, Int.cast_one, Int.cast_neg]
                  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
                  field_simp [hI]; simp [Complex.I_sq]; ring
              · simp only [hr, ↓reduceIte]
                have hne_mod : r₁.1 % 2 ≠ r₂.1 % 2 := fun hm ↦ hr (Fin.ext (by omega))
                rcases (by omega : (r₁.1 % 2 = 0 ∧ r₂.1 % 2 = 1) ∨
                    (r₁.1 % 2 = 1 ∧ r₂.1 % 2 = 0)) with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
                  (simp only [s9TrigCoeff, hb1, hb2, one_ne_zero, ↓reduceIte,
                    Int.cast_one, Int.cast_neg]; ring)
            have hfin5 : ∑ j : Fin 5,
                (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : E) r₁ *
                  (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : E) r₂ =
                if r₁ = r₂ then (5 : ℝ) / 2 else 0 := by
              apply Complex.ofReal_injective; rw [Complex.ofReal_sum, h5c]
              split_ifs <;> push_cast <;> rfl
            rw [hfin5]
            by_cases hr : r₁ = r₂
            · simp [hr, h12.2]
            · simp [hr]
          · have hnot : ¬ (r₁ = r₂ ∧ r₁.1 < 2) := fun h ↦ h12 ⟨h.2, h.1 ▸ h.2⟩
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot]
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [s9OddDesignPoint_inl, s9OddDesignPoint_inl]
            rcases not_and_or.mp h12 with hn1 | hn2
            · have ha : r₁.1 ≠ 0 := by omega
              have hb : r₁.1 ≠ 1 := by omega
              simp [ha, hb]
            · have ha : r₂.1 ≠ 0 := by omega
              have hb : r₂.1 ≠ 1 := by omega
              simp [ha, hb]
        have hsumK : ∑ k : Fin K,
            ((s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : E) r₁ *
                (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : E) r₂ +
              (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ : E) r₁ *
                (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ : E) r₂) =
            if r₁ = r₂ then
              if r₁.1 < 2 then ((K : ℝ) - 10) / 5 else (5 + 2 * (K : ℝ)) / 10
            else 0 := by
          have hpair (k : Fin K) :
              (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : E) r₁ *
                  (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : E) r₂ +
                (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ : E) r₁ *
                  (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ : E) r₂ =
                2 * ((s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : E) r₁ *
                  (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : E) r₂) := by
            have hn1 := congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k)) r₁
            have hn2 := congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k)) r₂
            change _ + (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ : E) r₁ *
                (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ : E) r₂ = _
            rw [hn1, hn2, PiLp.neg_apply, PiLp.neg_apply]; ring
          simp_rw [hpair, ← Finset.mul_sum]
          let m₁ : ℕ := r₁.1 / 2
          let m₂ : ℕ := r₂.1 / 2
          let amp₁ : ℝ := if m₁ = 0 then Real.sqrt (((K : ℝ) - 10) / (5 * (K : ℝ)))
            else Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ)))
          let amp₂ : ℝ := if m₂ = 0 then Real.sqrt (((K : ℝ) - 10) / (5 * (K : ℝ)))
            else Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ)))
          have htrig_c : (∑ k : Fin K,
              (((if r₁.1 % 2 = 0 then
                  Real.cos (2 * Real.pi * ((m₁ + 1 : ℕ) : ℝ) * (k : ℝ) / K)
                else
                  Real.sin (2 * Real.pi * ((m₁ + 1 : ℕ) : ℝ) * (k : ℝ) / K)) *
                (if r₂.1 % 2 = 0 then
                  Real.cos (2 * Real.pi * ((m₂ + 1 : ℕ) : ℝ) * (k : ℝ) / K)
                else
                  Real.sin (2 * Real.pi * ((m₂ + 1 : ℕ) : ℝ) * (k : ℝ) / K)) : ℝ) : ℂ)) =
              if r₁ = r₂ then (K : ℂ) / 2 else 0 := by
            let f₁ : ℤ := m₁ + 1
            let f₂ : ℤ := m₂ + 1
            have hf1_bnd : 1 ≤ f₁ ∧ f₁ ≤ 5 := ⟨by dsimp [f₁]; omega, by dsimp [f₁, m₁]; omega⟩
            have hf2_bnd : 1 ≤ f₂ ∧ f₂ ≤ 5 := ⟨by dsimp [f₂]; omega, by dsimp [f₂, m₂]; omega⟩
            have hpt (k : Fin K) :
                (((if r₁.1 % 2 = 0 then
                    Real.cos (2 * Real.pi * ((m₁ + 1 : ℕ) : ℝ) * (k : ℝ) / K)
                  else
                    Real.sin (2 * Real.pi * ((m₁ + 1 : ℕ) : ℝ) * (k : ℝ) / K)) *
                  (if r₂.1 % 2 = 0 then
                    Real.cos (2 * Real.pi * ((m₂ + 1 : ℕ) : ℝ) * (k : ℝ) / K)
                  else
                    Real.sin (2 * Real.pi * ((m₂ + 1 : ℕ) : ℝ) * (k : ℝ) / K)) : ℝ) : ℂ) =
                  s9TrigCoeff (r₁.1 % 2) 1 * s9TrigCoeff (r₂.1 % 2) 1 *
                      s9OmegaExp K (f₁ + f₂) k +
                    s9TrigCoeff (r₁.1 % 2) 1 * s9TrigCoeff (r₂.1 % 2) (-1) *
                      s9OmegaExp K (f₁ + -f₂) k +
                    s9TrigCoeff (r₁.1 % 2) (-1) * s9TrigCoeff (r₂.1 % 2) 1 *
                      s9OmegaExp K (-f₁ + f₂) k +
                    s9TrigCoeff (r₁.1 % 2) (-1) * s9TrigCoeff (r₂.1 % 2) (-1) *
                      s9OmegaExp K (-f₁ + -f₂) k := by
              rw [Complex.ofReal_mul,
                show ((m₁ + 1 : ℕ) : ℝ) = (f₁ : ℝ) by dsimp [f₁]; push_cast; rfl,
                show ((m₂ + 1 : ℕ) : ℝ) = (f₂ : ℝ) by dsimp [f₂]; push_cast; rfl,
                ofReal_cos_sin (r₁.1 % 2) (n := K) f₁ k,
                ofReal_cos_sin (r₂.1 % 2) (n := K) f₂ k]
              simp_rw [s9OmegaExp_add]; ring
            simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_s9OmegaExp hK1]
            have hp : ((f₁ + f₂ : ℤ) : ZMod K) ≠ 0 :=
              zmod_ne_zero_of_abs_lt (by omega) (by omega)
            have hm : ((-f₁ + -f₂ : ℤ) : ZMod K) ≠ 0 :=
              zmod_ne_zero_of_abs_lt (by omega) (by omega)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp,
              ite_eq_right_iff.mpr fun h ↦ absurd h hm]
            simp only [mul_zero, zero_add, add_zero]
            by_cases hm12 : m₁ = m₂
            · have hf12 : f₁ = f₂ := by dsimp [f₁, f₂]; rw [hm12]
              have hz1 : ((f₁ + -f₂ : ℤ) : ZMod K) = 0 := by
                rw [hf12, add_neg_cancel, Int.cast_zero]
              have hz2 : ((-f₁ + f₂ : ℤ) : ZMod K) = 0 := by
                rw [hf12, neg_add_cancel, Int.cast_zero]
              rw [ite_eq_left_iff.mpr fun h ↦ absurd hz1 h,
                ite_eq_left_iff.mpr fun h ↦ absurd hz2 h]
              by_cases hr12 : r₁ = r₂
              · subst hr12; simp only [↓reduceIte]
                rcases (by omega : r₁.1 % 2 = 0 ∨ r₁.1 % 2 = 1) with hb | hb
                · simp [s9TrigCoeff, hb]; ring
                · simp only [s9TrigCoeff, hb, one_ne_zero, ↓reduceIte, Int.cast_one, Int.cast_neg]
                  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
                  field_simp [hI]; simp [Complex.I_sq]; ring
              · simp only [hr12, ↓reduceIte]
                have hne_mod : r₁.1 % 2 ≠ r₂.1 % 2 := fun h ↦ hr12 (Fin.ext (by
                  have hdiv : r₁.1 / 2 = r₂.1 / 2 := hm12; omega))
                rcases (by omega : (r₁.1 % 2 = 0 ∧ r₂.1 % 2 = 1) ∨
                    (r₁.1 % 2 = 1 ∧ r₂.1 % 2 = 0)) with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
                  (simp only [s9TrigCoeff, hb1, hb2, one_ne_zero, ↓reduceIte,
                    Int.cast_one, Int.cast_neg]; ring)
            · have hr12 : r₁ ≠ r₂ := fun h ↦ hm12 (by dsimp [m₁, m₂]; rw [h])
              simp only [hr12, ↓reduceIte]
              have hd1 : ((f₁ + -f₂ : ℤ) : ZMod K) ≠ 0 :=
                zmod_ne_zero_of_abs_lt (by dsimp [f₁, f₂]; omega) (by dsimp [f₁, f₂]; omega)
              have hd2 : ((-f₁ + f₂ : ℤ) : ZMod K) ≠ 0 :=
                zmod_ne_zero_of_abs_lt (by dsimp [f₁, f₂]; omega) (by dsimp [f₁, f₂]; omega)
              rw [ite_eq_right_iff.mpr fun h ↦ absurd h hd1,
                ite_eq_right_iff.mpr fun h ↦ absurd h hd2]
              ring
          have htrig_r : ∑ k : Fin K,
              (if r₁.1 % 2 = 0 then
                Real.cos (2 * Real.pi * ((m₁ + 1 : ℕ) : ℝ) * (k : ℝ) / K)
              else
                Real.sin (2 * Real.pi * ((m₁ + 1 : ℕ) : ℝ) * (k : ℝ) / K)) *
              (if r₂.1 % 2 = 0 then
                Real.cos (2 * Real.pi * ((m₂ + 1 : ℕ) : ℝ) * (k : ℝ) / K)
              else
                Real.sin (2 * Real.pi * ((m₂ + 1 : ℕ) : ℝ) * (k : ℝ) / K)) =
              if r₁ = r₂ then (K : ℝ) / 2 else 0 := by
            apply Complex.ofReal_injective; rw [Complex.ofReal_sum, htrig_c]
            split_ifs <;> push_cast <;> rfl
          have hfact : ∑ k : Fin K,
              (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : E) r₁ *
                (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : E) r₂ =
              amp₁ * amp₂ * ∑ k : Fin K,
                (if r₁.1 % 2 = 0 then
                  Real.cos (2 * Real.pi * ((m₁ + 1 : ℕ) : ℝ) * (k : ℝ) / K)
                else
                  Real.sin (2 * Real.pi * ((m₁ + 1 : ℕ) : ℝ) * (k : ℝ) / K)) *
                (if r₂.1 % 2 = 0 then
                  Real.cos (2 * Real.pi * ((m₂ + 1 : ℕ) : ℝ) * (k : ℝ) / K)
                else
                  Real.sin (2 * Real.pi * ((m₂ + 1 : ℕ) : ℝ) * (k : ℝ) / K)) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [s9OddDesignPoint_inr_pos, s9OddDesignPoint_inr_pos]
            dsimp only [amp₁, amp₂, m₁, m₂]; ring
          rw [hfact, htrig_r]
          by_cases hr12 : r₁ = r₂
          · subst hr12; simp only [↓reduceIte]
            by_cases hr0 : r₁.1 < 2
            · have hm10 : m₁ = 0 := by dsimp [m₁]; omega
              have hm20 : m₂ = 0 := by dsimp [m₂]; omega
              simp only [hr0, ↓reduceIte, amp₁, amp₂, hm10, hm20]
              calc
                2 * (Real.sqrt (((K : ℝ) - 10) / (5 * (K : ℝ))) *
                    Real.sqrt (((K : ℝ) - 10) / (5 * (K : ℝ))) * ((K : ℝ) / 2))
                    = (Real.sqrt (((K : ℝ) - 10) / (5 * (K : ℝ)))) ^ 2 * (K : ℝ) := by ring
                _ = (((K : ℝ) - 10) / (5 * (K : ℝ))) * (K : ℝ) := by rw [Real.sq_sqrt h0_nn]
                _ = ((K : ℝ) - 10) / 5 := by field_simp [hK_pos.ne']
            · have hm1n : m₁ ≠ 0 := by dsimp [m₁]; omega
              have hm2n : m₂ ≠ 0 := by dsimp [m₂]; omega
              simp only [hr0, ↓reduceIte, amp₁, amp₂, hm1n, hm2n]
              calc
                2 * (Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ))) *
                    Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ))) * ((K : ℝ) / 2))
                    = (Real.sqrt ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ)))) ^ 2 * (K : ℝ) := by ring
                _ = ((5 + 2 * (K : ℝ)) / (10 * (K : ℝ))) * (K : ℝ) := by rw [Real.sq_sqrt h1_nn]
                _ = (5 + 2 * (K : ℝ)) / 10 := by field_simp [hK_pos.ne']
          · simp [hr12]
        have hRHS : ∑ idx : Fin (5 + 2 * K),
            sphereEval (X r₁ * X r₂) (s9OddDesignPoint K hK idx) =
            if r₁ = r₂ then (5 + 2 * (K : ℝ)) / 10 else 0 := by
          simp_rw [sphereEval_apply, eval_mul, eval_X, sum_fin_five_add_two_mul]
          rw [hsum5, hsumK]
          by_cases hr12 : r₁ = r₂
          · subst hr12
            by_cases hr2 : r₁.1 < 2
            · simp only [hr2, and_self, ↓reduceIte]; ring
            · simp only [hr2, and_false, ↓reduceIte, zero_add]
          · simp [hr12]
        rw [hLHS, hRHS]
        by_cases hr12 : r₁ = r₂
        · simp only [hr12, ↓reduceIte]; push_cast; field_simp [hN_ne]
        · simp [hr12]
      · have hs3 : s = Finsupp.single r₁ 1 + Finsupp.single r₂ 1 + Finsupp.single r₃ 1 := by
          simpa [add_assoc] using hsum
        have hmon : monomial s (1 : ℝ) = X r₁ * X r₂ * X r₃ := by
          rw [hs3, ← one_mul (1 : ℝ), ← monomial_mul_monomial, hX_mon r₃,
            ← one_mul (1 : ℝ), ← monomial_mul_monomial, hX_mon r₁, hX_mon r₂]
        rw [hmon]
        have hLHS : ∫ y, sphereEval (X r₁ * X r₂ * X r₃) y ∂(Quadrature.sphereProbMeasure 9) =
            0 := by
          have hcont : Continuous (fun y : Quadrature.UnitSphere 9 ↦
              sphereEval (X r₁ * X r₂ * X r₃) y) := (sphereEval (X r₁ * X r₂ * X r₃)).continuous
          refine s9_neg_integral_odd hcont fun y ↦ ?_
          simp only [sphereEval_apply, eval_mul, eval_X, PiLp.neg_apply]; ring
        have hRHS : ∑ idx : Fin (5 + 2 * K),
            sphereEval (X r₁ * X r₂ * X r₃) (s9OddDesignPoint K hK idx) = 0 := by
          simp_rw [sphereEval_apply, eval_mul, eval_X, sum_fin_five_add_two_mul]
          have hpair (k : Fin K) :
              (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₁ *
                  (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ :
                    EuclideanSpace ℝ (Fin 10)) r₂ *
                  (s9OddDesignPoint K hK ⟨5 + 2 * k.1, by omega⟩ :
                    EuclideanSpace ℝ (Fin 10)) r₃ +
                (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ :
                    EuclideanSpace ℝ (Fin 10)) r₁ *
                  (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ :
                    EuclideanSpace ℝ (Fin 10)) r₂ *
                  (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ :
                    EuclideanSpace ℝ (Fin 10)) r₃ = 0 := by
            have hn1 := congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k)) r₁
            have hn2 := congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k)) r₂
            have hn3 := congrFun (congrArg WithLp.ofLp (s9OddDesignPoint_inr_neg K hK k)) r₃
            change _ + (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ :
                EuclideanSpace ℝ (Fin 10)) r₁ *
              (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ :
                EuclideanSpace ℝ (Fin 10)) r₂ *
              (s9OddDesignPoint K hK ⟨5 + 2 * k.1 + 1, by omega⟩ :
                EuclideanSpace ℝ (Fin 10)) r₃ = 0
            rw [hn1, hn2, hn3, PiLp.neg_apply, PiLp.neg_apply, PiLp.neg_apply]; ring
          rw [Finset.sum_eq_zero fun k _ ↦ hpair k, add_zero]
          by_cases hlt : r₁.1 < 2 ∧ r₂.1 < 2 ∧ r₃.1 < 2
          · have h5c : (∑ j : Fin 5,
                (((s9OddDesignPoint K hK ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₁ *
                  (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₂ *
                  (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₃ : ℝ) :
                  ℂ)) = 0 := by
              have hpt (j : Fin 5) :
                  (((s9OddDesignPoint K hK ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₁ *
                    (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₂ *
                    (s9OddDesignPoint K hK ⟨j.1, by omega⟩ : EuclideanSpace ℝ (Fin 10)) r₃ : ℝ) :
                    ℂ) =
                    s9TrigCoeff (r₁.1 % 2) 1 * s9TrigCoeff (r₂.1 % 2) 1 * s9TrigCoeff (r₃.1 % 2) 1 *
                      s9OmegaExp 5 (1 + 1 + 1) j +
                    s9TrigCoeff (r₁.1 % 2) 1 * s9TrigCoeff (r₂.1 % 2) 1 *
                      s9TrigCoeff (r₃.1 % 2) (-1) * s9OmegaExp 5 (1 + 1 + -1) j +
                    s9TrigCoeff (r₁.1 % 2) 1 * s9TrigCoeff (r₂.1 % 2) (-1) *
                      s9TrigCoeff (r₃.1 % 2) 1 * s9OmegaExp 5 (1 + -1 + 1) j +
                    s9TrigCoeff (r₁.1 % 2) 1 * s9TrigCoeff (r₂.1 % 2) (-1) *
                      s9TrigCoeff (r₃.1 % 2) (-1) * s9OmegaExp 5 (1 + -1 + -1) j +
                    s9TrigCoeff (r₁.1 % 2) (-1) * s9TrigCoeff (r₂.1 % 2) 1 *
                      s9TrigCoeff (r₃.1 % 2) 1 * s9OmegaExp 5 (-1 + 1 + 1) j +
                    s9TrigCoeff (r₁.1 % 2) (-1) * s9TrigCoeff (r₂.1 % 2) 1 *
                      s9TrigCoeff (r₃.1 % 2) (-1) * s9OmegaExp 5 (-1 + 1 + -1) j +
                    s9TrigCoeff (r₁.1 % 2) (-1) * s9TrigCoeff (r₂.1 % 2) (-1) *
                      s9TrigCoeff (r₃.1 % 2) 1 * s9OmegaExp 5 (-1 + -1 + 1) j +
                    s9TrigCoeff (r₁.1 % 2) (-1) * s9TrigCoeff (r₂.1 % 2) (-1) *
                      s9TrigCoeff (r₃.1 % 2) (-1) * s9OmegaExp 5 (-1 + -1 + -1) j := by
                rw [s9OddDesignPoint_inl, s9OddDesignPoint_inl, s9OddDesignPoint_inl]
                have hf (r : Fin 10) (hr : r.1 < 2) :
                    (((if r.1 = 0 then Real.cos (2 * Real.pi * (j : ℝ) / 5)
                      else if r.1 = 1 then Real.sin (2 * Real.pi * (j : ℝ) / 5)
                      else 0 : ℝ)) : ℂ) =
                      s9TrigCoeff (r.1 % 2) 1 * s9OmegaExp 5 1 j +
                        s9TrigCoeff (r.1 % 2) (-1) * s9OmegaExp 5 (-1) j := by
                  rcases (by omega : r.1 = 0 ∨ r.1 = 1) with h0 | h1
                  · simpa [h0, mul_comm] using ofReal_cos_sin 0 (n := 5) 1 j
                  · simpa [h1, mul_comm] using ofReal_cos_sin 1 (n := 5) 1 j
                rw [Complex.ofReal_mul, Complex.ofReal_mul,
                  hf r₁ hlt.1, hf r₂ hlt.2.1, hf r₃ hlt.2.2]
                simp_rw [s9OmegaExp_add]; ring
              simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum,
                sum_s9OmegaExp (by omega : 1 ≤ 5)]
              have hz1 : (if ((1 + 1 + 1 : ℤ) : ZMod 5) = 0 then ((5 : ℕ) : ℂ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
              have hz2 : (if ((1 + 1 + -1 : ℤ) : ZMod 5) = 0 then ((5 : ℕ) : ℂ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
              have hz3 : (if ((1 + -1 + 1 : ℤ) : ZMod 5) = 0 then ((5 : ℕ) : ℂ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
              have hz4 : (if ((1 + -1 + -1 : ℤ) : ZMod 5) = 0 then ((5 : ℕ) : ℂ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
              have hz5 : (if ((-1 + 1 + 1 : ℤ) : ZMod 5) = 0 then ((5 : ℕ) : ℂ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
              have hz6 : (if ((-1 + 1 + -1 : ℤ) : ZMod 5) = 0 then ((5 : ℕ) : ℂ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
              have hz7 : (if ((-1 + -1 + 1 : ℤ) : ZMod 5) = 0 then ((5 : ℕ) : ℂ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
              have hz8 : (if ((-1 + -1 + -1 : ℤ) : ZMod 5) = 0 then ((5 : ℕ) : ℂ) else 0) = 0 :=
                ite_eq_right_iff.mpr fun h ↦ absurd h (by decide)
              rw [hz1, hz2, hz3, hz4, hz5, hz6, hz7, hz8]; ring
            apply Complex.ofReal_injective; rw [Complex.ofReal_sum, h5c, Complex.ofReal_zero]
          · refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [s9OddDesignPoint_inl, s9OddDesignPoint_inl, s9OddDesignPoint_inl]
            rcases not_and_or.mp hlt with hn1 | h23
            · have ha : r₁.1 ≠ 0 := by omega
              have hb : r₁.1 ≠ 1 := by omega
              simp [ha, hb]
            · rcases not_and_or.mp h23 with hn2 | hn3
              · have ha : r₂.1 ≠ 0 := by omega
                have hb : r₂.1 ≠ 1 := by omega
                simp [ha, hb]
              · have ha : r₃.1 ≠ 0 := by omega
                have hb : r₃.1 ≠ 1 := by omega
                simp [ha, hb]
        rw [hLHS, hRHS, mul_zero]
      · simp only [List.length_cons] at hlen_le; omega
    have hL : ∫ y, sphereEval P y ∂(Quadrature.sphereProbMeasure 9) =
        ∑ s ∈ P.support, P.coeff s *
          ∫ y, sphereEval (monomial s (1 : ℝ)) y ∂(Quadrature.sphereProbMeasure 9) := by
      conv_lhs => rw [has]
      simp only [map_sum, map_smul, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
        Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      have hint (s : Fin 10 →₀ ℕ) :
          Integrable (fun y : Quadrature.UnitSphere 9 ↦
            P.coeff s * sphereEval (monomial s (1 : ℝ)) y) (Quadrature.sphereProbMeasure 9) :=
        ((sphereEval (monomial s (1 : ℝ))).continuous.const_mul
          (P.coeff s)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      rw [integral_finsetSum P.support fun s _ ↦ hint s]
      exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
    have hR : ((5 + 2 * K : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (5 + 2 * K),
          sphereEval P (s9OddDesignPoint K hK idx) =
        ∑ s ∈ P.support, P.coeff s *
          (((5 + 2 * K : ℕ) : ℝ)⁻¹ * ∑ idx : Fin (5 + 2 * K),
            sphereEval (monomial s (1 : ℝ)) (s9OddDesignPoint K hK idx)) := by
      conv_lhs => rw [has]
      simp only [map_sum, map_smul, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [← Finset.mul_sum]; ring
    rw [hL, hR]
    exact Finset.sum_congr rfl fun s hs ↦ by rw [hterm s hs]
  have hset : IsSphericalDesignSet 9 3 (s9OddDesignSet K hK) := by
    rw [s9OddDesignSet, isSphericalDesignSet_image_of_equal_fibers 9 3 (5 + 2 * K) 1
      (by omega) le_rfl (s9OddDesignPoint K hK)]
    · exact hdes
    · intro z hz; obtain ⟨idx₀, _, rfl⟩ := Finset.mem_image.mp hz
      have hfilt : Finset.univ.filter
          (fun idx ↦ s9OddDesignPoint K hK idx = s9OddDesignPoint K hK idx₀) = {idx₀} := by
        ext idx; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact hinj.eq_iff
      rw [hfilt, Finset.card_singleton]
  exact ⟨hdes, hset, hinj, hcard⟩

/-- **Complete classification of spherical $3$-designs on $S^9$**:
an $n$-point spherical $3$-design on $S^9$ exists if and only if $n \ge 20$ is even or
$n \ge 25$ is odd (equivalently `n = 20 ∨ n = 22 ∨ n = 24 ∨ 25 ≤ n`). -/
theorem exists_three_design_s9_iff (n : ℕ) :
    (∃ X : Finset (Quadrature.UnitSphere 9), IsSphericalDesignSet 9 3 X ∧ #X = n) ↔
      n = 20 ∨ n = 22 ∨ n = 24 ∨ 25 ≤ n := by
  constructor
  · rintro ⟨X, hX, hc⟩
    by_contra hnot
    rcases (by omega : n ≤ 19 ∨ n = 21 ∨ n = 23) with h19 | rfl | rfl
    · exact (no_isSphericalDesign_three_of_le (d := 9) (n := n) (by omega)).2 ⟨X, hX, hc⟩
    · have hdes := (isSphericalDesignSet_iff_isSphericalDesign 9 3).mp hX
      exact no_three_design_s9_twenty_one
        ⟨fun i ↦ X.equivFin.symm (finCongr hc.symm i),
          (Quadrature.isSphericalDesign_iff 9 3 _).mpr ⟨by omega, fun P hP ↦ by
            have heq := (Quadrature.isSphericalDesign_iff 9 3 _).mp hdes |>.2 P hP
            have hsum : ∑ i : Fin 21, sphereEval P (X.equivFin.symm (finCongr hc.symm i)) =
                ∑ i : Fin #X, sphereEval P (X.equivFin.symm i) :=
              Equiv.sum_comp (finCongr hc.symm) (fun i ↦ sphereEval P (X.equivFin.symm i))
            have hcard : ((21 : ℕ) : ℝ) = (#X : ℝ) := congrArg (Nat.cast : ℕ → ℝ) hc.symm
            rw [hsum, hcard]
            exact heq⟩⟩
    · exact no_three_designSet_s9_twenty_three ⟨X, hX, hc⟩
  · rintro (rfl | rfl | rfl | h25)
    · obtain ⟨_, hset, _, hcard⟩ :=
        isSphericalDesign_torus_three_even (d := 9) (n := 20) (by decide) (by decide) (by omega)
      exact ⟨_, hset, hcard⟩
    · obtain ⟨_, hset, _, hcard⟩ :=
        isSphericalDesign_torus_three_even (d := 9) (n := 22) (by decide) (by decide) (by omega)
      exact ⟨_, hset, hcard⟩
    · obtain ⟨_, hset, _, hcard⟩ :=
        isSphericalDesign_torus_three_even (d := 9) (n := 24) (by decide) (by decide) (by omega)
      exact ⟨_, hset, hcard⟩
    · rcases Nat.even_or_odd n with hev | hodd
      · obtain ⟨_, hset, _, hcard⟩ :=
          isSphericalDesign_torus_three_even (d := 9) (n := n) (by decide) hev (by omega)
        exact ⟨_, hset, hcard⟩
      · rcases eq_or_lt_of_le h25 with rfl | h26
        · exact ⟨ex2Set, isSphericalDesignSet_ex2, card_ex2Set⟩
        · obtain ⟨K, hK_eq⟩ : ∃ K, n = 5 + 2 * K := ⟨(n - 5) / 2, by
            rcases hodd with ⟨m, rfl⟩; omega⟩
          have hK11 : 11 ≤ K := by omega
          obtain ⟨_, hset, _, hcard⟩ := isSphericalDesign_s9OddDesignPoint hK11
          exact ⟨_, hset, hcard.trans hK_eq.symm⟩

/-- **Indexed-family classification of spherical $3$-designs on $S^9$**:
an $n$-point spherical $3$-design `x : Fin n → UnitSphere 9` exists if and only if
`n = 20 ∨ n = 22 ∨ n = 24 ∨ 25 ≤ n`. -/
theorem exists_isSphericalDesign_s9_iff (n : ℕ) :
    (∃ x : Fin n → Quadrature.UnitSphere 9, Quadrature.IsSphericalDesign 9 3 x) ↔
      n = 20 ∨ n = 22 ∨ n = 24 ∨ 25 ≤ n := by
  constructor
  · rintro ⟨x, hx⟩
    by_contra hnot
    rcases (by omega : n ≤ 19 ∨ n = 21 ∨ n = 23) with h19 | rfl | rfl
    · exact (no_isSphericalDesign_three_of_le (d := 9) (n := n) (by omega)).1 ⟨x, hx⟩
    · exact no_three_design_s9_twenty_one ⟨x, hx⟩
    · exact no_three_design_s9_twenty_three ⟨x, hx⟩
  · intro hn
    obtain ⟨X, hX, hc⟩ := (exists_three_design_s9_iff n).mpr hn
    have hdes := (isSphericalDesignSet_iff_isSphericalDesign 9 3).mp hX
    exact ⟨fun i ↦ X.equivFin.symm (finCongr hc.symm i),
      (Quadrature.isSphericalDesign_iff 9 3 _).mpr ⟨by omega, fun P hP ↦ by
        have heq := (Quadrature.isSphericalDesign_iff 9 3 _).mp hdes |>.2 P hP
        have hsum : ∑ i : Fin n, sphereEval P (X.equivFin.symm (finCongr hc.symm i)) =
            ∑ i : Fin #X, sphereEval P (X.equivFin.symm i) :=
          Equiv.sum_comp (finCongr hc.symm) (fun i ↦ sphereEval P (X.equivFin.symm i))
        have hcard : (n : ℝ) = (#X : ℝ) := by exact_mod_cast hc.symm
        rw [hsum, hcard]
        exact heq⟩⟩

/-- `n = 25` is the minimum odd size for which a spherical $3$-design on $S^9$ exists. -/
theorem ex2_min_odd_s9 {n : ℕ} (hodd : Odd n)
    (h : ∃ X : Finset (Quadrature.UnitSphere 9), IsSphericalDesignSet 9 3 X ∧ #X = n) :
    25 ≤ n := by
  rw [exists_three_design_s9_iff] at h
  rcases h with rfl | rfl | rfl | h25
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact absurd hodd (by decide)
  · exact h25

end Papers.arxiv_2406_04011

end
