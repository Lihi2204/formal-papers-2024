module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amirhossein Mashghdoust, Stephane Durocher,
   "Hyperplane Distance Depth", arXiv:2411.06114, https://arxiv.org/abs/2411.06114. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Hull
public import Papers.arxiv_2411_06114.Defs
public import Papers.arxiv_2411_06114.Properties
public import Papers.arxiv_2411_06114.MedianIntersections

import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Hyperplane Distance Depth: Refutation of `MedianInCH` and Positive `2a`-Radius Enclosure

Formalizes the exact resolution of Theorem `\label{MedianInCH}` (`main.tex:186-192`) from
*Hyperplane Distance Depth* (Amirhossein Mashghdoust and Stephane Durocher, `arXiv:2411.06114`),
together with a positive replacement enclosure theorem in `ℝ^2` used by the approximation
algorithm (Theorem `\label{thm:medianApproximate2D}`).

## Main results

- `hddMedian_mem_convexHull_1D`: In `ℝ^1`, every HDD median lies in `convexHull ℝ P`.
- `exists_generalPosition_no_hddMedian_in_convexHull` and `not_hddMedian_always_in_convexHull`:
  Refutation of Theorem `\label{MedianInCH}` (`main.tex:186-192`) via an explicit 8-point
  integer configuration in `ℝ^2` in strict general position where **no** HDD median lies in
  `convexHull ℝ P`.
- `hddMedian_dist_lt_two_diam_2D` and `hddMedian_mem_sixDiamSquare_2D`: Positive replacement
  enclosure lemma in `ℝ^2` showing that for any general-position `P ⊂ ℝ^2` with `3 ≤ P.card`,
  every HDD median lies within `< 2 * diam(P)` of some point of `P`, hence inside the
  `6a × 6a` axis-aligned square around any point of `P`.
-/

public section

namespace Papers.arxiv_2411_06114

/-! ### Helper Constructors and 2D Distance Formulas -/

/-- Coordinate extensionality in `ℝ^1`. -/
public theorem pt1_ext {a b : Point 1} (h0 : a 0 = b 0) : a = b := by
  ext k
  fin_cases k
  exact h0

/-- Coordinate extensionality in `ℝ^2`. -/
public theorem pt2_ext {a b : Point 2} (h0 : a 0 = b 0) (h1 : a 1 = b 1) : a = b := by
  ext k
  fin_cases k
  · exact h0
  · exact h1

/-- Unit-normal representation of the line through two distinct points `a ≠ b` in `ℝ^2`. -/
public noncomputable def lineRep2D (a b : Point 2) (hab : a ≠ b) : HyperplaneRep 2 :=
  let dx := b 0 - a 0
  let dy := b 1 - a 1
  let L := Real.sqrt (dx ^ 2 + dy ^ 2)
  { normal := pt2 (dy / L) (-dx / L)
    norm_eq_one := by
      have hsq_pos : 0 < dx ^ 2 + dy ^ 2 := by
        by_contra hle
        push Not at hle
        have hdx : dx = 0 := by nlinarith
        have hdy : dy = 0 := by nlinarith
        exact hab (pt2_ext (by linarith) (by linarith))
      have hL_pos : 0 < L := Real.sqrt_pos.mpr hsq_pos
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [pt2_zero, pt2_one, Real.norm_eq_abs, sq_abs]
      have h1 : (dy / L) ^ 2 + (-dx / L) ^ 2 = 1 := by
        rw [div_pow, div_pow, ← add_div, neg_sq, add_comm,
          Real.sq_sqrt (le_of_lt hsq_pos), div_self (ne_of_gt hsq_pos)]
      rw [h1, Real.sqrt_one]
    offset := (dy * a 0 - dx * a 1) / L }

/-- The affine line through `a ≠ b` in `ℝ^2` coincides with `(lineRep2D a b hab).toAffineSubspace`.
-/
public theorem affineSpan_pair_eq_lineRep2D {a b : Point 2} (hab : a ≠ b) :
    affineSpan ℝ ({a, b} : Set (Point 2)) = (lineRep2D a b hab).toAffineSubspace := by
  apply affineSpan_pair_eq_hyperplaneRep hab
  · rw [HyperplaneRep.mem_toAffineSubspace_iff]
    dsimp [lineRep2D]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [pt2_zero, pt2_one, RCLike.inner_apply, conj_trivial]
    ring
  · rw [HyperplaneRep.mem_toAffineSubspace_iff]
    dsimp [lineRep2D]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [pt2_zero, pt2_one, RCLike.inner_apply, conj_trivial]
    ring

/-- Explicit point-to-line distance formula in `ℝ^2`. -/
public theorem infDist_affineSpan_pair_2D {a b : Point 2} (hab : a ≠ b) (q : Point 2) :
    Metric.infDist q (affineSpan ℝ ({a, b} : Set (Point 2)) : Set (Point 2)) =
      |((b 1 - a 1) * q 0 - (b 0 - a 0) * q 1 - ((b 1 - a 1) * a 0 - (b 0 - a 0) * a 1)) /
        Real.sqrt ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2)| := by
  rw [affineSpan_pair_eq_lineRep2D hab, HyperplaneRep.infDist_eq_abs_signedDist,
    HyperplaneRep.signedDist_eq]
  dsimp [lineRep2D]
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [pt2_zero, pt2_one, RCLike.inner_apply, conj_trivial]
  congr 1
  ring

/-- Explicit Euclidean distance formula in `ℝ^2`. -/
public theorem dist_pt2_eq_sqrt (a b : Point 2) :
    dist a b = Real.sqrt ((a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2) := by
  rw [dist_eq_norm, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]

/-! ### Part 1: Theorem `\label{MedianInCH}` — 1D Positive Case and Disproof in `ℝ^2` -/

/-- In `ℝ^1`, every HDD median of a nonempty finite point set lies in its convex hull. -/
public theorem hddMedian_mem_convexHull_1D {P : Finset (Point 1)} (hP : P.Nonempty)
    {q : Point 1} (hq : IsHddMedian P q) :
    q ∈ convexHull ℝ (P : Set (Point 1)) := by
  classical
  have huniv : IsUnivariateMedian P q := (hddMedian_iff_univariateMedian_1D P q).mp hq
  rw [isUnivariateMedian_iff] at huniv
  have hcard_pos : 0 < P.card := Finset.card_pos.mpr hP
  have hle_ex : ∃ p₁ ∈ P, p₁ 0 ≤ q 0 := by
    by_contra hnone
    push Not at hnone
    have hfilt : P.filter (fun p => q 0 < p 0) = P :=
      Finset.filter_eq_self.mpr hnone
    have h2 := huniv.2
    rw [hfilt] at h2
    omega
  have hge_ex : ∃ p₂ ∈ P, q 0 ≤ p₂ 0 := by
    by_contra hnone
    push Not at hnone
    have hfilt : P.filter (fun p => p 0 < q 0) = P :=
      Finset.filter_eq_self.mpr hnone
    have h1 := huniv.1
    rw [hfilt] at h1
    omega
  obtain ⟨p₁, hp₁P, hp₁_le⟩ := hle_ex
  obtain ⟨p₂, hp₂P, hp₂_ge⟩ := hge_ex
  by_cases heq : p₁ 0 = p₂ 0
  · have hq_eq : q = p₁ := pt1_ext (by linarith)
    rw [hq_eq]
    exact subset_convexHull ℝ (P : Set (Point 1)) hp₁P
  · have hdiff : 0 < p₂ 0 - p₁ 0 :=
      lt_of_le_of_ne (by linarith) (sub_ne_zero.mpr (Ne.symm heq)).symm
    let t : ℝ := (q 0 - p₁ 0) / (p₂ 0 - p₁ 0)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hdiff)
    have ht1 : t ≤ 1 := (div_le_one hdiff).mpr (by linarith)
    have hcomb : (1 - t) • p₁ + t • p₂ = q := by
      apply pt1_ext
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, t]
      field_simp [ne_of_gt hdiff]
      ring
    rw [← hcomb]
    exact (convex_convexHull ℝ (P : Set (Point 1)))
      (subset_convexHull ℝ (P : Set (Point 1)) hp₁P)
      (subset_convexHull ℝ (P : Set (Point 1)) hp₂P)
      (by linarith) ht0 (by ring)

/-- Exact integer coordinates for the 8-point strict-general-position counterexample to Theorem
`\label{MedianInCH}` (`main.tex:186-192`). -/
private def chPtInt (i : Fin 8) : ℤ × ℤ :=
  match i.1 with
  | 0 => (1000000, 1000000)
  | 1 => (1100000, 1100001)
  | 2 => (1200000, 1200004)
  | 3 => (1300000, 1300009)
  | 4 => (1400000, 1400016)
  | 5 => (1500000, 1500025)
  | 6 => (10000, -10000)
  | _ => (20000, -20000)

/-- The 8-point configuration `Fin 8 → Point 2` refuting Theorem `\label{MedianInCH}`. -/
public def chCounterexamplePt (i : Fin 8) : Point 2 :=
  pt2 (chPtInt i).1 (chPtInt i).2

/-- The 8-point strict-general-position counterexample set `P ⊂ ℝ^2` whose HDD medians all lie
strictly outside `convexHull ℝ P` (refuting Theorem `\label{MedianInCH}`, `main.tex:186-192`). -/
public noncomputable def convexHullCounterexample : Finset (Point 2) := by
  classical
  exact Finset.univ.image chCounterexamplePt

private lemma chPtInt_injective : Function.Injective chPtInt := by
  intro i j h
  fin_cases i <;> fin_cases j <;> simp [chPtInt] at h <;> rfl

private lemma chCounterexamplePt_injective : Function.Injective chCounterexamplePt := by
  intro i j h
  apply chPtInt_injective
  have h0 := congrArg (fun p : Point 2 => p 0) h
  have h1 := congrArg (fun p : Point 2 => p 1) h
  simp only [chCounterexamplePt, pt2_zero, pt2_one] at h0 h1
  exact Prod.ext (Int.cast_injective h0) (Int.cast_injective h1)

private lemma chPtInt_cross_ne_zero :
    ∀ i j k : Fin 8, i ≠ j → i ≠ k → j ≠ k →
      ((chPtInt j).1 - (chPtInt i).1) * ((chPtInt k).2 - (chPtInt i).2) -
      ((chPtInt j).2 - (chPtInt i).2) * ((chPtInt k).1 - (chPtInt i).1) ≠ 0 := by
  decide

/-- `convexHullCounterexample` has cardinality 8. -/
public theorem convexHullCounterexample_card : convexHullCounterexample.card = 8 := by
  classical
  rw [convexHullCounterexample, Finset.card_image_of_injective _ chCounterexamplePt_injective,
    Finset.card_univ, Fintype.card_fin]

/-- `convexHullCounterexample` is in strict general position in `ℝ^2`. -/
public theorem convexHullCounterexample_generalPosition :
    InGeneralPosition convexHullCounterexample := by
  classical
  apply inGeneralPosition_2D_of_cross
  intro a ha b hb c hc hab hac hbc
  rw [convexHullCounterexample, Finset.mem_image] at ha hb hc
  obtain ⟨i, _, rfl⟩ := ha
  obtain ⟨j, _, rfl⟩ := hb
  obtain ⟨k, _, rfl⟩ := hc
  have hij : i ≠ j := fun h => hab (by rw [h])
  have hik : i ≠ k := fun h => hac (by rw [h])
  have hjk : j ≠ k := fun h => hbc (by rw [h])
  have hZ := chPtInt_cross_ne_zero i j k hij hik hjk
  simp only [chCounterexamplePt, pt2_zero, pt2_one]
  exact_mod_cast hZ

/-- Oriented normal components `(ux, uy, c)` for pair `(i, j)` (`i < j`) of
`convexHullCounterexample`. -/
private noncomputable def chPairData (i j : Fin 8) : ℝ × ℝ × ℝ :=
  if i.1 < 6 ∧ j.1 < 6 then
    let xi : ℝ := (chPtInt i).1
    let yi : ℝ := (chPtInt i).2
    let xj : ℝ := (chPtInt j).1
    let yj : ℝ := (chPtInt j).2
    let dx := xj - xi
    let dy := yj - yi
    let L := Real.sqrt (dx ^ 2 + dy ^ 2)
    (dy / L, -dx / L, (dy * xi - dx * yi) / L)
  else if i.1 = 6 ∧ j.1 = 7 then
    (1 / Real.sqrt 2, 1 / Real.sqrt 2, 0)
  else
    let xi : ℝ := (chPtInt i).1
    let yi : ℝ := (chPtInt i).2
    let xj : ℝ := (chPtInt j).1
    let yj : ℝ := (chPtInt j).2
    let dx := xi - xj
    let dy := yi - yj
    let L := Real.sqrt (dx ^ 2 + dy ^ 2)
    (dy / L, -dx / L, (dy * xj - dx * yj) / L)

private lemma chPairData_dist {i j : Fin 8} (hij : i < j) (q : Point 2) :
    Metric.infDist q
      (affineSpan ℝ ({chCounterexamplePt i, chCounterexamplePt j} : Set (Point 2)) :
        Set (Point 2)) =
      |(chPairData i j).1 * q 0 + (chPairData i j).2.1 * q 1 - (chPairData i j).2.2| := by
  have hne : chCounterexamplePt i ≠ chCounterexamplePt j :=
    fun h => ne_of_lt hij (chCounterexamplePt_injective h)
  rw [infDist_affineSpan_pair_2D hne]
  by_cases h1 : i.1 < 6 ∧ j.1 < 6
  · simp only [chPairData, h1, and_self, ↓reduceIte, chCounterexamplePt, pt2_zero, pt2_one]
    congr 1; ring
  · by_cases h2 : i.1 = 6 ∧ j.1 = 7
    · have hi6 : i = 6 := Fin.ext h2.1
      have hj7 : j = 7 := Fin.ext h2.2
      subst hi6; subst hj7
      have hdata : chPairData 6 7 = (1 / Real.sqrt 2, 1 / Real.sqrt 2, 0) := by
        simp [chPairData]
      rw [hdata]
      have hsq : Real.sqrt ((chCounterexamplePt 7 0 - chCounterexamplePt 6 0) ^ 2 +
          (chCounterexamplePt 7 1 - chCounterexamplePt 6 1) ^ 2) = 10000 * Real.sqrt 2 := by
        have hval : (chCounterexamplePt 7 0 - chCounterexamplePt 6 0) ^ 2 +
            (chCounterexamplePt 7 1 - chCounterexamplePt 6 1) ^ 2 = 10000 ^ 2 * 2 := by
          norm_num [chCounterexamplePt, chPtInt, pt2_zero, pt2_one]
        rw [hval, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
      rw [hsq, ← abs_neg]
      congr 1
      have h60 : chCounterexamplePt 6 0 = 10000 := by
        norm_num [chCounterexamplePt, chPtInt, pt2_zero]
      have h61 : chCounterexamplePt 6 1 = -10000 := by
        norm_num [chCounterexamplePt, chPtInt, pt2_one]
      have h70 : chCounterexamplePt 7 0 = 20000 := by
        norm_num [chCounterexamplePt, chPtInt, pt2_zero]
      have h71 : chCounterexamplePt 7 1 = -20000 := by
        norm_num [chCounterexamplePt, chPtInt, pt2_one]
      rw [h60, h61, h70, h71]
      have hne2 : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [hne2]
      ring
    · simp only [chPairData, h1, h2, ↓reduceIte, chCounterexamplePt, pt2_zero, pt2_one]
      have hsq :
          ((chPtInt j).1 - (chPtInt i).1 : ℝ) ^ 2 + ((chPtInt j).2 - (chPtInt i).2 : ℝ) ^ 2 =
          ((chPtInt i).1 - (chPtInt j).1 : ℝ) ^ 2 + ((chPtInt i).2 - (chPtInt j).2 : ℝ) ^ 2 := by
        ring
      rw [hsq, ← abs_neg]
      congr 1
      ring

private lemma chPtInt_ray1_eq {i : Fin 8} (hi : i.1 < 6) :
    ((chPtInt i).1 : ℝ) = 1000000 + 100000 * (i.1 : ℝ) ∧
    ((chPtInt i).2 : ℝ) = 1000000 + 100000 * (i.1 : ℝ) + (i.1 : ℝ) ^ 2 := by
  fin_cases i
  · norm_num [chPtInt]
  · norm_num [chPtInt]
  · norm_num [chPtInt]
  · norm_num [chPtInt]
  · norm_num [chPtInt]
  · norm_num [chPtInt]
  · exact (Nat.not_lt.mpr (by decide : 6 ≤ (6 : Fin 8).1) hi).elim
  · exact (Nat.not_lt.mpr (by decide : 6 ≤ (7 : Fin 8).1) hi).elim

private lemma chPtInt_ray2_eq {j : Fin 8} (hj : 6 ≤ j.1) :
    ∃ T : ℝ, ((chPtInt j).1 : ℝ) = T ∧ ((chPtInt j).2 : ℝ) = -T ∧
      10000 ≤ T ∧ T ≤ 20000 := by
  fin_cases j
  · exact (Nat.not_le.mpr (by decide : (0 : Fin 8).1 < 6) hj).elim
  · exact (Nat.not_le.mpr (by decide : (1 : Fin 8).1 < 6) hj).elim
  · exact (Nat.not_le.mpr (by decide : (2 : Fin 8).1 < 6) hj).elim
  · exact (Nat.not_le.mpr (by decide : (3 : Fin 8).1 < 6) hj).elim
  · exact (Nat.not_le.mpr (by decide : (4 : Fin 8).1 < 6) hj).elim
  · exact (Nat.not_le.mpr (by decide : (5 : Fin 8).1 < 6) hj).elim
  · exact ⟨10000, by norm_num [chPtInt], by norm_num [chPtInt], by norm_num, by norm_num⟩
  · exact ⟨20000, by norm_num [chPtInt], by norm_num [chPtInt], by norm_num, by norm_num⟩

private lemma chPairData_ray1_bounds {i j : Fin 8} (hij : i < j) (hi : i.1 < 6) (hj : j.1 < 6) :
    0 ≤ (chPairData i j).1 + (chPairData i j).2.1 ∧
    (chPairData i j).2.1 ≤ -(2 / 3 : ℝ) ∧
    0 ≤ (chPairData i j).2.2 ∧
    (chPairData i j).2.2 ≤ 110 := by
  have hcond : i.1 < 6 ∧ j.1 < 6 := ⟨hi, hj⟩
  have hdata : chPairData i j =
      let xi : ℝ := (chPtInt i).1
      let yi : ℝ := (chPtInt i).2
      let xj : ℝ := (chPtInt j).1
      let yj : ℝ := (chPtInt j).2
      let dx := xj - xi
      let dy := yj - yi
      let L := Real.sqrt (dx ^ 2 + dy ^ 2)
      (dy / L, -dx / L, (dy * xi - dx * yi) / L) := by
    simp only [chPairData, hcond, and_self, ↓reduceIte]
  rw [hdata]
  obtain ⟨hxi', hyi'⟩ := chPtInt_ray1_eq hi
  obtain ⟨hxj', hyj'⟩ := chPtInt_ray1_eq hj
  have ha0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have hab : (1 : ℝ) ≤ (j.1 : ℝ) - (i.1 : ℝ) := by
    have : (i.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast (hij : i.1 + 1 ≤ j.1)
    linarith
  have hb5 : (j.1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : j.1 ≤ 5)
  set a : ℝ := (i.1 : ℝ)
  set b : ℝ := (j.1 : ℝ)
  set dx : ℝ := 100000 * (b - a)
  set dy : ℝ := 100000 * (b - a) + (b ^ 2 - a ^ 2)
  set L : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hdx_eq : ((chPtInt j).1 : ℝ) - ((chPtInt i).1 : ℝ) = dx := by
    rw [hxj', hxi']; dsimp [dx]; ring
  have hdy_eq : ((chPtInt j).2 : ℝ) - ((chPtInt i).2 : ℝ) = dy := by
    rw [hyj', hyi']; dsimp [dy]; ring
  have hdx_pos : 0 < dx := by dsimp [dx]; linarith
  have hsum_le : a + b ≤ 9 := by linarith
  have hdy_ge : dx ≤ dy := by dsimp [dx, dy]; nlinarith
  have hdy_le : dy ≤ (11 / 10 : ℝ) * dx := by dsimp [dx, dy]; nlinarith
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hL_ge : dx ≤ L := by
    rw [← Real.sqrt_sq (le_of_lt hdx_pos)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hL_le : L ≤ (3 / 2 : ℝ) * dx := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ (3 / 2 : ℝ) * dx)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hnum_eq :
      dy * ((chPtInt i).1 : ℝ) - dx * ((chPtInt i).2 : ℝ) =
      (b - a) * (1000000 * (a + b) + 100000 * a * b) := by
    rw [hxi', hyi']; dsimp [dx, dy]; ring
  dsimp only
  rw [hdx_eq, hdy_eq, hnum_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← add_div]
    exact div_nonneg (by linarith) (le_of_lt hL_pos)
  · rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ (by norm_num) hL_pos]
    linarith
  · exact div_nonneg (by nlinarith) (le_of_lt hL_pos)
  · rw [div_le_iff₀ hL_pos]
    have hprod : a * b ≤ 20 := by nlinarith
    have hnum_le : (b - a) * (1000000 * (a + b) + 100000 * a * b) ≤ 110 * dx := by
      dsimp [dx]; nlinarith
    nlinarith

private lemma chPairData_cross_bounds {i j : Fin 8} (hi : i.1 < 6) (hj : 6 ≤ j.1) :
    0 ≤ (chPairData i j).1 + (chPairData i j).2.1 ∧
    (chPairData i j).1 + (chPairData i j).2.1 ≤ 1 / 24 ∧
    -(3 / 4 : ℝ) ≤ (chPairData i j).2.1 ∧
    (chPairData i j).2.1 ≤ 0 ∧
    0 ≤ (chPairData i j).2.2 := by
  have h1 : ¬ (i.1 < 6 ∧ j.1 < 6) := by omega
  have h2 : ¬ (i.1 = 6 ∧ j.1 = 7) := by omega
  have hdata : chPairData i j =
      let xi : ℝ := (chPtInt i).1
      let yi : ℝ := (chPtInt i).2
      let xj : ℝ := (chPtInt j).1
      let yj : ℝ := (chPtInt j).2
      let dx := xi - xj
      let dy := yi - yj
      let L := Real.sqrt (dx ^ 2 + dy ^ 2)
      (dy / L, -dx / L, (dy * xj - dx * yj) / L) := by
    simp only [chPairData, h1, h2, ↓reduceIte]
  rw [hdata]
  obtain ⟨hxi', hyi'⟩ := chPtInt_ray1_eq hi
  obtain ⟨T, hxj', hyj', hT_lo, hT_hi⟩ := chPtInt_ray2_eq hj
  have ha0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg _
  have ha5 : (i.1 : ℝ) ≤ 5 := by exact_mod_cast (by omega : i.1 ≤ 5)
  set a : ℝ := (i.1 : ℝ)
  set X : ℝ := 1000000 + 100000 * a
  set dx : ℝ := X - T
  set dy : ℝ := X + T + a ^ 2
  set L : ℝ := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hX_ge : 1000000 ≤ X := by dsimp [X]; linarith
  have hdx_eq : ((chPtInt i).1 : ℝ) - ((chPtInt j).1 : ℝ) = dx := by
    rw [hxi', hxj']
  have hdy_eq : ((chPtInt i).2 : ℝ) - ((chPtInt j).2 : ℝ) = dy := by
    rw [hyi', hyj']; dsimp [dy, X]; ring
  have hdx_pos : 0 < dx := by dsimp [dx]; linarith
  have hdy_gt : dx < dy := by dsimp [dx, dy]; nlinarith
  have hdy_ge_A : 1000000 ≤ dy := by dsimp [dy]; nlinarith
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hL_ge_dy : dy ≤ L := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ dy)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hL_ge_dx : (4 / 3 : ℝ) * dx ≤ L := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ (4 / 3 : ℝ) * dx)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  dsimp only
  rw [hdx_eq, hdy_eq, hxj', hyj']
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← add_div]
    exact div_nonneg (by linarith) (le_of_lt hL_pos)
  · rw [← add_div, div_le_div_iff₀ hL_pos (by norm_num)]
    have hdiff : dy + -dx = 2 * T + a ^ 2 := by dsimp [dx, dy]; ring
    rw [hdiff]
    nlinarith
  · rw [neg_div, neg_le_neg_iff, div_le_div_iff₀ hL_pos (by norm_num)]
    linarith
  · rw [neg_div]
    exact neg_nonpos.mpr (div_nonneg (le_of_lt hdx_pos) (le_of_lt hL_pos))
  · exact div_nonneg (by nlinarith) (le_of_lt hL_pos)

private def chPairs : Finset (Fin 8 × Fin 8) :=
  Finset.univ.filter (fun p => p.1 < p.2)

private def chRay1Pairs : Finset (Fin 8 × Fin 8) :=
  chPairs.filter (fun p => p.1.1 < 6 ∧ p.2.1 < 6)

private def chCrossPairs : Finset (Fin 8 × Fin 8) :=
  chPairs.filter (fun p => p.1.1 < 6 ∧ 6 ≤ p.2.1)

private lemma chRay1Pairs_card : chRay1Pairs.card = 15 := by decide

private lemma chCrossPairs_card : chCrossPairs.card = 12 := by decide

private lemma chPairs_partition :
    chPairs = chRay1Pairs ∪ insert ((6 : Fin 8), (7 : Fin 8)) chCrossPairs := by decide

private lemma chPairs_disj₁ :
    Disjoint chRay1Pairs (insert ((6 : Fin 8), (7 : Fin 8)) chCrossPairs) := by decide

private lemma chPairs_notMem : ((6 : Fin 8), (7 : Fin 8)) ∉ chCrossPairs := by decide

private lemma hdd_convexHullCounterexample_eq_sum (q : Point 2) :
    hdd convexHullCounterexample q =
      ∑ p ∈ chPairs,
        |(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
          (chPairData p.1 p.2).2.2| := by
  classical
  rw [hdd_eq_sum_powersetCard_of_generalPosition convexHullCounterexample_generalPosition]
  let f : Fin 8 × Fin 8 → Finset (Point 2) :=
    fun p => {chCounterexamplePt p.1, chCounterexamplePt p.2}
  have himg : chPairs.image f = convexHullCounterexample.powersetCard 2 := by
    ext S
    simp only [Finset.mem_image, Finset.mem_powersetCard, chPairs, Finset.mem_filter,
      Finset.mem_univ, true_and, f]
    constructor
    · rintro ⟨⟨i, j⟩, hij, rfl⟩
      refine ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;>
          exact Finset.mem_image_of_mem _ (Finset.mem_univ _)
      · exact Finset.card_pair (fun h => ne_of_lt hij (chCounterexamplePt_injective h))
    · rintro ⟨hsub, hcard⟩
      obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
      have ha := hsub (Finset.mem_insert_self a {b})
      have hb := hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
      rw [convexHullCounterexample, Finset.mem_image] at ha hb
      obtain ⟨i, _, rfl⟩ := ha
      obtain ⟨j, _, rfl⟩ := hb
      have hij : i ≠ j := fun h => hab (by rw [h])
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact ⟨(i, j), hlt, rfl⟩
      · exact ⟨(j, i), hgt, Finset.pair_comm _ _⟩
  have hinj : Set.InjOn f (chPairs : Set (Fin 8 × Fin 8)) := by
    rintro ⟨i₁, j₁⟩ h₁ ⟨i₂, j₂⟩ h₂ hEq
    simp only [Finset.mem_coe, chPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
    dsimp only [f] at hEq
    have hmem₁ : chCounterexamplePt i₁ ∈ ({chCounterexamplePt i₂, chCounterexamplePt j₂} :
        Finset (Point 2)) := hEq ▸ Finset.mem_insert_self _ _
    have hmem₂ : chCounterexamplePt j₁ ∈ ({chCounterexamplePt i₂, chCounterexamplePt j₂} :
        Finset (Point 2)) := hEq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem₁ hmem₂
    rcases hmem₁ with h11 | h12 <;> rcases hmem₂ with h21 | h22
    · exfalso
      exact ne_of_lt h₁ (chCounterexamplePt_injective (h11.trans h21.symm))
    · exact Prod.ext (chCounterexamplePt_injective h11) (chCounterexamplePt_injective h22)
    · exfalso
      have hi : i₁ = j₂ := chCounterexamplePt_injective h12
      have hj : j₁ = i₂ := chCounterexamplePt_injective h21
      omega
    · exfalso
      exact ne_of_lt h₁ (chCounterexamplePt_injective (h12.trans h22.symm))
  rw [← himg, Finset.sum_image hinj]
  apply Finset.sum_congr rfl
  intro p hp
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  dsimp only [f]
  rw [Finset.coe_pair]
  exact chPairData_dist hlt q

/-- **Refutation of Theorem `\label{MedianInCH}` (`main.tex:186-192`)**: there exists a
strict general-position 8-point set `P ⊂ ℝ^2` such that `P` admits an HDD median, yet **no**
HDD median of `P` lies in `convexHull ℝ P` (in fact `D_P(0) < D_P(q)` for every
`q ∈ convexHull ℝ P`). -/
public theorem exists_generalPosition_no_hddMedian_in_convexHull :
    ∃ P : Finset (Point 2),
      InGeneralPosition P ∧ P.card = 8 ∧
      (∃ m, IsHddMedian P m) ∧
      ∀ q ∈ convexHull ℝ (P : Set (Point 2)), ¬ IsHddMedian P q := by
  classical
  refine ⟨convexHullCounterexample, convexHullCounterexample_generalPosition,
    convexHullCounterexample_card, ?_, ?_⟩
  · have hspan : HyperplanesSpanning convexHullCounterexample :=
      hyperplanesSpanning_of_affineSpan_eq_top (by norm_num)
        (affineSpan_eq_top_of_generalPosition convexHullCounterexample_generalPosition
          (by rw [convexHullCounterexample_card]; norm_num))
    exact exists_isHddMedian (by norm_num) hspan
  · intro q hq hmed
    have hq0 : 10000 ≤ q 0 := by
      let H : Set (Point 2) := {x | 10000 ≤ x 0}
      have hH_conv : Convex ℝ H := by
        intro x hx y hy a b ha hb hab
        change 10000 ≤ (a • x + b • y) 0
        have hx' : 10000 ≤ x 0 := hx
        have hy' : 10000 ≤ y 0 := hy
        simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        nlinarith
      have hP_sub : (convexHullCounterexample : Set (Point 2)) ⊆ H := by
        intro p hp
        rw [Finset.mem_coe, convexHullCounterexample, Finset.mem_image] at hp
        obtain ⟨i, _, rfl⟩ := hp
        change 10000 ≤ (chCounterexamplePt i) 0
        simp only [chCounterexamplePt, pt2_zero]
        fin_cases i <;> norm_num [chPtInt]
      exact convexHull_min hP_sub hH_conv hq
    let sy_ray1 : ℝ := ∑ p ∈ chRay1Pairs, (chPairData p.1 p.2).2.1
    let sy_cross : ℝ := ∑ p ∈ chCrossPairs, (chPairData p.1 p.2).2.1
    let sy_fixed : ℝ := (1 / Real.sqrt 2) - sy_cross
    have hsy_ray1_le : sy_ray1 ≤ -10 := by
      have hsum : sy_ray1 ≤ ∑ _p ∈ chRay1Pairs, (-(2 / 3 : ℝ)) := by
        apply Finset.sum_le_sum
        intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact (chPairData_ray1_bounds hlt h1.1 h1.2).2.1
      rw [Finset.sum_const, chRay1Pairs_card] at hsum
      norm_num at hsum
      exact hsum
    have hsy_cross_ge : -9 ≤ sy_cross := by
      have hsum : ∑ _p ∈ chCrossPairs, (-(3 / 4 : ℝ)) ≤ sy_cross := by
        apply Finset.sum_le_sum
        intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        exact (chPairData_cross_bounds h1.1 h1.2).2.2.1
      rw [Finset.sum_const, chCrossPairs_card] at hsum
      norm_num at hsum
      exact hsum
    have hsy_cross_le : sy_cross ≤ 0 := by
      apply Finset.sum_nonpos
      intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      exact (chPairData_cross_bounds h1.1 h1.2).2.2.2.1
    have hsqrt2_gt : (7 / 5 : ℝ) < Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
      exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    have hsqrt2_inv_lt : (1 : ℝ) / Real.sqrt 2 < 3 / 4 := by
      have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
      rw [div_lt_div_iff₀ hpos (by norm_num)]
      linarith
    have hsy_fixed_pos : 0 < sy_fixed := by
      dsimp [sy_fixed]
      have hpos : 0 < 1 / Real.sqrt 2 := div_pos zero_lt_one (Real.sqrt_pos.mpr (by norm_num))
      linarith
    have hsy_fixed_lt : sy_fixed < 10 := by
      dsimp [sy_fixed]; linarith
    let s₁ : ℝ := sy_fixed / (-sy_ray1)
    have hs₁_pos : 0 < s₁ := div_pos hsy_fixed_pos (by linarith)
    have hs₁_lt : s₁ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hray1_lb :
        ∑ p ∈ chRay1Pairs,
          (|(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
            (chPairData p.1 p.2).2.2| - |(chPairData p.1 p.2).2.2|) ≥
        s₁ * (∑ p ∈ chRay1Pairs, (chPairData p.1 p.2).1) * q 0 +
          s₁ * sy_ray1 * q 1 - 3300 := by
      have hstep : ∀ p ∈ chRay1Pairs,
          |(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
            (chPairData p.1 p.2).2.2| - |(chPairData p.1 p.2).2.2| ≥
          s₁ * (chPairData p.1 p.2).1 * q 0 + s₁ * (chPairData p.1 p.2).2.1 * q 1 - 220 := by
        intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        obtain ⟨_, _, hc0, hc110⟩ := chPairData_ray1_bounds hlt h1.1 h1.2
        have habs_le : s₁ * ((chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
            (chPairData p.1 p.2).2.2) ≤
            |(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
              (chPairData p.1 p.2).2.2| := by
          calc
            s₁ * ((chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
                (chPairData p.1 p.2).2.2)
                ≤ s₁ * |(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
                  (chPairData p.1 p.2).2.2| :=
                  mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hs₁_pos)
            _ ≤ 1 * |(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
                  (chPairData p.1 p.2).2.2| :=
                  mul_le_mul_of_nonneg_right (le_of_lt hs₁_lt) (abs_nonneg _)
            _ = _ := one_mul _
        rw [abs_of_nonneg hc0]
        nlinarith
      calc
        ∑ p ∈ chRay1Pairs,
            (|(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
              (chPairData p.1 p.2).2.2| - |(chPairData p.1 p.2).2.2|)
            ≥ ∑ p ∈ chRay1Pairs,
              (s₁ * (chPairData p.1 p.2).1 * q 0 + s₁ * (chPairData p.1 p.2).2.1 * q 1 - 220) :=
              Finset.sum_le_sum hstep
        _ = s₁ * (∑ p ∈ chRay1Pairs, (chPairData p.1 p.2).1) * q 0 +
              s₁ * sy_ray1 * q 1 - 3300 := by
              simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
                ← Finset.sum_mul, Finset.sum_const, chRay1Pairs_card, sy_ray1]
              norm_num
    have hray2_lb :
        |(chPairData 6 7).1 * q 0 + (chPairData 6 7).2.1 * q 1 - (chPairData 6 7).2.2| -
          |(chPairData 6 7).2.2| ≥
        (1 / Real.sqrt 2) * q 0 + (1 / Real.sqrt 2) * q 1 := by
      have hdata : chPairData 6 7 = (1 / Real.sqrt 2, 1 / Real.sqrt 2, 0) := by
        simp [chPairData]
      rw [hdata]
      simp only [sub_zero, abs_zero]
      exact le_abs_self _
    have hcross_lb :
        ∑ p ∈ chCrossPairs,
          (|(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
            (chPairData p.1 p.2).2.2| - |(chPairData p.1 p.2).2.2|) ≥
        -(∑ p ∈ chCrossPairs, (chPairData p.1 p.2).1) * q 0 - sy_cross * q 1 := by
      have hstep : ∀ p ∈ chCrossPairs,
          |(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
            (chPairData p.1 p.2).2.2| - |(chPairData p.1 p.2).2.2| ≥
          -((chPairData p.1 p.2).1 * q 0) - (chPairData p.1 p.2).2.1 * q 1 := by
        intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        have hc0 := (chPairData_cross_bounds h1.1 h1.2).2.2.2.2
        have hneg := neg_le_abs ((chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
          (chPairData p.1 p.2).2.2)
        rw [abs_of_nonneg hc0]
        linarith
      calc
        ∑ p ∈ chCrossPairs,
            (|(chPairData p.1 p.2).1 * q 0 + (chPairData p.1 p.2).2.1 * q 1 -
              (chPairData p.1 p.2).2.2| - |(chPairData p.1 p.2).2.2|)
            ≥ ∑ p ∈ chCrossPairs,
              (-((chPairData p.1 p.2).1 * q 0) - (chPairData p.1 p.2).2.1 * q 1) :=
              Finset.sum_le_sum hstep
        _ = -(∑ p ∈ chCrossPairs, (chPairData p.1 p.2).1) * q 0 - sy_cross * q 1 := by
              simp only [Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← Finset.sum_mul,
                sy_cross]
              ring
    have hy_cancel : s₁ * sy_ray1 + 1 / Real.sqrt 2 - sy_cross = 0 := by
      have hne : sy_ray1 ≠ 0 := by linarith
      dsimp [s₁, sy_fixed]
      rw [div_neg, neg_mul, div_mul_cancel₀ _ hne]
      ring
    let alpha : ℝ :=
      s₁ * (∑ p ∈ chRay1Pairs, (chPairData p.1 p.2).1) + 1 / Real.sqrt 2 -
        (∑ p ∈ chCrossPairs, (chPairData p.1 p.2).1)
    have halpha_ge : (9 / 10 : ℝ) ≤ alpha := by
      have hrewrite : alpha =
          s₁ * (∑ p ∈ chRay1Pairs, ((chPairData p.1 p.2).1 + (chPairData p.1 p.2).2.1)) +
          (1 / Real.sqrt 2 + 1 / Real.sqrt 2) -
          (∑ p ∈ chCrossPairs, ((chPairData p.1 p.2).1 + (chPairData p.1 p.2).2.1)) := by
        simp only [Finset.sum_add_distrib, alpha]
        linarith [hy_cancel]
      rw [hrewrite]
      have hray1_nn :
          0 ≤ ∑ p ∈ chRay1Pairs, ((chPairData p.1 p.2).1 + (chPairData p.1 p.2).2.1) := by
        apply Finset.sum_nonneg
        intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        have hlt := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact (chPairData_ray1_bounds hlt h1.1 h1.2).1
      have hcross_ub :
          ∑ p ∈ chCrossPairs, ((chPairData p.1 p.2).1 + (chPairData p.1 p.2).2.1) ≤ 1 / 2 := by
        have hsum :
            ∑ p ∈ chCrossPairs, ((chPairData p.1 p.2).1 + (chPairData p.1 p.2).2.1) ≤
            ∑ _p ∈ chCrossPairs, (1 / 24 : ℝ) := by
          apply Finset.sum_le_sum
          intro p hp
          have h1 := (Finset.mem_filter.mp hp).2
          exact (chPairData_cross_bounds h1.1 h1.2).2.1
        rw [Finset.sum_const, chCrossPairs_card] at hsum
        norm_num at hsum
        exact hsum
      have htwo : (7 / 5 : ℝ) ≤ 1 / Real.sqrt 2 + 1 / Real.sqrt 2 := by
        have hpos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
        have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
        have heq : 1 / Real.sqrt 2 + 1 / Real.sqrt 2 = Real.sqrt 2 := by
          field_simp [ne_of_gt hpos]
          linarith
        rw [heq]
        exact le_of_lt hsqrt2_gt
      have hterm1 : 0 ≤ s₁ * ∑ p ∈ chRay1Pairs,
          ((chPairData p.1 p.2).1 + (chPairData p.1 p.2).2.1) :=
        mul_nonneg (le_of_lt hs₁_pos) hray1_nn
      linarith
    have hdiff_pos : 0 < hdd convexHullCounterexample q - hdd convexHullCounterexample 0 := by
      rw [hdd_convexHullCounterexample_eq_sum q, hdd_convexHullCounterexample_eq_sum 0]
      simp only [PiLp.zero_apply, mul_zero, add_zero, zero_sub, abs_neg]
      rw [← Finset.sum_sub_distrib, chPairs_partition, Finset.sum_union chPairs_disj₁,
        Finset.sum_insert chPairs_notMem]
      have hcomb :
          (s₁ * (∑ p ∈ chRay1Pairs, (chPairData p.1 p.2).1) * q 0 + s₁ * sy_ray1 * q 1 - 3300) +
          ((1 / Real.sqrt 2) * q 0 + (1 / Real.sqrt 2) * q 1 +
            (-(∑ p ∈ chCrossPairs, (chPairData p.1 p.2).1) * q 0 - sy_cross * q 1)) =
          alpha * q 0 + (s₁ * sy_ray1 + 1 / Real.sqrt 2 - sy_cross) * q 1 - 3300 := by
        dsimp [alpha]; ring
      have hq1_zero : (s₁ * sy_ray1 + 1 / Real.sqrt 2 - sy_cross) * q 1 = 0 := by
        rw [hy_cancel, zero_mul]
      have halpha_q0 : (9 / 10 : ℝ) * 10000 ≤ alpha * q 0 := by nlinarith
      linarith
    have hle : hdd convexHullCounterexample q ≤ hdd convexHullCounterexample 0 :=
      (isHddMedian_iff.mp hmed) 0
    linarith

/-- Explicit negation of the universal statement of Theorem `\label{MedianInCH}`
(`main.tex:186-192`) in `ℝ^2`. -/
public theorem not_hddMedian_always_in_convexHull :
    ¬ ∀ (P : Finset (Point 2)) (q : Point 2),
        InGeneralPosition P → 3 ≤ P.card → IsHddMedian P q →
        q ∈ convexHull ℝ (P : Set (Point 2)) := by
  intro hall
  obtain ⟨P, hgp, hcard, ⟨m, hm⟩, hnone⟩ := exists_generalPosition_no_hddMedian_in_convexHull
  exact hnone m (hall P m hgp (by omega) hm) hm

/-! ### Part 2: Positive `2a`-Radius and `6a × 6a` Square Enclosure in `ℝ^2` -/

private lemma infDist_pair_eq_abs_cross_div_dist {u v q : Point 2} (huv : u ≠ v) :
    Metric.infDist q (affineSpan ℝ ({u, v} : Set (Point 2)) : Set (Point 2)) =
      |(u 0 - q 0) * (v 1 - q 1) - (u 1 - q 1) * (v 0 - q 0)| / dist u v := by
  rw [infDist_affineSpan_pair_2D huv, dist_pt2_eq_sqrt]
  have hsq_eq : (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by ring
  rw [hsq_eq, abs_div]
  have hpos : 0 < Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2) := by
    rw [← dist_pt2_eq_sqrt]
    exact dist_pos.mpr huv
  rw [abs_of_pos hpos]
  congr 1
  rw [← abs_neg]
  congr 1
  ring

private lemma triangle_barycentric_ineq {A B C q : Point 2} {a R : ℝ}
    (hR_nn : 0 ≤ R)
    (hcross : (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0)
    (hAB_le : dist A B ≤ a) (hBC_le : dist B C ≤ a) (hCA_le : dist C A ≤ a)
    (hR_A : R ≤ dist q A) (hR_B : R ≤ dist q B) (hR_C : R ≤ dist q C) :
    let dAB := Metric.infDist q (affineSpan ℝ ({A, B} : Set (Point 2)) : Set (Point 2))
    let dBC := Metric.infDist q (affineSpan ℝ ({B, C} : Set (Point 2)) : Set (Point 2))
    let dCA := Metric.infDist q (affineSpan ℝ ({C, A} : Set (Point 2)) : Set (Point 2))
    let hA := Metric.infDist A (affineSpan ℝ ({B, C} : Set (Point 2)) : Set (Point 2))
    let hB := Metric.infDist B (affineSpan ℝ ({C, A} : Set (Point 2)) : Set (Point 2))
    let hC := Metric.infDist C (affineSpan ℝ ({A, B} : Set (Point 2)) : Set (Point 2))
    (R / a) * (hA + hB + hC) ≤ 2 * (dAB + dBC + dCA) := by
  intro dAB dBC dCA hA hB hC
  have hAB_ne : A ≠ B := fun h => hcross (by rw [h]; ring)
  have hBC_ne : B ≠ C := fun h => hcross (by rw [h]; ring)
  have hCA_ne : C ≠ A := fun h => hcross (by rw [h]; ring)
  set cC : ℝ := dist A B
  set cA : ℝ := dist B C
  set cB : ℝ := dist C A
  have hcA_pos : 0 < cA := dist_pos.mpr hBC_ne
  have hcB_pos : 0 < cB := dist_pos.mpr hCA_ne
  have hcC_pos : 0 < cC := dist_pos.mpr hAB_ne
  set Δ0 : ℝ := (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0)
  set ΔA : ℝ := (B 0 - q 0) * (C 1 - q 1) - (B 1 - q 1) * (C 0 - q 0)
  set ΔB : ℝ := (C 0 - q 0) * (A 1 - q 1) - (C 1 - q 1) * (A 0 - q 0)
  set ΔC : ℝ := (A 0 - q 0) * (B 1 - q 1) - (A 1 - q 1) * (B 0 - q 0)
  have hdBC : dBC = |ΔA| / cA := infDist_pair_eq_abs_cross_div_dist hBC_ne
  have hdCA : dCA = |ΔB| / cB := infDist_pair_eq_abs_cross_div_dist hCA_ne
  have hdAB : dAB = |ΔC| / cC := infDist_pair_eq_abs_cross_div_dist hAB_ne
  have hhA : hA = |Δ0| / cA := by
    dsimp [hA]; rw [infDist_pair_eq_abs_cross_div_dist hBC_ne]
  have hhB : hB = |Δ0| / cB := by
    dsimp [hB]; rw [infDist_pair_eq_abs_cross_div_dist hCA_ne]; congr 2; dsimp [Δ0]; ring
  have hhC : hC = |Δ0| / cC := by
    dsimp [hC]; rw [infDist_pair_eq_abs_cross_div_dist hAB_ne]; congr 2; dsimp [Δ0]; ring
  have hvecA : Δ0 • (q - A) = ΔB • (B - A) + ΔC • (C - A) := by
    apply pt2_ext <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Δ0, ΔB, ΔC] <;>
      ring
  have hvecB : Δ0 • (q - B) = ΔC • (C - B) + ΔA • (A - B) := by
    apply pt2_ext <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Δ0, ΔC, ΔA] <;>
      ring
  have hvecC : Δ0 • (q - C) = ΔA • (A - C) + ΔB • (B - C) := by
    apply pt2_ext <;>
      simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, Δ0, ΔA, ΔB] <;>
      ring
  have hnormA : |Δ0| * dist q A ≤ |ΔB| * cC + |ΔC| * cB := by
    calc
      |Δ0| * dist q A = ‖Δ0 • (q - A)‖ := by rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
      _ = ‖ΔB • (B - A) + ΔC • (C - A)‖ := by rw [hvecA]
      _ ≤ ‖ΔB • (B - A)‖ + ‖ΔC • (C - A)‖ := norm_add_le _ _
      _ = |ΔB| * cC + |ΔC| * cB := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              ← dist_eq_norm, ← dist_eq_norm, dist_comm B A]
  have hnormB : |Δ0| * dist q B ≤ |ΔC| * cA + |ΔA| * cC := by
    calc
      |Δ0| * dist q B = ‖Δ0 • (q - B)‖ := by rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
      _ = ‖ΔC • (C - B) + ΔA • (A - B)‖ := by rw [hvecB]
      _ ≤ ‖ΔC • (C - B)‖ + ‖ΔA • (A - B)‖ := norm_add_le _ _
      _ = |ΔC| * cA + |ΔA| * cC := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              ← dist_eq_norm, ← dist_eq_norm, dist_comm C B]
  have hnormC : |Δ0| * dist q C ≤ |ΔA| * cB + |ΔB| * cA := by
    calc
      |Δ0| * dist q C = ‖Δ0 • (q - C)‖ := by rw [norm_smul, Real.norm_eq_abs, dist_eq_norm]
      _ = ‖ΔA • (A - C) + ΔB • (B - C)‖ := by rw [hvecC]
      _ ≤ ‖ΔA • (A - C)‖ + ‖ΔB • (B - C)‖ := norm_add_le _ _
      _ = |ΔA| * cB + |ΔB| * cA := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              ← dist_eq_norm, ← dist_eq_norm, dist_comm A C]
  have hΔ_pos : 0 < |Δ0| := abs_pos.mpr hcross
  have hineq1 : |Δ0| * R / (cB * cC) ≤ dCA + dAB := by
    rw [hdCA, hdAB, div_le_iff₀ (mul_pos hcB_pos hcC_pos)]
    have h1 : |Δ0| * R ≤ |ΔB| * cC + |ΔC| * cB :=
      le_trans (mul_le_mul_of_nonneg_left hR_A (le_of_lt hΔ_pos)) hnormA
    have h2 : (|ΔB| / cB + |ΔC| / cC) * (cB * cC) = |ΔB| * cC + |ΔC| * cB := by
      field_simp [ne_of_gt hcB_pos, ne_of_gt hcC_pos]
    linarith
  have hineq2 : |Δ0| * R / (cC * cA) ≤ dAB + dBC := by
    rw [hdAB, hdBC, div_le_iff₀ (mul_pos hcC_pos hcA_pos)]
    have h1 : |Δ0| * R ≤ |ΔC| * cA + |ΔA| * cC :=
      le_trans (mul_le_mul_of_nonneg_left hR_B (le_of_lt hΔ_pos)) hnormB
    have h2 : (|ΔC| / cC + |ΔA| / cA) * (cC * cA) = |ΔC| * cA + |ΔA| * cC := by
      field_simp [ne_of_gt hcC_pos, ne_of_gt hcA_pos]
    linarith
  have hineq3 : |Δ0| * R / (cA * cB) ≤ dBC + dCA := by
    rw [hdBC, hdCA, div_le_iff₀ (mul_pos hcA_pos hcB_pos)]
    have h1 : |Δ0| * R ≤ |ΔA| * cB + |ΔB| * cA :=
      le_trans (mul_le_mul_of_nonneg_left hR_C (le_of_lt hΔ_pos)) hnormC
    have h2 : (|ΔA| / cA + |ΔB| / cB) * (cA * cB) = |ΔA| * cB + |ΔB| * cA := by
      field_simp [ne_of_gt hcA_pos, ne_of_gt hcB_pos]
    linarith
  have hboundB : (R / a) * hB ≤ |Δ0| * R / (cB * cC) := by
    rw [hhB, div_mul_div_comm, mul_comm R |Δ0|]
    exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hΔ_pos) hR_nn)
      (mul_pos hcB_pos hcC_pos) (by nlinarith [hAB_le])
  have hboundC : (R / a) * hC ≤ |Δ0| * R / (cC * cA) := by
    rw [hhC, div_mul_div_comm, mul_comm R |Δ0|]
    exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hΔ_pos) hR_nn)
      (mul_pos hcC_pos hcA_pos) (by nlinarith [hBC_le])
  have hboundA : (R / a) * hA ≤ |Δ0| * R / (cA * cB) := by
    rw [hhA, div_mul_div_comm, mul_comm R |Δ0|]
    exact div_le_div_of_nonneg_left (mul_nonneg (le_of_lt hΔ_pos) hR_nn)
      (mul_pos hcA_pos hcB_pos) (by nlinarith [hCA_le])
  linarith

private lemma cross_ne_zero_of_generalPosition_triple {P : Finset (Point 2)}
    (hgp : InGeneralPosition P) {A B C : Point 2}
    (hA : A ∈ P) (hB : B ∈ P) (hC : C ∈ P) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C) :
    (B 0 - A 0) * (C 1 - A 1) - (B 1 - A 1) * (C 0 - A 0) ≠ 0 := by
  classical
  have hTsub : ({A, B, C} : Finset (Point 2)) ⊆ P := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTcard : ({A, B, C} : Finset (Point 2)).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hAB, hAC]),
      Finset.card_insert_of_notMem (by simp [hBC]), Finset.card_singleton]
  have hind := (inGeneralPosition_iff.mp hgp) {A, B, C} hTsub (by rw [hTcard])
  let e : Fin 3 ≃ ({A, B, C} : Finset (Point 2)) :=
    { toFun := fun i => match i with
        | 0 => ⟨A, by simp⟩
        | 1 => ⟨B, by simp⟩
        | 2 => ⟨C, by simp⟩
      invFun := fun x => if x.1 = A then 0 else if x.1 = B then 1 else 2
      left_inv := fun i => by
        fin_cases i
        · simp
        · simp [Ne.symm hAB]
        · simp [Ne.symm hAC, Ne.symm hBC]
      right_inv := fun ⟨x, hx⟩ => by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl
        · simp
        · simp [Ne.symm hAB]
        · simp [Ne.symm hAC, Ne.symm hBC] }
  have hcomp : ![A, B, C] =
      (Subtype.val : ({A, B, C} : Finset (Point 2)) → Point 2) ∘ e := by
    funext i; fin_cases i <;> rfl
  have hind3 : AffineIndependent ℝ ![A, B, C] := by
    rw [hcomp]
    exact hind.comp_embedding e.toEmbedding
  exact affineIndependent_three_pt2_iff.mp hind3

/-- Positive enclosure replacement for Theorem `\label{MedianInCH}` in `ℝ^2`: for any
general-position finite set `P ⊂ ℝ^2` with `3 ≤ P.card`, every HDD median `q` lies within
strictly less than `2 * pointSetDiam P` of some point of `P`. -/
public theorem hddMedian_dist_lt_two_diam_2D {P : Finset (Point 2)}
    (hgp : InGeneralPosition P) (hcard : 3 ≤ P.card) {q : Point 2} (hq : IsHddMedian P q) :
    ∃ p ∈ P, dist q p < 2 * pointSetDiam P := by
  classical
  by_contra hfar
  push Not at hfar
  set a : ℝ := pointSetDiam P
  have ha_pos : 0 < a := by
    have h2 : 1 < P.card := by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := Finset.one_lt_card.mp h2
    exact lt_of_lt_of_le (dist_pos.mpr hne) (dist_le_pointSetDiam hp₁ hp₂)
  have htri : ∀ T ∈ P.powersetCard 3,
      2 * (∑ p ∈ T, ∑ S ∈ T.powersetCard 2,
          Metric.infDist p (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2))) ≤
      2 * (∑ S ∈ T.powersetCard 2,
          Metric.infDist q (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2))) := by
    intro T hT
    obtain ⟨hTsub, hTcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hTcard
    have hA : A ∈ P := hTsub (by simp)
    have hB : B ∈ P := hTsub (by simp)
    have hC : C ∈ P := hTsub (by simp)
    have hcross := cross_ne_zero_of_generalPosition_triple hgp hA hB hC hAB hAC hBC
    have h2 : ({A, B, C} : Finset (Point 2)).powersetCard 2 =
        {{A, B}, {B, C}, {C, A}} := by
      ext S
      simp only [Finset.mem_powersetCard, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hSsub, hScard⟩
        obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp hScard
        have hu : u ∈ ({A, B, C} : Finset (Point 2)) := hSsub (Finset.mem_insert_self u {v})
        have hv : v ∈ ({A, B, C} : Finset (Point 2)) :=
          hSsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
        simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact (huv rfl).elim
        · left; rfl
        · right; right; exact Finset.pair_comm _ _
        · left; exact Finset.pair_comm _ _
        · exact (huv rfl).elim
        · right; left; rfl
        · right; right; rfl
        · right; left; exact Finset.pair_comm _ _
        · exact (huv rfl).elim
      · rintro (rfl | rfl | rfl)
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair hAB⟩
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair hBC⟩
        · exact ⟨by intro x hx; simp at hx ⊢; tauto, Finset.card_pair (Ne.symm hAC)⟩
    have hne1 : ({A, B} : Finset (Point 2)) ≠ {B, C} := by
      intro h; have : A ∈ ({B, C} : Finset (Point 2)) := h ▸ by simp
      simp [hAB, hAC] at this
    have hne2 : ({A, B} : Finset (Point 2)) ≠ {C, A} := by
      intro h; have : B ∈ ({C, A} : Finset (Point 2)) := h ▸ by simp
      simp [Ne.symm hAB, hBC] at this
    have hne3 : ({B, C} : Finset (Point 2)) ≠ {C, A} := by
      intro h; have : B ∈ ({C, A} : Finset (Point 2)) := h ▸ by simp
      simp [Ne.symm hAB, hBC] at this
    have hsum_q :
        ∑ S ∈ ({A, B, C} : Finset (Point 2)).powersetCard 2,
          Metric.infDist q (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
        Metric.infDist q (affineSpan ℝ ({A, B} : Set (Point 2)) : Set (Point 2)) +
        Metric.infDist q (affineSpan ℝ ({B, C} : Set (Point 2)) : Set (Point 2)) +
        Metric.infDist q (affineSpan ℝ ({C, A} : Set (Point 2)) : Set (Point 2)) := by
      rw [h2, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
        Finset.sum_singleton]
      simp only [Finset.coe_pair]
      ring
    have hzL : ∀ (x y : Point 2),
        Metric.infDist x (affineSpan ℝ ({x, y} : Set (Point 2)) : Set (Point 2)) = 0 :=
      fun x y => Metric.infDist_zero_of_mem (subset_affineSpan ℝ _ (Set.mem_insert x _))
    have hzR : ∀ (x y : Point 2),
        Metric.infDist y (affineSpan ℝ ({x, y} : Set (Point 2)) : Set (Point 2)) = 0 :=
      fun x y => Metric.infDist_zero_of_mem
        (subset_affineSpan ℝ _ (Set.mem_insert_of_mem x (Set.mem_singleton y)))
    have hsum_A :
        ∑ S ∈ ({A, B, C} : Finset (Point 2)).powersetCard 2,
          Metric.infDist A (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
        Metric.infDist A (affineSpan ℝ ({B, C} : Set (Point 2)) : Set (Point 2)) := by
      rw [h2, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
        Finset.sum_singleton]
      simp only [Finset.coe_pair]
      rw [hzL A B, hzR C A]; ring
    have hsum_B :
        ∑ S ∈ ({A, B, C} : Finset (Point 2)).powersetCard 2,
          Metric.infDist B (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
        Metric.infDist B (affineSpan ℝ ({C, A} : Set (Point 2)) : Set (Point 2)) := by
      rw [h2, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
        Finset.sum_singleton]
      simp only [Finset.coe_pair]
      rw [hzR A B, hzL B C]; ring
    have hsum_C :
        ∑ S ∈ ({A, B, C} : Finset (Point 2)).powersetCard 2,
          Metric.infDist C (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
        Metric.infDist C (affineSpan ℝ ({A, B} : Set (Point 2)) : Set (Point 2)) := by
      rw [h2, Finset.sum_insert (by simp [hne1, hne2]), Finset.sum_insert (by simp [hne3]),
        Finset.sum_singleton]
      simp only [Finset.coe_pair]
      rw [hzR B C, hzL C A]; ring
    have hsum_v :
        ∑ p ∈ ({A, B, C} : Finset (Point 2)),
          ∑ S ∈ ({A, B, C} : Finset (Point 2)).powersetCard 2,
            Metric.infDist p (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
        Metric.infDist A (affineSpan ℝ ({B, C} : Set (Point 2)) : Set (Point 2)) +
        Metric.infDist B (affineSpan ℝ ({C, A} : Set (Point 2)) : Set (Point 2)) +
        Metric.infDist C (affineSpan ℝ ({A, B} : Set (Point 2)) : Set (Point 2)) := by
      rw [Finset.sum_insert (by simp [hAB, hAC]), Finset.sum_insert (by simp [hBC]),
        Finset.sum_singleton, hsum_A, hsum_B, hsum_C]
      ring
    rw [hsum_q, hsum_v]
    have hineq := triangle_barycentric_ineq (A := A) (B := B) (C := C) (q := q)
      (a := a) (R := 2 * a) (by linarith) hcross
      (dist_le_pointSetDiam hA hB) (dist_le_pointSetDiam hB hC) (dist_le_pointSetDiam hC hA)
      (hfar A hA) (hfar B hB) (hfar C hC)
    have h2a : (2 * a) / a = 2 := by field_simp [ne_of_gt ha_pos]
    simpa only [h2a] using hineq
  have hsum_all := Finset.sum_le_sum htri
  rw [← Finset.mul_sum, ← Finset.mul_sum] at hsum_all
  have hrhs_eq :
      ∑ T ∈ P.powersetCard 3, ∑ S ∈ T.powersetCard 2,
          Metric.infDist q (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
      ((P.card - 2 : ℕ) : ℝ) * hdd P q := by
    rw [hdd_eq_sum_powersetCard_of_generalPosition hgp q, Finset.mul_sum]
    have hswap :
        ∑ T ∈ P.powersetCard 3, ∑ S ∈ T.powersetCard 2,
            Metric.infDist q (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
        ∑ S ∈ P.powersetCard 2,
            ((P.powersetCard 3).filter (fun T => S ⊆ T)).card •
              Metric.infDist q (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) := by
      calc
        ∑ T ∈ P.powersetCard 3, ∑ S ∈ T.powersetCard 2,
            Metric.infDist q (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2))
            = ∑ T ∈ P.powersetCard 3, ∑ S ∈ P.powersetCard 2,
                if S ⊆ T then
                  Metric.infDist q (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2))
                else 0 := by
              apply Finset.sum_congr rfl
              intro T hT
              rw [← Finset.sum_filter]
              apply Finset.sum_congr _ (fun _ _ => rfl)
              ext S
              simp only [Finset.mem_powersetCard, Finset.mem_filter]
              have hTsub := (Finset.mem_powersetCard.mp hT).1
              tauto
        _ = ∑ S ∈ P.powersetCard 2, ∑ T ∈ P.powersetCard 3,
                if S ⊆ T then
                  Metric.infDist q (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2))
                else 0 := Finset.sum_comm
        _ = _ := by
              apply Finset.sum_congr rfl
              intro S _
              rw [← Finset.sum_filter, Finset.sum_const]
    rw [hswap]
    apply Finset.sum_congr rfl
    intro S hS
    rw [nsmul_eq_mul]
    congr 1
    have hSsub := (Finset.mem_powersetCard.mp hS).1
    have hScard := (Finset.mem_powersetCard.mp hS).2
    have hbij : ((P.powersetCard 3).filter (fun T => S ⊆ T)).card = (P \ S).card := by
      have heq : (P.powersetCard 3).filter (fun T => S ⊆ T) =
          (P \ S).image (fun p => insert p S) := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.mem_image, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hTsub, hTcard⟩, hST⟩
          have hne : (T \ S).Nonempty := by
            rw [← Finset.card_pos, Finset.card_sdiff_of_subset hST]
            omega
          obtain ⟨p, hp⟩ := hne
          rw [Finset.mem_sdiff] at hp
          refine ⟨p, ⟨hTsub hp.1, hp.2⟩, ?_⟩
          apply Finset.eq_of_subset_of_card_le (Finset.insert_subset hp.1 hST)
          rw [Finset.card_insert_of_notMem hp.2, hScard, hTcard]
        · rintro ⟨p, ⟨hpP, hpS⟩, rfl⟩
          exact ⟨⟨Finset.insert_subset hpP hSsub,
            by rw [Finset.card_insert_of_notMem hpS, hScard]⟩, Finset.subset_insert p S⟩
      rw [heq, Finset.card_image_of_injOn]
      intro p₁ hp₁ p₂ hp₂ hEq
      simp only [Finset.mem_coe, Finset.mem_sdiff] at hp₁ hp₂
      have hm : p₁ ∈ insert p₂ S := by
        dsimp only at hEq
        rw [← hEq]
        exact Finset.mem_insert_self p₁ S
      rw [Finset.mem_insert] at hm
      exact hm.resolve_right hp₁.2
    rw [hbij, Finset.card_sdiff_of_subset hSsub, hScard]
  have hlhs_eq :
      ∑ T ∈ P.powersetCard 3, ∑ p ∈ T, ∑ S ∈ T.powersetCard 2,
          Metric.infDist p (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
      ∑ p ∈ P, hdd P p := by
    have hstep1 :
        ∑ T ∈ P.powersetCard 3, ∑ p ∈ T, ∑ S ∈ T.powersetCard 2,
            Metric.infDist p (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
        ∑ p ∈ P, ∑ T ∈ (P.powersetCard 3).filter (fun T => p ∈ T),
            Metric.infDist p (affineSpan ℝ ((T.erase p : Finset (Point 2)) : Set (Point 2)) :
              Set (Point 2)) := by
      calc
        ∑ T ∈ P.powersetCard 3, ∑ p ∈ T, ∑ S ∈ T.powersetCard 2,
            Metric.infDist p (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2))
            = ∑ T ∈ P.powersetCard 3, ∑ p ∈ P,
                if p ∈ T then
                  Metric.infDist p (affineSpan ℝ ((T.erase p : Finset (Point 2)) : Set (Point 2)) :
                    Set (Point 2))
                else 0 := by
              apply Finset.sum_congr rfl
              intro T hT
              have hTsub := (Finset.mem_powersetCard.mp hT).1
              have hTcard := (Finset.mem_powersetCard.mp hT).2
              rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
                Finset.inter_eq_right.mpr hTsub]
              apply Finset.sum_congr rfl
              intro p hpT
              have herase_mem : T.erase p ∈ T.powersetCard 2 := by
                rw [Finset.mem_powersetCard]
                exact ⟨Finset.erase_subset p T, by rw [Finset.card_erase_of_mem hpT, hTcard]⟩
              rw [Finset.sum_eq_single (T.erase p)]
              · intro S hS hSne
                have hSsub := (Finset.mem_powersetCard.mp hS).1
                have hScard := (Finset.mem_powersetCard.mp hS).2
                have hpS : p ∈ S := by
                  by_contra hpS
                  apply hSne
                  apply Finset.eq_of_subset_of_card_le
                  · exact Finset.subset_erase.mpr ⟨hSsub, hpS⟩
                  · rw [Finset.card_erase_of_mem hpT, hTcard, hScard]
                exact Metric.infDist_zero_of_mem (subset_affineSpan ℝ _ hpS)
              · intro hno; exact (hno herase_mem).elim
        _ = ∑ p ∈ P, ∑ T ∈ P.powersetCard 3,
              if p ∈ T then
                Metric.infDist p (affineSpan ℝ ((T.erase p : Finset (Point 2)) : Set (Point 2)) :
                  Set (Point 2))
              else 0 := Finset.sum_comm
        _ = _ := by
              apply Finset.sum_congr rfl
              intro p _
              rw [Finset.sum_filter]
    rw [hstep1]
    apply Finset.sum_congr rfl
    intro p hpP
    rw [hdd_eq_sum_powersetCard_of_generalPosition hgp p]
    have hsplit :
        ∑ S ∈ P.powersetCard 2,
          Metric.infDist p (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) =
        ∑ S ∈ (P.powersetCard 2).filter (fun S => p ∉ S),
          Metric.infDist p (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)) := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro S hS hnot
      rw [Finset.mem_filter] at hnot
      have hpS : p ∈ S := by by_contra h; exact hnot ⟨hS, h⟩
      exact Metric.infDist_zero_of_mem (subset_affineSpan ℝ _ hpS)
    rw [hsplit]
    symm
    refine Finset.sum_bij (fun S _ => insert p S) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
      exact ⟨⟨Finset.insert_subset hpP hS.1.1,
        by rw [Finset.card_insert_of_notMem hS.2, hS.1.2]⟩, Finset.mem_insert_self p S⟩
    · intro S₁ hS₁ S₂ hS₂ hEq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      have := congrArg (fun T : Finset (Point 2) => T.erase p) hEq
      rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this
    · intro T hT
      simp only [Finset.mem_filter, Finset.mem_powersetCard] at hT
      refine ⟨T.erase p, ?_, Finset.insert_erase hT.2⟩
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      exact ⟨⟨(Finset.erase_subset p T).trans hT.1.1,
        by rw [Finset.card_erase_of_mem hT.2, hT.1.2]⟩, Finset.notMem_erase p T⟩
    · intro S hS
      have hnot := (Finset.mem_filter.mp hS).2
      rw [Finset.erase_insert hnot]
  rw [hlhs_eq, hrhs_eq] at hsum_all
  have hsum_ge : (P.card : ℝ) * hdd P q ≤ ∑ p ∈ P, hdd P p := by
    have hle : ∑ _p ∈ P, hdd P q ≤ ∑ p ∈ P, hdd P p :=
      Finset.sum_le_sum fun p _ => (isHddMedian_iff.mp hq) p
    simpa only [Finset.sum_const, nsmul_eq_mul] using hle
  have hcard_cast : ((P.card - 2 : ℕ) : ℝ) + 2 = (P.card : ℝ) := by
    have : P.card - 2 + 2 = P.card := by omega
    exact_mod_cast this
  have hq_nonpos : hdd P q ≤ 0 := by nlinarith
  have hsum_nonpos : ∑ p ∈ P, hdd P p ≤ 0 := by nlinarith
  obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hcard
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := Finset.card_eq_three.mp hTcard
  have hA : A ∈ P := hTsub (by simp)
  have hB : B ∈ P := hTsub (by simp)
  have hC : C ∈ P := hTsub (by simp)
  have hBC_mem : ({B, C} : Finset (Point 2)) ∈ P.powersetCard 2 :=
    Finset.mem_powersetCard.mpr ⟨by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl <;> assumption, Finset.card_pair hBC⟩
  have hdist_pos :
      0 < Metric.infDist A (affineSpan ℝ (({B, C} : Finset (Point 2)) : Set (Point 2)) :
        Set (Point 2)) := by
    rw [Finset.coe_pair, infDist_pair_eq_abs_cross_div_dist hBC]
    apply div_pos
    · exact abs_pos.mpr (cross_ne_zero_of_generalPosition_triple hgp hA hB hC hAB hAC hBC)
    · exact dist_pos.mpr hBC
  have hhddA_pos : 0 < hdd P A := by
    rw [hdd_eq_sum_powersetCard_of_generalPosition hgp A]
    exact lt_of_lt_of_le hdist_pos
      (Finset.single_le_sum
        (f := fun S : Finset (Point 2) =>
          Metric.infDist A (affineSpan ℝ (S : Set (Point 2)) : Set (Point 2)))
        (fun _ _ => Metric.infDist_nonneg) hBC_mem)
  have hsum_pos : 0 < ∑ p ∈ P, hdd P p :=
    lt_of_lt_of_le hhddA_pos (Finset.single_le_sum (fun x _ => hdd_nonneg P x) hA)
  linarith

/-- Every HDD median `q` of a general-position set `P ⊂ ℝ^2` with `3 ≤ P.card` lies inside the
`6a × 6a` axis-aligned square `[p₀ 0 - 3a, p₀ 0 + 3a] × [p₀ 1 - 3a, p₀ 1 + 3a]` centered at any
point `p₀ ∈ P`, where `a = pointSetDiam P`. -/
public theorem hddMedian_mem_sixDiamSquare_2D {P : Finset (Point 2)}
    (hgp : InGeneralPosition P) (hcard : 3 ≤ P.card) {p₀ : Point 2} (hp₀ : p₀ ∈ P)
    {q : Point 2} (hq : IsHddMedian P q) :
    |q 0 - p₀ 0| ≤ 3 * pointSetDiam P ∧ |q 1 - p₀ 1| ≤ 3 * pointSetDiam P := by
  obtain ⟨p, hpP, hqp⟩ := hddMedian_dist_lt_two_diam_2D hgp hcard hq
  have hdist : dist q p₀ ≤ 3 * pointSetDiam P := by
    calc
      dist q p₀ ≤ dist q p + dist p p₀ := dist_triangle q p p₀
      _ ≤ 2 * pointSetDiam P + pointSetDiam P := add_le_add (le_of_lt hqp)
            (dist_le_pointSetDiam hpP hp₀)
      _ = 3 * pointSetDiam P := by ring
  have hcoord : ∀ i : Fin 2, |q i - p₀ i| ≤ dist q p₀ := by
    intro i
    rw [dist_eq_norm, ← Real.norm_eq_abs]
    have hsub : q i - p₀ i = (q - p₀) i := rfl
    rw [hsub]
    exact PiLp.norm_apply_le (q - p₀) i
  exact ⟨le_trans (hcoord 0) hdist, le_trans (hcoord 1) hdist⟩

end Papers.arxiv_2411_06114
