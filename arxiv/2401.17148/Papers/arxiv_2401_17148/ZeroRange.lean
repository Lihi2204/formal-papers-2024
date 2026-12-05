module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pietro Caputo, Florentin Münch, Justin
   Salez, "Entropy and curvature: Beyond the Peres-Tetali conjecture", arXiv:2401.17148,
   https://arxiv.org/abs/2401.17148, DOI: https://doi.org/10.1090/tran/9395. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovProcess.Lumpability
public import Papers.arxiv_2401_17148.MainTheorem

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Zero-Range Processes: Attractiveness, Sectional Curvature, and Coalescence Bounds

Formalization of the Zero-Range Process (ZRP) foundations, attractiveness, and curvature bounds
from Caputo, Münch, and Salez, *Entropy and curvature: beyond the Peres-Tetali conjecture*
(`arXiv:2401.17148`), Section 3.5 (mean-field MLSI and erratum witnesses live in
`Papers.arxiv_2401_17148.ZeroRangeMeanField`):

1. **Configuration space and half-$\ell^1$ metric**: `ZRPConfig`, finite metric space instance,
   natural-number distance identity, single-particle step/insertion/removal maps, and geodesic
   generation by unit-distance pairs.
2. **ZRP generator, stationary measure, and $L^2(\pi)$ adjoint**: `zrpGenerator`,
   `zrpInvMeasure`, `zrpStationaryMeasure`, and exact reversal
   `(zrpGenerator G r)^\star = zrpGenerator (G^\star) r`.
3. **Attractiveness and non-negative sectional curvature**: coupled two-walk generator
   `zrpCoupledGenerator`, projection intertwining, diagonal invariance, non-negative sectional
   curvature of $P_t = e^{t L}$ and $P_t^\star = e^{t L^\star}$, and the coalescence curvature
   bound.

## Main declarations

* `Papers.arxiv_2401_17148.ZRPConfig`, `Papers.arxiv_2401_17148.zrpStep`,
  `Papers.arxiv_2401_17148.zrpInsert`, `Papers.arxiv_2401_17148.zrpRemove`,
  `Papers.arxiv_2401_17148.isGeneratingSet_zrpConfig_dist_eq_one`.
* `Papers.arxiv_2401_17148.zrpGenerator`,
  `Papers.arxiv_2401_17148.isMarkovGenerator_zrpGenerator`,
  `Papers.arxiv_2401_17148.zrpStationaryMeasure`,
  `Papers.arxiv_2401_17148.zrpStationaryMeasure_vecMul_zrpGenerator`,
  `Papers.arxiv_2401_17148.adjointMatrix_zrpGenerator_stationaryMeasure`.
* `Papers.arxiv_2401_17148.zrpCoupledGenerator`,
  `Papers.arxiv_2401_17148.zrpCoupledGenerator_mulVec_apply`,
  `Papers.arxiv_2401_17148.zrpCoupled_coupling_of_state`,
  `Papers.arxiv_2401_17148.exp_smul_mulVec_le_exp_neg_mul`,
  `Papers.arxiv_2401_17148.zrp_hasNonnegSectionalCurvature`,
  `Papers.arxiv_2401_17148.one_sub_ollivierCurvature_zrp_le`.

## Source correspondence

* Section 3.5 (`sec:ZRP`):
  * Eq. (`def:ZRPX`): `ZRPConfig` with half-$\ell^1$ metric `dist`.
  * Eq. (`def:ZRPL`): `zrpGenerator`, `zrpStationaryMeasure`.
  * Eq. (`assume:monotone`), Lemma 4 (`lm:ZRP`): `zrp_hasNonnegSectionalCurvature`.
  * Eq. (`ZRP:curvature`): `one_sub_ollivierCurvature_zrp_le`.

## Formalization Notes

None for the ZRP configuration space, adjoint identity, attractiveness lemma, or coalescence
curvature bound; the mean-field index erratum (`def:delta`) is documented in
`Papers.arxiv_2401_17148.ZeroRangeMeanField`.
-/

public section

open scoped BigOperators Matrix Topology
open Filter Finset ProbabilityTheory

namespace Papers.arxiv_2401_17148

/-! ### 1. Zero-range configuration space and half-L1 metric -/

section ZRPConfigSpace

/-- Zero-range process configuration of `m` indistinguishable particles distributed across `n`
sites. -/
@[ext]
structure ZRPConfig (n m : ℕ) where
  /-- Particle count at each site. -/
  toFun : Fin n → ℕ
  /-- Total number of particles equals `m`. -/
  sum_eq : ∑ i : Fin n, toFun i = m

lemma zrpConfig_toFun_injective (n m : ℕ) :
    Function.Injective (fun x : ZRPConfig n m ↦ x.toFun) :=
  fun _ _ h ↦ ZRPConfig.ext h

instance (n m : ℕ) : DecidableEq (ZRPConfig n m) :=
  fun x y ↦ decidable_of_iff (x.toFun = y.toFun)
    ⟨fun h ↦ ZRPConfig.ext h, fun h ↦ congrArg ZRPConfig.toFun h⟩

/-- Equivalence identifying `ZRPConfig n m` with bounded site-occupancy vectors summing to `m`. -/
def zrpConfigEquivSubtype (n m : ℕ) :
    ZRPConfig n m ≃ {f : Fin n → Fin (m + 1) // ∑ i : Fin n, (f i : ℕ) = m} where
  toFun x :=
    ⟨fun i ↦ ⟨x.toFun i, Nat.lt_succ_of_le
      ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq x.sum_eq)⟩,
      x.sum_eq⟩
  invFun f := ⟨fun i ↦ (f.1 i).1, f.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance (n m : ℕ) : Fintype (ZRPConfig n m) :=
  Fintype.ofEquiv _ (zrpConfigEquivSubtype n m).symm

/-- When `1 ≤ n`, `ZRPConfig n m` is nonempty (putting all `m` particles at site `0`). -/
lemma zrpConfig_nonempty {n m : ℕ} (hn : 1 ≤ n) : Nonempty (ZRPConfig n m) :=
  ⟨⟨fun i ↦ if i = ⟨0, hn⟩ then m else 0, by simp⟩⟩

instance (n m : ℕ) [NeZero n] : Nonempty (ZRPConfig n m) :=
  zrpConfig_nonempty (Nat.succ_le_of_lt (Nat.pos_of_ne_zero (NeZero.ne n)))

/-- Half-$\ell^1$ metric `dist x y = (1 / 2) * ∑ i, |x_i - y_i|` on `ZRPConfig n m`. -/
noncomputable instance (n m : ℕ) : MetricSpace (ZRPConfig n m) where
  dist x y := (1 / 2 : ℝ) * ∑ i : Fin n, |(x.toFun i : ℝ) - (y.toFun i : ℝ)|
  dist_self x := by simp
  dist_comm x y := by simp [abs_sub_comm]
  dist_triangle x y z := by
    simp only [← mul_add, ← Finset.sum_add_distrib]
    exact mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun _ _ ↦ abs_sub_le _ _ _) (by norm_num)
  eq_of_dist_eq_zero {x y} h := by
    rw [mul_eq_zero, or_iff_right (by norm_num : (1 / 2 : ℝ) ≠ 0),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _] at h
    ext i
    have hi := h i (Finset.mem_univ i)
    rw [abs_eq_zero, sub_eq_zero] at hi
    exact Nat.cast_injective hi

/-- Definitional unfolding of `dist` on `ZRPConfig n m`. -/
@[simp, grind =]
lemma zrpConfig_dist_def {n m : ℕ} (x y : ZRPConfig n m) :
    dist x y = (1 / 2 : ℝ) * ∑ i : Fin n, |(x.toFun i : ℝ) - (y.toFun i : ℝ)| := by
  rfl

private lemma nat_sub_sub_rev_cast (a b : ℕ) :
    ((a - b : ℕ) : ℝ) - ((b - a : ℕ) : ℝ) = (a : ℝ) - (b : ℝ) := by
  rcases le_total a b with h | h
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; norm_num
  · rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h]; norm_num

private lemma nat_sub_add_rev_cast (a b : ℕ) :
    ((a - b : ℕ) : ℝ) + ((b - a : ℕ) : ℝ) = |(a : ℝ) - (b : ℝ)| := by
  rcases le_total a b with h | h
  · have hle : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.mpr hle)]
    norm_num
  · have hle : (b : ℝ) ≤ (a : ℝ) := Nat.cast_le.mpr h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr hle)]
    norm_num

/-- Half-$\ell^1$ distance on `ZRPConfig n m` equals the total positive excess `∑ i, (x_i - y_i)`.
-/
theorem zrpConfig_dist_eq_nat_sum {n m : ℕ} (x y : ZRPConfig n m) :
    dist x y = ((∑ i : Fin n, (x.toFun i - y.toFun i) : ℕ) : ℝ) := by
  have hdiff :
      ((∑ i : Fin n, (x.toFun i - y.toFun i) : ℕ) : ℝ) -
        ((∑ i : Fin n, (y.toFun i - x.toFun i) : ℕ) : ℝ) = 0 := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    simp_rw [nat_sub_sub_rev_cast, Finset.sum_sub_distrib]
    have hx : (∑ i : Fin n, (x.toFun i : ℝ)) = m := by exact_mod_cast x.sum_eq
    have hy : (∑ i : Fin n, (y.toFun i : ℝ)) = m := by exact_mod_cast y.sum_eq
    rw [hx, hy, sub_self]
  have hsum :
      ((∑ i : Fin n, (x.toFun i - y.toFun i) : ℕ) : ℝ) +
        ((∑ i : Fin n, (y.toFun i - x.toFun i) : ℕ) : ℝ) = 2 * dist x y := by
    push_cast
    rw [← Finset.sum_add_distrib]
    simp_rw [nat_sub_add_rev_cast, zrpConfig_dist_def]
    ring
  linarith

/-- Every distance on `ZRPConfig n m` is a natural number. -/
lemma zrpConfig_dist_exists_nat {n m : ℕ} (x y : ZRPConfig n m) :
    ∃ k : ℕ, dist x y = (k : ℝ) :=
  ⟨∑ i : Fin n, (x.toFun i - y.toFun i), zrpConfig_dist_eq_nat_sum x y⟩

/-- Move one particle in `x : ZRPConfig n m` from site `i` to site `j`, assuming `0 < x_i`. -/
def zrpStep {n m : ℕ} (x : ZRPConfig n m) (i j : Fin n) (hi : 0 < x.toFun i) : ZRPConfig n m where
  toFun k := x.toFun k + (if k = j then 1 else 0) - (if k = i then 1 else 0)
  sum_eq := by
    have hle : ∀ k : Fin n,
        (if k = i then 1 else 0) ≤ x.toFun k + (if k = j then 1 else 0) := fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]; omega
      · simp [hki]
    have hadd : (∑ k : Fin n,
        (x.toFun k + (if k = j then 1 else 0) - (if k = i then 1 else 0))) +
        ∑ k : Fin n, (if k = i then 1 else 0) =
        ∑ k : Fin n, (x.toFun k + (if k = j then 1 else 0)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      exact Nat.sub_add_cancel (hle k)
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), Finset.sum_add_distrib,
      x.sum_eq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ j)] at hadd
    omega

@[simp, grind =]
lemma zrpStep_apply {n m : ℕ} (x : ZRPConfig n m) (i j : Fin n) (hi : 0 < x.toFun i) (k : Fin n) :
    (zrpStep x i j hi).toFun k =
      x.toFun k + (if k = j then 1 else 0) - (if k = i then 1 else 0) := by
  rfl

@[simp]
lemma zrpStep_self {n m : ℕ} (x : ZRPConfig n m) (i : Fin n) (hi : 0 < x.toFun i) :
    zrpStep x i i hi = x := by
  ext k
  by_cases hki : k = i <;> simp [hki]

lemma zrpStep_apply_pos_target {n m : ℕ} (x : ZRPConfig n m) (i j : Fin n)
    (hi : 0 < x.toFun i) : 0 < (zrpStep x i j hi).toFun j := by
  rw [zrpStep_apply]
  by_cases hji : j = i
  · subst hji; simpa using hi
  · simp [hji]

@[simp]
lemma zrpStep_zrpStep_symm {n m : ℕ} (x : ZRPConfig n m) (i j : Fin n) (hi : 0 < x.toFun i) :
    zrpStep (zrpStep x i j hi) j i (zrpStep_apply_pos_target x i j hi) = x := by
  ext k
  by_cases hki : k = i
  · subst hki
    by_cases hij : k = j <;> simp [hij]; omega
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

/-- Insert one particle at site `i` into `z : ZRPConfig n (m - 1)` when `1 ≤ m`. -/
def zrpInsert {n m : ℕ} (hm : 1 ≤ m) (z : ZRPConfig n (m - 1)) (i : Fin n) : ZRPConfig n m where
  toFun k := z.toFun k + if k = i then 1 else 0
  sum_eq := by
    rw [Finset.sum_add_distrib, z.sum_eq, Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i)]
    omega

@[simp, grind =]
lemma zrpInsert_apply {n m : ℕ} (hm : 1 ≤ m) (z : ZRPConfig n (m - 1)) (i k : Fin n) :
    (zrpInsert hm z i).toFun k = z.toFun k + if k = i then 1 else 0 := by
  rfl

lemma zrpInsert_apply_pos {n m : ℕ} (hm : 1 ≤ m) (z : ZRPConfig n (m - 1)) (i : Fin n) :
    0 < (zrpInsert hm z i).toFun i := by
  simp

/-- Remove one particle at site `i` from `x : ZRPConfig n m`, assuming `0 < x_i`. -/
def zrpRemove {n m : ℕ} (x : ZRPConfig n m) (i : Fin n) (hi : 0 < x.toFun i) :
    ZRPConfig n (m - 1) where
  toFun k := x.toFun k - if k = i then 1 else 0
  sum_eq := by
    have hle : ∀ k : Fin n, (if k = i then 1 else 0) ≤ x.toFun k := fun k ↦ by
      by_cases hki : k = i
      · subst hki; simp only [↓reduceIte]; omega
      · simp [hki]
    have hadd : (∑ k : Fin n, (x.toFun k - if k = i then 1 else 0)) +
        ∑ k : Fin n, (if k = i then 1 else 0) = ∑ k : Fin n, x.toFun k := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ Nat.sub_add_cancel (hle k)
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), x.sum_eq] at hadd
    omega

@[simp, grind =]
lemma zrpRemove_apply {n m : ℕ} (x : ZRPConfig n m) (i : Fin n) (hi : 0 < x.toFun i) (k : Fin n) :
    (zrpRemove x i hi).toFun k = x.toFun k - if k = i then 1 else 0 := by
  rfl

lemma zrpInsert_zrpRemove {n m : ℕ} (hm : 1 ≤ m) (x : ZRPConfig n m) (i : Fin n)
    (hi : 0 < x.toFun i) : zrpInsert hm (zrpRemove x i hi) i = x := by
  ext k
  by_cases hki : k = i
  · subst hki; simp; omega
  · simp [hki]

@[simp]
lemma zrpRemove_zrpInsert {n m : ℕ} (hm : 1 ≤ m) (z : ZRPConfig n (m - 1)) (i : Fin n) :
    zrpRemove (zrpInsert hm z i) i (zrpInsert_apply_pos hm z i) = z := by
  ext k
  by_cases hki : k = i <;> simp [hki]

lemma zrpStep_zrpInsert {n m : ℕ} (hm : 1 ≤ m) (z : ZRPConfig n (m - 1)) (i j : Fin n) :
    zrpStep (zrpInsert hm z i) i j (zrpInsert_apply_pos hm z i) = zrpInsert hm z j := by
  ext k
  by_cases hki : k = i
  · subst hki; by_cases hij : k = j <;> simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hki]
    · simp [hki, hkj]

lemma zrpInsert_zrpStep {n m : ℕ} (hm : 1 ≤ m) (z : ZRPConfig n (m - 1)) (u v i : Fin n)
    (hu : 0 < z.toFun u) :
    zrpInsert hm (zrpStep z u v hu) i =
      zrpStep (zrpInsert hm z i) u v (by
        rw [zrpInsert_apply]
        exact Nat.lt_of_lt_of_le hu (Nat.le_add_right _ _)) := by
  ext k
  by_cases hku : k = u
  · have hzk : 0 < z.toFun k := hku ▸ hu
    simp only [zrpInsert_apply, zrpStep_apply, ite_eq_left hku]
    split_ifs <;> omega
  · simp only [zrpInsert_apply, zrpStep_apply, ite_eq_right hku]
    split_ifs <;> omega

/-- Exact distance between `z + δ_i` and `z + δ_j` is `1` for `i ≠ j` and `0` for `i = j`. -/
lemma dist_zrpInsert_eq {n m : ℕ} (hm : 1 ≤ m) (z : ZRPConfig n (m - 1)) (i j : Fin n) :
    dist (zrpInsert hm z i) (zrpInsert hm z j) = if i = j then 0 else 1 := by
  by_cases hij : i = j
  · subst hij; simp
  · rw [ite_eq_right hij, zrpConfig_dist_eq_nat_sum]
    have hsum : ∑ k : Fin n, ((zrpInsert hm z i).toFun k - (zrpInsert hm z j).toFun k) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [hij]
      · intro k _ hki
        by_cases hkj : k = j
        · subst hkj; simp [hki]
        · simp [hki, hkj]
      · simp
    rw [hsum, Nat.cast_one]

lemma dist_zrpStep_le_one {n m : ℕ} (x : ZRPConfig n m) (i j : Fin n) (hi : 0 < x.toFun i) :
    dist x (zrpStep x i j hi) ≤ 1 := by
  have hm : 1 ≤ m := by
    calc
      1 ≤ x.toFun i := hi
      _ ≤ ∑ k : Fin n, x.toFun k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = m := x.sum_eq
  have hy : zrpStep x i j hi = zrpInsert hm (zrpRemove x i hi) j := by
    ext k
    simp only [zrpStep_apply, zrpInsert_apply, zrpRemove_apply]
    split_ifs with h1 h2
    all_goals try (have : 0 < x.toFun k := h2 ▸ hi; omega)
    all_goals omega
  have hdist : dist x (zrpStep x i j hi) =
      dist (zrpInsert hm (zrpRemove x i hi) i) (zrpInsert hm (zrpRemove x i hi) j) := by
    rw [← hy, zrpInsert_zrpRemove hm x i hi]
  rw [hdist, dist_zrpInsert_eq]
  split_ifs <;> norm_num

private lemma exists_lt_of_sum_nat_sub_pos {n : ℕ} (a b : Fin n → ℕ)
    (h : 0 < ∑ k : Fin n, (a k - b k)) : ∃ i : Fin n, b i < a i := by
  by_contra hnone
  push Not at hnone
  have h0 : ∑ k : Fin n, (a k - b k) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ Nat.sub_eq_zero_of_le (hnone k)
  omega

/-- Every unit-distance pair `(x, y)` in `ZRPConfig n m` decomposes as `(z + δ_i, z + δ_j)` for
some `z : ZRPConfig n (m - 1)` and `i ≠ j`. -/
theorem exists_zrpInsert_of_dist_eq_one {n m : ℕ} {x y : ZRPConfig n m} (hxy : dist x y = 1) :
    ∃ (hm : 1 ≤ m) (z : ZRPConfig n (m - 1)) (i j : Fin n),
      i ≠ j ∧ x = zrpInsert hm z i ∧ y = zrpInsert hm z j := by
  have hsum_xy : ∑ k : Fin n, (x.toFun k - y.toFun k) = 1 := by
    have h := zrpConfig_dist_eq_nat_sum x y; rw [hxy] at h; exact_mod_cast h.symm
  have hsum_yx : ∑ k : Fin n, (y.toFun k - x.toFun k) = 1 := by
    have h := zrpConfig_dist_eq_nat_sum y x; rw [dist_comm, hxy] at h; exact_mod_cast h.symm
  obtain ⟨i, hi_lt⟩ := exists_lt_of_sum_nat_sub_pos x.toFun y.toFun (by omega)
  obtain ⟨j, hj_lt⟩ := exists_lt_of_sum_nat_sub_pos y.toFun x.toFun (by omega)
  have hij : i ≠ j := fun h ↦ by subst h; omega
  have hi_pos : 0 < x.toFun i := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt
  have hm : 1 ≤ m := by
    calc 1 ≤ x.toFun i := hi_pos
      _ ≤ ∑ k : Fin n, x.toFun k :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = m := x.sum_eq
  have hi_eq : x.toFun i - y.toFun i = 1 := by
    have hle : x.toFun i - y.toFun i ≤ 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq hsum_xy
    omega
  have hj_eq : y.toFun j - x.toFun j = 1 := by
    have hle : y.toFun j - x.toFun j ≤ 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)).trans_eq hsum_yx
    omega
  have hother (a b : Fin n → ℕ) (hsum : ∑ k : Fin n, (a k - b k) = 1) (p : Fin n)
      (hp : a p - b p = 1) (k : Fin n) (hkp : k ≠ p) : a k ≤ b k := by
    have hsub : ({p, k} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
    have hs := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun u ↦ a u - b u) fun _ _ _ ↦ Nat.zero_le _
    rw [Finset.sum_pair hkp.symm, hsum] at hs
    omega
  refine ⟨hm, zrpRemove x i hi_pos, i, j, hij, (zrpInsert_zrpRemove hm x i hi_pos).symm, ?_⟩
  ext k
  by_cases hki : k = i
  · subst hki; simp [hij]; omega
  · by_cases hkj : k = j
    · subst hkj; simp [hki]; omega
    · have h1 := hother x.toFun y.toFun hsum_xy i hi_eq k hki
      have h2 := hother y.toFun x.toFun hsum_yx j hj_eq k hkj
      simp [hki, hkj]; omega

/-- Geodesic generation of the half-$\ell^1$ metric on `ZRPConfig n m` by unit-distance pairs. -/
theorem isGeneratingSet_zrpConfig_dist_eq_one (n m : ℕ) :
    IsGeneratingSet {p : ZRPConfig n m × ZRPConfig n m | dist p.1 p.2 = 1} := by
  intro x y; obtain ⟨k, hk⟩ := zrpConfig_dist_exists_nat x y
  induction k generalizing x with
  | zero =>
    have hxy : x = y := eq_of_dist_eq_zero (by simpa using hk)
    subst hxy; exact ⟨0, fun _ ↦ x, rfl, rfl, fun i ↦ Fin.elim0 i, by simp⟩
  | succ k ih =>
    have hsum_xy : ∑ u : Fin n, (x.toFun u - y.toFun u) = k + 1 := by
      have h := zrpConfig_dist_eq_nat_sum x y; rw [hk] at h; exact_mod_cast h.symm
    have hsum_yx : ∑ u : Fin n, (y.toFun u - x.toFun u) = k + 1 := by
      have h := zrpConfig_dist_eq_nat_sum y x; rw [dist_comm, hk] at h; exact_mod_cast h.symm
    obtain ⟨i, hi_lt⟩ := exists_lt_of_sum_nat_sub_pos x.toFun y.toFun (by omega)
    obtain ⟨j, hj_lt⟩ := exists_lt_of_sum_nat_sub_pos y.toFun x.toFun (by omega)
    have hij : i ≠ j := fun h ↦ by subst h; omega
    have hi_pos : 0 < x.toFun i := Nat.lt_of_le_of_lt (Nat.zero_le _) hi_lt
    let x' : ZRPConfig n m := zrpStep x i j hi_pos
    have hx'_dist1 : dist x x' = 1 := by
      rw [zrpConfig_dist_eq_nat_sum]
      have hsum1 : ∑ u : Fin n, (x.toFun u - x'.toFun u) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp [x', hij]; omega
        · intro u _ hui
          by_cases huj : u = j
          · subst huj; simp [x', hui]
          · simp [x', hui, huj]
        · simp
      rw [hsum1, Nat.cast_one]
    have hx'_sum : ∑ u : Fin n, (x'.toFun u - y.toFun u) = k := by
      have htot : (∑ u : Fin n, (x'.toFun u - y.toFun u)) +
          ∑ u : Fin n, (if u = i then 1 else 0) = ∑ u : Fin n, (x.toFun u - y.toFun u) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hui : u = i
        · subst hui; simp [x', hij]; omega
        · by_cases huj : u = j
          · subst huj; simp [x', hui]; omega
          · simp [x', hui, huj]
      rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ i), hsum_xy] at htot; omega
    have hk' : dist x' y = (k : ℝ) := by rw [zrpConfig_dist_eq_nat_sum, hx'_sum]
    obtain ⟨len, γ, hγ0, hγn, hγmem, hγlen⟩ := ih x' hk'
    let γ' : Fin (len + 2) → ZRPConfig n m := Fin.cons x γ
    refine ⟨len + 1, γ', rfl, ?_, Fin.cases (by simpa [γ', hγ0] using hx'_dist1)
      (fun b ↦ by simpa [γ'] using hγmem b), ?_⟩
    · rw [← Fin.succ_last len]; exact hγn
    · rw [Fin.sum_univ_succ]
      have h0 : dist (γ' (0 : Fin (len + 1)).castSucc) (γ' (0 : Fin (len + 1)).succ) = 1 := by
        simpa [γ', hγ0] using hx'_dist1
      have htail : (∑ b : Fin len, dist (γ' b.succ.castSucc) (γ' b.succ.succ)) =
          ∑ b : Fin len, dist (γ b.castSucc) (γ b.succ) := Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [h0, htail, hγlen, hk, hk']; push_cast; ring

end ZRPConfigSpace

/-! ### 2. ZRP generator, invariant measure, and L²(π) adjoint -/

section ZRPGeneratorAndAdjoint

/-- Positive off-diagonal jump rate kernel for the Zero-Range Process with routing matrix `G` and
site rate functions `r`. -/
noncomputable def zrpRateKernel {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ)
    (x y : ZRPConfig n m) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n,
    if hi : 0 < x.toFun i then
      if zrpStep x i j hi = y then r i (x.toFun i) * G i j else 0
    else 0

lemma zrpRateKernel_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ)
    (x y : ZRPConfig n m) :
    zrpRateKernel G r x y =
      ∑ i : Fin n, ∑ j : Fin n,
        if hi : 0 < x.toFun i then
          if zrpStep x i j hi = y then r i (x.toFun i) * G i j else 0
        else 0 := by
  rfl

lemma zrpRateKernel_nonneg {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℕ → ℝ}
    (hG : ∀ i j, 0 ≤ G i j) (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 ≤ r i k)
    (x y : ZRPConfig n m) : 0 ≤ zrpRateKernel G r x y := by
  refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
  split_ifs with hi _
  · have hle : x.toFun i ≤ m :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq x.sum_eq
    exact mul_nonneg (hr i (x.toFun i) (Finset.mem_Icc.mpr ⟨hi, hle⟩)) (hG i j)
  · exact le_rfl
  · exact le_rfl

/-- Generator `L` of the Zero-Range Process on `ZRPConfig n m`. -/
noncomputable def zrpGenerator {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ) :
    Matrix (ZRPConfig n m) (ZRPConfig n m) ℝ :=
  stdRateMatrix (zrpRateKernel G r)

lemma zrpGenerator_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ) :
    zrpGenerator (m := m) G r = stdRateMatrix (zrpRateKernel G r) := by
  rfl

private lemma stdRateMatrix_mulVec_apply {S : Type*} [Fintype S] [DecidableEq S]
    (qPos : S → S → ℝ) (f : S → ℝ) (s : S) :
    (stdRateMatrix qPos *ᵥ f) s = ∑ s' : S, qPos s s' * (f s' - f s) := by
  rw [Matrix.mulVec, dotProduct]
  have hterm (s' : S) : stdRateMatrix qPos s s' * f s' =
      qPos s s' * f s' + (if s = s' then -(∑ t : S, qPos s t) * f s' else 0) := by
    rw [stdRateMatrix_apply]
    by_cases h : s = s' <;> simp [h, negOutRate_def, add_mul]
  have hdiag : (∑ s' : S, if s = s' then -(∑ t : S, qPos s t) * f s' else 0) =
      -(∑ s' : S, qPos s s' * f s) := by
    rw [Finset.sum_eq_single s (fun s' _ hs ↦ by simp [hs.symm]) (by simp)]
    simp [Finset.sum_mul]
  simp_rw [hterm, Finset.sum_add_distrib]
  rw [hdiag, ← sub_eq_add_neg, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun s' _ ↦ by ring

/-- Pointwise evaluation of `(zrpGenerator G r *ᵥ f) x`. -/
theorem zrpGenerator_mulVec_apply {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ)
    (f : ZRPConfig n m → ℝ) (x : ZRPConfig n m) :
    (zrpGenerator G r *ᵥ f) x =
      ∑ i : Fin n, ∑ j : Fin n,
        if hi : 0 < x.toFun i then
          r i (x.toFun i) * G i j * (f (zrpStep x i j hi) - f x)
        else 0 := by
  rw [zrpGenerator_def, stdRateMatrix_mulVec_apply]
  simp only [zrpRateKernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hi : 0 < x.toFun i
  · simp only [dite_eq_left hi]
    rw [Finset.sum_eq_single (zrpStep x i j hi) (fun y _ hy ↦ by simp [hy.symm]) (by simp)]
    simp
  · simp [dite_eq_right hi]

/-- `zrpGenerator G r` is a Markov generator whenever `G` is entrywise nonnegative and `r` is
nonnegative on `{1, ..., m}`. -/
theorem isMarkovGenerator_zrpGenerator {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℕ → ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 ≤ r i k) :
    (zrpGenerator (m := m) G r).IsMarkovGenerator :=
  isMarkovGenerator_stdRateMatrix (zrpRateKernel_nonneg hG hr)

/-- Unnormalized product-form weight on `ZRPConfig n m` associated with site weights `ν` and jump
rates `r`. -/
noncomputable def zrpWeight {n m : ℕ} (ν : Fin n → ℝ) (r : Fin n → ℕ → ℝ)
    (x : ZRPConfig n m) : ℝ :=
  ∏ i : Fin n, ν i ^ x.toFun i / ∏ k ∈ Finset.Icc 1 (x.toFun i), r i k

lemma zrpWeight_def {n m : ℕ} (ν : Fin n → ℝ) (r : Fin n → ℕ → ℝ) (x : ZRPConfig n m) :
    zrpWeight ν r x = ∏ i : Fin n, ν i ^ x.toFun i / ∏ k ∈ Finset.Icc 1 (x.toFun i), r i k := by
  rfl

lemma zrpWeight_pos {n m : ℕ} {ν : Fin n → ℝ} {r : Fin n → ℕ → ℝ} (hν : ∀ i, 0 < ν i)
    (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) (x : ZRPConfig n m) :
    0 < zrpWeight ν r x := by
  refine Finset.prod_pos fun i _ ↦ div_pos (pow_pos (hν i) _) ?_
  refine Finset.prod_pos fun k hk ↦ hr i k ?_
  have hle : x.toFun i ≤ m :=
    (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq x.sum_eq
  exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hk).1, (Finset.mem_Icc.mp hk).2.trans hle⟩

/-- Normalized product-form invariant measure on `ZRPConfig n m` induced by `ν` and `r`. -/
noncomputable def zrpInvMeasure {n m : ℕ} (ν : Fin n → ℝ) (r : Fin n → ℕ → ℝ)
    (x : ZRPConfig n m) : ℝ :=
  zrpWeight ν r x / ∑ y : ZRPConfig n m, zrpWeight ν r y

lemma zrpInvMeasure_def {n m : ℕ} (ν : Fin n → ℝ) (r : Fin n → ℕ → ℝ) (x : ZRPConfig n m) :
    zrpInvMeasure ν r x = zrpWeight ν r x / ∑ y : ZRPConfig n m, zrpWeight ν r y := by
  rfl

lemma zrpInvMeasure_pos {n m : ℕ} (hn : 1 ≤ n) {ν : Fin n → ℝ} {r : Fin n → ℕ → ℝ}
    (hν : ∀ i, 0 < ν i) (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) (x : ZRPConfig n m) :
    0 < zrpInvMeasure ν r x := by
  have _ : Nonempty (ZRPConfig n m) := zrpConfig_nonempty hn
  exact div_pos (zrpWeight_pos hν hr x)
    (Finset.sum_pos (fun y _ ↦ zrpWeight_pos hν hr y) Finset.univ_nonempty)

lemma isProbDist_zrpInvMeasure {n m : ℕ} (hn : 1 ≤ n) {ν : Fin n → ℝ} {r : Fin n → ℕ → ℝ}
    (hν : ∀ i, 0 < ν i) (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) :
    IsProbDist (zrpInvMeasure (m := m) ν r) := by
  have _ : Nonempty (ZRPConfig n m) := zrpConfig_nonempty hn
  have hZ_pos : 0 < ∑ y : ZRPConfig n m, zrpWeight ν r y :=
    Finset.sum_pos (fun y _ ↦ zrpWeight_pos hν hr y) Finset.univ_nonempty
  refine ⟨fun x ↦ (zrpInvMeasure_pos hn hν hr x).le, ?_⟩
  simp_rw [zrpInvMeasure_def, ← Finset.sum_div]
  exact div_self hZ_pos.ne'

/-- Canonical stationary probability distribution $\pi$ of the Zero-Range Process with routing
matrix `G` and rate functions `r`. -/
noncomputable def zrpStationaryMeasure {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℕ → ℝ) (x : ZRPConfig n m) : ℝ :=
  zrpInvMeasure G.stationaryDist r x

lemma zrpStationaryMeasure_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ)
    (x : ZRPConfig n m) :
    zrpStationaryMeasure G r x = zrpInvMeasure G.stationaryDist r x := by
  rfl

lemma zrpStationaryMeasure_pos {n m : ℕ} (hn : 1 ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℕ → ℝ} (hIrr : G.IsIrreducible)
    (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) (x : ZRPConfig n m) :
    0 < zrpStationaryMeasure G r x :=
  zrpInvMeasure_pos hn (Matrix.stationaryDist_pos hIrr) hr x

lemma isProbDist_zrpStationaryMeasure {n m : ℕ} (hn : 1 ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℕ → ℝ} (hIrr : G.IsIrreducible)
    (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) :
    IsProbDist (zrpStationaryMeasure (m := m) G r) :=
  isProbDist_zrpInvMeasure hn (Matrix.stationaryDist_pos hIrr) hr

private lemma zrp_siteWeight_succ_mul {n : ℕ} (ν : Fin n → ℝ) (r : Fin n → ℕ → ℝ) (i : Fin n)
    (a : ℕ) (hr : r i (a + 1) ≠ 0) :
    (ν i ^ (a + 1) / ∏ k ∈ Finset.Icc 1 (a + 1), r i k) * r i (a + 1) =
      ν i * (ν i ^ a / ∏ k ∈ Finset.Icc 1 a, r i k) := by
  have hprod : ∏ k ∈ Finset.Icc 1 (a + 1), r i k =
      (∏ k ∈ Finset.Icc 1 a, r i k) * r i (a + 1) := by
    rw [Finset.prod_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le a))]
  rw [hprod, pow_succ]
  calc
    (ν i ^ a * ν i / ((∏ k ∈ Finset.Icc 1 a, r i k) * r i (a + 1))) * r i (a + 1)
        = (ν i * (ν i ^ a / ∏ k ∈ Finset.Icc 1 a, r i k)) * (r i (a + 1) / r i (a + 1)) := by ring
    _ = ν i * (ν i ^ a / ∏ k ∈ Finset.Icc 1 a, r i k) := by rw [div_self hr, mul_one]

private lemma zrpWeight_flux_eq {n m : ℕ} {G : Matrix (Fin n) (Fin n) ℝ} {ν : Fin n → ℝ}
    {r : Fin n → ℕ → ℝ} (hν : ∀ i, ν i ≠ 0)
    (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i k ≠ 0)
    (x : ZRPConfig n m) (i j : Fin n) (hi : 0 < x.toFun i) :
    zrpWeight ν r x * r i (x.toFun i) * G i j =
      zrpWeight ν r (zrpStep x i j hi) * r j ((zrpStep x i j hi).toFun j) *
        adjointMatrix G ν j i := by
  by_cases hij : i = j
  · subst hij
    rw [zrpStep_self, adjointMatrix_apply]
    calc
      zrpWeight ν r x * r i (x.toFun i) * G i i
          = zrpWeight ν r x * r i (x.toFun i) * (((ν i)⁻¹ * ν i) * G i i) := by
              rw [inv_mul_cancel₀ (hν i), one_mul]
      _ = zrpWeight ν r x * r i (x.toFun i) * ((ν i)⁻¹ * G i i * ν i) := by ring
  · set y := zrpStep x i j hi
    have hx_le (u : Fin n) : x.toFun u ≤ m :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)).trans_eq x.sum_eq
    have hy_le (u : Fin n) : y.toFun u ≤ m :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)).trans_eq y.sum_eq
    have hxi_mem : x.toFun i ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hi, hx_le i⟩
    have hyj_pos : 0 < y.toFun j := zrpStep_apply_pos_target x i j hi
    have hyj_mem : y.toFun j ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨hyj_pos, hy_le j⟩
    have hyi : y.toFun i + 1 = x.toFun i := by
      simp only [y, zrpStep_apply, hij, ↓reduceIte]
      omega
    have hyj : x.toFun j + 1 = y.toFun j := by
      simp [y, zrpStep_apply, Ne.symm hij]
    let w : Fin n → ℕ → ℝ := fun u a ↦ ν u ^ a / ∏ k ∈ Finset.Icc 1 a, r u k
    have hwi : w i (x.toFun i) * r i (x.toFun i) = ν i * w i (y.toFun i) := by
      rw [← hyi]
      exact zrp_siteWeight_succ_mul ν r i (y.toFun i) (by simpa [hyi] using hr i _ hxi_mem)
    have hwj : w j (y.toFun j) * r j (y.toFun j) = ν j * w j (x.toFun j) := by
      rw [← hyj]
      exact zrp_siteWeight_succ_mul ν r j (x.toFun j) (by simpa [hyj] using hr j _ hyj_mem)
    have hrest (u : Fin n) (hui : u ≠ i) (huj : u ≠ j) : y.toFun u = x.toFun u := by
      simp [y, zrpStep_apply, hui, huj]
    let s : Finset (Fin n) := (Finset.univ.erase i).erase j
    have hj_mem : j ∈ Finset.univ.erase i :=
      Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
    have hwx : zrpWeight ν r x =
        w i (x.toFun i) * (w j (x.toFun j) * ∏ u ∈ s, w u (x.toFun u)) := by
      rw [zrpWeight_def, ← Finset.mul_prod_erase Finset.univ (fun u ↦ w u (x.toFun u))
        (Finset.mem_univ i), ← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun u ↦ w u (x.toFun u)) hj_mem]
    have hwy : zrpWeight ν r y =
        w i (y.toFun i) * (w j (y.toFun j) * ∏ u ∈ s, w u (y.toFun u)) := by
      rw [zrpWeight_def, ← Finset.mul_prod_erase Finset.univ (fun u ↦ w u (y.toFun u))
        (Finset.mem_univ i), ← Finset.mul_prod_erase (Finset.univ.erase i)
        (fun u ↦ w u (y.toFun u)) hj_mem]
    have hprod_eq : ∏ u ∈ s, w u (y.toFun u) = ∏ u ∈ s, w u (x.toFun u) :=
      Finset.prod_congr rfl fun u hu ↦ by
        rw [hrest u (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu))
          (Finset.ne_of_mem_erase hu)]
    rw [hwx, hwy, hprod_eq, adjointMatrix_apply]
    set P := ∏ u ∈ s, w u (x.toFun u)
    calc
      w i (x.toFun i) * (w j (x.toFun j) * P) * r i (x.toFun i) * G i j
          = (w i (x.toFun i) * r i (x.toFun i)) * w j (x.toFun j) * P * G i j := by ring
      _ = (ν i * w i (y.toFun i)) * w j (x.toFun j) * P * G i j := by rw [hwi]
      _ = w i (y.toFun i) * (ν j * w j (x.toFun j)) * P * ((ν j)⁻¹ * G i j * ν i) := by
          have hj_inv : ν j * (ν j)⁻¹ = 1 := mul_inv_cancel₀ (hν j)
          linear_combination (w i (y.toFun i) * w j (x.toFun j) * P * ν i * G i j) * hj_inv.symm
      _ = w i (y.toFun i) * (w j (y.toFun j) * r j (y.toFun j)) * P * ((ν j)⁻¹ * G i j * ν i) := by
          rw [hwj]
      _ = w i (y.toFun i) * (w j (y.toFun j) * P) * r j (y.toFun j) * ((ν j)⁻¹ * G i j * ν i) := by
          ring

private lemma sum_zrpWeight_mulVec_split {n m : ℕ} {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : IsStochasticMatrix H) (ν : Fin n → ℝ) (r : Fin n → ℕ → ℝ) (a b : ZRPConfig n m → ℝ) :
    (∑ x : ZRPConfig n m, zrpWeight ν r x * (zrpGenerator H r *ᵥ a) x * b x) =
      (∑ x : ZRPConfig n m, ∑ i : Fin n, ∑ j : Fin n,
        if hi : 0 < x.toFun i then
          zrpWeight ν r x * r i (x.toFun i) * H i j * a (zrpStep x i j hi) * b x else 0) -
      (∑ x : ZRPConfig n m, ∑ i : Fin n,
        if 0 < x.toFun i then zrpWeight ν r x * r i (x.toFun i) * a x * b x else 0) := by
  simp_rw [zrpGenerator_mulVec_apply, Finset.mul_sum, Finset.sum_mul]
  have hpt (x : ZRPConfig n m) (i : Fin n) :
      (∑ j : Fin n, zrpWeight ν r x * (if hi : 0 < x.toFun i then
          r i (x.toFun i) * H i j * (a (zrpStep x i j hi) - a x) else 0) * b x) =
        (∑ j : Fin n, if hi : 0 < x.toFun i then
            zrpWeight ν r x * r i (x.toFun i) * H i j * a (zrpStep x i j hi) * b x else 0) -
          (if 0 < x.toFun i then zrpWeight ν r x * r i (x.toFun i) * a x * b x else 0) := by
    by_cases hi : 0 < x.toFun i
    · simp only [dite_eq_left hi, ite_eq_left hi]
      have hterm (j : Fin n) :
          zrpWeight ν r x * (r i (x.toFun i) * H i j * (a (zrpStep x i j hi) - a x)) * b x =
            zrpWeight ν r x * r i (x.toFun i) * H i j * a (zrpStep x i j hi) * b x -
              H i j * (zrpWeight ν r x * r i (x.toFun i) * a x * b x) := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul, hH.row_sum i, one_mul]
    · simp [dite_eq_right hi, ite_eq_right hi]
  simp_rw [hpt, Finset.sum_sub_distrib]

private lemma l2Inner_zrpGenerator_eq {n m : ℕ} (hn : 1 ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    {ν : Fin n → ℝ} {r : Fin n → ℕ → ℝ} (hG : IsStochasticMatrix G)
    (hstat : IsStationaryMeasure G ν) (hν : ∀ i, 0 < ν i)
    (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) (f g : ZRPConfig n m → ℝ) :
    l2Inner (zrpInvMeasure ν r) (zrpGenerator G r *ᵥ f) g =
      l2Inner (zrpInvMeasure ν r) f (zrpGenerator (adjointMatrix G ν) r *ᵥ g) := by
  have _ : Nonempty (ZRPConfig n m) := zrpConfig_nonempty hn
  have hAdj : IsStochasticMatrix (adjointMatrix G ν) :=
    isStochasticMatrix_adjointMatrix hG hstat hν
  simp only [l2Inner_def, zrpInvMeasure_def]
  have hL : (∑ x : ZRPConfig n m, (zrpWeight ν r x / ∑ y : ZRPConfig n m, zrpWeight ν r y) *
      ((zrpGenerator G r *ᵥ f) x * g x)) =
      (∑ x : ZRPConfig n m, zrpWeight ν r x * (zrpGenerator G r *ᵥ f) x * g x) /
        ∑ y : ZRPConfig n m, zrpWeight ν r y := by
    simp_rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hR : (∑ x : ZRPConfig n m, (zrpWeight ν r x / ∑ y : ZRPConfig n m, zrpWeight ν r y) *
      (f x * (zrpGenerator (adjointMatrix G ν) r *ᵥ g) x)) =
      (∑ x : ZRPConfig n m, zrpWeight ν r x * (zrpGenerator (adjointMatrix G ν) r *ᵥ g) x * f x) /
        ∑ y : ZRPConfig n m, zrpWeight ν r y := by
    simp_rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hL, hR, sum_zrpWeight_mulVec_split hG ν r f g, sum_zrpWeight_mulVec_split hAdj ν r g f]
  congr 2
  · let S := ZRPConfig n m × Fin n × Fin n
    let P : S → Prop := fun p ↦ 0 < p.1.toFun p.2.1
    let F₁ : S → ℝ := fun p ↦ if hp : P p then
      zrpWeight ν r p.1 * r p.2.1 (p.1.toFun p.2.1) * G p.2.1 p.2.2 *
        f (zrpStep p.1 p.2.1 p.2.2 hp) * g p.1 else 0
    let F₂ : S → ℝ := fun p ↦ if hp : P p then
      zrpWeight ν r p.1 * r p.2.1 (p.1.toFun p.2.1) * adjointMatrix G ν p.2.1 p.2.2 *
        g (zrpStep p.1 p.2.1 p.2.2 hp) * f p.1 else 0
    have hprodL : (∑ x : ZRPConfig n m, ∑ i : Fin n, ∑ j : Fin n, if hi : 0 < x.toFun i then
        zrpWeight ν r x * r i (x.toFun i) * G i j * f (zrpStep x i j hi) * g x else 0) =
        ∑ p : S, F₁ p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Fintype.sum_prod_type]
    have hprodR : (∑ y : ZRPConfig n m, ∑ j : Fin n, ∑ i : Fin n, if hj : 0 < y.toFun j then
        zrpWeight ν r y * r j (y.toFun j) * adjointMatrix G ν j i * g (zrpStep y j i hj) * f y
        else 0) = ∑ p : S, F₂ p := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [Fintype.sum_prod_type]
    have h1 : ∑ p : S, F₁ p = ∑ p ∈ Finset.univ.filter P, F₁ p :=
      (Finset.sum_filter_of_ne fun p _ hne ↦ by
        by_contra hnot; exact hne (by dsimp only [F₁]; rw [dite_eq_right hnot])).symm
    have h2 : ∑ p : S, F₂ p = ∑ p ∈ Finset.univ.filter P, F₂ p :=
      (Finset.sum_filter_of_ne fun p _ hne ↦ by
        by_contra hnot; exact hne (by dsimp only [F₂]; rw [dite_eq_right hnot])).symm
    rw [hprodL, hprodR, h1, h2]
    refine Finset.sum_bij (fun p hp ↦
      (zrpStep p.1 p.2.1 p.2.2 (Finset.mem_filter.mp hp).2, p.2.2, p.2.1))
      (fun p hp ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        zrpStep_apply_pos_target p.1 p.2.1 p.2.2 (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_
    · intro p₁ hp₁ p₂ hp₂ heq
      have hj : p₁.2.2 = p₂.2.2 := congrArg (fun q : S ↦ q.2.1) heq
      have hi : p₁.2.1 = p₂.2.1 := congrArg (fun q : S ↦ q.2.2) heq
      have hx : zrpStep p₁.1 p₁.2.1 p₁.2.2 (Finset.mem_filter.mp hp₁).2 =
          zrpStep p₂.1 p₂.2.1 p₂.2.2 (Finset.mem_filter.mp hp₂).2 := congrArg Prod.fst heq
      have hx' : p₁.1 = p₂.1 := by
        rw [← zrpStep_zrpStep_symm p₁.1 p₁.2.1 p₁.2.2 (Finset.mem_filter.mp hp₁).2,
          ← zrpStep_zrpStep_symm p₂.1 p₂.2.1 p₂.2.2 (Finset.mem_filter.mp hp₂).2]; congr 1
      ext <;> simp [hx', hi, hj]
    · intro q hq
      have hq' : 0 < q.1.toFun q.2.1 := (Finset.mem_filter.mp hq).2
      refine ⟨(zrpStep q.1 q.2.1 q.2.2 hq', q.2.2, q.2.1), Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, zrpStep_apply_pos_target q.1 q.2.1 q.2.2 hq'⟩, by ext <;> simp⟩
    · intro p hp
      have hp' : 0 < p.1.toFun p.2.1 := (Finset.mem_filter.mp hp).2
      have ht : 0 < (zrpStep p.1 p.2.1 p.2.2 hp').toFun p.2.2 :=
        zrpStep_apply_pos_target p.1 p.2.1 p.2.2 hp'
      dsimp only [F₁, F₂]; rw [dite_eq_left hp', dite_eq_left ht, zrpStep_zrpStep_symm]
      have hflux := zrpWeight_flux_eq (G := G) (fun i ↦ (hν i).ne')
        (fun i k hk ↦ (hr i k hk).ne') p.1 p.2.1 p.2.2 hp'
      linear_combination (f (zrpStep p.1 p.2.1 p.2.2 hp') * g p.1) * hflux
  · refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : 0 < x.toFun i <;> simp [hi, mul_comm, mul_left_comm]

/-- Exact $L^2(\pi)$-adjoint formula for the ZRP generator:
`adjointMatrix (zrpGenerator G r) (zrpInvMeasure ν r) = zrpGenerator (adjointMatrix G ν) r`. -/
theorem adjointMatrix_zrpGenerator {n m : ℕ} (hn : 1 ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    {ν : Fin n → ℝ} {r : Fin n → ℕ → ℝ} (hG : IsStochasticMatrix G)
    (hstat : IsStationaryMeasure G ν) (hν : ∀ i, 0 < ν i)
    (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) :
    adjointMatrix (zrpGenerator (m := m) G r) (zrpInvMeasure ν r) =
      zrpGenerator (adjointMatrix G ν) r := by
  ext x y
  have hπx : zrpInvMeasure ν r x ≠ 0 := (zrpInvMeasure_pos hn hν hr x).ne'
  have hl2' := l2Inner_zrpGenerator_eq hn hG hstat hν hr (diracDist x) (diracDist y)
  have hL' :
      l2Inner (zrpInvMeasure ν r) (zrpGenerator G r *ᵥ diracDist x) (diracDist y) =
        zrpInvMeasure ν r y * zrpGenerator G r y x := by
    rw [l2Inner_def, Finset.sum_eq_single y]
    · simp [Matrix.mulVec, dotProduct, diracDist_apply]
    · intro z _ hzy
      simp [diracDist_apply, hzy]
    · simp
  have hR' :
      l2Inner (zrpInvMeasure ν r) (diracDist x)
          (zrpGenerator (adjointMatrix G ν) r *ᵥ diracDist y) =
        zrpInvMeasure ν r x * zrpGenerator (adjointMatrix G ν) r x y := by
    rw [l2Inner_def, Finset.sum_eq_single x]
    · simp [Matrix.mulVec, dotProduct, diracDist_apply]
    · intro z _ hzx
      simp [diracDist_apply, hzx]
    · simp
  rw [hL', hR'] at hl2'
  rw [adjointMatrix_apply]
  calc
    (zrpInvMeasure ν r x)⁻¹ * zrpGenerator G r y x * zrpInvMeasure ν r y
        = (zrpInvMeasure ν r x)⁻¹ * (zrpInvMeasure ν r y * zrpGenerator G r y x) := by ring
    _ = (zrpInvMeasure ν r x)⁻¹ *
          (zrpInvMeasure ν r x * zrpGenerator (adjointMatrix G ν) r x y) :=
          congrArg ((zrpInvMeasure ν r x)⁻¹ * ·) hl2'
    _ = zrpGenerator (adjointMatrix G ν) r x y := by
          rw [← mul_assoc, inv_mul_cancel₀ hπx, one_mul]

/-- Invariance of `zrpInvMeasure ν r` under `zrpGenerator G r`:
`zrpInvMeasure ν r ᵥ* zrpGenerator G r = 0`. -/
theorem zrpInvMeasure_vecMul_zrpGenerator {n m : ℕ} (hn : 1 ≤ n) {G : Matrix (Fin n) (Fin n) ℝ}
    {ν : Fin n → ℝ} {r : Fin n → ℕ → ℝ} (hG : IsStochasticMatrix G)
    (hstat : IsStationaryMeasure G ν) (hν : ∀ i, 0 < ν i)
    (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) :
    zrpInvMeasure (m := m) ν r ᵥ* zrpGenerator G r = 0 := by
  have hAdj_gen : (zrpGenerator (m := m) (adjointMatrix G ν) r).IsMarkovGenerator :=
    isMarkovGenerator_zrpGenerator
      (isStochasticMatrix_adjointMatrix hG hstat hν).nonneg
      (fun i k hk ↦ (hr i k hk).le)
  ext y
  have hl2 := l2Inner_zrpGenerator_eq hn hG hstat hν hr (diracDist y) (fun _ ↦ (1 : ℝ))
  have hR0 : l2Inner (zrpInvMeasure ν r) (diracDist y)
      (zrpGenerator (adjointMatrix G ν) r *ᵥ fun _ ↦ (1 : ℝ)) = 0 := by
    rw [hAdj_gen.mulVec_const 1]
    simp [l2Inner_def]
  rw [hR0, l2Inner_def] at hl2
  have hL : ∑ x : ZRPConfig n m, zrpInvMeasure ν r x * ((zrpGenerator G r *ᵥ diracDist y) x * 1) =
      (zrpInvMeasure ν r ᵥ* zrpGenerator G r) y := by
    simp [Matrix.vecMul, Matrix.mulVec, dotProduct, diracDist_apply]
  rw [hL] at hl2
  exact hl2

/-- Exact $L^2(\pi)$-adjoint formula with the canonical stationary distribution `G.stationaryDist`.
-/
theorem adjointMatrix_zrpGenerator_stationaryMeasure {n m : ℕ} (hn : 1 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℕ → ℝ} (hG : IsStochasticMatrix G)
    (hIrr : G.IsIrreducible) (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) :
    adjointMatrix (zrpGenerator (m := m) G r) (zrpStationaryMeasure G r) =
      zrpGenerator (adjointMatrix G G.stationaryDist) r :=
  adjointMatrix_zrpGenerator hn hG (Matrix.isStationaryMeasure_stationaryDist hG)
    (Matrix.stationaryDist_pos hIrr) hr

/-- Stationarity of `zrpStationaryMeasure G r` for `zrpGenerator G r`. -/
theorem zrpStationaryMeasure_vecMul_zrpGenerator {n m : ℕ} (hn : 1 ≤ n)
    {G : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℕ → ℝ} (hG : IsStochasticMatrix G)
    (hIrr : G.IsIrreducible) (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k) :
    zrpStationaryMeasure (m := m) G r ᵥ* zrpGenerator G r = 0 :=
  zrpInvMeasure_vecMul_zrpGenerator hn hG (Matrix.isStationaryMeasure_stationaryDist hG)
    (Matrix.stationaryDist_pos hIrr) hr

end ZRPGeneratorAndAdjoint

/-! ### 3. Attractiveness coupling, intertwining, and sectional curvature -/

section ZRPAttractiveness

/-- First marginal projection `(z, i, j) ↦ z + δ_i` from `ZRPConfig n (m - 1) × Fin n × Fin n`
to `ZRPConfig n m`. -/
def zrpProj₁ {n m : ℕ} (hm : 1 ≤ m) (s : ZRPConfig n (m - 1) × Fin n × Fin n) :
    ZRPConfig n m :=
  zrpInsert hm s.1 s.2.1

@[simp, grind =]
lemma zrpProj₁_apply {n m : ℕ} (hm : 1 ≤ m) (s : ZRPConfig n (m - 1) × Fin n × Fin n) :
    zrpProj₁ hm s = zrpInsert hm s.1 s.2.1 := by
  rfl

/-- Second marginal projection `(z, i, j) ↦ z + δ_j` from `ZRPConfig n (m - 1) × Fin n × Fin n`
to `ZRPConfig n m`. -/
def zrpProj₂ {n m : ℕ} (hm : 1 ≤ m) (s : ZRPConfig n (m - 1) × Fin n × Fin n) :
    ZRPConfig n m :=
  zrpInsert hm s.1 s.2.2

@[simp, grind =]
lemma zrpProj₂_apply {n m : ℕ} (hm : 1 ≤ m) (s : ZRPConfig n (m - 1) × Fin n × Fin n) :
    zrpProj₂ hm s = zrpInsert hm s.1 s.2.2 := by
  rfl

private lemma zrpConfig_exists_pos {n m : ℕ} (hm : 1 ≤ m) (x : ZRPConfig n m) :
    ∃ i : Fin n, 0 < x.toFun i := by
  by_contra hnone; push Not at hnone
  have h0 : ∑ i : Fin n, x.toFun i = 0 :=
    Finset.sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hnone i)
  have hsum := x.sum_eq; omega

lemma zrpProj₁_surjective {n m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (zrpProj₁ (n := n) hm) := fun x ↦
  let ⟨i, hi⟩ := zrpConfig_exists_pos hm x
  ⟨(zrpRemove x i hi, i, i), zrpInsert_zrpRemove hm x i hi⟩

lemma zrpProj₂_surjective {n m : ℕ} (hm : 1 ≤ m) :
    Function.Surjective (zrpProj₂ (n := n) hm) := fun x ↦
  let ⟨i, hi⟩ := zrpConfig_exists_pos hm x
  ⟨(zrpRemove x i hi, i, i), zrpInsert_zrpRemove hm x i hi⟩

/-- Positive off-diagonal transition rate kernel for the coupled two-walk ZRP generator `(Z, I, J)`
with coalescing rate profile `c : Fin n → ℝ` (`c = 0` gives independent conditional walks when
`I ≠ J`; `c v = δ * ν v` gives maximal mean-field coalescence). -/
noncomputable def zrpCoupledPos {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℕ → ℝ) (c : Fin n → ℝ)
    (s s' : ZRPConfig n (m - 1) × Fin n × Fin n) : ℝ :=
  (∑ u : Fin n, ∑ v : Fin n,
    if hu : 0 < s.1.toFun u then
      if (zrpStep s.1 u v hu, s.2.1, s.2.2) = s' then r u (s.1.toFun u) * G u v else 0
    else 0) +
  if s.2.1 = s.2.2 then
    ∑ v : Fin n, if (s.1, v, v) = s' then
      (r s.2.1 (s.1.toFun s.2.1 + 1) - r s.2.1 (s.1.toFun s.2.1)) * G s.2.1 v else 0
  else
    (∑ v : Fin n, if (s.1, v, v) = s' then c v else 0) +
    (∑ v : Fin n, if (s.1, v, s.2.2) = s' then
      (r s.2.1 (s.1.toFun s.2.1 + 1) - r s.2.1 (s.1.toFun s.2.1)) * G s.2.1 v - c v else 0) +
    (∑ v : Fin n, if (s.1, s.2.1, v) = s' then
      (r s.2.2 (s.1.toFun s.2.2 + 1) - r s.2.2 (s.1.toFun s.2.2)) * G s.2.2 v - c v else 0)

lemma zrpCoupledPos_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ)
    (c : Fin n → ℝ) (s s' : ZRPConfig n (m - 1) × Fin n × Fin n) :
    zrpCoupledPos G r c s s' =
      (∑ u : Fin n, ∑ v : Fin n,
        if hu : 0 < s.1.toFun u then
          if (zrpStep s.1 u v hu, s.2.1, s.2.2) = s' then r u (s.1.toFun u) * G u v else 0
        else 0) +
      if s.2.1 = s.2.2 then
        ∑ v : Fin n, if (s.1, v, v) = s' then
          (r s.2.1 (s.1.toFun s.2.1 + 1) - r s.2.1 (s.1.toFun s.2.1)) * G s.2.1 v else 0
      else
        (∑ v : Fin n, if (s.1, v, v) = s' then c v else 0) +
        (∑ v : Fin n, if (s.1, v, s.2.2) = s' then
          (r s.2.1 (s.1.toFun s.2.1 + 1) - r s.2.1 (s.1.toFun s.2.1)) * G s.2.1 v - c v else 0) +
        (∑ v : Fin n, if (s.1, s.2.1, v) = s' then
          (r s.2.2 (s.1.toFun s.2.2 + 1) - r s.2.2 (s.1.toFun s.2.2)) * G s.2.2 v - c v
        else 0) := by
  rfl

/-- Coupled Markov generator on `ZRPConfig n (m - 1) × Fin n × Fin n` realizing two coupled ZRP
copies `(Z + δ_I, Z + δ_J)` with background `Z` and coalescing tagged particles `I, J`. -/
noncomputable def zrpCoupledGenerator {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℕ → ℝ) (c : Fin n → ℝ) :
    Matrix (ZRPConfig n (m - 1) × Fin n × Fin n)
      (ZRPConfig n (m - 1) × Fin n × Fin n) ℝ :=
  stdRateMatrix (zrpCoupledPos G r c)

lemma zrpCoupledGenerator_def {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ)
    (c : Fin n → ℝ) :
    zrpCoupledGenerator (m := m) G r c = stdRateMatrix (zrpCoupledPos G r c) := by
  rfl

lemma zrpCoupledPos_nonneg {n m : ℕ} (hm : 1 ≤ m) {G : Matrix (Fin n) (Fin n) ℝ}
    {r : Fin n → ℕ → ℝ} {c : Fin n → ℝ} (hG : ∀ i j, 0 ≤ G i j)
    (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 ≤ r i k)
    (hr_mono : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i (k - 1) ≤ r i k) (hc_nn : ∀ v, 0 ≤ c v)
    (hc_le : ∀ (z : ZRPConfig n (m - 1)) (i v : Fin n),
      c v ≤ (r i (z.toFun i + 1) - r i (z.toFun i)) * G i v)
    (s s' : ZRPConfig n (m - 1) × Fin n × Fin n) : 0 ≤ zrpCoupledPos G r c s s' := by
  have hbg : 0 ≤ ∑ u : Fin n, ∑ v : Fin n, if hu : 0 < s.1.toFun u then
      if (zrpStep s.1 u v hu, s.2.1, s.2.2) = s' then r u (s.1.toFun u) * G u v else 0 else 0 := by
    refine Finset.sum_nonneg fun u _ ↦ Finset.sum_nonneg fun v _ ↦ ?_
    split_ifs with hu _
    · have hle : s.1.toFun u ≤ m :=
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
          (Finset.mem_univ u)).trans_eq s.1.sum_eq).trans (Nat.sub_le m 1)
      exact mul_nonneg (hr u _ (Finset.mem_Icc.mpr ⟨hu, hle⟩)) (hG u v)
    · exact le_rfl
    · exact le_rfl
  have hle_succ (z : ZRPConfig n (m - 1)) (i : Fin n) :
      0 ≤ r i (z.toFun i + 1) - r i (z.toFun i) := by
    have hz : z.toFun i ≤ m - 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq z.sum_eq
    have h := hr_mono i (z.toFun i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel] at h; exact sub_nonneg.mpr h
  refine add_nonneg hbg ?_
  split_ifs with hij
  · exact Finset.sum_nonneg fun v _ ↦ by
      split_ifs <;> [exact mul_nonneg (hle_succ s.1 s.2.1) (hG s.2.1 v); exact le_rfl]
  · refine add_nonneg (add_nonneg ?_ ?_) ?_
    · exact Finset.sum_nonneg fun v _ ↦ by split_ifs <;> [exact hc_nn v; exact le_rfl]
    · exact Finset.sum_nonneg fun v _ ↦ by
        split_ifs <;> [exact sub_nonneg.mpr (hc_le s.1 s.2.1 v); exact le_rfl]
    · exact Finset.sum_nonneg fun v _ ↦ by
        split_ifs <;> [exact sub_nonneg.mpr (hc_le s.1 s.2.2 v); exact le_rfl]

theorem isMarkovGenerator_zrpCoupledGenerator {n m : ℕ} (hm : 1 ≤ m)
    {G : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℕ → ℝ} {c : Fin n → ℝ}
    (hG : ∀ i j, 0 ≤ G i j) (hr : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 ≤ r i k)
    (hr_mono : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i (k - 1) ≤ r i k) (hc_nn : ∀ v, 0 ≤ c v)
    (hc_le : ∀ (z : ZRPConfig n (m - 1)) (i v : Fin n),
      c v ≤ (r i (z.toFun i + 1) - r i (z.toFun i)) * G i v) :
    (zrpCoupledGenerator (m := m) G r c).IsMarkovGenerator :=
  isMarkovGenerator_stdRateMatrix (zrpCoupledPos_nonneg hm hG hr hr_mono hc_nn hc_le)

private lemma sum_ite_apply_mul {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β]
    (g : β → α) (a : β → ℝ) (h : α → ℝ) :
    ∑ x : α, (∑ b : β, if g b = x then a b else 0) * h x = ∑ b : β, a b * h (g b) := by
  simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.sum_eq_single (g b) (fun x _ hx ↦ by simp [hx.symm]) (by simp)]; simp

/-- Pointwise evaluation of `(zrpCoupledGenerator G r c *ᵥ f) (z, i, j)` splitting background
jumps from coupled and uncoupled tagged-particle jumps. -/
theorem zrpCoupledGenerator_mulVec_apply {n m : ℕ} (G : Matrix (Fin n) (Fin n) ℝ)
    (r : Fin n → ℕ → ℝ) (c : Fin n → ℝ) (f : ZRPConfig n (m - 1) × Fin n × Fin n → ℝ)
    (z : ZRPConfig n (m - 1)) (i j : Fin n) :
    (zrpCoupledGenerator G r c *ᵥ f) (z, i, j) =
      (∑ u : Fin n, ∑ v : Fin n,
        if hu : 0 < z.toFun u then
          r u (z.toFun u) * G u v * (f (zrpStep z u v hu, i, j) - f (z, i, j))
        else 0) +
      if i = j then
        ∑ v : Fin n,
          (r i (z.toFun i + 1) - r i (z.toFun i)) * G i v * (f (z, v, v) - f (z, i, i))
      else
        (∑ v : Fin n, c v * (f (z, v, v) - f (z, i, j))) +
        (∑ v : Fin n,
          ((r i (z.toFun i + 1) - r i (z.toFun i)) * G i v - c v) *
            (f (z, v, j) - f (z, i, j))) +
        (∑ v : Fin n,
          ((r j (z.toFun j + 1) - r j (z.toFun j)) * G j v - c v) *
            (f (z, i, v) - f (z, i, j))) := by
  let S := ZRPConfig n (m - 1) × Fin n × Fin n
  rw [zrpCoupledGenerator_def, stdRateMatrix_mulVec_apply]
  simp only [zrpCoupledPos, add_mul, Finset.sum_add_distrib]
  have hbg :
      (∑ s' : S, (∑ u : Fin n, ∑ v : Fin n, if hu : 0 < z.toFun u then
        if (zrpStep z u v hu, i, j) = s' then r u (z.toFun u) * G u v else 0 else 0) *
          (f s' - f (z, i, j))) =
      ∑ u : Fin n, ∑ v : Fin n, if hu : 0 < z.toFun u then
        r u (z.toFun u) * G u v * (f (zrpStep z u v hu, i, j) - f (z, i, j)) else 0 := by
    simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ ↦ ?_; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    by_cases hu : 0 < z.toFun u
    · simp only [dite_eq_left hu]
      rw [Finset.sum_eq_single (zrpStep z u v hu, i, j) (fun _ _ hs' ↦ by simp [hs'.symm])
        (by simp)]
      simp
    · simp [dite_eq_right hu]
  rw [hbg]
  congr 1
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte]
    exact sum_ite_apply_mul (fun v ↦ (z, v, v))
      (fun v ↦ (r i (z.toFun i + 1) - r i (z.toFun i)) * G i v) (fun s' ↦ f s' - f (z, i, i))
  · simp only [ite_eq_right hij, add_mul, Finset.sum_add_distrib]
    rw [sum_ite_apply_mul (fun v ↦ (z, v, v)) c, sum_ite_apply_mul (fun v ↦ (z, v, j)) _,
      sum_ite_apply_mul (fun v ↦ (z, i, v)) _]

private lemma zrpCoupledGenerator_mulVec_comp {n m : ℕ} (hm : 1 ≤ m)
    (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ) (c : Fin n → ℝ)
    (hr0 : ∀ i, r i 0 = 0) (f : ZRPConfig n m → ℝ)
    (s : ZRPConfig n (m - 1) × Fin n × Fin n) :
    (zrpCoupledGenerator G r c *ᵥ fun s' ↦ f (zrpProj₁ hm s')) s =
      (zrpGenerator G r *ᵥ f) (zrpProj₁ hm s) ∧
    (zrpCoupledGenerator G r c *ᵥ fun s' ↦ f (zrpProj₂ hm s')) s =
      (zrpGenerator G r *ᵥ f) (zrpProj₂ hm s) := by
  rcases s with ⟨z, i, j⟩
  have hcomb (k : Fin n) :
      (∑ u : Fin n, ∑ v : Fin n, if hu : 0 < z.toFun u then r u (z.toFun u) * G u v *
          (f (zrpInsert hm (zrpStep z u v hu) k) - f (zrpInsert hm z k)) else 0) +
      ∑ v : Fin n, (r k (z.toFun k + 1) - r k (z.toFun k)) * G k v *
          (f (zrpInsert hm z v) - f (zrpInsert hm z k)) =
      (zrpGenerator G r *ᵥ f) (zrpInsert hm z k) := by
    rw [zrpGenerator_mulVec_apply]
    have htag : ∑ v : Fin n, (r k (z.toFun k + 1) - r k (z.toFun k)) * G k v *
        (f (zrpInsert hm z v) - f (zrpInsert hm z k)) =
        ∑ u : Fin n, if u = k then ∑ v : Fin n, (r k (z.toFun k + 1) - r k (z.toFun k)) * G k v *
          (f (zrpInsert hm z v) - f (zrpInsert hm z k)) else 0 := by
      symm; rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_univ k)]
    rw [htag, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    by_cases huk : u = k
    · subst huk
      have hpos : 0 < (zrpInsert hm z u).toFun u := zrpInsert_apply_pos hm z u
      simp only [↓reduceIte, dite_eq_left hpos]
      have hstep (v : Fin n) (hu : 0 < z.toFun u) :
          zrpInsert hm (zrpStep z u v hu) u = zrpStep (zrpInsert hm z u) u v hpos :=
        zrpInsert_zrpStep hm z u v u hu
      have hstep2 (v : Fin n) : zrpInsert hm z v = zrpStep (zrpInsert hm z u) u v hpos :=
        (zrpStep_zrpInsert hm z u v).symm
      by_cases hu0 : 0 < z.toFun u
      · simp only [dite_eq_left hu0]; rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hstep v hu0, hstep2 v]; simp only [zrpInsert_apply, ↓reduceIte]; ring
      · simp only [dite_eq_right hu0, Finset.sum_const_zero, zero_add]
        have hz0 : z.toFun u = 0 := Nat.eq_zero_of_not_pos hu0
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        rw [hstep2 v]; simp only [zrpInsert_apply, ↓reduceIte, hz0, hr0 u, sub_zero]
    · simp only [ite_eq_right huk, add_zero]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      simp only [zrpInsert_apply, ite_eq_right huk, add_zero]
      by_cases hu : 0 < z.toFun u
      · simp only [dite_eq_left hu]; rw [zrpInsert_zrpStep hm z u v k hu]
      · simp [dite_eq_right hu]
  have heval1 : (zrpCoupledGenerator G r c *ᵥ fun s' ↦ f (zrpProj₁ hm s')) (z, i, j) =
      (zrpGenerator G r *ᵥ f) (zrpProj₁ hm (z, i, j)) := by
    rw [zrpCoupledGenerator_mulVec_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, zrpProj₁_apply]; exact hcomb i
    · simp only [ite_eq_right hij]
      have h3 : ∑ v : Fin n, ((r j (z.toFun j + 1) - r j (z.toFun j)) * G j v - c v) *
          (f (zrpProj₁ hm (z, i, v)) - f (zrpProj₁ hm (z, i, j))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [zrpProj₁_apply]
      have h12 : (∑ v : Fin n, c v * (f (zrpProj₁ hm (z, v, v)) - f (zrpProj₁ hm (z, i, j)))) +
          ∑ v : Fin n, ((r i (z.toFun i + 1) - r i (z.toFun i)) * G i v - c v) *
            (f (zrpProj₁ hm (z, v, j)) - f (zrpProj₁ hm (z, i, j))) =
          ∑ v : Fin n, (r i (z.toFun i + 1) - r i (z.toFun i)) * G i v *
            (f (zrpInsert hm z v) - f (zrpInsert hm z i)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [zrpProj₁_apply]; ring
      rw [h3, add_zero, h12]; simpa only [zrpProj₁_apply] using hcomb i
  have heval2 : (zrpCoupledGenerator G r c *ᵥ fun s' ↦ f (zrpProj₂ hm s')) (z, i, j) =
      (zrpGenerator G r *ᵥ f) (zrpProj₂ hm (z, i, j)) := by
    rw [zrpCoupledGenerator_mulVec_apply]
    by_cases hij : i = j
    · subst hij; simp only [↓reduceIte, zrpProj₂_apply]; exact hcomb i
    · simp only [ite_eq_right hij]
      have h2 : ∑ v : Fin n, ((r i (z.toFun i + 1) - r i (z.toFun i)) * G i v - c v) *
          (f (zrpProj₂ hm (z, v, j)) - f (zrpProj₂ hm (z, i, j))) = 0 :=
        Finset.sum_eq_zero fun _ _ ↦ by simp [zrpProj₂_apply]
      have h13 : (∑ v : Fin n, c v * (f (zrpProj₂ hm (z, v, v)) - f (zrpProj₂ hm (z, i, j)))) +
          ∑ v : Fin n, ((r j (z.toFun j + 1) - r j (z.toFun j)) * G j v - c v) *
            (f (zrpProj₂ hm (z, i, v)) - f (zrpProj₂ hm (z, i, j))) =
          ∑ v : Fin n, (r j (z.toFun j + 1) - r j (z.toFun j)) * G j v *
            (f (zrpInsert hm z v) - f (zrpInsert hm z j)) := by
        rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp only [zrpProj₂_apply]; ring
      rw [h2, add_zero, h13]; simpa only [zrpProj₂_apply] using hcomb j
  exact ⟨heval1, heval2⟩

private lemma zrpCoupledGenerator_exp_intertwine {n m : ℕ} (hm : 1 ≤ m)
    (G : Matrix (Fin n) (Fin n) ℝ) (r : Fin n → ℕ → ℝ) (c : Fin n → ℝ)
    (hr0 : ∀ i, r i 0 = 0) (t : ℝ) :
    NormedSpace.exp (t • zrpCoupledGenerator G r c) * detKernel (R := ℝ) (zrpProj₁ hm) =
      detKernel (R := ℝ) (zrpProj₁ hm) * NormedSpace.exp (t • zrpGenerator G r) ∧
    NormedSpace.exp (t • zrpCoupledGenerator G r c) * detKernel (R := ℝ) (zrpProj₂ hm) =
      detKernel (R := ℝ) (zrpProj₂ hm) * NormedSpace.exp (t • zrpGenerator G r) := by
  let Q := zrpCoupledGenerator (m := m) G r c
  let L := zrpGenerator (m := m) G r
  have hint (φ : ZRPConfig n (m - 1) × Fin n × Fin n → ZRPConfig n m)
      (hφ : Function.Surjective φ) (hmul : ∀ f s, (Q *ᵥ fun s' ↦ f (φ s')) s = (L *ᵥ f) (φ s)) :
      NormedSpace.exp (t • Q) * detKernel (R := ℝ) φ =
        detKernel (R := ℝ) φ * NormedSpace.exp (t • L) := by
    have hI : Q * detKernel (R := ℝ) φ = detKernel (R := ℝ) φ * L := by
      ext s x'
      have hLHS : (Q * detKernel (R := ℝ) φ) s x' = (Q *ᵥ fun s' ↦ diracDist x' (φ s')) s := by
        rw [Matrix.mul_apply, Matrix.mulVec, dotProduct]
        exact Finset.sum_congr rfl fun _ _ ↦ by simp [detKernel_apply, diracDist_apply, eq_comm]
      have hRHS : (detKernel (R := ℝ) φ * L) s x' = (L *ᵥ diracDist x') (φ s) := by
        rw [detKernel_mul_apply, Matrix.mulVec, dotProduct,
          Finset.sum_eq_single x' (fun _ _ hy ↦ by simp [diracDist_apply, hy]) (by simp)]
        simp [diracDist_apply]
      rw [hLHS, hRHS, hmul (diracDist x') s]
    simpa [lumpedMatrix_eq_of_intertwine hφ hI] using
      exp_smul_mul_detKernel ((isStronglyLumpable_iff_exists_intertwine Q φ).mpr ⟨L, hI⟩) hφ t
  exact ⟨hint (zrpProj₁ hm) (zrpProj₁_surjective hm)
      (fun f s ↦ (zrpCoupledGenerator_mulVec_comp hm G r c hr0 f s).1),
    hint (zrpProj₂ hm) (zrpProj₂_surjective hm)
      (fun f s ↦ (zrpCoupledGenerator_mulVec_comp hm G r c hr0 f s).2)⟩

/-- Indicator of disagreement between the two tagged walks (`1` if `I ≠ J`, `0` if `I = J`). -/
def zrpOffDiagInd {n m : ℕ} (s : ZRPConfig n (m - 1) × Fin n × Fin n) : ℝ :=
  if s.2.1 = s.2.2 then 0 else 1

@[simp, grind =]
lemma zrpOffDiagInd_apply {n m : ℕ} (s : ZRPConfig n (m - 1) × Fin n × Fin n) :
    zrpOffDiagInd s = if s.2.1 = s.2.2 then 0 else 1 := by
  rfl

/-- Pushforward of the coupled semigroup `e^{t Q}` from state `s = (z, i, j)` under `(zrpProj₁,
zrpProj₂)` yields a coupling of `P_t(z + δ_i, ·)` and `P_t(z + δ_j, ·)` supported on pairs at
distance at most `1`, with expected distance equal to `(e^{t Q} *ᵥ zrpOffDiagInd) s`. -/
theorem zrpCoupled_coupling_of_state {n m : ℕ} (hm : 1 ≤ m)
    {G : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℕ → ℝ} {c : Fin n → ℝ}
    (hQ : (zrpCoupledGenerator (m := m) G r c).IsMarkovGenerator) (hr0 : ∀ i, r i 0 = 0)
    {t : ℝ} (ht : 0 ≤ t) (s : ZRPConfig n (m - 1) × Fin n × Fin n) :
    ∃ Γ : Matrix (ZRPConfig n m) (ZRPConfig n m) ℝ,
      IsCouplingMatrix Γ (NormedSpace.exp (t • zrpGenerator G r) (zrpProj₁ hm s))
        (NormedSpace.exp (t • zrpGenerator G r) (zrpProj₂ hm s)) ∧
      (∀ x' y' : ZRPConfig n m, 1 < dist x' y' → Γ x' y' = 0) ∧
      ∑ x' : ZRPConfig n m, ∑ y' : ZRPConfig n m, Γ x' y' * dist x' y' =
        (NormedSpace.exp (t • zrpCoupledGenerator (m := m) G r c) *ᵥ zrpOffDiagInd) s := by
  let S := ZRPConfig n (m - 1) × Fin n × Fin n
  let Q := zrpCoupledGenerator (m := m) G r c
  have hPt := (Matrix.isStochasticMatrix_exp_smul hQ ht).nonneg
  obtain ⟨hint₁, hint₂⟩ := zrpCoupledGenerator_exp_intertwine hm G r c hr0 t
  let Γ : Matrix (ZRPConfig n m) (ZRPConfig n m) ℝ := Matrix.of fun x' y' ↦
    ∑ s' : S, if zrpProj₁ hm s' = x' ∧ zrpProj₂ hm s' = y' then
      NormedSpace.exp (t • Q) s s' else 0
  refine ⟨Γ, ⟨fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> [exact hPt s _; exact le_rfl],
    fun x' ↦ ?_, fun y' ↦ ?_⟩, fun _ _ hgt ↦ Finset.sum_eq_zero fun s' _ ↦ ?_, ?_⟩
  · simp only [Γ, Matrix.of_apply]; rw [Finset.sum_comm]
    have hcol : ∑ s' : S, ∑ y' : ZRPConfig n m, (if zrpProj₁ hm s' = x' ∧ zrpProj₂ hm s' = y' then
        NormedSpace.exp (t • Q) s s' else 0) =
        ∑ s' : S, if zrpProj₁ hm s' = x' then NormedSpace.exp (t • Q) s s' else 0 :=
      Finset.sum_congr rfl fun s' _ ↦ by
        rw [Finset.sum_eq_single (zrpProj₂ hm s')
          (fun _ _ hy' ↦ by simp only [hy'.symm, and_false, ↓reduceIte]) (by simp)]
        by_cases h1 : zrpProj₁ hm s' = x' <;> simp only [h1, ↓reduceIte, and_true]
    have hmul₁ := congrArg (fun M ↦ M s x') hint₁
    rw [detKernel_mul_apply, Matrix.mul_apply] at hmul₁
    rw [hcol]; simpa [detKernel_apply] using hmul₁
  · simp only [Γ, Matrix.of_apply]; rw [Finset.sum_comm]
    have hrow : ∑ s' : S, ∑ x' : ZRPConfig n m, (if zrpProj₁ hm s' = x' ∧ zrpProj₂ hm s' = y' then
        NormedSpace.exp (t • Q) s s' else 0) =
        ∑ s' : S, if zrpProj₂ hm s' = y' then NormedSpace.exp (t • Q) s s' else 0 :=
      Finset.sum_congr rfl fun s' _ ↦ by
        rw [Finset.sum_eq_single (zrpProj₁ hm s')
          (fun _ _ hx' ↦ by simp only [hx'.symm, false_and, ↓reduceIte]) (by simp)]
        by_cases h2 : zrpProj₂ hm s' = y' <;> simp only [h2, ↓reduceIte, and_true, and_false]
    have hmul₂ := congrArg (fun M ↦ M s y') hint₂
    rw [detKernel_mul_apply, Matrix.mul_apply] at hmul₂
    rw [hrow]; simpa [detKernel_apply] using hmul₂
  · split_ifs with hp
    · exfalso; have hle : dist (zrpInsert hm s'.1 s'.2.1) (zrpInsert hm s'.1 s'.2.2) ≤ 1 := by
        rw [dist_zrpInsert_eq]; split_ifs <;> norm_num
      have hp1 : zrpInsert hm s'.1 s'.2.1 = _ := hp.1
      have hp2 : zrpInsert hm s'.1 s'.2.2 = _ := hp.2
      linarith [hp1 ▸ hp2 ▸ hle]
    · rfl
  · simp only [Γ, Matrix.of_apply, Finset.sum_mul]
    have hinner (x' : ZRPConfig n m) : (∑ y' : ZRPConfig n m, ∑ s' : S,
        (if zrpProj₁ hm s' = x' ∧ zrpProj₂ hm s' = y' then
          NormedSpace.exp (t • Q) s s' else 0) * dist x' y') =
        ∑ s' : S, if zrpProj₁ hm s' = x' then
          NormedSpace.exp (t • Q) s s' * dist (zrpProj₁ hm s') (zrpProj₂ hm s') else 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_eq_single (zrpProj₂ hm s')
        (fun _ _ hy' ↦ by simp only [hy'.symm, and_false, ↓reduceIte, zero_mul]) (by simp)]
      by_cases h1 : zrpProj₁ hm s' = x'
      · simp only [h1, ↓reduceIte, and_true]
      · simp only [h1, ↓reduceIte, false_and, zero_mul]
    simp_rw [hinner]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    rw [Finset.sum_eq_single (zrpProj₁ hm s')
      (fun _ _ hx' ↦ by simp only [hx'.symm, ↓reduceIte]) (by simp)]
    simp only [↓reduceIte]
    change NormedSpace.exp (t • Q) s s' *
        dist (zrpInsert hm s'.1 s'.2.1) (zrpInsert hm s'.1 s'.2.2) =
      NormedSpace.exp (t • Q) s s' * zrpOffDiagInd s'
    rw [dist_zrpInsert_eq]; rfl

/-- Semigroup Grönwall comparison for finite Markov generators: if `(Q *ᵥ g) s ≤ -δ * g s` for
every state `s`, then `(e^{t Q} *ᵥ g) s ≤ e^{-δ t} * g s` for all `t ≥ 0`. -/
theorem exp_smul_mulVec_le_exp_neg_mul {S : Type*} [Fintype S] [DecidableEq S]
    {Q : Matrix S S ℝ} (hQ : Q.IsMarkovGenerator) {g : S → ℝ} {δ : ℝ}
    (hg : ∀ s : S, (Q *ᵥ g) s ≤ -δ * g s) {t : ℝ} (ht : 0 ≤ t) (s : S) :
    (NormedSpace.exp (t • Q) *ᵥ g) s ≤ Real.exp (-δ * t) * g s := by
  let u : ℝ → ℝ := fun τ ↦ (NormedSpace.exp (τ • Q) *ᵥ g) s
  let h : ℝ → ℝ := fun τ ↦ Real.exp (δ * τ) * u τ
  have hu_deriv (τ : ℝ) : HasDerivAt u ((NormedSpace.exp (τ • Q) *ᵥ (Q *ᵥ g)) s) τ := by
    have hmat := Matrix.hasDerivAt_exp_smul Q τ
    have hent (s' : S) : HasDerivAt (fun x ↦ NormedSpace.exp (x • Q) s s')
        ((NormedSpace.exp (τ • Q) * Q) s s') τ :=
      HasFDerivAtFilter.of_isLittleOTVS (((hmat.isLittleOTVS.proj s).proj s'))
    refine (HasDerivAt.fun_sum fun s' _ ↦ (hent s').mul_const (g s')).congr_deriv ?_
    change ((NormedSpace.exp (τ • Q) * Q) *ᵥ g) s = (NormedSpace.exp (τ • Q) *ᵥ (Q *ᵥ g)) s
    rw [Matrix.mulVec_mulVec]
  have hh_deriv (τ : ℝ) : HasDerivAt h
      (Real.exp (δ * τ) * (NormedSpace.exp (τ • Q) *ᵥ (δ • g + Q *ᵥ g)) s) τ := by
    have hexp : HasDerivAt (fun x ↦ Real.exp (δ * x)) (Real.exp (δ * τ) * δ) τ := by
      simpa using ((hasDerivAt_id τ).const_mul δ).exp
    refine (hexp.mul (hu_deriv τ)).congr_deriv ?_
    simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hh_anti : AntitoneOn h (Set.Ici 0) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici (0 : ℝ))
      (fun τ _ ↦ (hh_deriv τ).continuousAt.continuousWithinAt)
      (fun τ _ ↦ (hh_deriv τ).hasDerivWithinAt) (fun τ hτ ↦ ?_)
    rw [interior_Ici] at hτ
    have hPτ := (Matrix.isStochasticMatrix_exp_smul hQ hτ.le).nonneg
    refine mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le ?_
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_nonpos fun s' _ ↦ mul_nonpos_of_nonneg_of_nonpos (hPτ s s') ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linarith [hg s']
  have hle : h t ≤ h 0 := hh_anti Set.self_mem_Ici ht ht
  simp only [h, u, mul_zero, Real.exp_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec,
    one_mul] at hle
  have hexp_pos : 0 < Real.exp (δ * t) := Real.exp_pos _
  calc u t = (Real.exp (δ * t))⁻¹ * h t := by
          simp only [h]; rw [← mul_assoc, inv_mul_cancel₀ hexp_pos.ne', one_mul]
    _ ≤ (Real.exp (δ * t))⁻¹ * g s := mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hexp_pos.le)
    _ = Real.exp (-δ * t) * g s := by rw [← Real.exp_neg]; ring_nf

/-- Non-negative sectional curvature of $P_t = e^{t L}$ for any stochastic routing matrix `G` and
monotone site rates `r` with `r_i(0) = 0`. -/
theorem zrp_exp_smul_hasNonnegSectionalCurvature {n m : ℕ} (hm : 1 ≤ m)
    {G : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℕ → ℝ} (hG : IsStochasticMatrix G)
    (hr0 : ∀ i, r i 0 = 0) (hr_nonneg : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 ≤ r i k)
    (hr_mono : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i (k - 1) ≤ r i k) {t : ℝ} (ht : 0 ≤ t) :
    HasNonnegSectionalCurvature (NormedSpace.exp (t • zrpGenerator (m := m) G r)) := by
  have hPt : IsStochasticMatrix (NormedSpace.exp (t • zrpGenerator (m := m) G r)) :=
    Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_zrpGenerator hG.nonneg hr_nonneg) ht
  have hQ : (zrpCoupledGenerator (m := m) G r 0).IsMarkovGenerator := by
    refine isMarkovGenerator_zrpCoupledGenerator hm hG.nonneg hr_nonneg hr_mono (fun _ ↦ le_rfl)
      fun z i v ↦ ?_
    have hz : z.toFun i ≤ m - 1 :=
      (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq z.sum_eq
    have hrm := hr_mono i (z.toFun i + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    rw [Nat.add_sub_cancel] at hrm; exact mul_nonneg (sub_nonneg.mpr hrm) (hG.nonneg i v)
  refine hasNonnegSectionalCurvature_of_isGeneratingSet hPt
    (isGeneratingSet_zrpConfig_dist_eq_one n m) fun x y hxy ↦ ?_
  obtain ⟨_, z, i, j, hij, rfl, rfl⟩ := exists_zrpInsert_of_dist_eq_one hxy
  obtain ⟨Γ, hΓ, hsupp, _⟩ := zrpCoupled_coupling_of_state hm hQ hr0 ht (z, i, j)
  refine ⟨Γ, hΓ, fun x' y' hgt ↦ hsupp x' y' ?_⟩
  rw [dist_zrpInsert_eq, ite_eq_right hij] at hgt; exact hgt

/-- Attractiveness and non-negative sectional curvature of the Zero-Range Process: under the
monotone rate condition $\forall i, \forall k \in \{1, \dots, m\}, r_i(k - 1) \le r_i(k)$, both
$P_t = e^{t L}$ and its $L^2(\pi)$-adjoint $P_t^\star = e^{t L^\star}$ have non-negative sectional
curvature at every $t \ge 0$. -/
theorem zrp_hasNonnegSectionalCurvature {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m)
    {G : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℕ → ℝ} (hG : IsStochasticMatrix G)
    (hIrr : G.IsIrreducible) (hr0 : ∀ i, r i 0 = 0) (hr_pos : ∀ i k, 1 ≤ k → 0 < r i k)
    (hr_mono : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i (k - 1) ≤ r i k) {t : ℝ} (ht : 0 ≤ t) :
    HasNonnegSectionalCurvature (NormedSpace.exp (t • zrpGenerator (m := m) G r)) ∧
    HasNonnegSectionalCurvature
      (adjointMatrix (NormedSpace.exp (t • zrpGenerator (m := m) G r))
        (zrpStationaryMeasure G r)) := by
  have hr_nn : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 ≤ r i k :=
    fun i k hk ↦ (hr_pos i k (Finset.mem_Icc.mp hk).1).le
  have hr_pos' : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 < r i k :=
    fun i k hk ↦ hr_pos i k (Finset.mem_Icc.mp hk).1
  refine ⟨zrp_exp_smul_hasNonnegSectionalCurvature hm hG hr0 hr_nn hr_mono ht, ?_⟩
  rw [adjointMatrix_exp_smul (zrpGenerator (m := m) G r)
    (fun x ↦ (zrpStationaryMeasure_pos hn hIrr hr_pos' x).ne') t,
    adjointMatrix_zrpGenerator_stationaryMeasure hn hG hIrr hr_pos']
  exact zrp_exp_smul_hasNonnegSectionalCurvature hm
    (isStochasticMatrix_adjointMatrix hG (Matrix.isStationaryMeasure_stationaryDist hG)
      (Matrix.stationaryDist_pos hIrr)) hr0 hr_nn hr_mono ht

/-- Quantitative Ollivier–Ricci curvature lower bound for the Zero-Range Process: for $2 \le n$,
$1 \le m$, and any valid coalescing jump-rate profile $c$,
$1 - \kappa(P_t) \le \max_{z, i, j} \mathbb{P}_{z,i,j}(I_t \ne J_t)$. -/
theorem one_sub_ollivierCurvature_zrp_le {n m : ℕ} (hn : 2 ≤ n) (hm : 1 ≤ m)
    {G : Matrix (Fin n) (Fin n) ℝ} {r : Fin n → ℕ → ℝ} {c : Fin n → ℝ}
    (hG : IsStochasticMatrix G) (hr0 : ∀ i, r i 0 = 0)
    (hr_nonneg : ∀ i, ∀ k ∈ Finset.Icc 1 m, 0 ≤ r i k)
    (hr_mono : ∀ i, ∀ k ∈ Finset.Icc 1 m, r i (k - 1) ≤ r i k) (hc_nn : ∀ v, 0 ≤ c v)
    (hc_le : ∀ (z : ZRPConfig n (m - 1)) (i v : Fin n),
      c v ≤ (r i (z.toFun i + 1) - r i (z.toFun i)) * G i v) {t : ℝ} (ht : 0 ≤ t) :
    1 - ollivierCurvature (NormedSpace.exp (t • zrpGenerator (m := m) G r)) ≤
      Finset.univ.sup'
        (⟨(⟨fun k ↦ if k = ⟨0, by omega⟩ then m - 1 else 0, by simp⟩,
            ⟨0, by omega⟩, ⟨0, by omega⟩), Finset.mem_univ _⟩)
        (fun s ↦
          (NormedSpace.exp (t • zrpCoupledGenerator (m := m) G r c) *ᵥ zrpOffDiagInd) s) := by
  let s0 : ZRPConfig n (m - 1) × Fin n × Fin n :=
    (⟨fun k ↦ if k = ⟨0, by omega⟩ then m - 1 else 0, by simp⟩, ⟨0, by omega⟩, ⟨0, by omega⟩)
  let M : ℝ := Finset.univ.sup' ⟨s0, Finset.mem_univ _⟩
    (fun s ↦ (NormedSpace.exp (t • zrpCoupledGenerator (m := m) G r c) *ᵥ zrpOffDiagInd) s)
  have hPt : IsStochasticMatrix (NormedSpace.exp (t • zrpGenerator (m := m) G r)) :=
    Matrix.isStochasticMatrix_exp_smul (isMarkovGenerator_zrpGenerator hG.nonneg hr_nonneg) ht
  have hQ : (zrpCoupledGenerator (m := m) G r c).IsMarkovGenerator :=
    isMarkovGenerator_zrpCoupledGenerator hm hG.nonneg hr_nonneg hr_mono hc_nn hc_le
  have hpair : ∃ x y : ZRPConfig n m, x ≠ y := by
    refine ⟨zrpInsert hm s0.1 ⟨0, by omega⟩, zrpInsert hm s0.1 ⟨1, by omega⟩, fun h ↦ ?_⟩
    have hd := dist_zrpInsert_eq hm s0.1 ⟨0, by omega⟩ ⟨1, by omega⟩
    rw [h, dist_self] at hd; simp [Fin.ext_iff] at hd
  have hGC : HasGeometricContraction (NormedSpace.exp (t • zrpGenerator (m := m) G r)) (1 - M) := by
    refine hasGeometricContraction_of_isGeneratingSet hPt
      (isGeneratingSet_zrpConfig_dist_eq_one n m) fun x y hxy ↦ ?_
    obtain ⟨_, z, i, j, hij, rfl, rfl⟩ := exists_zrpInsert_of_dist_eq_one hxy
    obtain ⟨Γ, hΓ, _, hW⟩ := zrpCoupled_coupling_of_state hm hQ hr0 ht (z, i, j)
    have hW_le :
        wassersteinDist (NormedSpace.exp (t • zrpGenerator (m := m) G r) (zrpInsert hm z i))
          (NormedSpace.exp (t • zrpGenerator (m := m) G r) (zrpInsert hm z j)) ≤ M := by
      refine (wassersteinDist_le_of_isCouplingMatrix (isProbDist_row hPt _) (isProbDist_row hPt _)
        hΓ).trans ?_
      rw [hW]; exact Finset.le_sup' (fun s ↦
        (NormedSpace.exp (t • zrpCoupledGenerator (m := m) G r c) *ᵥ zrpOffDiagInd) s)
        (Finset.mem_univ (z, i, j))
    have hd : dist (zrpInsert hm z i) (zrpInsert hm z j) = 1 := by
      rw [dist_zrpInsert_eq, ite_eq_right hij]
    rw [sub_sub_cancel, hd, mul_one]; exact hW_le
  linarith [(hasGeometricContraction_iff_le_ollivierCurvature hpair hPt (1 - M)).mp hGC]

end ZRPAttractiveness

end Papers.arxiv_2401_17148

