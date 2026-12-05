module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weiran Lyu, Raghavendra Sridharamurthy,
   Jeff M. Phillips, Bei Wang, "Fast Comparative Analysis of Merge Trees Using Locality
   Sensitive Hashing", arXiv:2409.08519, https://arxiv.org/abs/2409.08519, DOI:
   https://doi.org/10.1109/TVCG.2024.3456383. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Probability.LocalitySensitiveHash
public import CslibFrontier.Probability.LocalitySensitiveHash.MinHash
public import Mathlib.Analysis.Normed.Lp.PiLp
public import Mathlib.Data.Multiset.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Locality Sensitive Hashing Foundations, LSHability, and Banding Tradeoffs

This module formalizes the locality sensitive hashing (LSH) foundations in Section 3.2
(`main.tex:229-287`) and the banding parameter monotonicity properties in Section 4.3
(`main.tex:447-450`) of Lyu, Sridharamurthy, Phillips, and Wang (`arXiv:2409.08519`), building
directly on `CslibFrontier.Probability.LocalitySensitiveHash` and
`CslibFrontier.Probability.LocalitySensitiveHash.MinHash`.

## Main definitions

* `Papers.arxiv_2409_08519.lshDistance`: the distance `1 - s(x, y)` induced by an LSH family.
* `Papers.arxiv_2409_08519.lshL1Embed`: the canonical isometric embedding of `lshDistance` into
  `PiLp 1`.
* `Papers.arxiv_2409_08519.jaccardDistance`: the Jaccard distance `1 - J(A, B)` on finite sets.
* `Papers.arxiv_2409_08519.bagToFinset` and `Papers.arxiv_2409_08519.multisetJaccard`:
  canonical multiplicity-indexed set encoding and weighted/multiset Jaccard similarity bridging
  multiset subpath signatures (Section 4.1) to standard MinHash.

## Main results

* `Papers.arxiv_2409_08519.lshDistance_triangle` and
  `Papers.arxiv_2409_08519.exists_l1_isometry_of_lsh`: the two necessary LSHability conditions
  (`main.tex:268-272`, Charikar 2002 / Chierichetti et al. 2019): `1 - s` satisfies the
  pseudometric axioms and embeds isometrically into `ℓ₁`.
* `Papers.arxiv_2409_08519.jaccard_bagToFinset`: exact equality between set Jaccard similarity
  on `bagToFinset` and multiset Jaccard similarity.
* `Papers.arxiv_2409_08519.sCurve_antitone_rows`,
  `Papers.arxiv_2409_08519.sCurve_monotone_bands`, and
  `Papers.arxiv_2409_08519.sCurve_fixed_budget_antitone`: exact monotonicity of the LSH banding
  S-curve `1 - (1 - p ^ r) ^ b` in row count `r`, band count `b`, and fixed budget `k = r * b`.
-/

public section

namespace Papers.arxiv_2409_08519

open Cslib.Probability
open scoped ENNReal

section LSHability

variable {ι X Y : Type*}

/-- The dissimilarity `1 - s(x, x')` associated with a keyed hash family `(seed, hash)`,
corresponding to `d = 1 - s` in Sections 3.2 and 4 (`main.tex:270, 334`). -/
noncomputable def lshDistance (seed : PMF ι) (hash : ι → X → Y) (x x' : X) : ℝ :=
  1 - collisionProb seed hash x x'

/-- Explicit formula `lshDistance seed hash x x' = 1 - collisionProb seed hash x x'`. -/
theorem lshDistance_eq_one_sub (seed : PMF ι) (hash : ι → X → Y) (x x' : X) :
    lshDistance seed hash x x' = 1 - collisionProb seed hash x x' := by
  rfl

/-- `lshDistance` is nonnegative. -/
theorem lshDistance_nonneg (seed : PMF ι) (hash : ι → X → Y) (x x' : X) :
    0 ≤ lshDistance seed hash x x' := by
  rw [lshDistance]
  linarith [collisionProb_le_one seed hash x x']

/-- `lshDistance` is bounded above by `1`. -/
theorem lshDistance_le_one (seed : PMF ι) (hash : ι → X → Y) (x x' : X) :
    lshDistance seed hash x x' ≤ 1 := by
  rw [lshDistance]
  linarith [collisionProb_nonneg seed hash x x']

/-- Every object has LSH distance `0` to itself. -/
@[simp]
theorem lshDistance_self (seed : PMF ι) (hash : ι → X → Y) (x : X) :
    lshDistance seed hash x x = 0 := by
  simp [lshDistance]

/-- `lshDistance` is symmetric. -/
theorem lshDistance_comm (seed : PMF ι) (hash : ι → X → Y) (x x' : X) :
    lshDistance seed hash x x' = lshDistance seed hash x' x := by
  simp only [lshDistance, collisionProb_comm]

/-- **LSHability Condition 1** (`main.tex:270`, Charikar 2002 / Chierichetti et al. 2019):
for any LSH family, `1 - s` satisfies the triangle inequality. -/
theorem lshDistance_triangle (seed : PMF ι) (hash : ι → X → Y) (x y z : X) :
    lshDistance seed hash x z ≤ lshDistance seed hash x y + lshDistance seed hash y z :=
  collisionProb_triangle seed hash x y z

/-- `lshDistance` vanishes if and only if the collision probability is `1`. -/
theorem lshDistance_eq_zero_iff (seed : PMF ι) (hash : ι → X → Y) (x x' : X) :
    lshDistance seed hash x x' = 0 ↔ collisionProb seed hash x x' = 1 := by
  rw [lshDistance, sub_eq_zero, eq_comm]

/-- The canonical feature map sending an object `x` into `ℓ₁(ι × Y)` with mass
`(seed i).toReal / 2` on the indicator of `(i, hash i x)`. -/
noncomputable def lshL1Embed [DecidableEq Y] (seed : PMF ι) (hash : ι → X → Y) (x : X) :
    PiLp 1 (fun _ : ι × Y => ℝ) :=
  WithLp.toLp 1 fun p : ι × Y => if hash p.1 x = p.2 then (seed p.1).toReal / 2 else 0

/-- For a finite seed space, `collisionProb` equals the sum of seed probabilities over seeds
where the two inputs collide. -/
private theorem collisionProb_eq_sum [Fintype ι] [DecidableEq Y] (seed : PMF ι)
    (hash : ι → X → Y) (x x' : X) :
    collisionProb seed hash x x' =
      ∑ i : ι, if hash i x = hash i x' then (seed i).toReal else 0 := by
  rw [collisionProb, PMF.toOuterMeasure_apply_fintype, ENNReal.toReal_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : hash i x = hash i x' <;> simp [Set.indicator, h]
  · intro i _
    by_cases h : hash i x = hash i x' <;> simp [Set.indicator, h, PMF.apply_ne_top]

/-- For a finite seed space, the sum of all seed probabilities is `1`. -/
private theorem sum_pmf_toReal [Fintype ι] (seed : PMF ι) :
    ∑ i : ι, (seed i).toReal = 1 := by
  have h1 : ∑ i : ι, seed i = 1 := by
    have ht := seed.tsum_coe
    rwa [tsum_fintype] at ht
  rw [← ENNReal.toReal_sum (fun i _ => PMF.apply_ne_top seed i), h1, ENNReal.toReal_one]

/-- For a finite seed space, `lshDistance` equals the sum of seed probabilities over non-colliding
seeds. -/
private theorem lshDistance_eq_sum [Fintype ι] [DecidableEq Y] (seed : PMF ι)
    (hash : ι → X → Y) (x x' : X) :
    lshDistance seed hash x x' =
      ∑ i : ι, if hash i x = hash i x' then 0 else (seed i).toReal := by
  rw [lshDistance, collisionProb_eq_sum, ← sum_pmf_toReal seed, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> ring

/-- **LSHability Condition 2 (explicit formula)** (`main.tex:271`, Charikar 2002 / Chierichetti et
al. 2019): `lshL1Embed` is an exact isometric embedding of `(X, 1 - s)` into `PiLp 1`. -/
theorem dist_lshL1Embed [Fintype ι] [Fintype Y] [DecidableEq Y]
    (seed : PMF ι) (hash : ι → X → Y) (x x' : X) :
    dist (lshL1Embed seed hash x) (lshL1Embed seed hash x') = lshDistance seed hash x x' := by
  rw [PiLp.dist_eq_of_L1, lshDistance_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hnonneg : 0 ≤ (seed i).toReal := ENNReal.toReal_nonneg
  by_cases h : hash i x = hash i x'
  · simp only [h, ↓reduceIte]
    refine Finset.sum_eq_zero fun y _ => ?_
    simp [lshL1Embed, h]
  · simp only [h, ↓reduceIte]
    have hsum :
        ∑ y : Y, dist (lshL1Embed seed hash x (i, y)) (lshL1Embed seed hash x' (i, y)) =
          ∑ y : Y, ((if y = hash i x then (seed i).toReal / 2 else 0) +
            (if y = hash i x' then (seed i).toReal / 2 else 0)) := by
      refine Finset.sum_congr rfl fun y _ => ?_
      simp only [lshL1Embed, PiLp.toLp_apply, Real.dist_eq]
      by_cases hyx : hash i x = y
      · subst hyx
        have hne : hash i x' ≠ hash i x := Ne.symm h
        simp only [h, hne, ↓reduceIte, sub_zero, add_zero]
        exact abs_of_nonneg (by linarith)
      · by_cases hyx' : hash i x' = y
        · subst hyx'
          have hne : hash i x' ≠ hash i x := Ne.symm h
          simp only [h, hne, ↓reduceIte, zero_sub, zero_add, abs_neg]
          exact abs_of_nonneg (by linarith)
        · have h1 : y ≠ hash i x := Ne.symm hyx
          have h2 : y ≠ hash i x' := Ne.symm hyx'
          simp only [hyx, hyx', h1, h2, ↓reduceIte, sub_self, abs_zero, add_zero]
    rw [hsum, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    ring

/-- **LSHability Condition 2** (`main.tex:271`): for any finite keyed hash family, `1 - s` embeds
isometrically into `ℓ₁`. -/
theorem exists_l1_isometry_of_lsh [Fintype ι] [Fintype Y] (seed : PMF ι) (hash : ι → X → Y) :
    ∃ Φ : X → PiLp 1 (fun _ : ι × Y => ℝ),
      ∀ x x', dist (Φ x) (Φ x') = lshDistance seed hash x x' := by
  classical
  exact ⟨lshL1Embed seed hash, dist_lshL1Embed seed hash⟩

end LSHability

section MinHashRecalls

variable {α : Type*}

/-- The Jaccard distance `1 - J(A, B)` on finite sets (`main.tex:261, 275`). -/
def jaccardDistance [DecidableEq α] (A B : Finset α) : ℝ :=
  1 - (jaccard A B : ℝ)

/-- Explicit formula `jaccardDistance A B = 1 - jaccard A B`. -/
theorem jaccardDistance_eq_one_sub [DecidableEq α] (A B : Finset α) :
    jaccardDistance A B = 1 - (jaccard A B : ℝ) := by
  rfl

/-- Jaccard distance is nonnegative. -/
theorem jaccardDistance_nonneg [DecidableEq α] (A B : Finset α) :
    0 ≤ jaccardDistance A B := by
  rw [jaccardDistance]
  have h : (jaccard A B : ℝ) ≤ 1 := by exact_mod_cast jaccard_le_one A B
  linarith

/-- Jaccard distance of a set to itself is `0`. -/
@[simp]
theorem jaccardDistance_self [DecidableEq α] (A : Finset α) :
    jaccardDistance A A = 0 := by
  simp [jaccardDistance]

/-- Jaccard distance is symmetric. -/
theorem jaccardDistance_comm [DecidableEq α] (A B : Finset α) :
    jaccardDistance A B = jaccardDistance B A := by
  simp only [jaccardDistance, jaccard_comm]

/-- Jaccard distance satisfies the triangle inequality. -/
theorem jaccardDistance_triangle [DecidableEq α] (A B C : Finset α) :
    jaccardDistance A C ≤ jaccardDistance A B + jaccardDistance B C := by
  have h : (1 - jaccard A C : ℚ) ≤ (1 - jaccard A B) + (1 - jaccard B C) :=
    jaccard_triangle A B C
  have hR : ((1 - jaccard A C : ℚ) : ℝ) ≤ (((1 - jaccard A B) + (1 - jaccard B C) : ℚ) : ℝ) := by
    exact_mod_cast h
  simp only [jaccardDistance]
  push_cast at hR
  exact hR

/-- Jaccard distance vanishes if and only if the two finite sets are equal. -/
theorem jaccardDistance_eq_zero_iff [DecidableEq α] {A B : Finset α} :
    jaccardDistance A B = 0 ↔ A = B := by
  rw [jaccardDistance, sub_eq_zero, eq_comm, ← Rat.cast_one, Rat.cast_inj, jaccard_eq_one_iff]

/-- **Broder's MinHash identity** (`main.tex:257-261`, Broder et al. 1998): direct recall of
`Cslib.Probability.collisionProb_minHash`. -/
theorem minHash_collisionProb_eq_jaccard [LinearOrder α] [Fintype α] (A B : Finset α) :
    collisionProb (PMF.uniformOfFintype (Equiv.Perm α)) minHash A B = jaccard A B :=
  collisionProb_minHash A B

/-- **MinHash LSH sensitivity** (`main.tex:257-265`): direct recall of
`Cslib.Probability.isLocalitySensitive_minHash`. -/
theorem minHash_isLocalitySensitive [LinearOrder α] [Fintype α] (d₁ d₂ : ℝ) :
    IsLocalitySensitive (collisionProb (PMF.uniformOfFintype (Equiv.Perm α)) minHash)
      (fun A B => jaccardDistance A B ≤ d₁) (fun A B => d₂ ≤ jaccardDistance A B)
      (1 - d₁) (1 - d₂) :=
  isLocalitySensitive_minHash d₁ d₂

/-- **Banded MinHash collision probability** (`main.tex:277-287`): direct recall of
`Cslib.Probability.orCollisionProb_andHash_minHash`. -/
theorem minHash_banded_collisionProb [LinearOrder α] [Fintype α] (r b : ℕ) (A B : Finset α) :
    orCollisionProb (PMF.iid (PMF.uniformOfFintype (Equiv.Perm α)) r) (andHash minHash r) b A B =
      sCurve r b (jaccard A B) :=
  orCollisionProb_andHash_minHash r b A B

end MinHashRecalls

section MultisetJaccard

variable {α : Type*} [DecidableEq α]

/-- Canonical encoding of a multiset `M` as a finite set of multiplicity-tagged pairs `(a, i)`
with `i < M.count a`, bridging multiset signatures (Section 4.1, `main.tex:359`) to standard
set-based MinHash. -/
def bagToFinset (M : Multiset α) : Finset (α × ℕ) :=
  M.toFinset.biUnion fun a => (Finset.range (M.count a)).image fun i => (a, i)

/-- Membership in `bagToFinset M` is exact multiplicity indexing `p.2 < M.count p.1`. -/
theorem mem_bagToFinset {M : Multiset α} {p : α × ℕ} :
    p ∈ bagToFinset M ↔ p.2 < M.count p.1 := by
  rcases p with ⟨a, i⟩
  simp only [bagToFinset, Finset.mem_biUnion, Multiset.mem_toFinset, Finset.mem_image,
    Finset.mem_range, Prod.mk.injEq]
  constructor
  · rintro ⟨b, _, j, hj, rfl, rfl⟩
    exact hj
  · intro hi
    exact ⟨a, Multiset.count_pos.mp (Nat.zero_le i |>.trans_lt hi), i, hi, rfl, rfl⟩

/-- `bagToFinset M` has the exact same cardinality as the multiset `M`. -/
theorem card_bagToFinset (M : Multiset α) : (bagToFinset M).card = M.card := by
  rw [bagToFinset, Finset.card_biUnion]
  · calc
      ∑ a ∈ M.toFinset, ((Finset.range (M.count a)).image fun i => (a, i)).card
          = ∑ a ∈ M.toFinset, M.count a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2),
              Finset.card_range]
      _ = M.card := by
            simp
  · intro a _ b _ hab
    exact Finset.disjoint_left.mpr fun p hpa hpb => by
      simp only [Finset.mem_image, Finset.mem_range] at hpa hpb
      rcases hpa with ⟨_, _, rfl⟩
      rcases hpb with ⟨_, _, hEq⟩
      exact hab (Prod.mk.inj hEq).1.symm

/-- `bagToFinset` preserves multiset intersection (`min` of counts). -/
theorem bagToFinset_inter (M₁ M₂ : Multiset α) :
    bagToFinset (M₁ ∩ M₂) = bagToFinset M₁ ∩ bagToFinset M₂ := by
  ext p
  simp only [mem_bagToFinset, Finset.mem_inter, Multiset.count_inter, lt_min_iff]

/-- `bagToFinset` preserves multiset union (`max` of counts). -/
theorem bagToFinset_union (M₁ M₂ : Multiset α) :
    bagToFinset (M₁ ∪ M₂) = bagToFinset M₁ ∪ bagToFinset M₂ := by
  ext p
  simp only [mem_bagToFinset, Finset.mem_union, Multiset.count_union, lt_max_iff]

/-- `bagToFinset` is injective on multisets. -/
theorem bagToFinset_injective : Function.Injective (bagToFinset (α := α)) := by
  intro M₁ M₂ h
  ext a
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (a, M₁.count a) ∈ bagToFinset M₂ := mem_bagToFinset.mpr hlt
    rw [← h, mem_bagToFinset] at hmem
    exact lt_irrefl _ hmem
  · have hmem : (a, M₂.count a) ∈ bagToFinset M₁ := mem_bagToFinset.mpr hgt
    rw [h, mem_bagToFinset] at hmem
    exact lt_irrefl _ hmem

/-- Multiset (weighted/bag) Jaccard similarity `|M₁ ∩ M₂| / |M₁ ∪ M₂|`, with value `1` when both
multisets are empty. -/
def multisetJaccard (M₁ M₂ : Multiset α) : ℚ :=
  if M₁ ∪ M₂ = 0 then 1 else ((M₁ ∩ M₂).card : ℚ) / (M₁ ∪ M₂).card

/-- Set Jaccard similarity on `bagToFinset` equals multiset Jaccard similarity identically. -/
theorem jaccard_bagToFinset (M₁ M₂ : Multiset α) :
    jaccard (bagToFinset M₁) (bagToFinset M₂) = multisetJaccard M₁ M₂ := by
  rw [jaccard, multisetJaccard, ← bagToFinset_union, ← bagToFinset_inter,
    card_bagToFinset, card_bagToFinset]
  have hempty : bagToFinset (M₁ ∪ M₂) = ∅ ↔ M₁ ∪ M₂ = 0 := by
    rw [← Finset.card_eq_zero, card_bagToFinset, Multiset.card_eq_zero]
  by_cases h : M₁ ∪ M₂ = 0
  · have h1 : bagToFinset (M₁ ∪ M₂) = ∅ := hempty.mpr h
    simp only [h1, ↓reduceIte]
    simp only [h, ↓reduceIte]
  · have h1 : bagToFinset (M₁ ∪ M₂) ≠ ∅ := mt hempty.mp h
    simp only [h1, ↓reduceIte]
    simp only [h, ↓reduceIte]

/-- Multiset Jaccard similarity is symmetric. -/
theorem multisetJaccard_comm (M₁ M₂ : Multiset α) :
    multisetJaccard M₁ M₂ = multisetJaccard M₂ M₁ := by
  rw [← jaccard_bagToFinset, ← jaccard_bagToFinset, jaccard_comm]

/-- Multiset Jaccard similarity of a multiset with itself is `1`. -/
@[simp]
theorem multisetJaccard_self (M : Multiset α) : multisetJaccard M M = 1 := by
  rw [← jaccard_bagToFinset, jaccard_self]

/-- Multiset Jaccard similarity lies in `[0, 1]`. -/
theorem multisetJaccard_nonneg (M₁ M₂ : Multiset α) : 0 ≤ multisetJaccard M₁ M₂ := by
  rw [← jaccard_bagToFinset]
  exact jaccard_nonneg _ _

/-- Multiset Jaccard similarity is at most `1`. -/
theorem multisetJaccard_le_one (M₁ M₂ : Multiset α) : multisetJaccard M₁ M₂ ≤ 1 := by
  rw [← jaccard_bagToFinset]
  exact jaccard_le_one _ _

/-- Two multisets have Jaccard similarity `1` if and only if they are equal. -/
theorem multisetJaccard_eq_one_iff {M₁ M₂ : Multiset α} :
    multisetJaccard M₁ M₂ = 1 ↔ M₁ = M₂ := by
  rw [← jaccard_bagToFinset, jaccard_eq_one_iff]
  exact bagToFinset_injective.eq_iff

/-- Multiset Jaccard distance `1 - multisetJaccard` satisfies the triangle inequality. -/
theorem multisetJaccard_triangle (M₁ M₂ M₃ : Multiset α) :
    1 - multisetJaccard M₁ M₃ ≤ (1 - multisetJaccard M₁ M₂) + (1 - multisetJaccard M₂ M₃) := by
  simp only [← jaccard_bagToFinset]
  exact jaccard_triangle _ _ _

/-- MinHash applied to a finite universe containing `bagToFinset` via an embedding `ι` collides
with probability equal to the multiset Jaccard similarity. -/
theorem collisionProb_minHash_bag {U : Type*} [LinearOrder U] [Fintype U]
    (e : α × ℕ ↪ U) (M₁ M₂ : Multiset α) :
    collisionProb (PMF.uniformOfFintype (Equiv.Perm U)) minHash
      ((bagToFinset M₁).map e) ((bagToFinset M₂).map e) = multisetJaccard M₁ M₂ := by
  rw [collisionProb_minHash, jaccard_map, jaccard_bagToFinset]

end MultisetJaccard

section BandingTradeoffs

/-- **Monotonicity in row count `r`** (`main.tex:447`): for any base collision probability
`p ∈ [0, 1]`, increasing rows per band `r` makes matching stricter (decreases collision
probability). -/
theorem sCurve_antitone_rows {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {r₁ r₂ : ℕ} (hr : r₁ ≤ r₂)
    (b : ℕ) : sCurve r₂ b p ≤ sCurve r₁ b p := by
  have hpow : p ^ r₂ ≤ p ^ r₁ := pow_le_pow_of_le_one hp0 hp1 hr
  exact one_sub_one_sub_pow_le_one_sub_one_sub_pow hpow (pow_le_one₀ hp0 hp1) b

/-- **Monotonicity in band count `b`** (`main.tex:447`): for any base collision probability
`p ∈ [0, 1]`, increasing the number of bands `b` makes matching more forgiving (increases collision
probability). -/
theorem sCurve_monotone_bands {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r : ℕ) {b₁ b₂ : ℕ}
    (hb : b₁ ≤ b₂) : sCurve r b₁ p ≤ sCurve r b₂ p := by
  rw [sCurve, sCurve]
  have hbase0 : 0 ≤ 1 - p ^ r := sub_nonneg.mpr (pow_le_one₀ hp0 hp1)
  have hbase1 : 1 - p ^ r ≤ 1 := sub_le_self 1 (pow_nonneg hp0 r)
  linarith [pow_le_pow_of_le_one hbase0 hbase1 hb]

/-- Elementary inequality `(1 - x) ^ m ≤ 1 - x ^ m` for `x ∈ [0, 1]` and `m ≥ 1`. -/
private theorem one_sub_pow_le_one_sub_pow_self {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) {m : ℕ}
    (hm : 1 ≤ m) : (1 - x) ^ m ≤ 1 - x ^ m := by
  have h1 : x ^ m ≤ x := by
    calc
      x ^ m ≤ x ^ 1 := pow_le_pow_of_le_one hx0 hx1 hm
      _ = x := pow_one x
  have h2 : (1 - x) ^ m ≤ 1 - x := by
    calc
      (1 - x) ^ m ≤ (1 - x) ^ 1 := pow_le_pow_of_le_one (by linarith) (by linarith) hm
      _ = 1 - x := pow_one (1 - x)
  linarith

/-- **Fixed-budget `k = r * b` specificity tradeoff** (`main.tex:447`): holding total hashes
`k = r * m * b` fixed (`m ≥ 1`), moving a factor `m` from bands `b` into rows `r` always decreases
(or preserves) the collision probability for every `p ∈ [0, 1]`. -/
theorem sCurve_fixed_budget_antitone {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (r b : ℕ) {m : ℕ}
    (hm : 1 ≤ m) : sCurve (r * m) b p ≤ sCurve r (m * b) p := by
  rw [sCurve, sCurve, pow_mul, pow_mul]
  have hpr0 : 0 ≤ p ^ r := pow_nonneg hp0 r
  have hpr1 : p ^ r ≤ 1 := pow_le_one₀ hp0 hp1
  have hbase : (1 - p ^ r) ^ m ≤ 1 - (p ^ r) ^ m :=
    one_sub_pow_le_one_sub_pow_self hpr0 hpr1 hm
  have hpow : ((1 - p ^ r) ^ m) ^ b ≤ (1 - (p ^ r) ^ m) ^ b :=
    pow_le_pow_left₀ (pow_nonneg (by linarith) m) hbase b
  linarith

/-- **S-curve amplification gap** (`main.tex:277-287`): direct recall of
`Cslib.Probability.exists_sCurve_gap`. -/
theorem sCurve_amplification_gap {p₁ p₂ δ δ' : ℝ} (hp₂ : 0 ≤ p₂) (hp₁₂ : p₂ < p₁) (hp₁ : p₁ ≤ 1)
    (hδ : 0 < δ) (hδ' : 0 < δ') :
    ∃ r : ℕ, ∃ b : ℕ, b = ⌈Real.log δ⁻¹ / p₁ ^ r⌉₊ ∧
      (∀ p, p₁ ≤ p → p ≤ 1 → 1 - δ ≤ sCurve r b p) ∧
      (∀ p, 0 ≤ p → p ≤ p₂ → sCurve r b p ≤ δ') :=
  exists_sCurve_gap hp₂ hp₁₂ hp₁ hδ hδ'

end BandingTradeoffs

section Witnesses

/-- Concrete non-degenerate witness verifying `multisetJaccard` strictly separates multisets with
identical underlying support `{0, 1}` (`{0, 0, 1}` vs `{0, 1, 1}` has multiset Jaccard `1/2`,
while set Jaccard on `{0, 1}` is `1`), and verifying the strict fixed-budget banding tradeoff at
`p = 1/2` (`sCurve 2 1 (1/2) = 1/4 < 3/4 = sCurve 1 2 (1/2)`). -/
theorem lsh_nonvacuity_witness :
    let M₁ : Multiset (Fin 3) := {0, 0, 1}
    let M₂ : Multiset (Fin 3) := {0, 1, 1}
    M₁.toFinset = M₂.toFinset ∧
      multisetJaccard M₁ M₂ = 1 / 2 ∧
      sCurve 2 1 (1 / 2 : ℝ) = 1 / 4 ∧
      sCurve 1 2 (1 / 2 : ℝ) = 3 / 4 ∧
      sCurve 2 1 (1 / 2 : ℝ) < sCurve 1 2 (1 / 2 : ℝ) := by
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · have hcap : ({0, 0, 1} : Multiset (Fin 3)) ∩ {0, 1, 1} = {0, 1} := by decide
    have hcup : ({0, 0, 1} : Multiset (Fin 3)) ∪ {0, 1, 1} = {0, 0, 1, 1} := by decide
    have hne : ({0, 0, 1, 1} : Multiset (Fin 3)) ≠ 0 := by decide
    rw [multisetJaccard, hcap, hcup]
    simp only [hne, ↓reduceIte]
    norm_num
  · unfold sCurve; norm_num
  · unfold sCurve; norm_num
  · unfold sCurve; norm_num

end Witnesses

end Papers.arxiv_2409_08519
