module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zoltán Kovács, "A note on Erd\H{o}s's
   mysterious remark", arXiv:2412.05190 (v1), https://arxiv.org/abs/2412.05190v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05190.Defs
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Normalized Five-Point and Six-Point Isosceles Configurations

Formalization of the geometric realization families in Subsection 3.1 of Zoltán Kovács, *A note on
Erdős's mysterious remark* (`arXiv:2412.05190v1`, lines 146--178, Figures `fig:dice5` and
`fig:6sets`):

* **The five normalized $\dice{5}$ configurations** (`diceFiveConfigs`): five $5$-point sets
  containing `(-1, 0)` and `(1, 0)`, each similar (`Set.AreSimilar`) to `diceFiveSet` and forming
  an isosceles point set.
* **The six normalized regular-pentagon-with-center configurations** (`pentagonCenterConfigs`): six
  $6$-point sets containing `(-1, 0)` and `(1, 0)`, each similar (`Set.AreSimilar`) to
  `regularPentagonWithCenterSet` and forming an isosceles point set.

## Main declarations

* `Papers.arxiv_2412_05190.diceFiveConfigs`, `diceFiveConfigs_zero`, `diceFiveConfigs_finite`,
  `diceFiveConfigs_ncard`, `areSimilar_diceFiveConfigs`, `isIsoscelesSet_diceFiveSet`,
  `isIsoscelesSet_diceFiveConfigs`
* `Papers.arxiv_2412_05190.pentagonCenterConfigs`, `pentagonCenterConfigs_finite`,
  `areSimilar_pentagonCenterConfigs`, `pentagonCenterConfigs_ncard`,
  `regularPentagonWithCenterSet_ncard`,
  `isIsoscelesSet_regularPentagonWithCenterSet`, `isIsoscelesSet_pentagonCenterConfigs`

## Source correspondence

* `Erdos91.tex`, Subsection 3.1 (lines 146--178, Figures
  `fig:dice5` and `fig:6sets`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_05190

open Set

/-! ### Coordinate Helpers, Set Permutations, and Explicit Planar Similarities -/

private lemma pt_ext {p q : EuclideanSpace ℝ (Fin 2)} (h0 : p 0 = q 0) (h1 : p 1 = q 1) :
    p = q := by rw [eq_pt_self p, eq_pt_self q, pt_inj]; exact ⟨h0, h1⟩
private lemma eq_pt_of {p : EuclideanSpace ℝ (Fin 2)} {x y : ℝ} (h0 : p 0 = x) (h1 : p 1 = y) :
    p = pt x y := pt_ext h0 h1
private lemma set5_swap12 {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {b, a, c, d, e} := by rw [Set.insert_comm]
private lemma set5_perm_one {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {a, e, c, d, b} := by ext x; simp; tauto
private lemma set5_perm_three {α : Type*} (a b c d e : α) :
    ({a, b, c, d, e} : Set α) = {c, b, a, d, e} := by ext x; simp; tauto

private noncomputable def orientSimMap (a b tx ty : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  pt (a * p 0 - b * p 1 + tx) (b * p 0 + a * p 1 + ty)

private lemma orientSimMap_pt (a b tx ty x y : ℝ) :
    orientSimMap a b tx ty (pt x y) = pt (a * x - b * y + tx) (b * x + a * y + ty) := rfl

private noncomputable def orientSimInv (a b tx ty : ℝ) (q : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  let d2 := a ^ 2 + b ^ 2; let dx := q 0 - tx; let dy := q 1 - ty
  pt ((a * dx + b * dy) / d2) ((-b * dx + a * dy) / d2)

private lemma orientSimMap_inv {a b tx ty : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0)
    (p : EuclideanSpace ℝ (Fin 2)) :
    orientSimInv a b tx ty (orientSimMap a b tx ty p) = p := by
  apply pt_ext <;> (simp only [orientSimInv, orientSimMap, pt_zero, pt_one]; field_simp [hab]; ring)

private lemma dist_orientSimMap_sq (a b tx ty : ℝ) (p q : EuclideanSpace ℝ (Fin 2)) :
    dist (orientSimMap a b tx ty p) (orientSimMap a b tx ty q) ^ 2 =
      (a ^ 2 + b ^ 2) * dist p q ^ 2 := by
  rw [dist_sq_eq_coord p q]; simp only [orientSimMap, dist_pt_sq]; ring

private lemma areSimilar_image_orientSimMap {a b tx ty : ℝ} (hab : a ^ 2 + b ^ 2 ≠ 0)
    (S : Set (EuclideanSpace ℝ (Fin 2))) : S.AreSimilar (orientSimMap a b tx ty '' S) := by
  let f := orientSimMap a b tx ty
  have hinj : Function.Injective f := fun p q h ↦ by
    have h' := congrArg (orientSimInv a b tx ty) h
    rwa [orientSimMap_inv hab, orientSimMap_inv hab] at h'
  have hpos : 0 < a ^ 2 + b ^ 2 := lt_of_le_of_ne (by positivity) hab.symm
  let r : NNReal := ⟨(Real.sqrt (a ^ 2 + b ^ 2))⁻¹, inv_nonneg.mpr (Real.sqrt_nonneg _)⟩
  have hr : r ≠ 0 := Subtype.coe_ne_coe.mp (inv_ne_zero (Real.sqrt_pos.mpr hpos).ne')
  refine ⟨Equiv.Set.image f S hinj, r, hr, fun x y ↦ ?_⟩
  change edist (x : EuclideanSpace ℝ (Fin 2)) y = (r : ENNReal) * edist (f x) (f y)
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg r)]
  congr 1
  have hsq := dist_orientSimMap_sq a b tx ty (x : EuclideanSpace ℝ (Fin 2)) y
  have hr2 : (r : ℝ) ^ 2 * (a ^ 2 + b ^ 2) = 1 := by
    change ((Real.sqrt (a ^ 2 + b ^ 2))⁻¹) ^ 2 * (a ^ 2 + b ^ 2) = 1
    rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hab]
  nlinarith [sq_nonneg (dist (x : EuclideanSpace ℝ (Fin 2)) y - (r : ℝ) * dist (f x) (f y)),
    show (0 : ℝ) ≤ dist (x : EuclideanSpace ℝ (Fin 2)) y from dist_nonneg,
    show (0 : ℝ) ≤ (r : ℝ) * dist (f x) (f y) by positivity]

private noncomputable def reflectX (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (p 0) (-p 1)
private noncomputable def reflectY (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  pt (-p 0) (p 1)
private lemma reflectX_pt (x y : ℝ) : reflectX (pt x y) = pt x (-y) := rfl
private lemma reflectY_pt (x y : ℝ) : reflectY (pt x y) = pt (-x) y := rfl

private lemma isometry_reflectX : Isometry reflectX := Isometry.of_dist_eq fun p q ↦ by
  have hsq : dist (reflectX p) (reflectX q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coord p q]; simp only [reflectX, dist_pt_sq]; ring
  nlinarith [dist_nonneg (x := reflectX p) (y := reflectX q), dist_nonneg (x := p) (y := q)]

private lemma isometry_reflectY : Isometry reflectY := Isometry.of_dist_eq fun p q ↦ by
  have hsq : dist (reflectY p) (reflectY q) ^ 2 = dist p q ^ 2 := by
    rw [dist_sq_eq_coord p q]; simp only [reflectY, dist_pt_sq]; ring
  nlinarith [dist_nonneg (x := reflectY p) (y := reflectY q), dist_nonneg (x := p) (y := q)]

private lemma areSimilar_image_reflectX (S : Set (EuclideanSpace ℝ (Fin 2))) :
    S.AreSimilar (reflectX '' S) :=
  (Set.AreCongruent.of_isometry isometry_reflectX isometry_reflectX.injective).similar
private lemma areSimilar_image_reflectY (S : Set (EuclideanSpace ℝ (Fin 2))) :
    S.AreSimilar (reflectY '' S) :=
  (Set.AreCongruent.of_isometry isometry_reflectY isometry_reflectY.injective).similar

private lemma ncard_five_of_distinct {α : Type*} {a b c d e : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d)
    (hbe : b ≠ e) (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) :
    ({a, b, c, d, e} : Set α).ncard = 5 := by
  rw [ncard_insert_of_notMem (by simp [hab, hac, had, hae]),
    ncard_insert_of_notMem (by simp [hbc, hbd, hbe]), ncard_insert_of_notMem (by simp [hcd, hce]),
    ncard_insert_of_notMem (by simp [hde]), ncard_singleton]

private lemma ncard_six_of_distinct {α : Type*} {a b c d e f : α}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hae : a ≠ e) (haf : a ≠ f) (hbc : b ≠ c)
    (hbd : b ≠ d) (hbe : b ≠ e) (hbf : b ≠ f) (hcd : c ≠ d) (hce : c ≠ e) (hcf : c ≠ f)
    (hde : d ≠ e) (hdf : d ≠ f) (hef : e ≠ f) :
    ({a, b, c, d, e, f} : Set α).ncard = 6 := by
  rw [ncard_insert_of_notMem (by simp [hab, hac, had, hae, haf]),
    ncard_insert_of_notMem (by simp [hbc, hbd, hbe, hbf]),
    ncard_insert_of_notMem (by simp [hcd, hce, hcf]), ncard_insert_of_notMem (by simp [hde, hdf]),
    ncard_insert_of_notMem (by simp [hef]), ncard_singleton]

/-! ### The Five Normalized `\dice{5}` Configurations -/

/-- The five normalized $\dice{5}$ configurations containing `(-1, 0)` and `(1, 0)`
(Subsection 3.1, Figure `fig:dice5`). -/
noncomputable def diceFiveConfigs : Fin 5 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {pt (-1) 0, pt 1 0, pt 0 0, pt 0 1, pt 0 (-1)}
  | 1 => {pt (-1) 0, pt 1 0, pt 0 1, pt (-1) 2, pt 1 2}
  | 2 => {pt (-1) 0, pt 1 0, pt 0 (-1), pt (-1) (-2), pt 1 (-2)}
  | 3 => {pt (-1) 0, pt 1 0, pt (-3) 0, pt (-1) 2, pt (-1) (-2)}
  | 4 => {pt (-1) 0, pt 1 0, pt 3 0, pt 1 2, pt 1 (-2)}

/-- Explicit piecewise expansion of `diceFiveConfigs`. -/
theorem diceFiveConfigs_def :
    diceFiveConfigs = fun i : Fin 5 ↦ match i with
      | 0 => {pt (-1) 0, pt 1 0, pt 0 0, pt 0 1, pt 0 (-1)}
      | 1 => {pt (-1) 0, pt 1 0, pt 0 1, pt (-1) 2, pt 1 2}
      | 2 => {pt (-1) 0, pt 1 0, pt 0 (-1), pt (-1) (-2), pt 1 (-2)}
      | 3 => {pt (-1) 0, pt 1 0, pt (-3) 0, pt (-1) 2, pt (-1) (-2)}
      | 4 => {pt (-1) 0, pt 1 0, pt 3 0, pt 1 2, pt 1 (-2)} := by
  ext i x; fin_cases i <;> rfl

/-- Explicit set forms of `diceFiveConfigs` for each index `0..4`. -/
theorem diceFiveConfigs_zero_eq :
    diceFiveConfigs 0 = {pt (-1) 0, pt 1 0, pt 0 0, pt 0 1, pt 0 (-1)} := by rfl

@[simp] theorem diceFiveConfigs_one_eq :
    diceFiveConfigs 1 = {pt (-1) 0, pt 1 0, pt 0 1, pt (-1) 2, pt 1 2} := by rfl

@[simp] theorem diceFiveConfigs_two_eq :
    diceFiveConfigs 2 = {pt (-1) 0, pt 1 0, pt 0 (-1), pt (-1) (-2), pt 1 (-2)} := by rfl

@[simp] theorem diceFiveConfigs_three_eq :
    diceFiveConfigs 3 = {pt (-1) 0, pt 1 0, pt (-3) 0, pt (-1) 2, pt (-1) (-2)} := by rfl

@[simp] theorem diceFiveConfigs_four_eq :
    diceFiveConfigs 4 = {pt (-1) 0, pt 1 0, pt 3 0, pt 1 2, pt 1 (-2)} := by rfl

/-- The `0`-th normalized $\dice{5}$ configuration coincides with `diceFiveSet`. -/
@[simp]
theorem diceFiveConfigs_zero : diceFiveConfigs 0 = diceFiveSet := by
  rw [diceFiveConfigs_zero_eq, diceFiveSet_def]

/-- Finiteness of each normalized $\dice{5}$ configuration. -/
theorem diceFiveConfigs_finite (i : Fin 5) : (diceFiveConfigs i).Finite := by
  fin_cases i <;> simp [diceFiveConfigs]

/-- Each normalized $\dice{5}$ configuration has cardinality `5`. -/
theorem diceFiveConfigs_ncard (i : Fin 5) : (diceFiveConfigs i).ncard = 5 := by
  fin_cases i
  · exact diceFiveSet_ncard
  all_goals refine ncard_five_of_distinct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    first | (simp; done) | (simp; norm_num)

private lemma diceFiveConfigs_one_eq_image :
    diceFiveConfigs 1 = orientSimMap 1 1 0 1 '' diceFiveSet := by
  simp only [diceFiveConfigs, diceFiveSet_def, Set.image_insert_eq, Set.image_singleton,
    orientSimMap_pt]; norm_num; exact set5_perm_one _ _ _ _ _

private lemma diceFiveConfigs_two_eq_image :
    diceFiveConfigs 2 = reflectX '' diceFiveConfigs 1 := by
  simp only [diceFiveConfigs, Set.image_insert_eq, Set.image_singleton, reflectX_pt]; norm_num

private lemma diceFiveConfigs_three_eq_image :
    diceFiveConfigs 3 = orientSimMap 2 0 (-1) 0 '' diceFiveSet := by
  simp only [diceFiveConfigs, diceFiveSet_def, Set.image_insert_eq, Set.image_singleton,
    orientSimMap_pt]; norm_num; exact set5_perm_three _ _ _ _ _

private lemma diceFiveConfigs_four_eq_image :
    diceFiveConfigs 4 = reflectY '' diceFiveConfigs 3 := by
  simp only [diceFiveConfigs, Set.image_insert_eq, Set.image_singleton, reflectY_pt]; norm_num
  exact set5_swap12 _ _ _ _ _

/-- Each of the five normalized $\dice{5}$ configurations is similar (`Set.AreSimilar`) to
`diceFiveSet`. -/
theorem areSimilar_diceFiveConfigs (i : Fin 5) :
    (diceFiveConfigs i).AreSimilar diceFiveSet := by
  have h1 : (orientSimMap 1 1 0 1 '' diceFiveSet).AreSimilar diceFiveSet :=
    (areSimilar_image_orientSimMap (by norm_num) _).symm
  have h3 : (orientSimMap 2 0 (-1) 0 '' diceFiveSet).AreSimilar diceFiveSet :=
    (areSimilar_image_orientSimMap (by norm_num) _).symm
  fin_cases i <;> dsimp only
  exacts [Set.AreSimilar.refl _, diceFiveConfigs_one_eq_image ▸ h1,
    diceFiveConfigs_two_eq_image ▸ diceFiveConfigs_one_eq_image ▸
      (areSimilar_image_reflectX _).symm.trans h1,
    diceFiveConfigs_three_eq_image ▸ h3,
    diceFiveConfigs_four_eq_image ▸ diceFiveConfigs_three_eq_image ▸
      (areSimilar_image_reflectY _).symm.trans h3]

/-- The canonical $\dice{5}$ configuration `diceFiveSet` is an isosceles point set. -/
theorem isIsoscelesSet_diceFiveSet : IsIsoscelesSet diceFiveSet := by
  intro u hu v hv w hw huv huw hvw
  simp only [diceFiveSet_def, mem_insert_iff, mem_singleton_iff] at hu hv hw
  rw [Set.isIsoscelesTriple_iff_sq]
  rcases hu with rfl | rfl | rfl | rfl | rfl <;>
    rcases hv with rfl | rfl | rfl | rfl | rfl <;>
    rcases hw with rfl | rfl | rfl | rfl | rfl <;>
    first | exact absurd rfl huv | exact absurd rfl huw | exact absurd rfl hvw |
      (simp only [dist_pt_sq]; norm_num)

/-- Every normalized $\dice{5}$ configuration `diceFiveConfigs i` is an isosceles point set. -/
theorem isIsoscelesSet_diceFiveConfigs (i : Fin 5) : IsIsoscelesSet (diceFiveConfigs i) :=
  isIsoscelesSet_diceFiveSet.of_areSimilar (areSimilar_diceFiveConfigs i).symm

/-! ### Radical Identities and the Six Pentagon-with-Center Configurations -/

private lemma eq_of_sq_eq_of_nonneg {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) :
    a = b := by nlinarith

private lemma sq_s5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
private lemma pos_s5 : 0 < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
private lemma lt_s5_3 : Real.sqrt 5 < 3 := by nlinarith [sq_s5, pos_s5]
private lemma sq_rp : Real.sqrt ((5 + Real.sqrt 5) / 2) ^ 2 = (5 + Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by positivity)
private lemma sq_rm : Real.sqrt ((5 - Real.sqrt 5) / 2) ^ 2 = (5 - Real.sqrt 5) / 2 :=
  Real.sq_sqrt (by nlinarith [lt_s5_3, pos_s5])
private lemma pos_rp : 0 < Real.sqrt ((5 + Real.sqrt 5) / 2) := Real.sqrt_pos.mpr (by positivity)
private lemma pos_rm : 0 < Real.sqrt ((5 - Real.sqrt 5) / 2) :=
  Real.sqrt_pos.mpr (by nlinarith [lt_s5_3, pos_s5])

private lemma rp_mul_rm :
    Real.sqrt ((5 + Real.sqrt 5) / 2) * Real.sqrt ((5 - Real.sqrt 5) / 2) = Real.sqrt 5 := by
  apply eq_of_sq_eq_of_nonneg (by positivity) (by positivity)
  rw [mul_pow, sq_rp, sq_rm]; nlinarith [sq_s5]

private lemma s5_mul_rm : Real.sqrt 5 * Real.sqrt ((5 - Real.sqrt 5) / 2) =
    (5 - Real.sqrt 5) / 2 * Real.sqrt ((5 + Real.sqrt 5) / 2) := by
  conv_lhs => arg 1; rw [← rp_mul_rm]
  rw [mul_assoc, ← sq, sq_rm]; ring

private lemma s5_mul_rp : Real.sqrt 5 * Real.sqrt ((5 + Real.sqrt 5) / 2) =
    (5 + Real.sqrt 5) / 2 * Real.sqrt ((5 - Real.sqrt 5) / 2) := by
  conv_lhs => arg 1; rw [← rp_mul_rm]
  rw [mul_comm (Real.sqrt ((5 + Real.sqrt 5) / 2)), mul_assoc, ← sq, sq_rp]; ring

private lemma qp5_eq : Real.sqrt ((5 + 2 * Real.sqrt 5) / 5) =
    (5 + Real.sqrt 5) / 10 * Real.sqrt ((5 + Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity) (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_pow, sq_rp]; nlinarith [sq_s5]

private lemma qp_eq : Real.sqrt (5 + 2 * Real.sqrt 5) =
    (Real.sqrt 5 + 1) / 2 * Real.sqrt ((5 + Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity) (by positivity)
  rw [Real.sq_sqrt (by positivity), mul_pow, sq_rp]; nlinarith [sq_s5]

private lemma b0_eq : Real.sqrt ((5 - Real.sqrt 5) / 10) =
    Real.sqrt 5 / 5 * Real.sqrt ((5 - Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity) (by positivity)
  rw [Real.sq_sqrt (by nlinarith [lt_s5_3]), mul_pow, div_pow, sq_rm, sq_s5]; ring

private lemma r2_eq : Real.sqrt (2 * (5 - Real.sqrt 5) / 5) =
    2 * Real.sqrt 5 / 5 * Real.sqrt ((5 - Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity) (by positivity)
  rw [Real.sq_sqrt (by nlinarith [lt_s5_3]), mul_pow, div_pow, mul_pow, sq_rm, sq_s5]; ring

private lemma qm5_eq : Real.sqrt ((5 - 2 * Real.sqrt 5) / 5) =
    (5 - Real.sqrt 5) / 10 * Real.sqrt ((5 - Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity) (mul_nonneg (by linarith [lt_s5_3]) (by positivity))
  rw [Real.sq_sqrt (by nlinarith [sq_s5]), mul_pow, sq_rm]; nlinarith [sq_s5]

private lemma qm_eq : Real.sqrt (5 - 2 * Real.sqrt 5) =
    (Real.sqrt 5 - 1) / 2 * Real.sqrt ((5 - Real.sqrt 5) / 2) := by
  apply eq_of_sq_eq_of_nonneg (by positivity)
    (mul_nonneg (by nlinarith [sq_s5, pos_s5]) (by positivity))
  rw [Real.sq_sqrt (by nlinarith [sq_s5]), mul_pow, sq_rm]; nlinarith [sq_s5]

private lemma cos_two_pi_div_five : Real.cos (2 * Real.pi / 5) = (Real.sqrt 5 - 1) / 4 := by
  rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul, Real.cos_pi_div_five]
  nlinarith [sq_s5]

private lemma sin_two_pi_div_five :
    Real.sin (2 * Real.pi / 5) = Real.sqrt ((5 + Real.sqrt 5) / 2) / 2 := by
  apply eq_of_sq_eq_of_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])) (by positivity)
  have h1 := Real.sin_sq_add_cos_sq (2 * Real.pi / 5)
  rw [cos_two_pi_div_five] at h1; nlinarith [sq_s5, sq_rp]

private lemma sin_pi_div_five :
    Real.sin (Real.pi / 5) = Real.sqrt ((5 - Real.sqrt 5) / 2) / 2 := by
  apply eq_of_sq_eq_of_nonneg
    (Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith [Real.pi_pos])) (by positivity)
  have h1 := Real.sin_sq_add_cos_sq (Real.pi / 5)
  rw [Real.cos_pi_div_five] at h1; nlinarith [sq_s5, sq_rm]

private lemma regularPentagonVertex_coord (k : Fin 5) :
    regularPentagonVertex k =
      match k with
      | 0 => pt 1 0
      | 1 => pt ((Real.sqrt 5 - 1) / 4) (Real.sqrt ((5 + Real.sqrt 5) / 2) / 2)
      | 2 => pt ((-Real.sqrt 5 - 1) / 4) (Real.sqrt ((5 - Real.sqrt 5) / 2) / 2)
      | 3 => pt ((-Real.sqrt 5 - 1) / 4) (-Real.sqrt ((5 - Real.sqrt 5) / 2) / 2)
      | 4 => pt ((Real.sqrt 5 - 1) / 4) (-Real.sqrt ((5 + Real.sqrt 5) / 2) / 2) := by
  fin_cases k <;> dsimp only <;> rw [regularPentagonVertex_def]
  · simp
  · rw [show 2 * Real.pi * ((⟨1, by decide⟩ : Fin 5) : ℝ) / 5 = 2 * Real.pi / 5 by norm_num,
      cos_two_pi_div_five, sin_two_pi_div_five]
  · rw [show 2 * Real.pi * ((⟨2, by decide⟩ : Fin 5) : ℝ) / 5 = Real.pi - Real.pi / 5 by
      norm_num; ring, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_pi_div_five, sin_pi_div_five,
      pt_inj]; constructor <;> ring
  · rw [show 2 * Real.pi * ((⟨3, by decide⟩ : Fin 5) : ℝ) / 5 = Real.pi - (-Real.pi / 5) by
      norm_num; ring, Real.cos_pi_sub, Real.sin_pi_sub, show -Real.pi / 5 = -(Real.pi / 5) by ring,
      Real.cos_neg, Real.sin_neg, Real.cos_pi_div_five, sin_pi_div_five, pt_inj]
    constructor <;> ring
  · rw [show 2 * Real.pi * ((⟨4, by decide⟩ : Fin 5) : ℝ) / 5 = 2 * Real.pi - 2 * Real.pi / 5 by
      norm_num; ring, Real.cos_two_pi_sub, Real.sin_two_pi_sub, cos_two_pi_div_five,
      sin_two_pi_div_five, pt_inj]; constructor <;> ring

private lemma regularPentagonWithCenterSet_coord_eq :
    regularPentagonWithCenterSet =
      {pt 0 0, pt 1 0,
        pt ((Real.sqrt 5 - 1) / 4) (Real.sqrt ((5 + Real.sqrt 5) / 2) / 2),
        pt ((Real.sqrt 5 - 1) / 4) (-Real.sqrt ((5 + Real.sqrt 5) / 2) / 2),
        pt ((-Real.sqrt 5 - 1) / 4) (Real.sqrt ((5 - Real.sqrt 5) / 2) / 2),
        pt ((-Real.sqrt 5 - 1) / 4) (-Real.sqrt ((5 - Real.sqrt 5) / 2) / 2)} := by
  ext p
  simp only [regularPentagonWithCenterSet_def, regularPentagonSet_def, mem_insert_iff, mem_range,
    mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨k, rfl⟩)
    exacts [Or.inl rfl, by rw [regularPentagonVertex_coord k]; fin_cases k <;> dsimp only <;> tauto]
  · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
    exacts [Or.inl rfl, Or.inr ⟨0, regularPentagonVertex_coord 0⟩,
      Or.inr ⟨1, regularPentagonVertex_coord 1⟩, Or.inr ⟨4, regularPentagonVertex_coord 4⟩,
      Or.inr ⟨2, regularPentagonVertex_coord 2⟩, Or.inr ⟨3, regularPentagonVertex_coord 3⟩]

/-- The six normalized regular-pentagon-with-center configurations containing `(-1, 0)` and
`(1, 0)` (Subsection 3.1, Figure `fig:6sets`). -/
noncomputable def pentagonCenterConfigs : Fin 6 → Set (EuclideanSpace ℝ (Fin 2))
  | 0 => {pt (-1) 0, pt 1 0, pt 0 (Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)),
      pt 0 (Real.sqrt (5 + 2 * Real.sqrt 5)),
      pt ((Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt (-(Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2))}
  | 1 => {pt (-1) 0, pt 1 0, pt 0 (-Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)),
      pt 0 (-Real.sqrt (5 + 2 * Real.sqrt 5)),
      pt ((Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt (-(Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2))}
  | 2 => {pt (-1) 0, pt 1 0, pt 0 (-Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)),
      pt 0 (Real.sqrt (5 - 2 * Real.sqrt 5)),
      pt ((Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)),
      pt (-(Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2))}
  | 3 => {pt (-1) 0, pt 1 0, pt 0 (Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)),
      pt 0 (-Real.sqrt (5 - 2 * Real.sqrt 5)),
      pt ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)),
      pt (-(Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2))}
  | 4 => {pt (-1) 0, pt 1 0, pt ((Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt ((Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt ((-Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)),
      pt ((-Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2))}
  | 5 => {pt (-1) 0, pt 1 0, pt ((-Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt ((-Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt ((Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)),
      pt ((Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2))}

@[simp] theorem pentagonCenterConfigs_zero_eq :
    pentagonCenterConfigs 0 = {pt (-1) 0, pt 1 0,
      pt 0 (Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)),
      pt 0 (Real.sqrt (5 + 2 * Real.sqrt 5)),
      pt ((Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt (-(Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2))} := by rfl

@[simp] theorem pentagonCenterConfigs_one_eq :
    pentagonCenterConfigs 1 = {pt (-1) 0, pt 1 0,
      pt 0 (-Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)),
      pt 0 (-Real.sqrt (5 + 2 * Real.sqrt 5)),
      pt ((Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt (-(Real.sqrt 5 + 1) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2))} := by rfl

@[simp] theorem pentagonCenterConfigs_two_eq :
    pentagonCenterConfigs 2 = {pt (-1) 0, pt 1 0,
      pt 0 (-Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)),
      pt 0 (Real.sqrt (5 - 2 * Real.sqrt 5)),
      pt ((Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2)),
      pt (-(Real.sqrt 5 - 1) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2))} := by rfl

@[simp] theorem pentagonCenterConfigs_three_eq :
    pentagonCenterConfigs 3 = {pt (-1) 0, pt 1 0,
      pt 0 (Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)),
      pt 0 (-Real.sqrt (5 - 2 * Real.sqrt 5)),
      pt ((Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)),
      pt (-(Real.sqrt 5 - 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2))} := by rfl

@[simp] theorem pentagonCenterConfigs_four_eq :
    pentagonCenterConfigs 4 = {pt (-1) 0, pt 1 0,
      pt ((Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt ((Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt ((-Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)),
      pt ((-Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2))} := by rfl

@[simp] theorem pentagonCenterConfigs_five_eq :
    pentagonCenterConfigs 5 = {pt (-1) 0, pt 1 0,
      pt ((-Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt ((-Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2)),
      pt ((Real.sqrt 5 + 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2)),
      pt ((Real.sqrt 5 + 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2))} := by rfl

/-- Finiteness of each normalized regular-pentagon-with-center configuration. -/
theorem pentagonCenterConfigs_finite (j : Fin 6) : (pentagonCenterConfigs j).Finite := by
  fin_cases j <;> dsimp only <;> simp

private lemma set6_eq_of {α : Type*} {a₁ a₂ a₃ a₄ a₅ a₆ b₁ b₂ b₃ b₄ b₅ b₆ : α}
    (h1 : a₁ = b₁) (h2 : a₂ = b₂) (h3 : a₃ = b₃) (h4 : a₄ = b₄) (h5 : a₅ = b₅) (h6 : a₆ = b₆) :
    ({a₁, a₂, a₃, a₄, a₅, a₆} : Set α) = {b₁, b₂, b₃, b₄, b₅, b₆} := by rw [h1, h2, h3, h4, h5, h6]

private lemma set6_perm_zero {α : Type*} (a₀ a₁ b₀ b₁ c₀ c₁ : α) :
    ({a₀, a₁, b₀, b₁, c₀, c₁} : Set α) = {b₀, c₀, b₁, a₁, c₁, a₀} := by ext; simp; tauto
private lemma set6_perm_two {α : Type*} (a₀ a₁ b₀ b₁ c₀ c₁ : α) :
    ({a₀, a₁, b₀, b₁, c₀, c₁} : Set α) = {b₀, b₁, a₀, a₁, c₁, c₀} := by ext; simp; tauto

private lemma pentagonCenterConfigs_four_eq_image :
    pentagonCenterConfigs 4 = orientSimMap 2 0 (-1) 0 '' regularPentagonWithCenterSet := by
  rw [regularPentagonWithCenterSet_coord_eq]
  simp only [pentagonCenterConfigs, Set.image_insert_eq, Set.image_singleton, orientSimMap_pt]
  refine set6_eq_of ?_ ?_ ?_ ?_ ?_ ?_ <;> (rw [pt_inj]; constructor <;> ring)

private lemma pentagonCenterConfigs_five_eq_image :
    pentagonCenterConfigs 5 = reflectY '' pentagonCenterConfigs 4 := by
  simp only [pentagonCenterConfigs, Set.image_insert_eq, Set.image_singleton, reflectY_pt, neg_neg]
  rw [Set.insert_comm (pt (-1) 0)]
  refine set6_eq_of rfl rfl ?_ ?_ ?_ ?_ <;> (rw [pt_inj]; constructor <;> ring)

private lemma pentagonCenterConfigs_zero_eq_image :
    pentagonCenterConfigs 0 =
      orientSimMap ((Real.sqrt 5 + 1) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 10))
        0 (Real.sqrt ((5 + 2 * Real.sqrt 5) / 5)) '' regularPentagonWithCenterSet := by
  rw [regularPentagonWithCenterSet_coord_eq]
  simp only [pentagonCenterConfigs, Set.image_insert_eq, Set.image_singleton, orientSimMap_pt]
  have h4 := rp_mul_rm; have h5 := sq_s5; have h6 := sq_rp; have h7 := sq_rm
  have h8 := s5_mul_rm; have h9 := s5_mul_rp
  rw [set6_perm_zero, qp5_eq, qp_eq, b0_eq]
  generalize Real.sqrt ((5 + Real.sqrt 5) / 2) = rp at h4 h6 h8 h9 ⊢
  generalize Real.sqrt ((5 - Real.sqrt 5) / 2) = rm at h4 h7 h8 h9 ⊢
  generalize Real.sqrt 5 = r5 at h4 h5 h6 h7 h8 h9 ⊢
  have h4' : rm * rp = r5 := by linear_combination h4
  have h4'' : r5 * rm * rp = 5 := by linear_combination r5 * h4 + h5
  have h5m : r5 ^ 2 * rm = rm * 5 := by linear_combination rm * h5
  have h5p : r5 ^ 2 * rp = rp * 5 := by linear_combination rp * h5
  have h5m2 : r5 * rm ^ 2 = -5 / 2 + r5 * (5 / 2) := by
    linear_combination r5 * h7 - (1 / 2 : ℝ) * h5
  have h5p2 : r5 * rp ^ 2 = 5 / 2 + r5 * (5 / 2) := by
    linear_combination r5 * h6 + (1 / 2 : ℝ) * h5
  have h8' : r5 * rm = r5 * rp * (-1 / 2) + rp * (5 / 2) := by linear_combination h8
  have h9' : r5 * rp = r5 * rm * (1 / 2) + rm * (5 / 2) := by linear_combination h9
  refine set6_eq_of ?_ ?_ ?_ ?_ ?_ ?_ <;> (rw [pt_inj]; constructor <;>
    (ring_nf; first | done | linarith only [h4', h5, h6, h7, h8', h9', h4'', h5m, h5p, h5m2, h5p2]))

private lemma pentagonCenterConfigs_one_eq_image :
    pentagonCenterConfigs 1 = reflectX '' pentagonCenterConfigs 0 := by
  simp only [pentagonCenterConfigs, Set.image_insert_eq, Set.image_singleton, reflectX_pt, neg_zero]

private lemma pentagonCenterConfigs_two_eq_image :
    pentagonCenterConfigs 2 =
      orientSimMap 0 (Real.sqrt (2 * (5 - Real.sqrt 5) / 5))
        0 (-Real.sqrt ((5 - 2 * Real.sqrt 5) / 5)) '' regularPentagonWithCenterSet := by
  rw [regularPentagonWithCenterSet_coord_eq]
  simp only [pentagonCenterConfigs, Set.image_insert_eq, Set.image_singleton, orientSimMap_pt]
  have h4 := rp_mul_rm; have h5 := sq_s5; have h6 := sq_rp; have h7 := sq_rm
  have h8 := s5_mul_rm; have h9 := s5_mul_rp
  rw [set6_perm_two, r2_eq, qm5_eq, qm_eq]
  generalize Real.sqrt ((5 + Real.sqrt 5) / 2) = rp at h4 h6 h8 h9 ⊢
  generalize Real.sqrt ((5 - Real.sqrt 5) / 2) = rm at h4 h7 h8 h9 ⊢
  generalize Real.sqrt 5 = r5 at h4 h5 h6 h7 h8 h9 ⊢
  have h4' : rm * rp = r5 := by linear_combination h4
  have h4'' : r5 * rm * rp = 5 := by linear_combination r5 * h4 + h5
  have h5m : r5 ^ 2 * rm = rm * 5 := by linear_combination rm * h5
  have h5p : r5 ^ 2 * rp = rp * 5 := by linear_combination rp * h5
  have h5m2 : r5 * rm ^ 2 = -5 / 2 + r5 * (5 / 2) := by
    linear_combination r5 * h7 - (1 / 2 : ℝ) * h5
  have h5p2 : r5 * rp ^ 2 = 5 / 2 + r5 * (5 / 2) := by
    linear_combination r5 * h6 + (1 / 2 : ℝ) * h5
  have h8' : r5 * rm = r5 * rp * (-1 / 2) + rp * (5 / 2) := by linear_combination h8
  have h9' : r5 * rp = r5 * rm * (1 / 2) + rm * (5 / 2) := by linear_combination h9
  refine set6_eq_of ?_ ?_ ?_ ?_ ?_ ?_ <;> (rw [pt_inj]; constructor <;>
    (ring_nf; first | done | linarith only [h4', h5, h6, h7, h8', h9', h4'', h5m, h5p, h5m2, h5p2]))

private lemma pentagonCenterConfigs_three_eq_image :
    pentagonCenterConfigs 3 = reflectX '' pentagonCenterConfigs 2 := by
  simp only [pentagonCenterConfigs, Set.image_insert_eq, Set.image_singleton, reflectX_pt,
    neg_zero, neg_neg]

/-- Each of the six normalized regular-pentagon-with-center configurations is similar
(`Set.AreSimilar`) to `regularPentagonWithCenterSet`. -/
theorem areSimilar_pentagonCenterConfigs (j : Fin 6) :
    (pentagonCenterConfigs j).AreSimilar regularPentagonWithCenterSet := by
  have h4 : (pentagonCenterConfigs 4).AreSimilar regularPentagonWithCenterSet := by
    rw [pentagonCenterConfigs_four_eq_image]
    exact (areSimilar_image_orientSimMap (by norm_num) _).symm
  have h0 : (pentagonCenterConfigs 0).AreSimilar regularPentagonWithCenterSet := by
    rw [pentagonCenterConfigs_zero_eq_image]
    exact (areSimilar_image_orientSimMap (by positivity) _).symm
  have h2 : (pentagonCenterConfigs 2).AreSimilar regularPentagonWithCenterSet := by
    rw [pentagonCenterConfigs_two_eq_image]
    have hab : (0 : ℝ) ^ 2 + Real.sqrt (2 * (5 - Real.sqrt 5) / 5) ^ 2 ≠ 0 := by
      have : 0 < Real.sqrt (2 * (5 - Real.sqrt 5) / 5) := Real.sqrt_pos.mpr (by nlinarith [lt_s5_3])
      positivity
    exact (areSimilar_image_orientSimMap hab _).symm
  fin_cases j <;> dsimp only
  exacts [h0, pentagonCenterConfigs_one_eq_image ▸ (areSimilar_image_reflectX _).symm.trans h0,
    h2, pentagonCenterConfigs_three_eq_image ▸ (areSimilar_image_reflectX _).symm.trans h2,
    h4, pentagonCenterConfigs_five_eq_image ▸ (areSimilar_image_reflectY _).symm.trans h4]

/-- Each normalized regular-pentagon-with-center configuration has cardinality `6`. -/
theorem pentagonCenterConfigs_ncard (j : Fin 6) : (pentagonCenterConfigs j).ncard = 6 := by
  have h4 : (pentagonCenterConfigs 4).ncard = 6 := by
    have hsq5 := sq_s5; have hrp := pos_rp; have hrm := pos_rm
    refine ncard_six_of_distinct ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [ne_eq, pt_inj, not_and]; first | (norm_num; done) | (intro; linarith) |
        (intro; nlinarith))
  rw [(areSimilar_pentagonCenterConfigs j).ncard_eq,
    ← (areSimilar_pentagonCenterConfigs 4).ncard_eq, h4]

private noncomputable def pc4Vert : Fin 6 → EuclideanSpace ℝ (Fin 2)
  | 0 => pt (-1) 0
  | 1 => pt 1 0
  | 2 => pt ((Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 + Real.sqrt 5) / 2))
  | 3 => pt ((Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 + Real.sqrt 5) / 2))
  | 4 => pt ((-Real.sqrt 5 - 3) / 2) (Real.sqrt ((5 - Real.sqrt 5) / 2))
  | 5 => pt ((-Real.sqrt 5 - 3) / 2) (-Real.sqrt ((5 - Real.sqrt 5) / 2))

private noncomputable def pc4DistSq (i j : Fin 6) : ℝ :=
  match i.val, j.val with
  | 0, 0 | 1, 1 | 2, 2 | 3, 3 | 4, 4 | 5, 5 => 0
  | 0, _ | _, 0 => 4
  | 1, 2 | 2, 1 | 1, 3 | 3, 1 | 2, 4 | 4, 2 | 3, 5 | 5, 3 | 4, 5 | 5, 4 =>
      10 - 2 * Real.sqrt 5
  | _, _ => 10 + 2 * Real.sqrt 5

private lemma pc4Vert_dist_sq_lt {i j : Fin 6} (hij : i < j) :
    dist (pc4Vert i) (pc4Vert j) ^ 2 = pc4DistSq i j := by
  have hsq5 := sq_s5; have hsqp := sq_rp; have hsqm := sq_rm; have hprm := rp_mul_rm
  fin_cases i <;> fin_cases j <;> dsimp only [pc4Vert, pc4DistSq] at hij ⊢ <;>
    first | exact absurd hij (by decide) |
      (simp only [dist_pt_sq]; first | (norm_num; done) | linarith)

private lemma pc4Vert_iso_lt {i j k : Fin 6} (hij : i < j) (hjk : j < k) :
    IsIsoscelesTriple (pc4Vert i) (pc4Vert j) (pc4Vert k) := by
  rw [isIsoscelesTriple_iff_or, pc4Vert_dist_sq_lt hij, pc4Vert_dist_sq_lt hjk, dist_comm,
    pc4Vert_dist_sq_lt (lt_trans hij hjk)]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp only [pc4DistSq] <;>
    first | exact absurd hij (by decide) | exact absurd hjk (by decide) | simp

private lemma pc4Vert_iso {i j k : Fin 6} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    IsIsoscelesTriple (pc4Vert i) (pc4Vert j) (pc4Vert k) := by
  have h12 : ∀ a b c : Fin 6, a < b → b ≠ c → a ≠ c →
      IsIsoscelesTriple (pc4Vert a) (pc4Vert b) (pc4Vert c) := fun a b c hab hbc hac ↦ by
    rcases lt_trichotomy b c with h2 | rfl | h2
    exacts [pc4Vert_iso_lt hab h2, absurd rfl hbc,
      by rcases lt_trichotomy a c with h3 | rfl | h3
         exacts [(pc4Vert_iso_lt h3 h2).swap_right, absurd rfl hac,
           (pc4Vert_iso_lt h3 hab).rotate]]
  rcases lt_trichotomy i j with h1 | rfl | h1
  exacts [h12 i j k h1 hjk hik, absurd rfl hij, (h12 j i k h1 hik hjk).swap_left]

/-- The canonical regular pentagon with center `regularPentagonWithCenterSet` is an isosceles
point set. -/
theorem isIsoscelesSet_regularPentagonWithCenterSet :
    IsIsoscelesSet regularPentagonWithCenterSet := by
  suffices h : IsIsoscelesSet (pentagonCenterConfigs 4) from
    h.of_areSimilar (areSimilar_pentagonCenterConfigs 4)
  have hmem : ∀ u, u ∈ pentagonCenterConfigs 4 → ∃ i : Fin 6, pc4Vert i = u := by
    intro u hu; simp only [pentagonCenterConfigs, mem_insert_iff, mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩, ⟨5, rfl⟩]
  intro u hu v hv w hw huv huw hvw
  obtain ⟨i, rfl⟩ := hmem u hu; obtain ⟨j, rfl⟩ := hmem v hv; obtain ⟨k, rfl⟩ := hmem w hw
  exact pc4Vert_iso (fun h ↦ huv (congrArg pc4Vert h))
    (fun h ↦ huw (congrArg pc4Vert h)) (fun h ↦ hvw (congrArg pc4Vert h))

/-- Every normalized regular-pentagon-with-center configuration `pentagonCenterConfigs j` is
an isosceles point set. -/
theorem isIsoscelesSet_pentagonCenterConfigs (j : Fin 6) :
    IsIsoscelesSet (pentagonCenterConfigs j) :=
  isIsoscelesSet_regularPentagonWithCenterSet.of_areSimilar
    (areSimilar_pentagonCenterConfigs j).symm

/-- `regularPentagonWithCenterSet` has cardinality `6`. -/
theorem regularPentagonWithCenterSet_ncard : regularPentagonWithCenterSet.ncard = 6 :=
  (areSimilar_pentagonCenterConfigs 4).symm.ncard_eq.trans (pentagonCenterConfigs_ncard 4)

end Papers.arxiv_2412_05190
