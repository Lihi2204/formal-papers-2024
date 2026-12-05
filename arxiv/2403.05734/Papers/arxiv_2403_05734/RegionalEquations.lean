module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Habib, Dylan Helliwell, "Cassini
   sets in taxicab geometry", arXiv:2403.05734, https://arxiv.org/abs/2403.05734. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Real.Sqrt
public import Papers.arxiv_2403_05734.SupportingStructure

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Regional Algebraic Equations and Hyperbola Pair for Taxicab Cassini Sets

This module formalizes the conjugate guide hyperbola pair $\mathcal{H}(p; r)$ and the
standard-position algebraic equations for taxicab Cassini sets $K(p, q; r)$ across quadrants,
the central rectangle, and half-strips under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2403_05734.guideHyperbolaPair`: the conjugate pair $\mathcal{H}(p; r)$ of
  Euclidean rectangular hyperbolas centered at $p$ with guide lines as asymptotes, together with
  symmetry, vertex, asymptote, and taxicab-isometry equivariance properties
  (`image_isometryEquiv_guideHyperbolaPair`).
* `Papers.arxiv_2403_05734.mem_cassiniSet_inter_quadrantUR_iff`,
  `Papers.arxiv_2403_05734.mem_cassiniSet_inter_quadrantLL_iff`,
  `Papers.arxiv_2403_05734.mem_cassiniSet_inter_quadrantUL_iff`,
  `Papers.arxiv_2403_05734.mem_cassiniSet_inter_quadrantLR_iff`,
  `Papers.arxiv_2403_05734.mem_cassiniSet_inter_centralRect_iff`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_halfStripTop_eq`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_halfStripBottom_eq`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_halfStripRight_eq`,
  `Papers.arxiv_2403_05734.cassiniSet_inter_halfStripLeft_eq`: closed-region standard-position
  characterizations of $K(p, q; r)$ across all nine regions.
* `Papers.arxiv_2403_05734.mem_cassiniSet_iff_sign_expansion`,
  `Papers.arxiv_2403_05734.mem_cassiniSet_iff_quadrant_eq`,
  `Papers.arxiv_2403_05734.mem_cassiniSet_iff_centralRect_sq`,
  `Papers.arxiv_2403_05734.mem_cassiniSet_iff_centralRect_eq`,
  `Papers.arxiv_2403_05734.mem_cassiniSet_iff_halfStrip_eq`: sign-weighted standard-position
  algebraic equations in each region interior.

## Source correspondence

* Section `\label{descriptionsec}` (`\label{Qeqn}`, and standard-position part of
  `\label{descriptionthm}`) of
  `arXiv:2403.05734`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_05734

/-! ### Isometric transport helpers -/

private lemma map_isometryEquiv_coordCompl (φ : TaxicabPlane ≃ᵢ TaxicabPlane) :
    (∀ x y, φ (coordCompl1 x y) = coordCompl1 (φ x) (φ y) ∧
        φ (coordCompl2 x y) = coordCompl2 (φ x) (φ y)) ∨
      (∀ x y, φ (coordCompl1 x y) = coordCompl2 (φ x) (φ y) ∧
        φ (coordCompl2 x y) = coordCompl1 (φ x) (φ y)) := by
  rcases image_isometryEquiv_coordLines φ with h | h
  · left; intro x y
    have h1 : φ (coordCompl1 x y) ∈ coordLine1 (φ x) ∩ coordLine2 (φ y) := by
      rw [← (h x).1, ← (h y).2]; exact ⟨Set.mem_image_of_mem φ (by simp),
        Set.mem_image_of_mem φ (by simp)⟩
    have h2 : φ (coordCompl2 x y) ∈ coordLine2 (φ x) ∩ coordLine1 (φ y) := by
      rw [← (h x).2, ← (h y).1]; exact ⟨Set.mem_image_of_mem φ (by simp),
        Set.mem_image_of_mem φ (by simp)⟩
    rw [coordLine1_inter_coordLine2, Set.mem_singleton_iff] at h1
    rw [coordLine2_inter_coordLine1, Set.mem_singleton_iff] at h2
    exact ⟨h1, h2⟩
  · right; intro x y
    have h1 : φ (coordCompl1 x y) ∈ coordLine2 (φ x) ∩ coordLine1 (φ y) := by
      rw [← (h x).1, ← (h y).2]; exact ⟨Set.mem_image_of_mem φ (by simp),
        Set.mem_image_of_mem φ (by simp)⟩
    have h2 : φ (coordCompl2 x y) ∈ coordLine1 (φ x) ∩ coordLine2 (φ y) := by
      rw [← (h x).2, ← (h y).1]; exact ⟨Set.mem_image_of_mem φ (by simp),
        Set.mem_image_of_mem φ (by simp)⟩
    rw [coordLine2_inter_coordLine1, Set.mem_singleton_iff] at h1
    rw [coordLine1_inter_coordLine2, Set.mem_singleton_iff] at h2
    exact ⟨h1, h2⟩

/-- Coordinatewise absolute differences are preserved up to coordinate permutation under every
taxicab isometry. -/
theorem isometryEquiv_abs_coord_sub (φ : TaxicabPlane ≃ᵢ TaxicabPlane) :
    (∀ x y : TaxicabPlane, |(φ x).fst - (φ y).fst| = |x.fst - y.fst| ∧
        |(φ x).snd - (φ y).snd| = |x.snd - y.snd|) ∨
      (∀ x y : TaxicabPlane, |(φ x).fst - (φ y).fst| = |x.snd - y.snd| ∧
        |(φ x).snd - (φ y).snd| = |x.fst - y.fst|) := by
  have hd1l : ∀ x y, dist x (coordCompl1 x y) = |x.snd - y.snd| := fun _ _ ↦ by
    rw [taxicab_dist_eq]; simp
  have hd1r : ∀ x y, dist (coordCompl1 x y) y = |x.fst - y.fst| := fun _ _ ↦ by
    rw [taxicab_dist_eq]; simp
  have hd2l : ∀ x y, dist x (coordCompl2 x y) = |x.fst - y.fst| := fun _ _ ↦ by
    rw [taxicab_dist_eq]; simp
  have hd2r : ∀ x y, dist (coordCompl2 x y) y = |x.snd - y.snd| := fun _ _ ↦ by
    rw [taxicab_dist_eq]; simp
  rcases map_isometryEquiv_coordCompl φ with h | h
  · exact Or.inl fun x y ↦ ⟨by rw [← hd1r, ← (h x y).1, φ.dist_eq, hd1r],
      by rw [← hd1l, ← (h x y).1, φ.dist_eq, hd1l]⟩
  · exact Or.inr fun x y ↦ ⟨by rw [← hd2l, ← (h x y).1, φ.dist_eq, hd1l],
      by rw [← hd2r, ← (h x y).1, φ.dist_eq, hd1r]⟩

/-- The product $|p_1 - q_1| \cdot |p_2 - q_2|$ is invariant under every taxicab isometry. -/
theorem abs_coord_sub_mul_isometryEquiv (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p q : TaxicabPlane) :
    |(φ p).fst - (φ q).fst| * |(φ p).snd - (φ q).snd| = |p.fst - q.fst| * |p.snd - q.snd| := by
  rcases isometryEquiv_abs_coord_sub φ with h | h
  · rw [(h p q).1, (h p q).2]
  · rw [(h p q).1, (h p q).2, mul_comm]

/-- Taxicab isometries preserve the unordered pair of coordinate complements
$\{c^1(p, q), c^2(p, q)\}$. -/
theorem image_isometryEquiv_coordCompls (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p q : TaxicabPlane) :
    φ '' {coordCompl1 p q, coordCompl2 p q} =
      {coordCompl1 (φ p) (φ q), coordCompl2 (φ p) (φ q)} := by
  rw [Set.image_pair]; rcases map_isometryEquiv_coordCompl φ with h | h
  · rw [(h p q).1, (h p q).2]
  · rw [(h p q).1, (h p q).2, Set.pair_comm]

/-! ### Conjugate guide hyperbola pair $\mathcal{H}(p; r)$ -/

/-- The conjugate pair $\mathcal{H}(p; r)$ of Euclidean rectangular hyperbolas centered at $p$ with
asymptotes $gl^+(p)$ and $gl^-(p)$ and vertices $p \pm (r, 0)$ and $p \pm (0, r)$. -/
def guideHyperbolaPair (p : TaxicabPlane) (r : ℝ) : Set TaxicabPlane :=
  {x | (x.fst - p.fst) ^ 2 - (x.snd - p.snd) ^ 2 = r ^ 2 ∨
    (x.snd - p.snd) ^ 2 - (x.fst - p.fst) ^ 2 = r ^ 2}

theorem guideHyperbolaPair_def (p : TaxicabPlane) (r : ℝ) :
    guideHyperbolaPair p r = {x | (x.fst - p.fst) ^ 2 - (x.snd - p.snd) ^ 2 = r ^ 2 ∨
      (x.snd - p.snd) ^ 2 - (x.fst - p.fst) ^ 2 = r ^ 2} := by rfl

@[simp, grind =] theorem mem_guideHyperbolaPair_iff {p : TaxicabPlane} {r : ℝ} {x : TaxicabPlane} :
    x ∈ guideHyperbolaPair p r ↔ (x.fst - p.fst) ^ 2 - (x.snd - p.snd) ^ 2 = r ^ 2 ∨
      (x.snd - p.snd) ^ 2 - (x.fst - p.fst) ^ 2 = r ^ 2 := by rfl

/-- Membership in $\mathcal{H}(p; r)$ is characterized by
$|(x_1 - p_1)^2 - (x_2 - p_2)^2| = r^2$. -/
theorem mem_guideHyperbolaPair_iff_abs {p : TaxicabPlane} {r : ℝ} {x : TaxicabPlane} :
    x ∈ guideHyperbolaPair p r ↔ |(x.fst - p.fst) ^ 2 - (x.snd - p.snd) ^ 2| = r ^ 2 := by
  rw [mem_guideHyperbolaPair_iff, abs_eq (sq_nonneg r)]
  exact or_congr_right ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- The conjugate guide hyperbola pair is closed in the taxicab plane. -/
theorem isClosed_guideHyperbolaPair (p : TaxicabPlane) (r : ℝ) :
    IsClosed (guideHyperbolaPair p r) := by
  have h1 : Continuous (fun x : TaxicabPlane ↦ x.fst) :=
    continuous_fst.comp (WithLp.prod_continuous_ofLp 1 ℝ ℝ)
  have h2 : Continuous (fun x : TaxicabPlane ↦ x.snd) :=
    continuous_snd.comp (WithLp.prod_continuous_ofLp 1 ℝ ℝ)
  rw [show guideHyperbolaPair p r = {x | |(x.fst - p.fst) ^ 2 - (x.snd - p.snd) ^ 2| = r ^ 2} from
    Set.ext fun _ ↦ mem_guideHyperbolaPair_iff_abs]
  exact isClosed_eq
    ((((h1.sub continuous_const).pow 2).sub ((h2.sub continuous_const).pow 2)).abs) continuous_const

/-- Point reflection across the center $p$ preserves $\mathcal{H}(p; r)$. -/
theorem mem_guideHyperbolaPair_pointReflection {p : TaxicabPlane} {r : ℝ} {x : TaxicabPlane} :
    Equiv.pointReflection p x ∈ guideHyperbolaPair p r ↔ x ∈ guideHyperbolaPair p r := by
  have hsub : Equiv.pointReflection p x - p = p - x := Equiv.pointReflection_vsub_left p x
  have h1 : ((Equiv.pointReflection p x).fst - p.fst) ^ 2 = (x.fst - p.fst) ^ 2 := by
    have hf := congr_arg WithLp.fst hsub; simp only [WithLp.sub_fst] at hf; rw [hf]; ring
  have h2 : ((Equiv.pointReflection p x).snd - p.snd) ^ 2 = (x.snd - p.snd) ^ 2 := by
    have hs := congr_arg WithLp.snd hsub; simp only [WithLp.sub_snd] at hs; rw [hs]; ring
  simp only [mem_guideHyperbolaPair_iff, h1, h2]

/-- The image of $\mathcal{H}(p; r)$ under point reflection in $p$ is $\mathcal{H}(p; r)$. -/
theorem image_pointReflection_guideHyperbolaPair (p : TaxicabPlane) (r : ℝ) :
    Equiv.pointReflection p '' guideHyperbolaPair p r = guideHyperbolaPair p r := by
  ext y; exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ mem_guideHyperbolaPair_pointReflection.mpr hx,
    fun hy ↦ ⟨Equiv.pointReflection p y, mem_guideHyperbolaPair_pointReflection.mpr hy,
      Equiv.pointReflection_involutive p y⟩⟩

/-- On the horizontal coordinate line $cl^2(p)$, the hyperbola pair $\mathcal{H}(p; r)$ meets
$cl^2(p)$ at the horizontal vertices $p \pm (r, 0)$. -/
theorem guideHyperbolaPair_inter_coordLine2 (p : TaxicabPlane) (r : ℝ) :
    guideHyperbolaPair p r ∩ coordLine2 p = {p + pt r 0, p - pt r 0} := by
  ext x; simp only [Set.mem_inter_iff, mem_guideHyperbolaPair_iff_abs, mem_coordLine2_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, taxicabPlane_eq_iff, WithLp.add_fst,
    WithLp.add_snd, WithLp.sub_fst, WithLp.sub_snd, pt_fst, pt_snd, add_zero, sub_zero]
  refine ⟨fun ⟨h, hx2⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hx2, sub_self, zero_pow two_ne_zero, sub_zero, abs_sq, sq_eq_sq_iff_eq_or_eq_neg] at h
    exact h.imp (fun _ ↦ ⟨by linarith, hx2⟩) (fun _ ↦ ⟨by linarith, hx2⟩)
  · rcases h with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> { rw [hx1, hx2]; simp }

/-- On the vertical coordinate line $cl^1(p)$, the hyperbola pair $\mathcal{H}(p; r)$ meets
$cl^1(p)$ at the vertical vertices $p \pm (0, r)$. -/
theorem guideHyperbolaPair_inter_coordLine1 (p : TaxicabPlane) (r : ℝ) :
    guideHyperbolaPair p r ∩ coordLine1 p = {p + pt 0 r, p - pt 0 r} := by
  ext x; simp only [Set.mem_inter_iff, mem_guideHyperbolaPair_iff_abs, mem_coordLine1_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff, taxicabPlane_eq_iff, WithLp.add_fst,
    WithLp.add_snd, WithLp.sub_fst, WithLp.sub_snd, pt_fst, pt_snd, add_zero, sub_zero]
  refine ⟨fun ⟨h, hx1⟩ ↦ ?_, fun h ↦ ?_⟩
  · rw [hx1, sub_self, zero_pow two_ne_zero, zero_sub, abs_neg, abs_sq,
      sq_eq_sq_iff_eq_or_eq_neg] at h
    exact h.imp (fun _ ↦ ⟨hx1, by linarith⟩) (fun _ ↦ ⟨hx1, by linarith⟩)
  · rcases h with ⟨hx1, hx2⟩ | ⟨hx1, hx2⟩ <;> { rw [hx1, hx2]; simp }

/-- At $r = 0$, the conjugate hyperbola pair degenerates to the union of the two guide lines
through $p$. -/
theorem guideHyperbolaPair_zero (p : TaxicabPlane) :
    guideHyperbolaPair p 0 = guideLinePos p ∪ guideLineNeg p := by
  ext x; simp only [mem_guideHyperbolaPair_iff_abs, zero_pow two_ne_zero, abs_eq_zero, sub_eq_zero,
    Set.mem_union, mem_guideLinePos_iff, mem_guideLineNeg_iff]
  rw [eq_comm (a := (x.fst - p.fst) ^ 2), sq_eq_sq_iff_eq_or_eq_neg]

/-- For $r > 0$, the hyperbola pair $\mathcal{H}(p; r)$ is disjoint from its asymptote guide lines
$gl^+(p) \cup gl^-(p)$. -/
theorem disjoint_guideHyperbolaPair_guideLines {p : TaxicabPlane} {r : ℝ} (hr : 0 < r) :
    Disjoint (guideHyperbolaPair p r) (guideLinePos p ∪ guideLineNeg p) := by
  rw [Set.disjoint_left]; intro x hx hgl
  rw [← guideHyperbolaPair_zero, mem_guideHyperbolaPair_iff_abs] at hgl
  rw [mem_guideHyperbolaPair_iff_abs, hgl, zero_pow two_ne_zero] at hx
  exact (sq_pos_of_pos hr).ne hx

/-- Taxicab isometries map $\mathcal{H}(p; r)$ onto $\mathcal{H}(\varphi(p); r)$. -/
theorem image_isometryEquiv_guideHyperbolaPair (φ : TaxicabPlane ≃ᵢ TaxicabPlane)
    (p : TaxicabPlane) (r : ℝ) :
    φ '' guideHyperbolaPair p r = guideHyperbolaPair (φ p) r := by
  have hmem : ∀ x, φ x ∈ guideHyperbolaPair (φ p) r ↔ x ∈ guideHyperbolaPair p r := fun x ↦ by
    simp only [mem_guideHyperbolaPair_iff_abs, ← sq_abs (_ - _)]
    rcases isometryEquiv_abs_coord_sub φ with h | h
    · rw [(h x p).1, (h x p).2]
    · rw [(h x p).1, (h x p).2, abs_sub_comm]
  ext y; exact ⟨fun ⟨x, hx, heq⟩ ↦ heq ▸ (hmem x).mpr hx,
    fun hy ↦ ⟨φ.symm y, (hmem (φ.symm y)).mp (by rwa [φ.apply_symm_apply]),
      φ.apply_symm_apply y⟩⟩

/-! ### Standard-position closed-region formulas -/

/-- When $m(p, q)$ and $p$ are in standard position, $q = -p$. -/
theorem stdPos_neg_focus {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) : q = -p :=
  taxicabMidpoint_eq_zero_iff.mp (inStandardPosition_iff.mp hstd).1

/-- Coordinate bounds and min/max identities when $m(p, q)$ and $p$ are in standard position. -/
theorem stdPos_min_max {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) :
    0 ≤ p.snd ∧ p.snd ≤ p.fst ∧ min p.fst q.fst = -p.fst ∧ max p.fst q.fst = p.fst ∧
      min p.snd q.snd = -p.snd ∧ max p.snd q.snd = p.snd := by
  obtain ⟨-, hp2, hp12⟩ := inStandardPosition_iff.mp hstd
  have hq := stdPos_neg_focus hstd
  have hq1 : q.fst = -p.fst := by rw [hq]; simp
  have hq2 : q.snd = -p.snd := by rw [hq]; simp
  exact ⟨hp2, hp12, by rw [hq1, min_eq_right (by linarith)],
    by rw [hq1, max_eq_left (by linarith)],
    by rw [hq2, min_eq_right (by linarith)], by rw [hq2, max_eq_left (by linarith)]⟩

/-- When $m(p, q)$ and $p$ are in standard position, $r^* = p_1 + p_2$. -/
theorem criticalRadius_of_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) :
    criticalRadius p q = p.fst + p.snd := by
  obtain ⟨hp2, hp12, -, -, -, -⟩ := stdPos_min_max hstd
  rw [criticalRadius_def, stdPos_neg_focus hstd, taxicab_dist_eq]
  simp only [WithLp.neg_fst, WithLp.neg_snd, sub_neg_eq_add, ← two_mul]
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

private lemma dist_mul_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) (x : TaxicabPlane) :
    dist x p * dist x q =
      (|x.fst - p.fst| + |x.snd - p.snd|) * (|x.fst + p.fst| + |x.snd + p.snd|) := by
  rw [stdPos_neg_focus hstd, taxicab_dist_eq, taxicab_dist_eq]
  simp only [WithLp.neg_fst, WithLp.neg_snd, sub_neg_eq_add]

private lemma sq_sub_sq_eq_iff_eq_sqrt {a b r : ℝ} (ha : 0 ≤ a) :
    a ^ 2 - b ^ 2 = r ^ 2 ↔ a = √(b ^ 2 + r ^ 2) := by
  have hnonneg : 0 ≤ b ^ 2 + r ^ 2 := by positivity
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Real.sq_sqrt hnonneg]; ring⟩
  rw [← Real.sqrt_sq ha]; congr 1; linarith

private lemma sq_sub_sq_eq_iff_or_of_abs_le {a b r : ℝ} (hab : |b| ≤ a) :
    a ^ 2 - b ^ 2 = r ^ 2 ↔ a ^ 2 - b ^ 2 = r ^ 2 ∨ b ^ 2 - a ^ 2 = r ^ 2 := by
  have ha : 0 ≤ a := (abs_nonneg b).trans hab
  have hle : b ^ 2 ≤ a ^ 2 := by rw [← sq_abs b]; exact (sq_le_sq₀ (abs_nonneg b) ha).mpr hab
  exact ⟨Or.inl, fun h ↦ h.elim id fun _ ↦ by linarith [sq_nonneg r]⟩

/-- In standard position, $K(p, q; r) \cap Q_{UR}$ is the set of points in $Q_{UR}$ lying on the
guide line $x_1 + x_2 = \sqrt{(p_1 + p_2)^2 + r^2}$. -/
theorem mem_cassiniSet_inter_quadrantUR_iff {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ∩ quadrantUR p q ↔
      x ∈ quadrantUR p q ∧ x.fst + x.snd = √((p.fst + p.snd) ^ 2 + r ^ 2) := by
  obtain ⟨hp2, hp12, -, hmax1, -, hmax2⟩ := stdPos_min_max hstd
  rw [Set.mem_inter_iff, and_comm]; refine and_congr_right fun hxQ ↦ ?_
  obtain ⟨hx1, hx2⟩ := mem_quadrantUR_iff.mp hxQ; rw [hmax1] at hx1; rw [hmax2] at hx2
  rw [mem_cassiniSet_iff, dist_mul_stdPos hstd, abs_of_nonneg (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith),
    ← sq_sub_sq_eq_iff_eq_sqrt (a := x.fst + x.snd) (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In standard position, $K(p, q; r) \cap Q_{LL}$ is the set of points in $Q_{LL}$ lying on the
guide line $x_1 + x_2 = -\sqrt{(p_1 + p_2)^2 + r^2}$. -/
theorem mem_cassiniSet_inter_quadrantLL_iff {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ∩ quadrantLL p q ↔
      x ∈ quadrantLL p q ∧ x.fst + x.snd = -√((p.fst + p.snd) ^ 2 + r ^ 2) := by
  obtain ⟨hp2, hp12, hmin1, -, hmin2, -⟩ := stdPos_min_max hstd
  rw [Set.mem_inter_iff, and_comm]; refine and_congr_right fun hxQ ↦ ?_
  obtain ⟨hx1, hx2⟩ := mem_quadrantLL_iff.mp hxQ; rw [hmin1] at hx1; rw [hmin2] at hx2
  rw [mem_cassiniSet_iff, dist_mul_stdPos hstd, abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith), abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
  have hiff := sq_sub_sq_eq_iff_eq_sqrt (a := -(x.fst + x.snd))
    (b := p.fst + p.snd) (r := r) (by linarith)
  exact ⟨fun h ↦ by linarith [hiff.mp (by linarith)], fun h ↦ by linarith [hiff.mpr (by linarith)]⟩

/-- In standard position, $K(p, q; r) \cap Q_{UL}$ is the set of points in $Q_{UL}$ lying on the
guide line $x_2 - x_1 = \sqrt{(p_1 - p_2)^2 + r^2}$. -/
theorem mem_cassiniSet_inter_quadrantUL_iff {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ∩ quadrantUL p q ↔
      x ∈ quadrantUL p q ∧ x.snd - x.fst = √((p.fst - p.snd) ^ 2 + r ^ 2) := by
  obtain ⟨hp2, hp12, hmin1, -, -, hmax2⟩ := stdPos_min_max hstd
  rw [Set.mem_inter_iff, and_comm]; refine and_congr_right fun hxQ ↦ ?_
  obtain ⟨hx1, hx2⟩ := mem_quadrantUL_iff.mp hxQ; rw [hmin1] at hx1; rw [hmax2] at hx2
  rw [mem_cassiniSet_iff, dist_mul_stdPos hstd, abs_of_nonpos (by linarith),
    abs_of_nonneg (by linarith), abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
    ← sq_sub_sq_eq_iff_eq_sqrt (a := x.snd - x.fst) (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In standard position, $K(p, q; r) \cap Q_{LR}$ is the set of points in $Q_{LR}$ lying on the
guide line $x_1 - x_2 = \sqrt{(p_1 - p_2)^2 + r^2}$. -/
theorem mem_cassiniSet_inter_quadrantLR_iff {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ∩ quadrantLR p q ↔
      x ∈ quadrantLR p q ∧ x.fst - x.snd = √((p.fst - p.snd) ^ 2 + r ^ 2) := by
  obtain ⟨hp2, hp12, -, hmax1, hmin2, -⟩ := stdPos_min_max hstd
  rw [Set.mem_inter_iff, and_comm]; refine and_congr_right fun hxQ ↦ ?_
  obtain ⟨hx1, hx2⟩ := mem_quadrantLR_iff.mp hxQ; rw [hmax1] at hx1; rw [hmin2] at hx2
  rw [mem_cassiniSet_iff, dist_mul_stdPos hstd, abs_of_nonneg (by linarith),
    abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
    ← sq_sub_sq_eq_iff_eq_sqrt (a := x.fst - x.snd) (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In standard position, throughout the closed central rectangle $R(p, q)$, membership in
$K(p, q; r)$ is equivalent to $(x_1 + x_2)^2 = (p_1 + p_2)^2 - r^2$. -/
theorem mem_cassiniSet_inter_centralRect_iff {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ∩ centralRect p q ↔
      x ∈ centralRect p q ∧ (x.fst + x.snd) ^ 2 = (p.fst + p.snd) ^ 2 - r ^ 2 := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  rw [Set.mem_inter_iff, and_comm]; refine and_congr_right fun hxR ↦ ?_
  obtain ⟨⟨hx1l, hx1u⟩, ⟨hx2l, hx2u⟩⟩ := mem_centralRect_iff.mp hxR
  rw [hmin1] at hx1l; rw [hmax1] at hx1u; rw [hmin2] at hx2l; rw [hmax2] at hx2u
  rw [mem_cassiniSet_iff, dist_mul_stdPos hstd, abs_of_nonpos (by linarith),
    abs_of_nonpos (by linarith), abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

private lemma dist_mul_halfStrips_stdPos {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) (x : TaxicabPlane) :
    (x ∈ halfStripTop p q → dist x p * dist x q = (x.snd + p.fst) ^ 2 - (x.fst + p.snd) ^ 2) ∧
    (x ∈ halfStripBottom p q → dist x p * dist x q = (p.fst - x.snd) ^ 2 - (x.fst - p.snd) ^ 2) ∧
    (x ∈ halfStripRight p q → dist x p * dist x q = (x.fst + p.snd) ^ 2 - (x.snd + p.fst) ^ 2) ∧
    (x ∈ halfStripLeft p q → dist x p * dist x q = (p.snd - x.fst) ^ 2 - (x.snd - p.fst) ^ 2) := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨⟨hx1l, hx1u⟩, hx2⟩ := mem_halfStripTop_iff.mp hx
    rw [hmin1] at hx1l; rw [hmax1] at hx1u; rw [hmax2] at hx2
    rw [dist_mul_stdPos hstd, abs_of_nonpos (by linarith), abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · obtain ⟨⟨hx1l, hx1u⟩, hx2⟩ := mem_halfStripBottom_iff.mp hx
    rw [hmin1] at hx1l; rw [hmax1] at hx1u; rw [hmin2] at hx2
    rw [dist_mul_stdPos hstd, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring
  · obtain ⟨hx1, ⟨hx2l, hx2u⟩⟩ := mem_halfStripRight_iff.mp hx
    rw [hmax1] at hx1; rw [hmin2] at hx2l; rw [hmax2] at hx2u
    rw [dist_mul_stdPos hstd, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring
  · obtain ⟨hx1, ⟨hx2l, hx2u⟩⟩ := mem_halfStripLeft_iff.mp hx
    rw [hmin1] at hx1; rw [hmin2] at hx2l; rw [hmax2] at hx2u
    rw [dist_mul_stdPos hstd, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith), abs_of_nonneg (by linarith)]; ring

/-- In standard position, $K(p, q; r)$ meets the closed top half-strip along
$\mathcal{H}(g^+; r)$. -/
theorem cassiniSet_inter_halfStripTop_eq {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) (r : ℝ) :
    cassiniSet p q r ∩ halfStripTop p q =
      guideHyperbolaPair (guideComplPos p q) r ∩ halfStripTop p q := by
  obtain ⟨hp2, hp12, hmin1, hmax1, -, hmax2⟩ := stdPos_min_max hstd
  ext x; refine and_congr_left fun hx ↦ ?_
  obtain ⟨⟨hx1l, hx1u⟩, hx2⟩ := mem_halfStripTop_iff.mp hx
  rw [hmin1] at hx1l; rw [hmax1] at hx1u; rw [hmax2] at hx2
  rw [mem_cassiniSet_iff, (dist_mul_halfStrips_stdPos hstd x).1 hx, stdPos_neg_focus hstd,
    guideComplPos_neg, mem_guideHyperbolaPair_iff, pt_fst, pt_snd, sub_neg_eq_add,
    sub_neg_eq_add, Or.comm]
  exact sq_sub_sq_eq_iff_or_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- In standard position, $x \in K(p, q; r) \cap S_{\mathrm{top}}$ iff $x \in S_{\mathrm{top}}$
and $x_2 = -p_1 + \sqrt{r^2 + (x_1 + p_2)^2}$. -/
theorem mem_cassiniSet_inter_halfStripTop_iff {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ∩ halfStripTop p q ↔
      x ∈ halfStripTop p q ∧ x.snd = -p.fst + √(r ^ 2 + (x.fst + p.snd) ^ 2) := by
  obtain ⟨hp2, hp12, -, -, -, hmax2⟩ := stdPos_min_max hstd
  rw [Set.mem_inter_iff, and_comm]; refine and_congr_right fun hxS ↦ ?_
  have hx2 : p.snd ≤ x.snd := by simpa only [hmax2] using (mem_halfStripTop_iff.mp hxS).2
  rw [mem_cassiniSet_iff, (dist_mul_halfStrips_stdPos hstd x).1 hxS,
    sq_sub_sq_eq_iff_eq_sqrt (a := x.snd + p.fst) (by linarith),
    add_comm ((x.fst + p.snd) ^ 2) (r ^ 2)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In standard position, $K(p, q; r)$ meets the closed bottom half-strip along
$\mathcal{H}(g^-; r)$. -/
theorem cassiniSet_inter_halfStripBottom_eq {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) (r : ℝ) :
    cassiniSet p q r ∩ halfStripBottom p q =
      guideHyperbolaPair (guideComplNeg p q) r ∩ halfStripBottom p q := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, -⟩ := stdPos_min_max hstd
  ext x; refine and_congr_left fun hx ↦ ?_
  obtain ⟨⟨hx1l, hx1u⟩, hx2⟩ := mem_halfStripBottom_iff.mp hx
  rw [hmin1] at hx1l; rw [hmax1] at hx1u; rw [hmin2] at hx2
  rw [mem_cassiniSet_iff, (dist_mul_halfStrips_stdPos hstd x).2.1 hx, stdPos_neg_focus hstd,
    guideComplNeg_neg, mem_guideHyperbolaPair_iff, pt_fst, pt_snd,
    show (x.snd - p.fst) ^ 2 = (p.fst - x.snd) ^ 2 by ring, Or.comm]
  exact sq_sub_sq_eq_iff_or_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- In standard position, $x \in K(p, q; r) \cap S_{\mathrm{bottom}}$ iff
$x \in S_{\mathrm{bottom}}$ and $x_2 = p_1 - \sqrt{r^2 + (x_1 - p_2)^2}$. -/
theorem mem_cassiniSet_inter_halfStripBottom_iff {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ∩ halfStripBottom p q ↔
      x ∈ halfStripBottom p q ∧ x.snd = p.fst - √(r ^ 2 + (x.fst - p.snd) ^ 2) := by
  obtain ⟨hp2, hp12, -, -, hmin2, -⟩ := stdPos_min_max hstd
  rw [Set.mem_inter_iff, and_comm]; refine and_congr_right fun hxS ↦ ?_
  have hx2 : x.snd ≤ -p.snd := by simpa only [hmin2] using (mem_halfStripBottom_iff.mp hxS).2
  rw [mem_cassiniSet_iff, (dist_mul_halfStrips_stdPos hstd x).2.1 hxS,
    sq_sub_sq_eq_iff_eq_sqrt (a := p.fst - x.snd) (by linarith),
    add_comm ((x.fst - p.snd) ^ 2) (r ^ 2)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In standard position, $K(p, q; r)$ meets the closed right half-strip along
$\mathcal{H}(g^+; r)$. -/
theorem cassiniSet_inter_halfStripRight_eq {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) (r : ℝ) :
    cassiniSet p q r ∩ halfStripRight p q =
      guideHyperbolaPair (guideComplPos p q) r ∩ halfStripRight p q := by
  obtain ⟨hp2, hp12, -, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  ext x; refine and_congr_left fun hx ↦ ?_
  obtain ⟨hx1, ⟨hx2l, hx2u⟩⟩ := mem_halfStripRight_iff.mp hx
  rw [hmax1] at hx1; rw [hmin2] at hx2l; rw [hmax2] at hx2u
  rw [mem_cassiniSet_iff, (dist_mul_halfStrips_stdPos hstd x).2.2.1 hx, stdPos_neg_focus hstd,
    guideComplPos_neg, mem_guideHyperbolaPair_iff, pt_fst, pt_snd, sub_neg_eq_add, sub_neg_eq_add]
  exact sq_sub_sq_eq_iff_or_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- In standard position, $x \in K(p, q; r) \cap S_{\mathrm{right}}$ iff $x \in S_{\mathrm{right}}$
and $x_1 = -p_2 + \sqrt{r^2 + (x_2 + p_1)^2}$. -/
theorem mem_cassiniSet_inter_halfStripRight_iff {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ∩ halfStripRight p q ↔
      x ∈ halfStripRight p q ∧ x.fst = -p.snd + √(r ^ 2 + (x.snd + p.fst) ^ 2) := by
  obtain ⟨hp2, hp12, -, hmax1, -, -⟩ := stdPos_min_max hstd
  rw [Set.mem_inter_iff, and_comm]; refine and_congr_right fun hxS ↦ ?_
  have hx1 : p.fst ≤ x.fst := by simpa only [hmax1] using (mem_halfStripRight_iff.mp hxS).1
  rw [mem_cassiniSet_iff, (dist_mul_halfStrips_stdPos hstd x).2.2.1 hxS,
    sq_sub_sq_eq_iff_eq_sqrt (a := x.fst + p.snd) (by linarith),
    add_comm ((x.snd + p.fst) ^ 2) (r ^ 2)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In standard position, $K(p, q; r)$ meets the closed left half-strip along
$\mathcal{H}(g^-; r)$. -/
theorem cassiniSet_inter_halfStripLeft_eq {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) (r : ℝ) :
    cassiniSet p q r ∩ halfStripLeft p q =
      guideHyperbolaPair (guideComplNeg p q) r ∩ halfStripLeft p q := by
  obtain ⟨hp2, hp12, hmin1, -, hmin2, hmax2⟩ := stdPos_min_max hstd
  ext x; refine and_congr_left fun hx ↦ ?_
  obtain ⟨hx1, ⟨hx2l, hx2u⟩⟩ := mem_halfStripLeft_iff.mp hx
  rw [hmin1] at hx1; rw [hmin2] at hx2l; rw [hmax2] at hx2u
  rw [mem_cassiniSet_iff, (dist_mul_halfStrips_stdPos hstd x).2.2.2 hx, stdPos_neg_focus hstd,
    guideComplNeg_neg, mem_guideHyperbolaPair_iff, pt_fst, pt_snd,
    show (x.fst - p.snd) ^ 2 = (p.snd - x.fst) ^ 2 by ring]
  exact sq_sub_sq_eq_iff_or_of_abs_le (abs_le.mpr ⟨by linarith, by linarith⟩)

/-- In standard position, $x \in K(p, q; r) \cap S_{\mathrm{left}}$ iff $x \in S_{\mathrm{left}}$
and $x_1 = p_2 - \sqrt{r^2 + (x_2 - p_1)^2}$. -/
theorem mem_cassiniSet_inter_halfStripLeft_iff {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ∩ halfStripLeft p q ↔
      x ∈ halfStripLeft p q ∧ x.fst = p.snd - √(r ^ 2 + (x.snd - p.fst) ^ 2) := by
  obtain ⟨hp2, hp12, hmin1, -, -, -⟩ := stdPos_min_max hstd
  rw [Set.mem_inter_iff, and_comm]; refine and_congr_right fun hxS ↦ ?_
  have hx1 : x.fst ≤ -p.fst := by simpa only [hmin1] using (mem_halfStripLeft_iff.mp hxS).1
  rw [mem_cassiniSet_iff, (dist_mul_halfStrips_stdPos hstd x).2.2.2 hxS,
    sq_sub_sq_eq_iff_eq_sqrt (a := p.snd - x.fst) (by linarith),
    add_comm ((x.snd - p.fst) ^ 2) (r ^ 2)]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-! ### Standard-position interior sign equations -/

/-- For opposite foci $q = -p$, membership in $K(p, q; r)$ expands into the quadratic identity
weighted by the coordinate signs $\sigma_p(x)$ and $\sigma_q(x)$. -/
theorem mem_cassiniSet_iff_sign_expansion {p q : TaxicabPlane} (hq : q = -p)
    {r : ℝ} {x : TaxicabPlane} :
    x ∈ cassiniSet p q r ↔
      coordSign1 p x * coordSign1 q x * (x.fst ^ 2 - p.fst ^ 2) +
          coordSign2 p x * coordSign2 q x * (x.snd ^ 2 - p.snd ^ 2) +
          coordSign1 p x * coordSign2 q x *
            (x.fst * x.snd - p.fst * x.snd + p.snd * x.fst - p.fst * p.snd) +
          coordSign2 p x * coordSign1 q x *
            (x.fst * x.snd + p.fst * x.snd - p.snd * x.fst - p.fst * p.snd) = r ^ 2 := by
  rw [mem_cassiniSet_iff, taxicab_dist_eq, taxicab_dist_eq, ← coordSign1_mul_sub p x,
    ← coordSign2_mul_sub p x, ← coordSign1_mul_sub q x, ← coordSign2_mul_sub q x]
  have hq1 : q.fst = -p.fst := by rw [hq]; simp
  have hq2 : q.snd = -p.snd := by rw [hq]; simp
  rw [hq1, hq2]
  have hid : (coordSign1 p x * (x.fst - p.fst) + coordSign2 p x * (x.snd - p.snd)) *
      (coordSign1 q x * (x.fst - -p.fst) + coordSign2 q x * (x.snd - -p.snd)) =
      coordSign1 p x * coordSign1 q x * (x.fst ^ 2 - p.fst ^ 2) +
        coordSign2 p x * coordSign2 q x * (x.snd ^ 2 - p.snd ^ 2) +
        coordSign1 p x * coordSign2 q x *
          (x.fst * x.snd - p.fst * x.snd + p.snd * x.fst - p.fst * p.snd) +
        coordSign2 p x * coordSign1 q x *
          (x.fst * x.snd + p.fst * x.snd - p.snd * x.fst - p.fst * p.snd) := by ring
  rw [hid]

/-- In standard position, in the interior of any quadrant $Q$, membership in $K(p, q; r)$ is
equivalent to $\sigma_{p1} x_1 + \sigma_{p2} x_2 = \sqrt{(\sigma_{p1} p_1 + \sigma_{p2} p_2)^2
+ r^2}$. -/
theorem mem_cassiniSet_iff_quadrant_eq {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ}
    {Q : Set TaxicabPlane} (hQ : Q ∈ quadrants p q) {x : TaxicabPlane} (hx : x ∈ interior Q) :
    x ∈ cassiniSet p q r ↔ coordSign1 p x * x.fst + coordSign2 p x * x.snd =
        √((coordSign1 p x * p.fst + coordSign2 p x * p.snd) ^ 2 + r ^ 2) := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  have hxQ : x ∈ Q := interior_subset hx
  rcases mem_quadrants_iff.mp hQ with rfl | rfl | rfl | rfl
  · rw [interior_quadrantUR, Set.mem_ofPred_eq, hmax1, hmax2] at hx
    have hmem := (mem_cassiniSet_inter_quadrantUR_iff hstd (r := r)).trans (and_iff_right hxQ)
    simp only [Set.mem_inter_iff, hxQ, and_true] at hmem
    rw [hmem, coordSign1_of_gt hx.1, coordSign2_of_gt hx.2]; simp
  · rw [interior_quadrantUL, Set.mem_ofPred_eq, hmin1, hmax2] at hx
    have hmem := (mem_cassiniSet_inter_quadrantUL_iff hstd (r := r)).trans (and_iff_right hxQ)
    simp only [Set.mem_inter_iff, hxQ, and_true] at hmem
    rw [hmem, coordSign1_of_lt (by linarith), coordSign2_of_gt hx.2,
      show (-1 * p.fst + 1 * p.snd) ^ 2 = (p.fst - p.snd) ^ 2 by ring]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [interior_quadrantLL, Set.mem_ofPred_eq, hmin1, hmin2] at hx
    have hmem := (mem_cassiniSet_inter_quadrantLL_iff hstd (r := r)).trans (and_iff_right hxQ)
    simp only [Set.mem_inter_iff, hxQ, and_true] at hmem
    rw [hmem, coordSign1_of_lt (by linarith), coordSign2_of_lt (by linarith),
      show (-1 * p.fst + -1 * p.snd) ^ 2 = (p.fst + p.snd) ^ 2 by ring]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [interior_quadrantLR, Set.mem_ofPred_eq, hmax1, hmin2] at hx
    have hmem := (mem_cassiniSet_inter_quadrantLR_iff hstd (r := r)).trans (and_iff_right hxQ)
    simp only [Set.mem_inter_iff, hxQ, and_true] at hmem
    rw [hmem, coordSign1_of_gt hx.1, coordSign2_of_lt (by linarith),
      show (1 * p.fst + -1 * p.snd) ^ 2 = (p.fst - p.snd) ^ 2 by ring]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- In standard position, in the interior of the central rectangle $R(p, q)$, membership in
$K(p, q; r)$ is equivalent to $(x_1 + x_2)^2 = (p_1 + p_2)^2 - r^2$. -/
theorem mem_cassiniSet_iff_centralRect_sq {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ}
    {x : TaxicabPlane} (hx : x ∈ interior (centralRect p q)) :
    x ∈ cassiniSet p q r ↔ (x.fst + x.snd) ^ 2 = (p.fst + p.snd) ^ 2 - r ^ 2 := by
  have hxR : x ∈ centralRect p q := interior_subset hx
  simpa only [Set.mem_inter_iff, hxR, and_true, true_and] using
    mem_cassiniSet_inter_centralRect_iff hstd (r := r) (x := x)

/-- In standard position with $r \ge 0$, in the interior of the central rectangle $R(p, q)$,
membership in $K(p, q; r)$ holds if and only if $r \le p_1 + p_2$ and
$x_1 + x_2 = \pm\sqrt{(p_1 + p_2)^2 - r^2}$. -/
theorem mem_cassiniSet_iff_centralRect_eq {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ} (hr : 0 ≤ r)
    {x : TaxicabPlane} (hx : x ∈ interior (centralRect p q)) :
    x ∈ cassiniSet p q r ↔ r ≤ p.fst + p.snd ∧
      (x.fst + x.snd = √((p.fst + p.snd) ^ 2 - r ^ 2) ∨
        x.fst + x.snd = -√((p.fst + p.snd) ^ 2 - r ^ 2)) := by
  obtain ⟨hp2, hp12, -, -, -, -⟩ := stdPos_min_max hstd
  rw [mem_cassiniSet_iff_centralRect_sq hstd hx]
  refine ⟨fun hsq ↦ ?_, fun ⟨hle, hor⟩ ↦ ?_⟩
  · have hnonneg : 0 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by linarith [sq_nonneg (x.fst + x.snd)]
    have hle : r ≤ p.fst + p.snd := by rw [← sq_le_sq₀ hr (by linarith)]; linarith
    rw [← Real.sq_sqrt hnonneg, sq_eq_sq_iff_eq_or_eq_neg] at hsq; exact ⟨hle, hsq⟩
  · have hnonneg : 0 ≤ (p.fst + p.snd) ^ 2 - r ^ 2 := by
      have hsq : r ^ 2 ≤ (p.fst + p.snd) ^ 2 := (sq_le_sq₀ hr (by linarith)).mpr hle; linarith
    rcases hor with h | h <;> rw [h] <;> simp [Real.sq_sqrt hnonneg]

/-- In standard position, in the interior of any half-strip $S$, membership in $K(p, q; r)$ is
equivalent to $(x_1 - \sigma_{p1}\sigma_{p2} p_2)^2 - (x_2 - \sigma_{p1}\sigma_{p2} p_1)^2
= \sigma_{p1}\sigma_{q1} r^2$. -/
theorem mem_cassiniSet_iff_halfStrip_eq {p q : TaxicabPlane}
    (hstd : InStandardPosition (taxicabMidpoint p q) p) {r : ℝ}
    {S : Set TaxicabPlane} (hS : S ∈ halfStrips p q) {x : TaxicabPlane} (hx : x ∈ interior S) :
    x ∈ cassiniSet p q r ↔
      (x.fst - coordSign1 p x * coordSign2 p x * p.snd) ^ 2 -
          (x.snd - coordSign1 p x * coordSign2 p x * p.fst) ^ 2 =
        coordSign1 p x * coordSign1 q x * r ^ 2 := by
  obtain ⟨hp2, hp12, hmin1, hmax1, hmin2, hmax2⟩ := stdPos_min_max hstd
  obtain ⟨hdT, hdB, hdR, hdL⟩ := dist_mul_halfStrips_stdPos hstd x
  have hq1 : q.fst = -p.fst := by rw [stdPos_neg_focus hstd]; simp
  have hxS : x ∈ S := interior_subset hx
  rcases mem_halfStrips_iff.mp hS with rfl | rfl | rfl | rfl
  · rw [interior_halfStripTop, Set.mem_ofPred_eq, hmin1, hmax1, hmax2] at hx
    rw [mem_cassiniSet_iff, hdT hxS, coordSign1_of_lt hx.1.2, coordSign2_of_gt hx.2,
      coordSign1_of_gt (show q.fst < x.fst by linarith [hx.1.1])]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [interior_halfStripLeft, Set.mem_ofPred_eq, hmin1, hmin2, hmax2] at hx
    rw [mem_cassiniSet_iff, hdL hxS, coordSign1_of_lt (by linarith), coordSign2_of_lt hx.2.2,
      coordSign1_of_lt (show x.fst < q.fst by linarith [hx.1])]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [interior_halfStripRight, Set.mem_ofPred_eq, hmax1, hmin2, hmax2] at hx
    rw [mem_cassiniSet_iff, hdR hxS, coordSign1_of_gt hx.1, coordSign2_of_lt hx.2.2,
      coordSign1_of_gt (show q.fst < x.fst by linarith [hx.1])]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  · rw [interior_halfStripBottom, Set.mem_ofPred_eq, hmin1, hmax1, hmin2] at hx
    rw [mem_cassiniSet_iff, hdB hxS, coordSign1_of_lt hx.1.2, coordSign2_of_lt (by linarith),
      coordSign1_of_gt (show q.fst < x.fst by linarith [hx.1.1])]
    exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

end Papers.arxiv_2403_05734
