module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Burkart, Alastair N. Fletcher, Daniel
   A. Nicks, "Interpolating quasiregular power mappings", arXiv:2411.10190,
   https://arxiv.org/abs/2411.10190, DOI: https://doi.org/10.1090/tran/9529. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See Papers/arxiv_2411_10190/README.md. -/

public import PaperLib.Analysis.Quasiregular.ZorichPower
public import Papers.arxiv_2411_10190.ClosingMap
public import Papers.arxiv_2411_10190.SlabExtension

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Sobolev.WeakDeriv.Lipschitz
import TauCeti.MeasureTheory.Measure.Haar.Lipschitz

/-!
# Quasiregular Interpolation Between Spatial Zorich Power Mappings

Formalizes Section 3 (`\label{eq:funcg}`, Theorem 2 `\label{thm:interp}`, Lemma 6 `\label{lem:L1}`)
and Section 4's generalized interpolation (Theorem 7 `\label{thm:interp_gen}`)
of Burkart, Fletcher, and Nicks (*Interpolating quasiregular power mappings*, `arXiv:2411.10190`).
Main declarations: `roundRing`, `nonnegZAxis`, `interpFlaps`, `interpDomainE`, `isCenterSubBeam`,
`closingTarget`, `interpLift`, `interpMapG`, `interpSupportW`, `interpMapP`, `interpDilatation`,
`thm_interp`, `interpMapP_zaxis_homeomorph`, `interpMapP_homeomorph_zaxis`, `interpCoeffNext`,
`interpMapGen`, `thm_interp_gen`. Source: `BFN_interp.tex`
(ll. 120–125, 290–312, 354–422). Source discrepancies: None. -/

@[expose] public section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2411_10190

section PrivateHelpers

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

private lemma norm_sq_fin3 (x : E3) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

private lemma neg_one_zpow_sq (k : ℤ) : ((-1 : ℝ) ^ k) ^ 2 = 1 := by
  rw [← zpow_natCast, ← zpow_mul]
  simpa [mul_comm] using (Even.neg_one_zpow (n := 2 * k) ⟨k, by ring⟩ : (-1 : ℝ) ^ (2 * k) = 1)

private lemma abs_neg_one_zpow (k : ℤ) : |(-1 : ℝ) ^ k| = 1 := by
  rw [abs_zpow, abs_neg, abs_one, one_zpow]

private lemma zorichBeamIdx_eq_of_mem_Ico {k : ℤ} {t : ℝ}
    (h1 : 2 * (k : ℝ) - 1 ≤ t) (h2 : t < 2 * (k : ℝ) + 1) : zorichBeamIdx t = k :=
  Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

private lemma zorichBeamIdx_odd_right (k : ℤ) : zorichBeamIdx (2 * (k : ℝ) + 1) = k + 1 := by
  rw [zorichBeamIdx_def, show (2 * (k : ℝ) + 1 + 1) / 2 = ((k + 1 : ℤ) : ℝ) by push_cast; ring,
    Int.floor_intCast]

private lemma abs_coord_sub_le_dist (x y : E3) (j : Fin 3) : |x j - y j| ≤ dist x y := by
  simpa [dist_eq_norm, Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) j

private lemma mem_beamPrism_self {w : E3} (hw2 : w 2 ∈ Icc (0 : ℝ) 1) :
    w ∈ beamPrism (zorichBeamIdx (w 0)) (zorichBeamIdx (w 1)) :=
  ⟨⟨(zorichBeamIdx_bounds (w 0)).1, (zorichBeamIdx_bounds (w 0)).2.le⟩,
    ⟨(zorichBeamIdx_bounds (w 1)).1, (zorichBeamIdx_bounds (w 1)).2.le⟩, hw2⟩

private lemma zorichMap_add_four_mul (h : ZorichBaseMap) (x : E3) (k l : ℤ) :
    zorichMap h (x + WithLp.toLp 2 ![4 * (k : ℝ), 4 * (l : ℝ), 0]) = zorichMap h x := by
  have hiter : ∀ v : E3, (∀ y, zorichMap h (y + v) = zorichMap h y) →
      ∀ q : ℤ, ∀ y, zorichMap h (y + (q : ℝ) • v) = zorichMap h y := fun v hp q ↦ by
    induction q using Int.induction_on with
    | zero => intro y; simp
    | succ m ih => intro y; rw [Int.cast_add, Int.cast_one, add_smul, one_smul, ← add_assoc, hp, ih]
    | pred m ih => intro y; rw [← ih y, show y + ((-m : ℤ) : ℝ) • v =
        (y + ((-m - 1 : ℤ) : ℝ) • v) + v by push_cast; module, hp]
  rw [show x + WithLp.toLp 2 ![4 * (k : ℝ), 4 * (l : ℝ), 0] =
      (x + (k : ℝ) • WithLp.toLp 2 ![4, 0, 0]) + (l : ℝ) • WithLp.toLp 2 ![0, 4, 0] by
      ext j; fin_cases j <;> simp <;> ring,
    hiter _ (zorichMap_periodic_y h), hiter _ (zorichMap_periodic_x h)]

private lemma zorichReflect_mem_odd_plane_iff (i : Fin 2) (a : ℤ) (y : E3) :
    ((∃ k : ℤ, (zorichReflect i a y) 0 = 2 * (k : ℝ) - 1) ∨
      (∃ l : ℤ, (zorichReflect i a y) 1 = 2 * (l : ℝ) - 1)) ↔
    ((∃ k : ℤ, y 0 = 2 * (k : ℝ) - 1) ∨ (∃ l : ℤ, y 1 = 2 * (l : ℝ) - 1)) := by
  have hiff : ∀ k : ℤ, ∀ t : ℝ,
      (∃ j : ℤ, 2 * (k : ℝ) - t = 2 * (j : ℝ) - 1) ↔ ∃ j : ℤ, t = 2 * (j : ℝ) - 1 := fun k t ↦
    ⟨fun ⟨j, _⟩ ↦ ⟨k - j + 1, by push_cast; linarith⟩,
      fun ⟨j, _⟩ ↦ ⟨k - j + 1, by push_cast; linarith⟩⟩
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp [zorichReflect_apply, hiff]

private lemma zorichGroup_mem_odd_plane_iff {R : E3 ≃ᵃⁱ[ℝ] E3} (hR : R ∈ zorichGroup) (y : E3) :
    ((∃ k : ℤ, (R y) 0 = 2 * (k : ℝ) - 1) ∨ (∃ l : ℤ, (R y) 1 = 2 * (l : ℝ) - 1)) ↔
    ((∃ k : ℤ, y 0 = 2 * (k : ℝ) - 1) ∨ (∃ l : ℤ, y 1 = 2 * (l : ℝ) - 1)) := by
  induction hR using Subgroup.closure_induction generalizing y with
  | mem _ h =>
    rcases h with ⟨i, j, a, b, _, _, rfl⟩
    exact (zorichReflect_mem_odd_plane_iff i a _).trans (zorichReflect_mem_odd_plane_iff j b _)
  | one => rfl
  | mul _ _ _ _ ih₁ ih₂ => simp [AffineIsometryEquiv.coe_mul, ih₁, ih₂]
  | inv R _ ih => simpa using (ih (R⁻¹ y)).symm

private lemma zorichGroup_mem_flapsGridF_iff {R : E3 ≃ᵃⁱ[ℝ] E3} (hR : R ∈ zorichGroup) (y : E3) :
    R y ∈ flapsGridF ↔ y ∈ flapsGridF := by
  simp only [mem_flapsGridF_iff, zorichGroup_mem_odd_plane_iff hR, zorichGroup_third_eq hR]

private lemma zorichReflect_fix_of_eq (i : Fin 2) {a : ℝ} {w : E3} (h : w i.castSucc = a) :
    zorichReflect i a w = w := by
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    (simp at h; ext j; fin_cases j <;> simp [zorichReflect_apply, h]; ring)

private lemma lipschitz_grid_1D {g : ℝ → E3} {C : ℝ≥0}
    (hg : ∀ k : ℤ, ∀ s ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1),
      ∀ t ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1), dist (g s) (g t) ≤ (C : ℝ) * |s - t|)
    (s t : ℝ) : dist (g s) (g t) ≤ (C : ℝ) * |s - t| := by
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm]; exact this t s (le_of_not_ge hst)
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
  suffices hstep : ∀ N : ℕ, ∀ a b : ℝ, a ≤ b → zorichBeamIdx b - zorichBeamIdx a ≤ (N : ℤ) →
      dist (g a) (g b) ≤ (C : ℝ) * (b - a) from
    hstep (zorichBeamIdx t - zorichBeamIdx s).toNat s t hst (Int.self_le_toNat _)
  intro N; induction N with
  | zero =>
    intro a b hab hN; have heq : zorichBeamIdx a = zorichBeamIdx b :=
      le_antisymm (Int.floor_mono (by linarith)) (by omega)
    have ha := zorichBeamIdx_bounds a; have hb := heq ▸ zorichBeamIdx_bounds b
    have h0 := hg (zorichBeamIdx a) a ⟨ha.1, ha.2.le⟩ b ⟨hb.1, hb.2.le⟩
    rwa [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at h0
  | succ N ih =>
    intro a b hab hN
    by_cases hle0 : zorichBeamIdx b - zorichBeamIdx a ≤ (N : ℤ)
    · exact ih a b hab hle0
    set k := zorichBeamIdx a; let m : ℝ := 2 * (k : ℝ) + 1
    have ha := zorichBeamIdx_bounds a; have hb := zorichBeamIdx_bounds b; have hmb : m ≤ b := by
      have : (k : ℝ) + 1 ≤ (zorichBeamIdx b : ℝ) := by exact_mod_cast (by omega : k + 1 ≤ _)
      linarith [hb.1]
    have h1 := hg k a ⟨ha.1, ha.2.le⟩ m ⟨by linarith, le_rfl⟩
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha.2.le)] at h1
    have h2 := ih m b hmb (by rw [zorichBeamIdx_odd_right k]; omega)
    linarith [dist_triangle (g a) (g m) (g b)]

private lemma lipschitzOnWith_of_grid_beams {f : E3 → E3} {a b : ℝ} {C : ℝ≥0}
    (hbeam : ∀ n m : ℤ, LipschitzOnWith C f
      {x : E3 | x 0 ∈ Icc (2 * (n : ℝ) - 1) (2 * (n : ℝ) + 1) ∧
        x 1 ∈ Icc (2 * (m : ℝ) - 1) (2 * (m : ℝ) + 1) ∧ x 2 ∈ Icc a b}) :
    LipschitzOnWith (3 * C) f {x : E3 | x 2 ∈ Icc a b} := by
  rw [lipschitzOnWith_iff_dist_le_mul]; intro x hx y hy
  let p₁ : E3 := WithLp.toLp 2 ![y 0, x 1, x 2]; let p₂ : E3 := WithLp.toLp 2 ![y 0, y 1, x 2]
  have hdist : ∀ (u v : E3) (j : Fin 3), (∀ i, i ≠ j → u i = v i) → dist u v = |u j - v j| := by
    intro u v j hj; refine (sq_eq_sq₀ dist_nonneg (abs_nonneg _)).mp ?_
    rw [dist_eq_norm, norm_sq_fin3, sq_abs]; fin_cases j <;> simp_all
  have hm := zorichBeamIdx_bounds (x 1); have hn := zorichBeamIdx_bounds (y 0)
  have hmy := zorichBeamIdx_bounds (y 1)
  have hd1' : dist (f x) (f p₁) ≤ (C : ℝ) * |x 0 - y 0| := by
    rw [show x = WithLp.toLp 2 ![x 0, x 1, x 2] by ext j; fin_cases j <;> rfl]
    refine lipschitz_grid_1D (g := fun s ↦ f (WithLp.toLp 2 ![s, x 1, x 2]))
      (fun k s hs t ht ↦ ((hbeam k (zorichBeamIdx (x 1))).dist_le_mul
        (WithLp.toLp 2 ![s, x 1, x 2]) ⟨hs, ⟨hm.1, hm.2.le⟩, hx⟩
        (WithLp.toLp 2 ![t, x 1, x 2]) ⟨ht, ⟨hm.1, hm.2.le⟩, hx⟩).trans_eq ?_) (x 0) (y 0)
    rw [hdist _ _ 0 fun i hi ↦ by fin_cases i <;> simp_all]; rfl
  have hd2' : dist (f p₁) (f p₂) ≤ (C : ℝ) * |x 1 - y 1| := by
    refine lipschitz_grid_1D (g := fun s ↦ f (WithLp.toLp 2 ![y 0, s, x 2]))
      (fun k s hs t ht ↦ ((hbeam (zorichBeamIdx (y 0)) k).dist_le_mul
        (WithLp.toLp 2 ![y 0, s, x 2]) ⟨⟨hn.1, hn.2.le⟩, hs, hx⟩
        (WithLp.toLp 2 ![y 0, t, x 2]) ⟨⟨hn.1, hn.2.le⟩, ht, hx⟩).trans_eq ?_) (x 1) (y 1)
    rw [hdist _ _ 1 fun i hi ↦ by fin_cases i <;> simp_all]; rfl
  have hd3' : dist (f p₂) (f y) ≤ (C : ℝ) * |x 2 - y 2| := by
    refine ((hbeam (zorichBeamIdx (y 0)) (zorichBeamIdx (y 1))).dist_le_mul p₂
      ⟨⟨hn.1, hn.2.le⟩, ⟨hmy.1, hmy.2.le⟩, hx⟩ y
      ⟨⟨hn.1, hn.2.le⟩, ⟨hmy.1, hmy.2.le⟩, hy⟩).trans_eq ?_
    rw [hdist p₂ y 2 fun i hi ↦ by dsimp [p₂]; fin_cases i <;> simp_all]; rfl
  have := (dist_triangle (f x) (f p₁) (f y)).trans
    (add_le_add le_rfl (dist_triangle (f p₁) (f p₂) (f y)))
  push_cast; nlinarith [abs_coord_sub_le_dist x y 0, abs_coord_sub_le_dist x y 1,
    abs_coord_sub_le_dist x y 2, C.coe_nonneg]

private lemma lipschitzOnWith_congr {f g : E3 → E3} {S : Set E3} {K : ℝ≥0}
    (h : LipschitzOnWith K g S) (heq : EqOn f g S) : LipschitzOnWith K f S :=
  lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ by
    rw [heq hx, heq hy]; exact h.dist_le_mul x hx y hy

private lemma exists_lipschitzOnWith_zorichMap_beam (h : ZorichBaseMap) :
    ∃ LZ : ℝ≥0, ∀ p q : ℤ, LipschitzOnWith LZ (zorichMap h)
      {y : E3 | y 0 ∈ Icc (2 * (p : ℝ) - 1) (2 * (p : ℝ) + 1) ∧
        y 1 ∈ Icc (2 * (q : ℝ) - 1) (2 * (q : ℝ) + 1) ∧ y 2 ∈ Icc (0 : ℝ) 3} := by
  obtain ⟨LZ, hLZ⟩ := ((locallyLipschitzOn_zorichMap h).mono
    (subset_univ _)).exists_lipschitzOnWith_of_compact (isCompact_closedBall (0 : E3) 6)
  refine ⟨LZ, fun p q ↦ lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  let k : ℤ := p / 2; let l : ℤ := q / 2
  let v : E3 := WithLp.toLp 2 ![4 * ((-k : ℤ) : ℝ), 4 * ((-l : ℤ) : ℝ), 0]
  have hmem : ∀ z : E3, z 0 ∈ Icc (2 * (p : ℝ) - 1) (2 * (p : ℝ) + 1) →
      z 1 ∈ Icc (2 * (q : ℝ) - 1) (2 * (q : ℝ) + 1) → z 2 ∈ Icc (0 : ℝ) 3 →
      z + v ∈ closedBall (0 : E3) 6 := fun z hz0 hz1 hz2 ↦ by
    have h3 : ∀ a : ℤ, ∀ t ∈ Icc (2 * (a : ℝ) - 1) (2 * (a : ℝ) + 1),
        |t + 4 * ((-(a / 2) : ℤ) : ℝ)| ≤ 3 := fun a t ht ↦ by
      have h1 : 2 * ((a / 2 : ℤ) : ℝ) ≤ (a : ℝ) := by exact_mod_cast (by omega : 2 * (a / 2) ≤ a)
      have h2 : (a : ℝ) ≤ 2 * ((a / 2 : ℤ) : ℝ) + 1 := by
        exact_mod_cast (by omega : a ≤ 2 * (a / 2) + 1)
      exact abs_le.mpr ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩
    have h0 : |(z + v) 0| ≤ 3 := by simpa [v, k] using h3 p _ hz0
    have h1 : |(z + v) 1| ≤ 3 := by simpa [v, l] using h3 q _ hz1
    have h2 : |(z + v) 2| ≤ 3 :=
      abs_le.mpr ⟨by simp [v]; linarith [hz2.1], by simp [v]; linarith [hz2.2]⟩
    rw [mem_closedBall_zero_iff]
    nlinarith [norm_sq_fin3 (z + v), norm_nonneg (z + v), sq_abs ((z + v) 0), sq_abs ((z + v) 1),
      sq_abs ((z + v) 2), abs_nonneg ((z + v) 0), abs_nonneg ((z + v) 1), abs_nonneg ((z + v) 2)]
  rw [← zorichMap_add_four_mul h x (-k) (-l), ← zorichMap_add_four_mul h y (-k) (-l)]
  exact (hLZ.dist_le_mul (x + v) (hmem x hx.1 hx.2.1 hx.2.2)
    (y + v) (hmem y hy.1 hy.2.1 hy.2.2)).trans_eq (by rw [dist_add_right])

end PrivateHelpers

section DomainsAndSets
/-- Closed round ring $A(r, s) = \{x \in \mathbb{R}^3 : r \le \lVert x \rVert \le s\}$. -/
def roundRing (r s : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ s}
/-- Definitional equation for `roundRing`. -/
lemma roundRing_def (r s : ℝ) : roundRing r s = {x | r ≤ ‖x‖ ∧ ‖x‖ ≤ s} := rfl
/-- Membership characterization for `roundRing`. -/
@[simp, grind =] lemma mem_roundRing_iff {r s : ℝ} {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ roundRing r s ↔ r ≤ ‖x‖ ∧ ‖x‖ ≤ s := Iff.rfl
/-- Every closed round ring `roundRing r s` is closed. -/
theorem isClosed_roundRing (r s : ℝ) : IsClosed (roundRing r s) :=
  (isClosed_le continuous_const continuous_norm).inter
    (isClosed_le continuous_norm continuous_const)
/-- Every closed round ring `roundRing r s` is compact. -/
theorem isCompact_roundRing (r s : ℝ) : IsCompact (roundRing r s) :=
  (isCompact_closedBall (0 : E3) s).of_isClosed_subset (isClosed_roundRing r s)
    fun _ hx ↦ mem_closedBall_zero_iff.mpr hx.2
/-- Explicit characterization of the interior of `roundRing r s` for $r > 0$. -/
theorem interior_roundRing {r s : ℝ} (hr : 0 < r) :
    interior (roundRing r s) = {x : EuclideanSpace ℝ (Fin 3) | r < ‖x‖ ∧ ‖x‖ < s} := by
  refine Subset.antisymm ?_ (interior_maximal (fun _ h ↦ ⟨h.1.le, h.2.le⟩)
    ((isOpen_lt continuous_const continuous_norm).inter
      (isOpen_lt continuous_norm continuous_const)))
  intro x hx; obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp isOpen_interior x hx
  have hnx : 0 < ‖x‖ := hr.trans_le (interior_subset hx).1
  let t : ℝ := min (ε / 2) (‖x‖ / 2); have ht0 : 0 < t := lt_min (half_pos hε) (half_pos hnx)
  have hsc : ∀ c : ℝ, |c - 1| * ‖x‖ < ε → 0 < c → c * ‖x‖ ∈ Icc r s := fun c hce hc ↦ by
    have hm : c • x ∈ roundRing r s := interior_subset <| hball <| by
      rw [mem_ball, dist_eq_norm, show c • x - x = (c - 1) • x by module, norm_smul,
        Real.norm_eq_abs]; exact hce
    rwa [mem_roundRing_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hc] at hm
  have hdiv : |t / ‖x‖| * ‖x‖ < ε := by
    rw [abs_of_pos (div_pos ht0 hnx), div_mul_cancel₀ _ hnx.ne']
    exact (min_le_left _ _).trans_lt (half_lt_self hε)
  have h1 := (hsc (1 - t / ‖x‖) (by rwa [sub_sub_cancel_left, abs_neg])
    (sub_pos.mpr ((div_lt_one hnx).mpr ((min_le_right _ _).trans_lt (half_lt_self hnx))))).1
  have h2 := (hsc (1 + t / ‖x‖) (by rwa [add_sub_cancel_left])
    (add_pos zero_lt_one (div_pos ht0 hnx))).2
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hnx.ne'] at h1
  rw [add_mul, one_mul, div_mul_cancel₀ _ hnx.ne'] at h2; exact ⟨by linarith, by linarith⟩
/-- The non-negative vertical half-axis $L = \{(0, 0, t) : t \ge 0\} \subset \mathbb{R}^3$. -/
def nonnegZAxis : Set (EuclideanSpace ℝ (Fin 3)) := {x | x 0 = 0 ∧ x 1 = 0 ∧ 0 ≤ x 2}
/-- Definitional equation for `nonnegZAxis`. -/
lemma nonnegZAxis_def : nonnegZAxis = {x | x 0 = 0 ∧ x 1 = 0 ∧ 0 ≤ x 2} := rfl
/-- Membership characterization for `nonnegZAxis`. -/
@[simp, grind =] lemma mem_nonnegZAxis_iff {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ nonnegZAxis ↔ x 0 = 0 ∧ x 1 = 0 ∧ 0 ≤ x 2 := Iff.rfl
/-- Image flaps $\mathcal{Z}_h(\frac{1}{d} F)$ attached to the unit sphere. -/
noncomputable def interpFlaps (h : ZorichBaseMap) (d : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  zorichMap h '' (((d : ℝ)⁻¹ • ·) '' flapsGridF)
/-- Definitional equation for `interpFlaps`. -/
lemma interpFlaps_def (h : ZorichBaseMap) (d : ℕ) :
    interpFlaps h d = zorichMap h '' (((d : ℝ)⁻¹ • ·) '' flapsGridF) := rfl
/-- Membership characterization for `interpFlaps` when $d > 0$. -/
lemma mem_interpFlaps_iff {h : ZorichBaseMap} {d : ℕ} (hd : 0 < d) {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ interpFlaps h d ↔ ∃ y, zorichMap h y = x ∧ (d : ℝ) • y ∈ flapsGridF := by
  have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  refine ⟨by rintro ⟨_, ⟨w, hw, rfl⟩, rfl⟩; exact ⟨_, rfl, by rwa [smul_inv_smul₀ hd_ne]⟩, ?_⟩
  rintro ⟨y, rfl, hy⟩
  exact ⟨(d : ℝ)⁻¹ • ((d : ℝ) • y), ⟨_, hy, rfl⟩, congrArg _ (inv_smul_smul₀ hd_ne y)⟩
/-- Strong-automorphy invariance: for odd $d$, $\mathcal{Z}_h(y) \in \mathcal{Z}_h(\frac{1}{d} F)$
iff $d y \in F$. -/
lemma zorichMap_mem_interpFlaps_iff (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    (y : EuclideanSpace ℝ (Fin 3)) :
    zorichMap h y ∈ interpFlaps h d ↔ (d : ℝ) • y ∈ flapsGridF := by
  rw [mem_interpFlaps_iff hd.pos]; refine ⟨fun ⟨y', hy', hF⟩ ↦ ?_, fun hF ↦ ⟨y, rfl, hF⟩⟩
  obtain ⟨R, hR, rfl⟩ := (zorichMap_eq_iff_exists_zorichGroup h).mp hy'.symm
  obtain ⟨R', hR', hconj⟩ := zorichGroup_conj_odd_nat_smul hd hR
  rwa [hconj y', zorichGroup_mem_flapsGridF_iff hR']
/-- Slit round ring $E = A(1, e^{1/d}) \setminus \mathcal{Z}_h(\frac{1}{d} F)$. -/
noncomputable def interpDomainE (h : ZorichBaseMap) (d : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  roundRing 1 (Real.exp (1 / (d : ℝ))) \ interpFlaps h d
/-- Definitional equation for `interpDomainE`. -/
lemma interpDomainE_def (h : ZorichBaseMap) (d : ℕ) :
    interpDomainE h d = roundRing 1 (Real.exp (1 / (d : ℝ))) \ interpFlaps h d := rfl
/-- Membership characterization for `interpDomainE`. -/
@[simp, grind =] lemma mem_interpDomainE_iff {h : ZorichBaseMap} {d : ℕ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ interpDomainE h d ↔ x ∈ roundRing 1 (Real.exp (1 / (d : ℝ))) ∧ x ∉ interpFlaps h d :=
  Iff.rfl
/-- Lift characterization of `interpDomainE`: for odd $d$, $\mathcal{Z}_h(y) \in E$ iff
$d y \in (\mathbb{R}^2 \times [0, 1]) \setminus F$. -/
lemma zorichMap_mem_interpDomainE_iff (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    (y : EuclideanSpace ℝ (Fin 3)) :
    zorichMap h y ∈ interpDomainE h d ↔ (d : ℝ) • y ∈ slabDomain := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  simp only [mem_interpDomainE_iff, mem_roundRing_iff, norm_zorichMap, Real.one_le_exp_iff,
    Real.exp_le_exp, zorichMap_mem_interpFlaps_iff h hd, mem_slabDomain_iff, mem_Icc,
    PiLp.smul_apply, smul_eq_mul]
  exact and_congr ⟨fun ⟨h0, h1⟩ ↦ ⟨mul_nonneg hd_pos.le h0, (le_div_iff₀' hd_pos).mp h1⟩,
    fun ⟨h0, h1⟩ ↦ ⟨nonneg_of_mul_nonneg_right h0 hd_pos, (le_div_iff₀' hd_pos).mpr h1⟩⟩ Iff.rfl

private lemma mem_Icc_of_smul_slab {d : ℕ} (hd : 0 < d) {y : E3} (hy : (d : ℝ) • y ∈ slabDomain) :
    y 2 ∈ Icc (0 : ℝ) (1 / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  exact ⟨nonneg_of_mul_nonneg_right hy.1.1 hd_pos, (le_div_iff₀' hd_pos).mpr hy.1.2⟩

end DomainsAndSets

section ClosingTargetAndLift
/-- Central sub-beam predicate: both horizontal Zorich beam indices of $y$ are multiples of $3$. -/
def isCenterSubBeam (y : EuclideanSpace ℝ (Fin 3)) : Prop :=
  3 ∣ zorichBeamIdx (y 0) ∧ 3 ∣ zorichBeamIdx (y 1)
/-- Definitional equation for `isCenterSubBeam`. -/
lemma isCenterSubBeam_def (y : EuclideanSpace ℝ (Fin 3)) :
    isCenterSubBeam y = (3 ∣ zorichBeamIdx (y 0) ∧ 3 ∣ zorichBeamIdx (y 1)) := rfl
/-- Characterization of `isCenterSubBeam`. -/
@[simp, grind =] lemma isCenterSubBeam_iff {y : EuclideanSpace ℝ (Fin 3)} :
    isCenterSubBeam y ↔ 3 ∣ zorichBeamIdx (y 0) ∧ 3 ∣ zorichBeamIdx (y 1) := Iff.rfl
/-- Target closing composite on $\mathbb{R}^2 \times [0, 3]$: $\mathcal{Z}_h(y)$ on central
sub-beams and $(\beta \circ \mathcal{Z}_h)(y)$ on outer sub-beams. -/
noncomputable def closingTarget (h : ZorichBaseMap) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  if 3 ∣ zorichBeamIdx (y 0) ∧ 3 ∣ zorichBeamIdx (y 1) then zorichMap h y
  else closingBeta (zorichMap h y)
/-- Definitional equation for `closingTarget`. -/
lemma closingTarget_def (h : ZorichBaseMap) (y : EuclideanSpace ℝ (Fin 3)) :
    closingTarget h y = if 3 ∣ zorichBeamIdx (y 0) ∧ 3 ∣ zorichBeamIdx (y 1) then zorichMap h y
      else closingBeta (zorichMap h y) := rfl
/-- On any odd vertical plane in $\{y_2 \ge 0\}$, $(\mathcal{Z}_h y)_2 = 0$,
`closingBeta (zorichMap h y) = zorichMap h y`, and `closingTarget h y = zorichMap h y`. -/
theorem closingTarget_eq_zorichMap_of_odd_plane (h : ZorichBaseMap)
    {y : EuclideanSpace ℝ (Fin 3)} (hy2 : 0 ≤ y 2)
    (hodd : (∃ k : ℤ, y 0 = 2 * (k : ℝ) - 1) ∨ (∃ l : ℤ, y 1 = 2 * (l : ℝ) - 1)) :
    (zorichMap h y) 2 = 0 ∧ closingBeta (zorichMap h y) = zorichMap h y ∧
      closingTarget h y = zorichMap h y := by
  have hf : ∀ (k : ℤ) {t : ℝ}, t = 2 * (k : ℝ) - 1 → |zorichFold1D t| = 1 := fun k t ht ↦ by
    rw [ht, zorichFold1D_of_mem_Icc (k := k) ⟨le_rfl, by linarith⟩, abs_mul, abs_neg_one_zpow,
      one_mul]; norm_num
  have hmax : max |zorichFold2D y 0| |zorichFold2D y 1| = 1 :=
    le_antisymm (max_le (abs_le.mpr (zorichFold1D_mem_Icc _)) (abs_le.mpr (zorichFold1D_mem_Icc _)))
      (hodd.elim (fun ⟨k, hk⟩ ↦ (hf k hk : |zorichFold2D y 0| = 1) ▸ le_max_left _ _)
        (fun ⟨l, hl⟩ ↦ (hf l hl : |zorichFold2D y 1| = 1) ▸ le_max_right _ _))
  have hZ2 : (zorichMap h y) 2 = 0 := by
    simp [zorichMap_def, (h.equator_iff _ (zorichFold2D_mem y)).mpr hmax]
  have hβ : closingBeta (zorichMap h y) = zorichMap h y :=
    closingBeta_eq_id_of_notMem_X (by rw [norm_zorichMap]; exact Real.one_le_exp hy2)
      (fun hx ↦ closingSupportX_disjoint_z_eq_zero hx hZ2)
  exact ⟨hZ2, hβ, by rw [closingTarget_def]; split_ifs <;> [rfl; exact hβ]⟩

private lemma closingTarget_eq_of_beam_aux (h : ZorichBaseMap) {p q : ℤ} {y : E3}
    (hy0 : y 0 ∈ Icc (2 * (p : ℝ) - 1) (2 * (p : ℝ) + 1))
    (hy1 : y 1 ∈ Icc (2 * (q : ℝ) - 1) (2 * (q : ℝ) + 1)) (hy2 : 0 ≤ y 2) :
    closingTarget h y = if 3 ∣ p ∧ 3 ∣ q then zorichMap h y else closingBeta (zorichMap h y) := by
  have hodd := fun ho ↦ closingTarget_eq_zorichMap_of_odd_plane h hy2 ho
  rcases hy0.2.lt_or_eq with h0 | _
  · rcases hy1.2.lt_or_eq with h1 | _
    · rw [closingTarget_def, zorichBeamIdx_eq_of_mem_Ico hy0.1 h0,
        zorichBeamIdx_eq_of_mem_Ico hy1.1 h1]
    · obtain ⟨_, hβ, hct⟩ := hodd (Or.inr ⟨q + 1, by push_cast; linarith⟩); rw [hct, hβ, ite_self]
  · obtain ⟨_, hβ, hct⟩ := hodd (Or.inl ⟨p + 1, by push_cast; linarith⟩); rw [hct, hβ, ite_self]
/-- On any closed central sub-beam ($3 \mid p \land 3 \mid q$), `closingTarget h = zorichMap h`. -/
lemma closingTarget_eq_zorichMap_of_center_beam (h : ZorichBaseMap) {p q : ℤ}
    (hp : 3 ∣ p) (hq : 3 ∣ q) {y : EuclideanSpace ℝ (Fin 3)}
    (hy0 : y 0 ∈ Icc (2 * (p : ℝ) - 1) (2 * (p : ℝ) + 1))
    (hy1 : y 1 ∈ Icc (2 * (q : ℝ) - 1) (2 * (q : ℝ) + 1)) (hy2 : 0 ≤ y 2) :
    closingTarget h y = zorichMap h y := by
  rw [closingTarget_eq_of_beam_aux h hy0 hy1 hy2, ite_eq_left ⟨hp, hq⟩]
/-- On any closed outer sub-beam ($\neg(3 \mid p \land 3 \mid q)$),
`closingTarget h = closingBeta ∘ zorichMap h`. -/
lemma closingTarget_eq_closingBeta_of_outer_beam (h : ZorichBaseMap) {p q : ℤ}
    (hnot : ¬ (3 ∣ p ∧ 3 ∣ q)) {y : EuclideanSpace ℝ (Fin 3)}
    (hy0 : y 0 ∈ Icc (2 * (p : ℝ) - 1) (2 * (p : ℝ) + 1))
    (hy1 : y 1 ∈ Icc (2 * (q : ℝ) - 1) (2 * (q : ℝ) + 1)) (hy2 : 0 ≤ y 2) :
    closingTarget h y = closingBeta (zorichMap h y) := by
  rw [closingTarget_eq_of_beam_aux h hy0 hy1 hy2, ite_eq_right hnot]
/-- `closingTarget h` is invariant under every $R' \in G$ preserving `isCenterSubBeam` off odd
vertical planes. -/
theorem closingTarget_comp_zorichGroup (h : ZorichBaseMap)
    {R' : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)} (hR' : R' ∈ zorichGroup)
    (hdiv : ∀ y : EuclideanSpace ℝ (Fin 3),
      (∀ k : ℤ, y 0 ≠ 2 * (k : ℝ) - 1 ∧ y 1 ≠ 2 * (k : ℝ) - 1) →
      ((3 ∣ zorichBeamIdx ((R' y) 0) ∧ 3 ∣ zorichBeamIdx ((R' y) 1)) ↔
        (3 ∣ zorichBeamIdx (y 0) ∧ 3 ∣ zorichBeamIdx (y 1))))
    {y : EuclideanSpace ℝ (Fin 3)} (hy2 : 0 ≤ y 2) :
    closingTarget h (R' y) = closingTarget h y := by
  by_cases hodd : (∃ k : ℤ, y 0 = 2 * (k : ℝ) - 1) ∨ (∃ l : ℤ, y 1 = 2 * (l : ℝ) - 1)
  · have hodd' := (zorichGroup_mem_odd_plane_iff hR' y).mpr hodd
    rw [(closingTarget_eq_zorichMap_of_odd_plane h (by rwa [zorichGroup_third_eq hR']) hodd').2.2,
      (closingTarget_eq_zorichMap_of_odd_plane h hy2 hodd).2.2, zorichMap_comp_zorichGroup h hR']
  · rw [closingTarget_def, closingTarget_def, zorichMap_comp_zorichGroup h hR',
      if_congr (hdiv y fun k ↦ ⟨fun h0 ↦ hodd (Or.inl ⟨k, h0⟩), fun h1 ↦ hodd (Or.inr ⟨k, h1⟩)⟩)
        rfl rfl]
/-- Norm bound $\lVert \text{closingTarget}_h(y) \rVert \le e^3$ on $\mathbb{R}^2 \times [0, 3]$. -/
theorem closingTarget_norm_le_exp_three (h : ZorichBaseMap) {y : EuclideanSpace ℝ (Fin 3)}
    (hy0 : 0 ≤ y 2) (hy3 : y 2 ≤ 3) : ‖closingTarget h y‖ ≤ Real.exp 3 := by
  have h1 : 1 ≤ ‖zorichMap h y‖ := by rw [norm_zorichMap]; exact Real.one_le_exp hy0
  have h2 : ‖zorichMap h y‖ ≤ Real.exp 3 := by rw [norm_zorichMap]; exact Real.exp_le_exp.mpr hy3
  rw [closingTarget_def]; split_ifs
  · exact h2
  · exact closingBeta_norm_le_exp_three h1 h2
/-- `closingTarget h` is globally Lipschitz on $\mathbb{R}^2 \times [0, 3]$. -/
theorem lipschitzOnWith_closingTarget (h : ZorichBaseMap) :
    ∃ L : ℝ≥0, LipschitzOnWith L (closingTarget h) {y | y 2 ∈ Icc (0 : ℝ) 3} := by
  obtain ⟨LZ, hLZ⟩ := exists_lipschitzOnWith_zorichMap_beam h
  refine ⟨3 * (3 * LZ), lipschitzOnWith_of_grid_beams fun p q ↦ ?_⟩; by_cases hcen : 3 ∣ p ∧ 3 ∣ q
  · exact lipschitzOnWith_congr
      ((hLZ p q).weaken (le_mul_of_one_le_left LZ.coe_nonneg (by norm_num)))
      fun _ hy ↦ closingTarget_eq_zorichMap_of_center_beam h hcen.1 hcen.2 hy.1 hy.2.1 hy.2.2.1
  · exact lipschitzOnWith_congr (lipschitzOnWith_closingBeta.comp (hLZ p q) fun y hy ↦ by
        change 1 ≤ ‖zorichMap h y‖; rw [norm_zorichMap]; exact Real.one_le_exp hy.2.2.1)
      fun _ hy ↦ closingTarget_eq_closingBeta_of_outer_beam h hcen hy.1 hy.2.1 hy.2.2.1
/-- Slab-level interpolation lift $\widetilde{P}_h = \text{closingTarget}_h \circ \alpha$ on
$\mathbb{R}^2 \times [0, 1]$. -/
noncomputable def interpLift (h : ZorichBaseMap) (w : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := closingTarget h (alphaSlab w)
/-- Definitional equation for `interpLift`. -/
lemma interpLift_def (h : ZorichBaseMap) (w : EuclideanSpace ℝ (Fin 3)) :
    interpLift h w = closingTarget h (alphaSlab w) := rfl
/-- Beam-independence of `interpLift`: on every closed beam `beamPrism n m`,
`interpLift h` agrees with `closingTarget h ∘ alphaBeam n m`. -/
theorem interpLift_eq_alphaBeam (h : ZorichBaseMap) {n m : ℤ} {w : EuclideanSpace ℝ (Fin 3)}
    (hw : w ∈ beamPrism n m) : interpLift h w = closingTarget h (alphaBeam n m w) := by
  by_cases hz_hi : 1 / 2 ≤ w 2
  · rw [interpLift_def, alphaSlab_eq_alphaBeam_of_mem hw (Or.inr hz_hi)]
  push Not at hz_hi
  by_cases hlt : w 0 < 2 * (n : ℝ) + 1 ∧ w 1 < 2 * (m : ℝ) + 1
  · rw [interpLift_def, alphaSlab_eq_alphaBeam_of_mem hw (Or.inl hlt)]
  set n' := zorichBeamIdx (w 0); set m' := zorichBeamIdx (w 1)
  have hw' := mem_beamPrism_self hw.2.2
  have hbd : w 0 = 2 * (n : ℝ) + 1 ∨ w 1 = 2 * (m : ℝ) + 1 := (not_and_or.mp hlt).imp
    (fun h0 ↦ le_antisymm hw.1.2 (not_lt.mp h0)) (fun h1 ↦ le_antisymm hw.2.1.2 (not_lt.mp h1))
  rcases hw.2.2.1.eq_or_lt with hz0 | hz_pos
  · have hbase : ∀ a b : ℤ, w ∈ beamPrism a b →
        closingTarget h (alphaBeam a b w) = zorichMap h w := fun a b hab ↦ by
      have hba := alphaBeam_base hab hz0.symm
      have hodd : (∃ k : ℤ, (alphaBeam a b w) 0 = 2 * (k : ℝ) - 1) ∨
          (∃ l : ℤ, (alphaBeam a b w) 1 = 2 * (l : ℝ) - 1) := by
        rw [hba]; exact hbd.imp (fun h0 ↦ ⟨n + 2 * a + 1, by simp [h0]; ring⟩)
          (fun h1 ↦ ⟨m + 2 * b + 1, by simp [h1]; ring⟩)
      rw [(closingTarget_eq_zorichMap_of_odd_plane h (by rw [hba]; rfl) hodd).2.2,
        show alphaBeam a b w = w + WithLp.toLp 2 ![4 * (a : ℝ), 4 * (b : ℝ), 0] by
          rw [hba]; ext j; fin_cases j <;> simp [hz0.symm], zorichMap_add_four_mul]
    rw [interpLift_def, alphaSlab_def, hbase n' m' hw', hbase n m hw]
  · have hidx : ∀ (k : ℤ) (t : ℝ), t ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) →
        zorichBeamIdx t = k ∨ (t = 2 * (k : ℝ) + 1 ∧ zorichBeamIdx t = k + 1) := fun k t ht ↦
      ht.2.lt_or_eq.imp (zorichBeamIdx_eq_of_mem_Ico ht.1)
        (fun h ↦ ⟨h, (congrArg zorichBeamIdx h).trans (zorichBeamIdx_odd_right k)⟩)
    have hface : |w 0 - 2 * (n : ℝ)| = 1 ∨ |w 1 - 2 * (m : ℝ)| = 1 :=
      hbd.imp (fun h0 ↦ by rw [h0]; norm_num) (fun h1 ↦ by rw [h1]; norm_num)
    have hface' : |w 0 - 2 * (n' : ℝ)| = 1 ∨ |w 1 - 2 * (m' : ℝ)| = 1 :=
      hbd.imp (fun h0 ↦ by simp [n', h0, zorichBeamIdx_odd_right]; ring_nf; norm_num)
        (fun h1 ↦ by simp [m', h1, zorichBeamIdx_odd_right]; ring_nf; norm_num)
    have hnorm1 : ‖zorichMap h (alphaBeam n m w)‖ = 1 := by
      rw [norm_zorichMap, alphaBeam_flap_z_eq_zero hw hface hz_hi.le, Real.exp_zero]
    rw [interpLift_def, alphaSlab_def, closingTarget_def, closingTarget_def,
      ite_eq_right (alphaBeam_flap_not_dvd_three hw' hface' hz_pos hz_hi),
      ite_eq_right (alphaBeam_flap_not_dvd_three hw hface hz_pos hz_hi)]
    change closingBeta (zorichMap h (alphaBeam n' m' w)) =
      closingBeta (zorichMap h (alphaBeam n m w))
    have h3 : Odd (3 : ℤ) := ⟨1, by ring⟩
    have href0 : ∀ a b : ℤ, w 0 = 2 * (a : ℝ) + 1 →
        zorichMap h (alphaBeam (a + 1) b w) = reflectZ (zorichMap h (alphaBeam a b w)) := by
      intro a b h0; have hc : Odd (2 * a + 1 : ℤ) := ⟨a, by ring⟩
      have hab := alphaBeam_reflect_odd a b 0 hc w
      rw [zorichReflect_fix_of_eq 0 (a := ((2 * a + 1 : ℤ) : ℝ)) (by push_cast; exact h0)] at hab
      simpa [show 2 * a + 1 - a = a + 1 by omega] using
        (congrArg (zorichMap h) hab).trans (zorichMap_reflect_odd h 0 (h3.mul hc) (alphaBeam a b w))
    have href1 : ∀ a b : ℤ, w 1 = 2 * (b : ℝ) + 1 →
        zorichMap h (alphaBeam a (b + 1) w) = reflectZ (zorichMap h (alphaBeam a b w)) := by
      intro a b h1; have hc : Odd (2 * b + 1 : ℤ) := ⟨b, by ring⟩
      have hab := alphaBeam_reflect_odd a b 1 hc w
      rw [zorichReflect_fix_of_eq 1 (a := ((2 * b + 1 : ℤ) : ℝ)) (by push_cast; exact h1)] at hab
      simpa [show 2 * b + 1 - b = b + 1 by omega] using
        (congrArg (zorichMap h) hab).trans (zorichMap_reflect_odd h 1 (h3.mul hc) (alphaBeam a b w))
    rcases hidx n (w 0) hw.1 with hn' | ⟨h0, hn'⟩ <;>
      rcases hidx m (w 1) hw.2.1 with hm' | ⟨h1, hm'⟩
    · rw [show n' = n from hn', show m' = m from hm']
    · rw [show n' = n from hn', show m' = m + 1 from hm', href1 n m h1]
      exact (closingBeta_reflect_z hnorm1).symm
    · rw [show n' = n + 1 from hn', show m' = m from hm', href0 n m h0]
      exact (closingBeta_reflect_z hnorm1).symm
    · rw [show n' = n + 1 from hn', show m' = m + 1 from hm', href1 (n + 1) m h1, href0 n m h0,
        reflectZ_involutive]
/-- `interpLift h` is invariant under `zorichGroup` on $\mathbb{R}^2 \times [0, 1]$. -/
theorem interpLift_zorichGroup (h : ZorichBaseMap)
    {R : EuclideanSpace ℝ (Fin 3) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 3)} (hR : R ∈ zorichGroup)
    {w : EuclideanSpace ℝ (Fin 3)} (hw : w 2 ∈ Icc (0 : ℝ) 1) :
    interpLift h (R w) = interpLift h w := by
  have hwm := mem_beamPrism_self hw
  obtain ⟨R', hR', _, hdiv, hbeams⟩ := exists_alphaBeam_zorichGroup hR
  obtain ⟨_, _, hmem, hbeam_eq⟩ := hbeams (zorichBeamIdx (w 0)) (zorichBeamIdx (w 1))
  rw [interpLift_eq_alphaBeam h ((hmem w).mp hwm), hbeam_eq w,
    closingTarget_comp_zorichGroup h hR' hdiv (alphaBeam_mapsTo _ _ hwm).2.2.1,
    ← interpLift_eq_alphaBeam h hwm]
/-- `interpLift h` is globally Lipschitz on the closed slab $\mathbb{R}^2 \times [0, 1]$. -/
theorem lipschitzOnWith_interpLift (h : ZorichBaseMap) :
    ∃ L : ℝ≥0, LipschitzOnWith L (interpLift h) {w | w 2 ∈ Icc (0 : ℝ) 1} := by
  obtain ⟨L_ct, hL_ct⟩ := lipschitzOnWith_closingTarget h
  exact ⟨3 * (L_ct * 9), lipschitzOnWith_of_grid_beams fun n m ↦ lipschitzOnWith_congr
    (hL_ct.comp (lipschitzOnWith_alphaBeam n m) fun _ hw ↦ (alphaBeam_mapsTo n m hw).2.2)
    fun _ hw ↦ interpLift_eq_alphaBeam h hw⟩

end ClosingTargetAndLift

section InterpMapGAndP

private lemma alphaSlab_outer_eq {d : ℕ} (hd : 0 < d) {y : E3} (hy2 : y 2 = 1 / (d : ℝ)) :
    alphaSlab ((d : ℝ) • y) = ((3 * d : ℕ) : ℝ) • y := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hw2 : ((d : ℝ) • y) 2 = 1 := by change (d : ℝ) * y 2 = 1; rw [hy2]; field_simp [hd_pos.ne']
  rw [show (d : ℝ) • y = WithLp.toLp 2 ![((d : ℝ) • y) 0, ((d : ℝ) • y) 1, 1] by
    ext j; fin_cases j <;> simp [hw2], alphaSlab_top]
  ext j; fin_cases j
  · change (3 : ℝ) * ((d : ℝ) * y 0) = ((3 * d : ℕ) : ℝ) * y 0; push_cast; ring
  · change (3 : ℝ) * ((d : ℝ) * y 1) = ((3 * d : ℕ) : ℝ) * y 1; push_cast; ring
  · change (3 : ℝ) = ((3 * d : ℕ) : ℝ) * y 2; rw [hy2]; push_cast; field_simp [hd_pos.ne']

private lemma interpLift_base_eq (h : ZorichBaseMap) {w : E3} (hw2 : w 2 = 0) :
    zorichMap h (alphaSlab w) = zorichMap h w ∧ interpLift h w = zorichMap h w := by
  set n := zorichBeamIdx (w 0); set m := zorichBeamIdx (w 1)
  have hwm := mem_beamPrism_self (w := w) (by rw [hw2]; exact ⟨le_rfl, zero_le_one⟩)
  have hba := alphaBeam_base hwm hw2
  have hsh : alphaBeam n m w = w + WithLp.toLp 2 ![4 * (n : ℝ), 4 * (m : ℝ), 0] := by
    rw [hba]; ext j; fin_cases j <;> simp [hw2, n, m]
  refine ⟨by rw [alphaSlab_def, hsh, zorichMap_add_four_mul], ?_⟩
  rw [interpLift_eq_alphaBeam h hwm, closingTarget_eq_zorichMap_of_center_beam h ⟨n, rfl⟩ ⟨m, rfl⟩
      (by rw [hba]; exact ⟨by simp; linarith [hwm.1.1], by simp; linarith [hwm.1.2]⟩)
      (by rw [hba]; exact ⟨by simp; linarith [hwm.2.1.1], by simp; linarith [hwm.2.1.2]⟩)
      (by rw [hba]; rfl), hsh, zorichMap_add_four_mul]

private lemma zaxis_lift (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ Real.exp (1 / (d : ℝ))) :
    let y : E3 := WithLp.toLp 2 ![0, 0, Real.log t]
    zorichMap h y = WithLp.toLp 2 ![0, 0, t] ∧ y 2 ∈ Icc (0 : ℝ) (1 / (d : ℝ)) ∧
      (d : ℝ) • y ∈ slabDomain ∧
      alphaSlab ((d : ℝ) • y) = WithLp.toLp 2 ![0, 0, 3 * ((d : ℝ) * Real.log t)] ∧
      zorichMap h (WithLp.toLp 2 ![0, 0, 3 * ((d : ℝ) * Real.log t)]) =
        WithLp.toLp 2 ![0, 0, t ^ (3 * d)] := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have ht_pos : 0 < t := zero_lt_one.trans_le ht1; intro y
  have hy2 : y 2 ∈ Icc (0 : ℝ) (1 / (d : ℝ)) :=
    ⟨Real.log_nonneg ht1, (Real.log_le_iff_le_exp ht_pos).mpr ht2⟩
  have hdy : (d : ℝ) • y = WithLp.toLp 2 ![0, 0, (d : ℝ) * Real.log t] := by
    ext j; fin_cases j <;> simp [y]
  have hlog : (d : ℝ) * Real.log t ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg hd_pos.le hy2.1, (le_div_iff₀' hd_pos).mp hy2.2⟩
  refine ⟨by rw [zorichMap_zaxis, Real.exp_log ht_pos], hy2, ?_,
    by rw [hdy, alphaSlab_zaxis hlog], by rw [zorichMap_zaxis, show 3 * ((d : ℝ) * Real.log t) =
      ((3 * d : ℕ) : ℝ) * Real.log t by push_cast; ring, Real.exp_nat_mul, Real.exp_log ht_pos]⟩
  rw [hdy, mem_slabDomain_iff]; refine ⟨hlog, fun hF ↦ ?_⟩; rcases hF.1 with ⟨j, hj⟩ | ⟨j, hj⟩ <;>
    (have : 2 * j - 1 = 0 := by exact_mod_cast (by simpa using hj.symm : 2 * (j : ℝ) - 1 = 0)
     omega)
/-- Pre-closing interpolation map $g(x) = (\mathcal{Z}_h \circ \alpha)(d \mathcal{Z}_h^{-1}(x))$. -/
noncomputable def interpMapG (h : ZorichBaseMap) (d : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := if hx : x = 0 then 0
  else zorichMap h (alphaSlab ((d : ℝ) • Classical.choose (surjOn_zorichMap h hx)))
/-- Definitional equation for `interpMapG`. -/
lemma interpMapG_def (h : ZorichBaseMap) (d : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    interpMapG h d x = if hx : x = 0 then 0
      else zorichMap h (alphaSlab ((d : ℝ) • Classical.choose (surjOn_zorichMap h hx))) := rfl
/-- Functional equation $g(\mathcal{Z}_h(y)) = \mathcal{Z}_h(\alpha(d y))$ on `slabDomain`
for odd $d$. -/
theorem interpMapG_comp_zorichMap (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : (d : ℝ) • y ∈ slabDomain) :
    interpMapG h d (zorichMap h y) = zorichMap h (alphaSlab ((d : ℝ) • y)) := by
  have hne := zorichMap_ne_zero h y; rw [interpMapG_def, dite_eq_right hne]
  obtain ⟨R, hR, hwy⟩ := (zorichMap_eq_iff_exists_zorichGroup h).mp
    (Classical.choose_spec (surjOn_zorichMap h hne))
  obtain ⟨R₁, hR₁, hconj⟩ := zorichGroup_conj_odd_nat_smul hd hR
  obtain ⟨R', hR', hα, _⟩ := alphaSlab_zorichGroup hR₁
  rw [hwy, hconj y, hα _ hy, zorichMap_comp_zorichGroup h hR']
/-- `interpMapG h d` maps $E = A(1, e^{1/d}) \setminus \mathcal{Z}_h(\frac{1}{d} F)$ into
$A(1, e^3)$. -/
theorem interpMapG_mapsTo (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    MapsTo (interpMapG h d) (interpDomainE h d) (roundRing 1 (Real.exp 3)) := fun _ hx ↦ by
  obtain ⟨y, rfl⟩ := surjOn_zorichMap h (norm_pos_iff.mp (zero_lt_one.trans_le hx.1.1))
  have hy := (zorichMap_mem_interpDomainE_iff h hd y).mp hx
  rw [interpMapG_comp_zorichMap h hd hy, mem_roundRing_iff, norm_zorichMap]
  have hz := alphaSlab_mapsTo hy; exact ⟨Real.one_le_exp hz.1, Real.exp_le_exp.mpr hz.2⟩
/-- On $E \cap \{\lVert x \rVert = 1\}$, `interpMapG h d` equals `zorichPowerMap h d`. -/
theorem interpMapG_inner (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    {x : EuclideanSpace ℝ (Fin 3)} (hxE : x ∈ interpDomainE h d) (hx1 : ‖x‖ = 1) :
    interpMapG h d x = zorichPowerMap h d x := by
  obtain ⟨y, rfl⟩ := surjOn_zorichMap h (norm_pos_iff.mp (by linarith))
  have hy2 : y 2 = 0 := Real.exp_injective (by simpa [norm_zorichMap] using hx1)
  rw [interpMapG_comp_zorichMap h hd ((zorichMap_mem_interpDomainE_iff h hd y).mp hxE),
    (interpLift_base_eq h (by simp [hy2])).1, zorichPowerMap_comp_zorichMap h hd y]
/-- On $E \cap \{\lVert x \rVert = e^{1/d}\}$, `interpMapG h d` equals
`zorichPowerMap h (3 * d)`. -/
theorem interpMapG_outer (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    {x : EuclideanSpace ℝ (Fin 3)} (hxE : x ∈ interpDomainE h d)
    (hxR : ‖x‖ = Real.exp (1 / (d : ℝ))) : interpMapG h d x = zorichPowerMap h (3 * d) x := by
  obtain ⟨y, rfl⟩ := surjOn_zorichMap h (norm_pos_iff.mp (hxR ▸ Real.exp_pos _))
  rw [interpMapG_comp_zorichMap h hd ((zorichMap_mem_interpDomainE_iff h hd y).mp hxE),
    alphaSlab_outer_eq hd.pos (Real.exp_injective (by simpa [norm_zorichMap] using hxR)),
    zorichPowerMap_comp_zorichMap h ((by decide : Odd 3).mul hd) y]
/-- Explicit vertical-axis formula for `interpMapG`: $g(0, 0, t) = (0, 0, t^{3d})$ for
$1 \le t \le e^{1/d}$. -/
theorem interpMapG_zaxis (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ Real.exp (1 / (d : ℝ))) :
    interpMapG h d (WithLp.toLp 2 ![0, 0, t]) = WithLp.toLp 2 ![0, 0, t ^ (3 * d)] := by
  obtain ⟨hZy, _, hslab, hα, hZ⟩ := zaxis_lift h hd ht1 ht2
  rw [← hZy, interpMapG_comp_zorichMap h hd hslab, hα, hZ]
/-- Flap neighborhood $W \subset E$ where the closing map $\beta$ is applied: points of $E$ mapped
by $g$ into $X$ via outer target sub-beams. -/
noncomputable def interpSupportW (h : ZorichBaseMap) (d : ℕ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x ∈ interpDomainE h d | interpMapG h d x ∈ closingSupportX ∧
    ∀ y, zorichMap h y = x → ¬ isCenterSubBeam (alphaSlab ((d : ℝ) • y))}
/-- On $E \cap g^{-1}(X)$, the outer sub-beam condition is independent of the choice of lift $y$. -/
lemma interpSupportW_exists_iff_forall (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    {x : EuclideanSpace ℝ (Fin 3)} (hxE : x ∈ interpDomainE h d)
    (hxX : interpMapG h d x ∈ closingSupportX) :
    (∃ y, zorichMap h y = x ∧ ¬ isCenterSubBeam (alphaSlab ((d : ℝ) • y))) ↔
      (∀ y, zorichMap h y = x → ¬ isCenterSubBeam (alphaSlab ((d : ℝ) • y))) := by
  refine ⟨fun ⟨y₀, hy₀, hnot₀⟩ y hy hc ↦ hnot₀ ?_, fun hall ↦ ?_⟩
  · obtain ⟨R, hR, rfl⟩ := (zorichMap_eq_iff_exists_zorichGroup h).mp (hy₀.trans hy.symm)
    obtain ⟨R₁, hR₁, hconj⟩ := zorichGroup_conj_odd_nat_smul hd hR
    obtain ⟨_, _, hα, hdiv⟩ := alphaSlab_zorichGroup hR₁
    have hslab := (zorichMap_mem_interpDomainE_iff h hd y).mp (hy.symm ▸ hxE)
    have hno_odd : ∀ k : ℤ, (alphaSlab ((d : ℝ) • y)) 0 ≠ 2 * (k : ℝ) - 1 ∧
        (alphaSlab ((d : ℝ) • y)) 1 ≠ 2 * (k : ℝ) - 1 := fun k ↦ by
      have hz2 := (alphaSlab_mapsTo hslab).1
      have hZne : (zorichMap h (alphaSlab ((d : ℝ) • y))) 2 ≠ 0 := by
        rw [← interpMapG_comp_zorichMap h hd hslab, hy]
        exact closingSupportX_disjoint_z_eq_zero hxX
      exact ⟨fun h0 ↦ hZne (closingTarget_eq_zorichMap_of_odd_plane h hz2 (Or.inl ⟨k, h0⟩)).1,
        fun h1 ↦ hZne (closingTarget_eq_zorichMap_of_odd_plane h hz2 (Or.inr ⟨k, h1⟩)).1⟩
    rw [hconj y, hα _ hslab]; exact (hdiv _ hno_odd).mpr hc
  · obtain ⟨y, hy⟩ := surjOn_zorichMap h (norm_pos_iff.mp (zero_lt_one.trans_le hxE.1.1))
    exact ⟨y, hy, hall y hy⟩
/-- Quasiregular interpolation map $P : A(1, e^{1/d}) \to \overline{B(0, e^3)}$ descending
`interpLift h` through `zorichMap h`. -/
noncomputable def interpMapP (h : ZorichBaseMap) (d : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) := if hx : x = 0 then 0
  else interpLift h ((d : ℝ) • Classical.choose (surjOn_zorichMap h hx))
/-- Definitional equation for `interpMapP`. -/
lemma interpMapP_def (h : ZorichBaseMap) (d : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    interpMapP h d x = if hx : x = 0 then 0
      else interpLift h ((d : ℝ) • Classical.choose (surjOn_zorichMap h hx)) := rfl
/-- Uniform dilatation bound $324 \cdot K_{\mathrm{pow}}(h)$ for `interpMapP h d` and
`interpMapGen h R d c`, independent of $d$, $c$, and $R$. -/
noncomputable def interpDilatation (h : ZorichBaseMap) : ℝ := 324 * zorichPowerDilatation h
/-- Definitional equation for `interpDilatation`. -/
lemma interpDilatation_def (h : ZorichBaseMap) :
    interpDilatation h = 324 * zorichPowerDilatation h := rfl
/-- The uniform interpolation dilatation bound satisfies $1 \le \text{interpDilatation}\; h$. -/
theorem one_le_interpDilatation (h : ZorichBaseMap) : 1 ≤ interpDilatation h := by
  have : 1 ≤ zorichPowerDilatation h :=
    zorichPowerDilatation_def h ▸ one_le_pow₀ (isQuasiregularOn_zorichMap h).one_le_outer
  rw [interpDilatation_def]; linarith
/-- Lift identity $P(\mathcal{Z}_h(y)) = \widetilde{P}_h(d y)$ for odd $d$ and
$y_2 \in [0, 1/d]$ (valid across the flaps as well as on $E$). -/
theorem interpMapP_comp_zorichMap (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y 2 ∈ Icc (0 : ℝ) (1 / (d : ℝ))) :
    interpMapP h d (zorichMap h y) = interpLift h ((d : ℝ) • y) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hne := zorichMap_ne_zero h y; rw [interpMapP_def, dite_eq_right hne]
  obtain ⟨R, hR, hwy⟩ := (zorichMap_eq_iff_exists_zorichGroup h).mp
    (Classical.choose_spec (surjOn_zorichMap h hne))
  obtain ⟨R₁, hR₁, hconj⟩ := zorichGroup_conj_odd_nat_smul hd hR
  rw [hwy, hconj y, interpLift_zorichGroup h hR₁
    ⟨mul_nonneg hd_pos.le hy.1, (le_div_iff₀' hd_pos).mp hy.2⟩]
/-- On $W \subset E$, `interpMapP h d` equals `closingBeta ∘ interpMapG h d`. -/
theorem interpMapP_eq_on_W (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ interpSupportW h d) :
    interpMapP h d x = closingBeta (interpMapG h d x) := by
  obtain ⟨y, rfl⟩ := surjOn_zorichMap h (norm_pos_iff.mp (zero_lt_one.trans_le hx.1.1.1))
  have hslab := (zorichMap_mem_interpDomainE_iff h hd y).mp hx.1
  rw [interpMapP_comp_zorichMap h hd (mem_Icc_of_smul_slab hd.pos hslab),
    interpMapG_comp_zorichMap h hd hslab, interpLift_def, closingTarget_def,
    ite_eq_right (isCenterSubBeam_iff.not.mp (hx.2.2 y rfl))]
/-- On $E \setminus W$, `interpMapP h d` equals `interpMapG h d`. -/
theorem interpMapP_eq_on_E_sdiff_W (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ interpDomainE h d \ interpSupportW h d) :
    interpMapP h d x = interpMapG h d x := by
  obtain ⟨y, rfl⟩ := surjOn_zorichMap h (norm_pos_iff.mp (zero_lt_one.trans_le hx.1.1.1))
  have hslab := (zorichMap_mem_interpDomainE_iff h hd y).mp hx.1
  rw [interpMapP_comp_zorichMap h hd (mem_Icc_of_smul_slab hd.pos hslab),
    interpMapG_comp_zorichMap h hd hslab, interpLift_def, closingTarget_def]
  by_cases hgX : interpMapG h d (zorichMap h y) ∈ closingSupportX
  · refine ite_eq_left ?_; by_contra hnot
    exact hx.2 ⟨hx.1, hgX, (interpSupportW_exists_iff_forall h hd hx.1 hgX).mp ⟨y, rfl, hnot⟩⟩
  · rw [interpMapG_comp_zorichMap h hd hslab] at hgX; split_ifs
    · rfl
    · exact closingBeta_eq_id_of_notMem_X
        (by rw [norm_zorichMap]; exact Real.one_le_exp (alphaSlab_mapsTo hslab).1) hgX
/-- `interpMapP h d` maps $A(1, e^{1/d})$ into $\overline{B(0, e^3)}$. -/
theorem interpMapP_mapsTo (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    MapsTo (interpMapP h d) (roundRing 1 (Real.exp (1 / (d : ℝ)))) (closedBall 0 (Real.exp 3)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  intro x hx; obtain ⟨y, rfl⟩ := surjOn_zorichMap h (norm_pos_iff.mp (zero_lt_one.trans_le hx.1))
  rw [mem_roundRing_iff, norm_zorichMap, Real.one_le_exp_iff, Real.exp_le_exp] at hx
  have hα := (alphaBeam_mapsTo _ _ (mem_beamPrism_self (w := (d : ℝ) • y)
    ⟨mul_nonneg hd_pos.le hx.1, (le_div_iff₀' hd_pos).mp hx.2⟩)).2.2
  rw [interpMapP_comp_zorichMap h hd hx, interpLift_def, alphaSlab_def, mem_closedBall_zero_iff]
  exact closingTarget_norm_le_exp_three h hα.1 hα.2

private lemma exists_mem_subBeam_zorichMap (h : ZorichBaseMap) (p q : ℤ) {v : E3} (hv : v ≠ 0)
    (hsgn : if Even (p + q) then 0 ≤ v 2 else v 2 ≤ 0) :
    ∃ y : E3, y 0 ∈ Icc (2 * (p : ℝ) - 1) (2 * (p : ℝ) + 1) ∧
      y 1 ∈ Icc (2 * (q : ℝ) - 1) (2 * (q : ℝ) + 1) ∧ y 2 = Real.log ‖v‖ ∧ zorichMap h y = v := by
  have hnv : 0 < ‖v‖ := norm_pos_iff.mpr hv; set s : ℝ := (-1 : ℝ) ^ (p + q)
  have hs_mul : 0 ≤ s * v 2 := by
    by_cases he : Even (p + q)
    · rw [ite_eq_left he] at hsgn; simpa [s, Even.neg_one_zpow he] using hsgn
    · rw [ite_eq_right he] at hsgn
      rw [show s = -1 from Odd.neg_one_zpow (Int.not_even_iff_odd.mp he)]; nlinarith
  let w : E3 := ‖v‖⁻¹ • WithLp.toLp 2 ![v 0, v 1, s * v 2]; have hsq : ‖w‖ ^ 2 = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hnv, mul_pow, norm_sq_fin3]
    change ‖v‖⁻¹ ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + (s * v 2) ^ 2) = 1
    rw [mul_pow, neg_one_zpow_sq, one_mul, ← norm_sq_fin3, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 hnv.ne')]
  have hw_mem : w ∈ upperHemisphere :=
    ⟨by nlinarith [norm_nonneg w], mul_nonneg (inv_nonneg.mpr hnv.le) hs_mul⟩
  let u := h.invFun w; have hu := h.invFun_mem hw_mem; let y : E3 := WithLp.toLp 2
    ![2 * (p : ℝ) + (-1 : ℝ) ^ p * u 0, 2 * (q : ℝ) + (-1 : ℝ) ^ q * u 1, Real.log ‖v‖]
  have hbd : ∀ (k : ℤ) {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 →
      2 * (k : ℝ) + (-1 : ℝ) ^ k * t ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) := fun k t ht ↦ by
    rcases abs_le.mp (by rw [abs_mul, abs_neg_one_zpow, one_mul]; exact abs_le.mpr ht :
      |(-1 : ℝ) ^ k * t| ≤ 1) with ⟨ha, hb⟩; exact ⟨by linarith, by linarith⟩
  have hy0 := hbd p hu.1; have hy1 := hbd q hu.2; have hfold1 : ∀ (k : ℤ) {t : ℝ},
      2 * (k : ℝ) + (-1 : ℝ) ^ k * t ∈ Icc (2 * (k : ℝ) - 1) (2 * (k : ℝ) + 1) →
      zorichFold1D (2 * (k : ℝ) + (-1 : ℝ) ^ k * t) = t := fun k _ hk ↦ by
    rw [zorichFold1D_of_mem_Icc hk, add_sub_cancel_left, ← mul_assoc, ← sq,
      neg_one_zpow_sq, one_mul]
  refine ⟨y, hy0, hy1, rfl, ?_⟩
  have hfold : zorichFold2D y = u := by ext j; fin_cases j; exacts [hfold1 p hy0, hfold1 q hy1]
  rw [zorichMap_eq_exp_smul_unit, zorichUnit_of_mem_beam h hy0 hy1, hfold, h.invFun_right hw_mem]
  change Real.exp (Real.log ‖v‖) • WithLp.toLp 2 ![w 0, w 1, s * w 2] = v
  rw [Real.exp_log hnv]; ext j; fin_cases j
  · simp [w, mul_inv_cancel_left₀ hnv.ne']
  · simp [w, mul_inv_cancel_left₀ hnv.ne']
  · change ‖v‖ * (s * (‖v‖⁻¹ * (s * v 2))) = v 2
    rw [show ‖v‖ * (s * (‖v‖⁻¹ * (s * v 2))) = (‖v‖ * ‖v‖⁻¹) * (s ^ 2 * v 2) by ring,
      mul_inv_cancel₀ hnv.ne', neg_one_zpow_sq, one_mul, one_mul]
/-- Surjectivity of `interpMapP h d`: $P(A(1, e^{1/d})) = \overline{B(0, e^3)}$. -/
theorem interpMapP_surjOn (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    SurjOn (interpMapP h d) (roundRing 1 (Real.exp (1 / (d : ℝ)))) (closedBall 0 (Real.exp 3)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  have hlift : ∀ (n m p q : ℤ) (v : E3), 1 ≤ ‖v‖ → ‖v‖ ≤ Real.exp 3 →
      (if Even (p + q) then 0 ≤ v 2 else v 2 ≤ 0) →
      p ∈ Icc (3 * n - 1) (3 * n + 1) → q ∈ Icc (3 * m - 1) (3 * m + 1) →
      ∃ x ∈ roundRing 1 (Real.exp (1 / (d : ℝ))),
        interpMapP h d x = if 3 ∣ p ∧ 3 ∣ q then v else closingBeta v := by
    intro n m p q v hv1 hv3 hsgn ⟨hp1, hp2⟩ ⟨hq1, hq2⟩
    have hlog : Real.log ‖v‖ ∈ Icc (0 : ℝ) 3 :=
      ⟨Real.log_nonneg hv1, (Real.log_le_iff_le_exp (zero_lt_one.trans_le hv1)).mpr hv3⟩
    obtain ⟨y, hy0, hy1, hy2, hZy⟩ :=
      exists_mem_subBeam_zorichMap h p q (norm_pos_iff.mp (zero_lt_one.trans_le hv1)) hsgn
    have h3 : ∀ a b : ℤ, 3 * b - 1 ≤ a → a ≤ 3 * b + 1 →
        6 * (b : ℝ) - 3 ≤ 2 * (a : ℝ) - 1 ∧ 2 * (a : ℝ) + 1 ≤ 6 * (b : ℝ) + 3 :=
      fun a b h1 h2 ↦ ⟨by exact_mod_cast (by omega : 6 * b - 3 ≤ 2 * a - 1),
        by exact_mod_cast (by omega : 2 * a + 1 ≤ 6 * b + 3)⟩
    obtain ⟨w, hw, rfl⟩ := (alphaBeam_bijOn n m).surjOn
      ⟨⟨(h3 p n hp1 hp2).1.trans hy0.1, hy0.2.trans (h3 p n hp1 hp2).2⟩,
       ⟨(h3 q m hq1 hq2).1.trans hy1.1, hy1.2.trans (h3 q m hq1 hq2).2⟩, hy2 ▸ hlog⟩
    have hx_z : ((d : ℝ)⁻¹ • w) 2 ∈ Icc (0 : ℝ) (1 / (d : ℝ)) :=
      ⟨mul_nonneg (inv_nonneg.mpr hd_pos.le) hw.2.2.1, by
        change (d : ℝ)⁻¹ * w 2 ≤ _
        rw [inv_mul_eq_div, div_le_div_iff_of_pos_right hd_pos]; exact hw.2.2.2⟩
    refine ⟨zorichMap h ((d : ℝ)⁻¹ • w), by rw [mem_roundRing_iff, norm_zorichMap]; exact
      ⟨Real.one_le_exp hx_z.1, Real.exp_le_exp.mpr hx_z.2⟩, ?_⟩
    rw [interpMapP_comp_zorichMap h hd hx_z, smul_inv_smul₀ hd_pos.ne',
      interpLift_eq_alphaBeam h hw]
    split_ifs with hc
    · exact (closingTarget_eq_zorichMap_of_center_beam h hc.1 hc.2 hy0 hy1 (hy2 ▸ hlog.1)).trans hZy
    · exact (closingTarget_eq_closingBeta_of_outer_beam h hc hy0 hy1 (hy2 ▸ hlog.1)).trans
        (congrArg closingBeta hZy)
  have houter : ∀ v : E3, 1 ≤ ‖v‖ → ‖v‖ ≤ Real.exp 3 →
      ∃ x ∈ roundRing 1 (Real.exp (1 / (d : ℝ))), interpMapP h d x = closingBeta v := by
    intro v h1 h3; rcases le_total 0 (v 2) with hv2 | hv2
    · simpa using hlift 0 0 1 1 v h1 h3 (by simpa) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · simpa using hlift 0 0 1 0 v h1 h3 (by simpa) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  intro z hz; rw [mem_closedBall_zero_iff] at hz; by_cases h1 : 1 ≤ ‖z‖
  · rcases le_total 0 (z 2) with hz2 | hz2
    · simpa using hlift 0 0 0 0 z h1 hz (by simpa) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
    · simpa using hlift 1 0 3 0 z h1 hz (by simpa) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩
  · by_cases hdisc : z ∈ closedUnitDisc
    · rw [← closingBeta_image_sphere_eq_disc] at hdisc; obtain ⟨v, hv, rfl⟩ := hdisc
      have hv1 : ‖v‖ = 1 := by simpa [mem_sphere_zero_iff_norm] using hv
      exact houter v hv1.ge (hv1.le.trans (Real.one_le_exp (by norm_num)))
    · obtain ⟨v, ⟨hvX, _⟩, rfl⟩ :=
        closingBeta_surj_ball_sdiff_disc ⟨mem_ball_zero_iff.mpr (not_le.mp h1), hdisc⟩
      exact houter v (closingSupportX_subset_ring hvX).1 (closingSupportX_subset_ring hvX).2

/-- Exact image identity $P(A(1, e^{1/d})) = \overline{B(0, e^3)}$. -/
theorem interpMapP_image_roundRing (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    interpMapP h d '' roundRing 1 (Real.exp (1 / (d : ℝ))) = closedBall 0 (Real.exp 3) :=
  Subset.antisymm (interpMapP_mapsTo h hd).image_subset (interpMapP_surjOn h hd)

/-- Inner boundary condition for `interpMapP`: $P(x) = p_d(x)$ whenever $\lVert x \rVert = 1$. -/
theorem interpMapP_inner (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    {x : EuclideanSpace ℝ (Fin 3)} (hx1 : ‖x‖ = 1) : interpMapP h d x = zorichPowerMap h d x := by
  obtain ⟨y, rfl⟩ := surjOn_zorichMap h (norm_pos_iff.mp (by linarith))
  have hy2 : y 2 = 0 := Real.exp_injective (by simpa [norm_zorichMap] using hx1)
  rw [interpMapP_comp_zorichMap h hd ⟨hy2.ge, by rw [hy2]; positivity⟩,
    (interpLift_base_eq h (by simp [hy2])).2, zorichPowerMap_comp_zorichMap h hd y]

/-- Outer boundary condition for `interpMapP`: $P(x) = p_{3d}(x)$ whenever
$\lVert x \rVert = e^{1/d}$. -/
theorem interpMapP_outer (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    {x : EuclideanSpace ℝ (Fin 3)} (hxR : ‖x‖ = Real.exp (1 / (d : ℝ))) :
    interpMapP h d x = zorichPowerMap h (3 * d) x := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  obtain ⟨y, rfl⟩ := surjOn_zorichMap h (norm_pos_iff.mp (hxR ▸ Real.exp_pos _))
  have hy2 : y 2 = 1 / (d : ℝ) := Real.exp_injective (by simpa [norm_zorichMap] using hxR)
  have hnorm : ‖zorichMap h (((3 * d : ℕ) : ℝ) • y)‖ = Real.exp 3 := by
    rw [norm_zorichMap]; congr 1; change ((3 * d : ℕ) : ℝ) * y 2 = 3
    rw [hy2]; push_cast; field_simp [hd_pos.ne']
  have hnotX : zorichMap h (((3 * d : ℕ) : ℝ) • y) ∉ closingSupportX := fun hX ↦ by
    have hb : ∀ c : ℝ, c ^ 2 = 1 →
        zorichMap h (((3 * d : ℕ) : ℝ) • y) ∉ ball (WithLp.toLp 2 ![0, 0, c]) (Real.sqrt 2) :=
      fun c hc hm ↦ by
        have hp : ‖(WithLp.toLp 2 ![0, 0, c] : E3)‖ = 1 :=
          (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp (by rw [norm_sq_fin3]; simp [hc])
        have hsq2 : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        have := norm_add_le (zorichMap h (((3 * d : ℕ) : ℝ) • y) - WithLp.toLp 2 ![0, 0, c])
          (WithLp.toLp 2 ![0, 0, c])
        rw [sub_add_cancel] at this
        linarith [hp, hsq2, mem_ball_iff_norm.mp hm, Real.add_one_le_exp (3 : ℝ)]
    exact hX.1.elim (hb 1 (by norm_num)) (hb (-1) (by norm_num))
  rw [interpMapP_comp_zorichMap h hd ⟨by rw [hy2]; positivity, hy2.le⟩, interpLift_def,
    alphaSlab_outer_eq hd.pos hy2, closingTarget_def,
    zorichPowerMap_comp_zorichMap h ((by decide : Odd 3).mul hd) y]
  split_ifs
  · rfl
  · exact closingBeta_eq_id_of_notMem_X (hnorm ▸ Real.one_le_exp (by norm_num)) hnotX

/-- `interpMapP h d` is globally Lipschitz on the closed round ring $A(1, e^{1/d})$. -/
theorem lipschitzOnWith_interpMapP (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    ∃ L : ℝ≥0, LipschitzOnWith L (interpMapP h d) (roundRing 1 (Real.exp (1 / (d : ℝ)))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos
  obtain ⟨L_lift, hL_lift⟩ := lipschitzOnWith_interpLift h; let R := Real.exp (1 / (d : ℝ))
  have hwedge : ∀ b : Bool, ∃ C : ℝ, 0 ≤ C ∧
      ∀ u ∈ roundRing 1 R, ∀ v ∈ roundRing 1 R,
        (if b then 0 ≤ u 2 else u 2 ≤ 0) → (if b then 0 ≤ v 2 else v 2 ≤ 0) →
        dist (interpMapP h d u) (interpMapP h d v) ≤ C * dist u v := fun b ↦ by
    obtain ⟨Lg, g, _, hg_right, hg_lip⟩ := exists_lift_dist_le h (r₁ := 1) (r₂ := R) zero_lt_one b
    have hpt : ∀ a ∈ roundRing 1 R, (if b then 0 ≤ a 2 else a 2 ≤ 0) →
        ((d : ℝ) • g a) 2 ∈ Icc (0 : ℝ) 1 ∧ interpMapP h d a = interpLift h ((d : ℝ) • g a) := by
      intro a ha haz
      have hn : Real.exp ((g a) 2) = ‖a‖ := by rw [← norm_zorichMap h, hg_right a ha.1 ha.2 haz]
      have hga : (g a) 2 ∈ Icc (0 : ℝ) (1 / (d : ℝ)) :=
        ⟨Real.one_le_exp_iff.mp (hn.symm ▸ ha.1), Real.exp_le_exp.mp (hn.symm ▸ ha.2)⟩
      refine ⟨⟨mul_nonneg hd_pos.le hga.1, (le_div_iff₀' hd_pos).mp hga.2⟩, ?_⟩
      conv_lhs => rw [← hg_right a ha.1 ha.2 haz]; exact interpMapP_comp_zorichMap h hd hga
    refine ⟨(L_lift : ℝ) * (d : ℝ) * Lg, by positivity, fun u hu v hv huz hvz ↦ ?_⟩
    obtain ⟨hdu, hPu⟩ := hpt u hu huz; obtain ⟨hdv, hPv⟩ := hpt v hv hvz; rw [hPu, hPv]
    have hdl : dist ((d : ℝ) • g u) ((d : ℝ) • g v) ≤ (d : ℝ) * (Lg * dist u v) := by
      rw [dist_smul₀, Real.norm_eq_abs, abs_of_pos hd_pos]
      exact mul_le_mul_of_nonneg_left (hg_lip u v hu.1 hu.2 huz hv.1 hv.2 hvz) hd_pos.le
    exact (hL_lift.dist_le_mul _ hdu _ hdv).trans
      ((mul_le_mul_of_nonneg_left hdl L_lift.coe_nonneg).trans_eq (by ring))
  obtain ⟨C₁, hC₁, hup⟩ := hwedge true; obtain ⟨C₂, _, hdn⟩ := hwedge false
  let C : ℝ := max C₁ C₂; have hC0 : 0 ≤ C := le_max_of_le_left hC₁
  refine ⟨⟨max (5 * C) (4 * Real.exp 3), le_max_of_le_left (by linarith)⟩,
    lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ ?_⟩
  have hside : ∀ b : Bool, ∀ a ∈ roundRing 1 R, ∀ c ∈ roundRing 1 R,
      (if b then 0 ≤ a 2 else a 2 ≤ 0) → (if b then 0 ≤ c 2 else c 2 ≤ 0) →
      dist (interpMapP h d a) (interpMapP h d c) ≤ C * dist a c := fun b a ha c hc ha2 hc2 ↦ by
    cases b
    · exact (hdn a ha c hc ha2 hc2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg)
    · exact (hup a ha c hc ha2 hc2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)
  by_cases hfar : (1 / 2 : ℝ) ≤ dist u v
  · have htri : dist (interpMapP h d u) (interpMapP h d v) ≤
        ‖interpMapP h d u‖ + ‖interpMapP h d v‖ := by
      simpa [dist_eq_norm] using norm_sub_le (interpMapP h d u) (interpMapP h d v)
    have hPu := mem_closedBall_zero_iff.mp (interpMapP_mapsTo h hd hu)
    have hPv := mem_closedBall_zero_iff.mp (interpMapP_mapsTo h hd hv)
    exact htri.trans ((by nlinarith [Real.exp_pos 3] : _ ≤ 4 * Real.exp 3 * dist u v).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg))
  · push Not at hfar
    have hcross : ∀ a ∈ roundRing 1 R, ∀ b ∈ roundRing 1 R, 0 ≤ a 2 → b 2 ≤ 0 →
        dist a b < 1 / 2 → dist (interpMapP h d a) (interpMapP h d b) ≤ 5 * C * dist a b := by
      intro a ha b hb ha2 hb2 hab
      let u₀ : E3 := WithLp.toLp 2 ![a 0, a 1, 0]; have hda : dist a u₀ = a 2 :=
        (sq_eq_sq₀ dist_nonneg ha2).mp (by rw [dist_eq_norm, norm_sq_fin3]; simp [u₀])
      have hda_le : dist a u₀ ≤ dist a b := by
        have := abs_coord_sub_le_dist a b 2; rw [abs_of_nonneg (by linarith)] at this; linarith
      have hu_le : ‖u₀‖ ≤ ‖a‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        (by rw [norm_sq_fin3, norm_sq_fin3]; dsimp [u₀]; nlinarith [sq_nonneg (a 2)])
      have htri_a : ‖a‖ ≤ dist a u₀ + ‖u₀‖ := by simpa [dist_eq_norm] using norm_add_le (a - u₀) u₀
      have hu_pos : 0 < ‖u₀‖ := by linarith [ha.1]
      let w' : E3 := (‖a‖ / ‖u₀‖) • u₀; have hw'2 : w' 2 = 0 := by simp [w', u₀]
      have hnw' : ‖w'‖ = ‖a‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (zero_lt_one.trans_le ha.1) hu_pos),
          div_mul_cancel₀ _ hu_pos.ne']
      have hduw' : dist u₀ w' ≤ dist a b := by
        rw [dist_comm, dist_eq_norm, show w' - u₀ = (‖a‖ / ‖u₀‖ - 1) • u₀ by dsimp [w']; module,
          norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr ((one_le_div hu_pos).mpr hu_le)),
          sub_mul, div_mul_cancel₀ _ hu_pos.ne', one_mul]; linarith
      have h1 : dist a w' ≤ 2 * dist a b := by linarith [dist_triangle a u₀ w']
      have h2 : dist w' b ≤ 3 * dist a b := by
        have := dist_triangle w' a b; rw [dist_comm w' a] at this; linarith
      have htri := (dist_triangle (interpMapP h d a) (interpMapP h d w') (interpMapP h d b)).trans
        (add_le_add (hside true a ha w' ⟨hnw' ▸ ha.1, hnw' ▸ ha.2⟩ ha2 hw'2.ge)
          (hside false w' ⟨hnw' ▸ ha.1, hnw' ▸ ha.2⟩ b hb hw'2.le hb2))
      nlinarith
    refine (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg).trans' ?_
    rcases le_total 0 (u 2) with hu2 | hu2 <;> rcases le_total 0 (v 2) with hv2 | hv2
    · exact (hside true u hu v hv hu2 hv2).trans (by nlinarith [dist_nonneg (x := u) (y := v)])
    · exact hcross u hu v hv hu2 hv2 hfar
    · rw [dist_comm, dist_comm u v]; exact hcross v hv u hu hv2 hu2 (by rwa [dist_comm])
    · exact (hside false u hu v hv hu2 hv2).trans (by nlinarith [dist_nonneg (x := u) (y := v)])

/-- `interpMapP h d` is continuous on the closed round ring $A(1, e^{1/d})$. -/
theorem continuousOn_interpMapP (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    ContinuousOn (interpMapP h d) (roundRing 1 (Real.exp (1 / (d : ℝ)))) :=
  (lipschitzOnWith_interpMapP h hd).choose_spec.continuousOn

/-- `interpMapP h d` is locally Lipschitz on the open round ring $\mathrm{int}(A(1, e^{1/d}))$. -/
theorem locallyLipschitzOn_interpMapP (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    LocallyLipschitzOn (interior (roundRing 1 (Real.exp (1 / (d : ℝ))))) (interpMapP h d) := by
  obtain ⟨L, hL⟩ := lipschitzOnWith_interpMapP h hd
  exact fun _ hx ↦ ⟨L, interior (roundRing 1 (Real.exp (1 / (d : ℝ)))),
    mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hx), hL.mono interior_subset⟩

end InterpMapGAndP

section QuasiregularityOfP

private abbrev HasDistortion (KO KI : ℝ) (T : E3 →L[ℝ] E3) : Prop :=
  ‖T‖ ^ 3 ≤ KO * T.toLinearMap.det ∧ T.toLinearMap.det ≤ KI * T.minNorm ^ 3

private lemma HasDistortion.mono {KO KI KO' KI' : ℝ} {T : E3 →L[ℝ] E3} (h : HasDistortion KO KI T)
    (hKO : 0 < KO) (ho : KO ≤ KO') (hi : KI ≤ KI') : HasDistortion KO' KI' T :=
  ⟨h.1.trans (mul_le_mul_of_nonneg_right ho
    (nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) 3).trans h.1) hKO)),
   h.2.trans (mul_le_mul_of_nonneg_right hi (pow_nonneg T.minNorm_nonneg 3))⟩

private lemma HasDistortion.comp {K₁ K₂ L₁ L₂ : ℝ} (hK₂ : 0 < K₂) (hL₁ : 0 ≤ L₁) (hL₂ : 0 ≤ L₂)
    {S T : E3 →L[ℝ] E3} (hS : HasDistortion K₁ L₁ S) (hT : HasDistortion K₂ L₂ T) :
    HasDistortion (K₁ * K₂) (L₁ * L₂) (S.comp T) := by
  have hmin : S.minNorm * T.minNorm ≤ (S.comp T).minNorm :=
    (S.comp T).le_minNorm_of_forall_mul_norm_le fun v ↦ (mul_assoc _ _ _).le.trans
      ((mul_le_mul_of_nonneg_left (T.minNorm_mul_norm_le v) S.minNorm_nonneg).trans
        (S.minNorm_mul_norm_le (T v)))
  have hTd : 0 ≤ T.toLinearMap.det :=
    nonneg_of_mul_nonneg_right ((pow_nonneg (norm_nonneg _) 3).trans hT.1) hK₂
  rw [HasDistortion, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp]
  refine ⟨((pow_le_pow_left₀ (norm_nonneg _) (S.opNorm_comp_le T) 3).trans_eq
      (mul_pow _ _ 3)).trans ((mul_le_mul hS.1 hT.1 (pow_nonneg (norm_nonneg _) 3)
      ((pow_nonneg (norm_nonneg _) 3).trans hS.1)).trans_eq (by ring)),
    (mul_le_mul hS.2 hT.2 hTd (mul_nonneg hL₁ (pow_nonneg S.minNorm_nonneg 3))).trans
      ((le_of_eq (by rw [mul_pow]; ring)).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
        (mul_nonneg S.minNorm_nonneg T.minNorm_nonneg) hmin 3) (mul_nonneg hL₁ hL₂)))⟩

private lemma cle_hasDistortion {K : ℝ} (e : E3 ≃L[ℝ] E3) (hd : 0 < (e : E3 →ₗ[ℝ] E3).det)
    (ho : e.outerDilatation ≤ K) (hi : e.innerDilatation ≤ K) :
    HasDistortion K K (e : E3 →L[ℝ] E3) :=
  ⟨(e.opNorm_pow_le_outerDilatation_mul_det hd).trans (mul_le_mul_of_nonneg_right ho hd.le),
   (e.det_le_innerDilatation_mul_minNorm_pow hd).trans
     (mul_le_mul_of_nonneg_right hi (pow_nonneg (ContinuousLinearMap.minNorm_nonneg _) 3))⟩

private lemma cle_symm_hasDistortion {K : ℝ} (e : E3 ≃L[ℝ] E3) (hd : 0 < (e : E3 →ₗ[ℝ] E3).det)
    (ho : e.outerDilatation ≤ K) (hi : e.innerDilatation ≤ K) :
    HasDistortion K K (e.symm : E3 →L[ℝ] E3) := by
  have hsd : 0 < (e.symm : E3 →ₗ[ℝ] E3).det := by
    have : (e.symm : E3 →ₗ[ℝ] E3).det * (e : E3 →ₗ[ℝ] E3).det = 1 := by
      rw [← LinearMap.det_comp, show (e.symm : E3 →ₗ[ℝ] E3).comp (e : E3 →ₗ[ℝ] E3) =
        LinearMap.id from LinearMap.ext fun v ↦ e.symm_apply_apply v, LinearMap.det_id]
    nlinarith
  exact cle_hasDistortion e.symm hsd (e.outerDilatation_symm ▸ hi)
    (by rw [← e.symm.outerDilatation_symm, ContinuousLinearEquiv.symm_symm]; exact ho)

private lemma smul_id_hasDistortion {c : ℝ} (hc : 0 < c) :
    HasDistortion 1 1 (c • ContinuousLinearMap.id ℝ E3) := by
  rw [HasDistortion, ContinuousLinearMap.toLinearMap_smul, LinearMap.det_smul,
    finrank_euclideanSpace_fin, ContinuousLinearMap.coe_id, LinearMap.det_id]
  simp only [mul_one, one_mul]
  exact ⟨pow_le_pow_left₀ (norm_nonneg _) (ContinuousLinearMap.opNorm_le_bound _ hc.le
    fun _ ↦ by simp [norm_smul, abs_of_pos hc]) 3, pow_le_pow_left₀ hc.le
    ((c • ContinuousLinearMap.id ℝ E3).le_minNorm_of_forall_mul_norm_le fun _ ↦ by
      simp [norm_smul, abs_of_pos hc]) 3⟩

private lemma volume_bad_distortion_eq_zero {KO KI : ℝ} {f : E3 → E3} {U : Set E3}
    (hf : IsQuasiregularOn KO KI f U) (hlip : LocallyLipschitzOn U f) :
    volume {x | x ∈ U ∧ ¬ (DifferentiableAt ℝ f x ∧ HasDistortion KO KI (fderiv ℝ f x))} = 0 := by
  rcases hf with ⟨_, _, hU, _, D, hD, _, hout, hin⟩
  rw [ae_restrict_iff' hU.measurableSet] at hout hin
  have hae := (ae_restrict_iff' hU.measurableSet).mp (hD.ae_eq hlip.hasWeakFDerivOn_fderiv)
  have hall : ∀ᵐ x ∂(volume : Measure E3),
      x ∈ U → DifferentiableAt ℝ f x ∧ HasDistortion KO KI (fderiv ℝ f x) := by
    filter_upwards [hlip.ae_differentiableAt_of_mem (μ := volume) hU, hout, hin, hae]
      with x hdx ho hi heq hx
    exact ⟨hdx hx, by simpa [heq hx] using ho hx, by simpa [heq hx] using hi hx⟩
  simpa [Classical.not_imp] using ae_iff.mp hall

private lemma volume_coord_eq_zero (j : Fin 3) (c : ℝ) : volume {x : E3 | x j = c} = 0 := by
  let φ : E3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj j).toLinearMap; let x₀ := EuclideanSpace.single j c
  rw [show {x : E3 | x j = c} = (· + x₀) '' (LinearMap.ker φ : Set E3) by
    ext x; refine ⟨fun hx ↦ ⟨x - x₀, ?_, sub_add_cancel x x₀⟩, fun ⟨y, hy, hxy⟩ ↦ ?_⟩
    · change x j - x₀ j = 0; rw [show x₀ j = c by simp [x₀], show x j = c from hx, sub_self]
    · rw [← hxy]; have hy0 : y j = 0 := hy; simp [x₀, hy0],
    image_add_right, measure_preimage_add_right]
  exact Measure.addHaar_submodule volume (LinearMap.ker φ) fun ht ↦ by
    have h0 : φ (EuclideanSpace.single j 1) = 0 :=
      LinearMap.mem_ker.mp (ht.symm ▸ Submodule.mem_top); simp [φ] at h0

private lemma zorichGroup_countable : (zorichGroup : Set (E3 ≃ᵃⁱ[ℝ] E3)).Countable := by
  let g : Bool × Fin 2 × Fin 2 × ℤ × ℤ → (E3 ≃ᵃⁱ[ℝ] E3) := fun ⟨s, i, j, a, b⟩ ↦
    if s then zorichReflect i a * zorichReflect j b else (zorichReflect i a * zorichReflect j b)⁻¹
  have hinv : ∀ l : List _, (l.map g).prod⁻¹ = ((l.map fun x ↦ (!x.1, x.2)).reverse.map g).prod :=
    fun l ↦ by
      induction l with
      | nil => simp
      | cons x xs ih =>
        simp only [List.map_cons, List.prod_cons, mul_inv_rev, List.reverse_cons, List.map_append,
          List.prod_append, List.map_nil, List.prod_nil, mul_one, ih]
        congr 1; rcases x with ⟨s, i, j, a, b⟩; cases s <;> simp [g]
  refine (Set.countable_range (fun l : List _ ↦ (l.map g).prod)).mono fun R hR ↦ ?_
  induction hR using Subgroup.closure_induction with
  | mem _ h => rcases h with ⟨i, j, a, b, _, _, rfl⟩; exact ⟨[(true, i, j, a, b)], by simp [g]⟩
  | one => exact ⟨[], rfl⟩
  | mul _ _ _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨l₁, rfl⟩; rcases ih₂ with ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, by simp⟩
  | inv _ _ ih => rcases ih with ⟨l, rfl⟩; exact ⟨_, (hinv l).symm⟩

private lemma zorichMap_preimage_null_of_Icc (h : ZorichBaseMap) {S : Set E3} (hS : volume S = 0) :
    volume (zorichMap h ⁻¹' S ∩ {z : E3 | z 2 ∈ Icc (0 : ℝ) 3}) = 0 := by
  let V (b : Bool) : Set E3 := {v | 1 ≤ ‖v‖ ∧ ‖v‖ ≤ Real.exp 3 ∧ (if b then 0 ≤ v 2 else v 2 ≤ 0)}
  have hlift : ∀ b : Bool, ∃ (L : ℝ≥0) (g : E3 → E3),
      (∀ v ∈ V b, zorichMap h (g v) = v) ∧ LipschitzOnWith L g (V b) := fun b ↦ by
    obtain ⟨L, g, hL, hgr, hgl⟩ := exists_lift_dist_le h (r₁ := 1) (r₂ := Real.exp 3) zero_lt_one b
    exact ⟨⟨L, hL.le⟩, g, fun v hv ↦ hgr v hv.1 hv.2.1 hv.2.2, lipschitzOnWith_iff_dist_le_mul.mpr
      fun u hu v hv ↦ hgl u v hu.1 hu.2.1 hu.2.2 hv.1 hv.2.1 hv.2.2⟩
  choose Lb gb hgb_r hgb_l using hlift
  refine measure_mono_null (t := ⋃ (b : Bool), ⋃ R ∈ (zorichGroup : Set (E3 ≃ᵃⁱ[ℝ] E3)),
      (R ∘ gb b) '' (S ∩ V b)) (fun z ⟨hzS, hz2⟩ ↦ ?_)
    (measure_iUnion_null fun b ↦ (measure_biUnion_null_iff zorichGroup_countable).mpr fun R _ ↦
      ((R.isometry.lipschitzWith.lipschitzOnWith.comp (hgb_l b) (mapsTo_univ _ _)).mono
        inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
        (measure_mono_null inter_subset_left hS))
  set v := zorichMap h z; let b := decide (0 ≤ v 2)
  have hv : v ∈ V b := ⟨by rw [norm_zorichMap]; exact Real.one_le_exp hz2.1,
    by rw [norm_zorichMap]; exact Real.exp_le_exp.mpr hz2.2, by
    by_cases h0 : 0 ≤ v 2
    · simp [b, h0]
    · simp only [b, h0, decide_false, Bool.false_eq_true, ↓reduceIte]; linarith⟩
  obtain ⟨R, hR, hRz⟩ := (zorichMap_eq_iff_exists_zorichGroup h).mp (hgb_r b v hv).symm
  exact mem_iUnion.mpr ⟨b, mem_biUnion hR ⟨v, ⟨hzS, hv⟩, hRz.symm⟩⟩

private lemma alphaSlab_preimage_null_of_Icc {S : Set E3} (hS : volume S = 0) :
    volume (alphaSlab ⁻¹' S ∩ {w : E3 | w 2 ∈ Icc (0 : ℝ) 1}) = 0 := by
  let invB (n m : ℤ) (z : E3) : E3 :=
    (beamToUnit n m).symm (alphaPrimeInv ((unitToTargetBeam n m).symm z))
  have hinv_lip : ∀ n m : ℤ, LipschitzOnWith 1 (invB n m) (targetBeamPrism n m) := fun n m ↦
    lipschitzOnWith_iff_dist_le_mul.mpr fun z₁ hz₁ z₂ hz₂ ↦ by
      simp only [invB, (beamToUnit n m).symm.isometry.dist_eq]
      have hzV : ∀ z ∈ targetBeamPrism n m, (unitToTargetBeam n m).symm z ∈ targetPrismV :=
        fun z hz ↦ (unitToTargetBeam_mem_targetBeamPrism_iff n m ((unitToTargetBeam n m).symm z)).mp
          (by rwa [(unitToTargetBeam n m).apply_symm_apply])
      exact (lipschitzOnWith_alphaPrimeInv.dist_le_mul _ (hzV z₁ hz₁) _ (hzV z₂ hz₂)).trans_eq
        (by rw [(unitToTargetBeam n m).symm.isometry.dist_eq])
  refine measure_mono_null (t := ⋃ (n : ℤ) (m : ℤ), invB n m '' (S ∩ targetBeamPrism n m))
    (fun w ⟨hwS, hw2⟩ ↦ ?_) (measure_iUnion_null fun n ↦ measure_iUnion_null fun m ↦
      ((hinv_lip n m).mono inter_subset_right).addHaar_image_eq_zero volume volume le_rfl
        (measure_mono_null inter_subset_left hS))
  set n := zorichBeamIdx (w 0); set m := zorichBeamIdx (w 1); have hwm := mem_beamPrism_self hw2
  refine mem_iUnion.mpr ⟨n, mem_iUnion.mpr ⟨m, ⟨alphaBeam n m w,
    ⟨by simpa [alphaSlab_def] using hwS, alphaBeam_mapsTo n m hwm⟩, ?_⟩⟩⟩
  dsimp only [invB]; rw [alphaBeam_def, AffineIsometryEquiv.symm_apply_apply,
    alphaPrime_leftInv ((beamToUnit_mem_unitPrismU_iff n m w).mpr hwm),
    AffineIsometryEquiv.symm_apply_apply]

/-- Uniform analytic quasiregularity of `interpMapP h d` on $\mathrm{int}(A(1, e^{1/d}))$ with
dilatation bound `interpDilatation h = 324 * zorichPowerDilatation h` independent of $d$. -/
theorem isQuasiregularOn_interpMapP (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    IsKQuasiregularOn (interpDilatation h) (interpMapP h d)
      (interior (roundRing 1 (Real.exp (1 / (d : ℝ))))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd.pos; set K_Z := zorichDilatation h
  have hKZ0 : 0 < K_Z := zero_lt_one.trans_le (isQuasiregularOn_zorichMap h).one_le_outer
  let OddGrid : Set E3 :=
    (⋃ k : ℤ, {x | x 0 = 2 * (k : ℝ) - 1}) ∪ (⋃ l : ℤ, {x | x 1 = 2 * (l : ℝ) - 1})
  have hOdd_null : volume OddGrid = 0 := measure_union_null
    (measure_iUnion_null fun _ ↦ volume_coord_eq_zero 0 _)
    (measure_iUnion_null fun _ ↦ volume_coord_eq_zero 1 _)
  let GoodZ : Set E3 := {y | ∃ e : E3 ≃L[ℝ] E3, HasFDerivAt (zorichMap h) (e : E3 →L[ℝ] E3) y ∧
    0 < (e : E3 →ₗ[ℝ] E3).det ∧ e.outerDilatation ≤ K_Z ∧ e.innerDilatation ≤ K_Z}
  have hGoodZ_null : volume GoodZᶜ = 0 := ae_iff.mp (zorichMap_ae_fderiv_equiv h)
  let BadZ : Set E3 := GoodZᶜ ∪ OddGrid ∪ (zorichMap h ⁻¹' {v | 1 < ‖v‖ ∧
    ¬ (DifferentiableAt ℝ closingBeta v ∧ HasDistortion 9 3 (fderiv ℝ closingBeta v))} ∩
      {z | z 2 ∈ Icc (0 : ℝ) 3})
  have hBadZ_null : volume BadZ = 0 := measure_union_null (measure_union_null hGoodZ_null hOdd_null)
    (zorichMap_preimage_null_of_Icc h (volume_bad_distortion_eq_zero isQuasiregularOn_closingBeta
      (locallyLipschitzOn_closingBeta.mono fun _ (hv : 1 < _) ↦ hv.le)))
  let BadW : Set E3 := OddGrid ∪ {w | w ∈ interior slabDomain ∧ ¬ (DifferentiableAt ℝ alphaSlab w ∧
      HasDistortion alphaDilatation alphaDilatation (fderiv ℝ alphaSlab w))} ∪
    (alphaSlab ⁻¹' BadZ ∩ {w | w 2 ∈ Icc (0 : ℝ) 1})
  have hBadW_null : volume BadW = 0 := measure_union_null (measure_union_null hOdd_null
    (volume_bad_distortion_eq_zero isQuasiregularOn_alphaSlab locallyLipschitzOn_alphaSlab))
    (alphaSlab_preimage_null_of_Icc hBadZ_null)
  let BadY : Set E3 := GoodZᶜ ∪ (fun y : E3 ↦ (d : ℝ) • y) ⁻¹' BadW
  have hBadY_null : volume BadY = 0 := measure_union_null hGoodZ_null <| by
    let T : E3 →L[ℝ] E3 := (d : ℝ)⁻¹ • ContinuousLinearMap.id ℝ E3
    rw [show (fun y : E3 ↦ (d : ℝ) • y) ⁻¹' BadW = T '' BadW by
      ext y; simp only [T, mem_preimage, mem_image, smul_apply, ContinuousLinearMap.id_apply]
      exact ⟨fun hy ↦ ⟨(d : ℝ) • y, hy, inv_smul_smul₀ hd_pos.ne' y⟩,
        fun ⟨z, hz, hzy⟩ ↦ by rwa [← hzy, smul_inv_smul₀ hd_pos.ne']⟩]
    exact measure_image_eq_zero_of_locallyLipschitzOn isOpen_univ
      T.lipschitzWith.locallyLipschitz.locallyLipschitzOn (subset_univ _) hBadW_null
  refine isQuasiregularOn_of_locallyLipschitzOn_off_null (one_le_interpDilatation h)
    (one_le_interpDilatation h) isOpen_interior (locallyLipschitzOn_interpMapP h hd)
    (measure_union_null (measure_image_eq_zero_of_locallyLipschitzOn isOpen_univ
      (locallyLipschitzOn_zorichMap h) (subset_univ _) hBadY_null) (volume_coord_eq_zero 2 0)) ?_
  intro x ⟨hxU, hxZ⟩; have hx_bad : x ∉ zorichMap h '' BadY := fun hm ↦ hxZ (Or.inl hm)
  have hx2 : x 2 ≠ 0 := fun hm ↦ hxZ (Or.inr hm)
  have hxU' : 1 < ‖x‖ ∧ ‖x‖ < Real.exp (1 / (d : ℝ)) := by
    rwa [interior_roundRing zero_lt_one] at hxU
  let b := decide (0 < x 2)
  obtain ⟨Lg, g, hLg, hgr, hgl⟩ :=
    exists_lift_dist_le h (r₁ := 1) (r₂ := Real.exp (1 / (d : ℝ))) zero_lt_one b
  let N : Set E3 :=
    interior (roundRing 1 (Real.exp (1 / (d : ℝ)))) ∩ {v | if b then 0 < v 2 else v 2 < 0}
  have hN_open : IsOpen N := isOpen_interior.inter <| by
    by_cases hb : b = true
    · simp only [hb]; exact isOpen_lt continuous_const (EuclideanSpace.proj 2).continuous
    · simp only [hb]; exact isOpen_lt (EuclideanSpace.proj 2).continuous continuous_const
  have hxN : x ∈ N := ⟨hxU, by
    dsimp only [N, b]; split_ifs with h0
    · exact of_decide_eq_true h0
    · exact lt_of_le_of_ne (not_lt.mp fun h ↦ h0 (decide_eq_true h)) hx2⟩
  have hN_cond : ∀ v ∈ N, 1 ≤ ‖v‖ ∧ ‖v‖ ≤ Real.exp (1 / (d : ℝ)) ∧
      (if b then 0 ≤ v 2 else v 2 ≤ 0) := fun v ⟨hvU, hv2⟩ ↦ by
    have hv' : 1 < ‖v‖ ∧ ‖v‖ < Real.exp (1 / (d : ℝ)) := by
      rwa [interior_roundRing zero_lt_one] at hvU
    refine ⟨hv'.1.le, hv'.2.le, ?_⟩; change (if b then 0 < v 2 else v 2 < 0) at hv2
    by_cases hb : b = true <;> (simp only [hb] at hv2 ⊢; exact hv2.le)
  have hZg_ev : ∀ᶠ v in 𝓝 x, zorichMap h (g v) = v := eventually_of_mem
    (hN_open.mem_nhds hxN) fun v hv ↦ let ⟨h1, h2, h3⟩ := hN_cond v hv; hgr v h1 h2 h3
  have hlip_N : LipschitzOnWith ⟨Lg, hLg.le⟩ g N :=
    lipschitzOnWith_iff_dist_le_mul.mpr fun u hu v hv ↦ let ⟨a1, a2, a3⟩ := hN_cond u hu
      let ⟨b1, b2, b3⟩ := hN_cond v hv; hgl u v a1 a2 a3 b1 b2 b3
  set y₀ := g x; set w₀ := (d : ℝ) • y₀; set z₀ := alphaSlab w₀; set v₀ := zorichMap h z₀
  have hZy₀ : zorichMap h y₀ = x := hZg_ev.self_of_nhds
  have hy₀_nb : y₀ ∉ BadY := fun hm ↦ hx_bad ⟨y₀, hm, hZy₀⟩
  obtain ⟨e₁, he₁_fd, he₁_det, he₁_out, he₁_in⟩ : y₀ ∈ GoodZ :=
    by_contra fun hm ↦ hy₀_nb (Or.inl hm)
  have hw₀_nb : w₀ ∉ BadW := fun hm ↦ hy₀_nb (Or.inr hm)
  have hy₀2 : y₀ 2 ∈ Ioo (0 : ℝ) (1 / (d : ℝ)) := by
    have hn : Real.exp (y₀ 2) = ‖x‖ := by rw [← norm_zorichMap h, hZy₀]
    exact ⟨Real.one_lt_exp_iff.mp (hn.symm ▸ hxU'.1), Real.exp_lt_exp.mp (hn.symm ▸ hxU'.2)⟩
  have hw₀2 : w₀ 2 ∈ Ioo (0 : ℝ) 1 := ⟨mul_pos hd_pos hy₀2.1, (lt_div_iff₀' hd_pos).mp hy₀2.2⟩
  have hw₀_int : w₀ ∈ interior slabDomain := interior_slabDomain.symm ▸ ⟨hw₀2, fun hF ↦
    hw₀_nb (Or.inl (Or.inl (hF.1.imp (fun ⟨k, hk⟩ ↦ mem_iUnion.mpr ⟨k, hk⟩)
      (fun ⟨l, hl⟩ ↦ mem_iUnion.mpr ⟨l, hl⟩))))⟩
  have hα_good : DifferentiableAt ℝ alphaSlab w₀ ∧ HasDistortion 36 36 (fderiv ℝ alphaSlab w₀) :=
    alphaDilatation_def ▸ by_contra fun hm ↦ hw₀_nb (Or.inl (Or.inr ⟨hw₀_int, hm⟩))
  have hz₀_nb : z₀ ∉ BadZ := fun hm ↦ hw₀_nb (Or.inr ⟨hm, Ioo_subset_Icc_self hw₀2⟩)
  obtain ⟨e₂, he₂_fd, he₂_det, he₂_out, he₂_in⟩ : z₀ ∈ GoodZ :=
    by_contra fun hm ↦ hz₀_nb (Or.inl (Or.inl hm))
  have hz₀2 : z₀ 2 ∈ Ioo (0 : ℝ) 3 :=
    ⟨alphaSlab_z_pos_of_interior hw₀_int, alphaSlab_z_lt_three_of_interior hw₀_int⟩
  have hβ_good :
      DifferentiableAt ℝ closingBeta v₀ ∧ HasDistortion 9 3 (fderiv ℝ closingBeta v₀) :=
    by_contra fun hm ↦ hz₀_nb (Or.inr
      ⟨⟨by rw [norm_zorichMap]; exact Real.one_lt_exp_iff.mpr hz₀2.1, hm⟩,
       Ioo_subset_Icc_self hz₀2⟩)
  have hαcomp_fd := hα_good.1.hasFDerivAt.comp x (((d : ℝ) • ContinuousLinearMap.id ℝ E3
    ).hasFDerivAt.comp x (he₁_fd.of_local_left_inverse
      (hlip_N.continuousOn.continuousAt (hN_open.mem_nhds hxN)) hZg_ev))
  have hF_fd := he₂_fd.comp x hαcomp_fd
  have hF_dist := (cle_hasDistortion e₂ he₂_det he₂_out he₂_in).comp (by positivity) hKZ0.le
    (by positivity) (hα_good.2.comp (by positivity) (by norm_num) (by positivity)
      ((smul_id_hasDistortion hd_pos).comp hKZ0 zero_le_one hKZ0.le
        (cle_symm_hasDistortion e₁ he₁_det he₁_out he₁_in)))
  set p := zorichBeamIdx (z₀ 0); set q := zorichBeamIdx (z₀ 1)
  have hC_idx : ∀ᶠ v in 𝓝 x, zorichBeamIdx ((alphaSlab ((d : ℝ) • g v)) 0) = p ∧
      zorichBeamIdx ((alphaSlab ((d : ℝ) • g v)) 1) = q := (hαcomp_fd.continuousAt.eventually
      (((isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 3)).continuous).inter
        (isOpen_Ioo.preimage (EuclideanSpace.proj (1 : Fin 3)).continuous)).mem_nhds
        ⟨⟨lt_of_le_of_ne (zorichBeamIdx_bounds (z₀ 0)).1 fun heq ↦
            hz₀_nb (Or.inl (Or.inr (Or.inl (mem_iUnion.mpr ⟨p, heq.symm⟩)))),
          (zorichBeamIdx_bounds (z₀ 0)).2⟩,
         ⟨lt_of_le_of_ne (zorichBeamIdx_bounds (z₀ 1)).1 fun heq ↦
            hz₀_nb (Or.inl (Or.inr (Or.inr (mem_iUnion.mpr ⟨q, heq.symm⟩)))),
          (zorichBeamIdx_bounds (z₀ 1)).2⟩⟩)).mono
      fun _ hc ↦ ⟨zorichBeamIdx_eq_of_mem_Ico hc.1.1.le hc.1.2,
        zorichBeamIdx_eq_of_mem_Ico hc.2.1.le hc.2.2⟩
  have hP_ev : ∀ᶠ v in 𝓝 x, interpMapP h d v = closingTarget h (alphaSlab ((d : ℝ) • g v)) := by
    filter_upwards [hN_open.mem_nhds hxN] with v hv
    obtain ⟨h1, h2, h3⟩ := hN_cond v hv; have hgv := hgr v h1 h2 h3
    have hn : Real.exp ((g v) 2) = ‖v‖ := by rw [← norm_zorichMap h, hgv]
    conv_lhs => rw [← hgv]
    exact interpMapP_comp_zorichMap h hd
      ⟨Real.one_le_exp_iff.mp (hn.symm ▸ h1), Real.exp_le_exp.mp (hn.symm ▸ h2)⟩
  have hK_eq : interpDilatation h = 324 * K_Z ^ 2 :=
    (interpDilatation_def h).trans (congrArg (324 * ·) (zorichPowerDilatation_def h))
  by_cases hcen : 3 ∣ p ∧ 3 ∣ q
  · have hd1 := hF_dist.mono (by positivity) (by nlinarith) (by nlinarith)
    exact ⟨_, hF_fd.congr_of_eventuallyEq ((hP_ev.and hC_idx).mono fun _ ⟨hv, hc0, hc1⟩ ↦ by
      rw [hv, closingTarget_def, hc0, hc1, ite_eq_left hcen]; rfl), hK_eq ▸ hd1.1, hK_eq ▸ hd1.2⟩
  · have hd2 := (hβ_good.2.comp (by positivity) (by norm_num) (by positivity) hF_dist).mono
      (by positivity) (by nlinarith) (by nlinarith)
    exact ⟨_, (hβ_good.1.hasFDerivAt.comp x hF_fd).congr_of_eventuallyEq
      ((hP_ev.and hC_idx).mono fun _ ⟨hv, hc0, hc1⟩ ↦ by
        rw [hv, closingTarget_def, hc0, hc1, ite_eq_right hcen]; rfl), hK_eq ▸ hd2.1, hK_eq ▸ hd2.2⟩

/-- Uniform upper bound on the maximal dilatation of `interpMapP h d`, independent of $d$. -/
theorem maxDilatationOn_interpMapP_le (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    maxDilatationOn (interpMapP h d) (interior (roundRing 1 (Real.exp (1 / (d : ℝ))))) ≤
      interpDilatation h :=
  maxDilatationOn_le_of_isKQuasiregularOn (isQuasiregularOn_interpMapP h hd)

end QuasiregularityOfP

section ZAxisAndTheorem2

/-- Explicit vertical-axis formula for `interpMapP`: $P(0, 0, t) = (0, 0, t^{3d})$ for
$1 \le t \le e^{1/d}$. -/
theorem interpMapP_zaxis (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) {t : ℝ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ Real.exp (1 / (d : ℝ))) :
    interpMapP h d (WithLp.toLp 2 ![0, 0, t]) = WithLp.toLp 2 ![0, 0, t ^ (3 * d)] := by
  obtain ⟨hZy, hy2, _, hα, hZ⟩ := zaxis_lift h hd ht1 ht2
  have h0 : zorichBeamIdx (0 : ℝ) = 0 := by rw [zorichBeamIdx_def]; norm_num
  rw [← hZy, interpMapP_comp_zorichMap h hd hy2, interpLift_def, hα, closingTarget_def,
    ite_eq_left (by simp [h0]), hZ]

private lemma eq_zaxis_vec {x : E3} (hx : x ∈ nonnegZAxis) : x = WithLp.toLp 2 ![0, 0, x 2] := by
  ext j; fin_cases j <;> simp [hx.1, hx.2.1]

private lemma norm_zaxis_vec {t : ℝ} (ht : 0 ≤ t) : ‖(WithLp.toLp 2 ![0, 0, t] : E3)‖ = t :=
  (sq_eq_sq₀ (norm_nonneg _) ht).mp (by rw [norm_sq_fin3]; simp)

private lemma norm_zaxis_mem {x : E3} (hx : x ∈ nonnegZAxis) : ‖x‖ = x 2 :=
  (congrArg norm (eq_zaxis_vec hx)).trans (norm_zaxis_vec hx.2.2)

private lemma rpow_inv_three_mul_le {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t)
    (ht3 : t ≤ Real.exp 3) : t ^ (1 / ((3 * d : ℕ) : ℝ)) ≤ Real.exp (1 / (d : ℝ)) :=
  (Real.rpow_le_rpow ht ht3 (by positivity)).trans_eq
    (by rw [← Real.exp_mul]; congr 1; push_cast; field_simp [(Nat.cast_pos.mpr hd).ne'])

private lemma zaxis_rpow_cancel {d : ℕ} (hd : 0 < d) {t : ℝ} (ht : 0 ≤ t) :
    ((t ^ (3 * d)) ^ (1 / ((3 * d : ℕ) : ℝ)) = t) ∧
      ((t ^ (1 / ((3 * d : ℕ) : ℝ))) ^ (3 * d) = t) := by
  have h3d : ((3 * d : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (by decide) hd.ne')
  exact ⟨by rw [← Real.rpow_natCast, ← Real.rpow_mul ht, mul_one_div_cancel h3d, Real.rpow_one],
    by rw [← Real.rpow_natCast, ← Real.rpow_mul ht, one_div_mul_cancel h3d, Real.rpow_one]⟩

/-- Explicit homeomorphism induced by `interpMapP h d` from $L \cap A(1, e^{1/d})$ onto
$L \cap A(1, e^3)$. -/
noncomputable def interpMapP_zaxis_homeomorph (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    (nonnegZAxis ∩ roundRing 1 (Real.exp (1 / (d : ℝ))) : Set (EuclideanSpace ℝ (Fin 3))) ≃ₜ
      (nonnegZAxis ∩ roundRing 1 (Real.exp 3) : Set (EuclideanSpace ℝ (Fin 3))) where
  toFun x := ⟨interpMapP h d x.1, by
    obtain ⟨hxL, h1, h2⟩ := x.2; rw [norm_zaxis_mem hxL] at h1 h2
    rw [eq_zaxis_vec hxL, interpMapP_zaxis h hd h1 h2]
    refine ⟨⟨rfl, rfl, pow_nonneg hxL.2.2 _⟩, ?_⟩
    rw [mem_roundRing_iff, norm_zaxis_vec (pow_nonneg hxL.2.2 _)]
    exact ⟨one_le_pow₀ h1, (pow_le_pow_left₀ hxL.2.2 h2 _).trans_eq (by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; field_simp [(Nat.cast_pos.mpr hd.pos).ne'])⟩⟩
  invFun y := ⟨WithLp.toLp 2 ![0, 0, (y.1 2) ^ (1 / ((3 * d : ℕ) : ℝ))], by
    obtain ⟨hyL, h1, h2⟩ := y.2; rw [norm_zaxis_mem hyL] at h1 h2
    have hr1 : 1 ≤ (y.1 2) ^ (1 / ((3 * d : ℕ) : ℝ)) := Real.one_le_rpow h1 (by positivity)
    exact ⟨⟨rfl, rfl, zero_le_one.trans hr1⟩, by
      rw [mem_roundRing_iff, norm_zaxis_vec (zero_le_one.trans hr1)]
      exact ⟨hr1, rpow_inv_three_mul_le hd.pos hyL.2.2 h2⟩⟩⟩
  left_inv x := Subtype.ext <| by
    obtain ⟨hxL, h1, h2⟩ := x.2; rw [norm_zaxis_mem hxL] at h1 h2
    conv_rhs => rw [eq_zaxis_vec hxL]
    dsimp only; rw [eq_zaxis_vec hxL, interpMapP_zaxis h hd h1 h2]; ext j; fin_cases j <;> try rfl
    exact (zaxis_rpow_cancel hd.pos hxL.2.2).1
  right_inv y := Subtype.ext <| by
    obtain ⟨hyL, h1, h2⟩ := y.2; rw [norm_zaxis_mem hyL] at h1 h2
    dsimp only; rw [interpMapP_zaxis h hd (Real.one_le_rpow h1 (by positivity))
      (rpow_inv_three_mul_le hd.pos hyL.2.2 h2), eq_zaxis_vec hyL]; ext j; fin_cases j <;> try rfl
    exact (zaxis_rpow_cancel hd.pos hyL.2.2).2
  continuous_toFun := Continuous.subtype_mk
    ((continuousOn_interpMapP h hd).comp_continuous continuous_subtype_val fun x ↦ x.2.2) _
  continuous_invFun := Continuous.subtype_mk (by
    rw [show (fun y : (nonnegZAxis ∩ roundRing 1 (Real.exp 3) : Set E3) ↦
        (WithLp.toLp 2 ![0, 0, (y.1 2) ^ (1 / ((3 * d : ℕ) : ℝ))] : E3)) =
        fun y ↦ (y.1 2) ^ (1 / ((3 * d : ℕ) : ℝ)) • EuclideanSpace.single (2 : Fin 3) 1 by
      funext y; ext j; fin_cases j <;> simp]
    exact (((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).rpow_const
      fun _ ↦ Or.inr (by positivity)).smul continuous_const) _
/-- Evaluation formula for `interpMapP_zaxis_homeomorph`. -/
@[simp] lemma interpMapP_zaxis_homeomorph_apply (h : ZorichBaseMap) {d : ℕ} (hd : Odd d)
    (x : (nonnegZAxis ∩ roundRing 1 (Real.exp (1 / (d : ℝ))) : Set (EuclideanSpace ℝ (Fin 3)))) :
    (interpMapP_zaxis_homeomorph h hd x : EuclideanSpace ℝ (Fin 3)) = interpMapP h d x := rfl

/-- `interpMapP h d` maps $L \cap A(1, e^{1/d})$ homeomorphically onto
$L \cap A(1, e^3) \subset L$. -/
theorem interpMapP_homeomorph_zaxis (h : ZorichBaseMap) {d : ℕ} (hd : Odd d) :
    ∃ φ : (nonnegZAxis ∩ roundRing 1 (Real.exp (1 / (d : ℝ))) : Set (EuclideanSpace ℝ (Fin 3))) ≃ₜ
      (nonnegZAxis ∩ roundRing 1 (Real.exp 3) : Set (EuclideanSpace ℝ (Fin 3))),
      ∀ x, (φ x : EuclideanSpace ℝ (Fin 3)) = interpMapP h d x :=
  ⟨interpMapP_zaxis_homeomorph h hd, fun _ ↦ rfl⟩

/-- There exists a uniform dilatation constant $K \ge 1$ (independent of $d$) such that for every
odd $d \in \mathbb{N}$ there is a continuous surjective $K$-quasiregular interpolation
$P : A(1, e^{1/d}) \to \overline{B(0, e^3)}$ matching $p_d$ on $\{\lVert x \rVert = 1\}$, matching
$p_{3d}$ on $\{\lVert x \rVert = e^{1/d}\}$, and satisfying $P(0, 0, t) = (0, 0, t^{3d})$ on
$L \cap A(1, e^{1/d})$. -/
theorem thm_interp (h : ZorichBaseMap) : ∃ K ≥ 1, ∀ (d : ℕ), Odd d →
      ∃ P : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContinuousOn P (roundRing 1 (Real.exp (1 / (d : ℝ)))) ∧
        MapsTo P (roundRing 1 (Real.exp (1 / (d : ℝ)))) (closedBall 0 (Real.exp 3)) ∧
        SurjOn P (roundRing 1 (Real.exp (1 / (d : ℝ)))) (closedBall 0 (Real.exp 3)) ∧
        IsKQuasiregularOn K P (interior (roundRing 1 (Real.exp (1 / (d : ℝ))))) ∧
        (∀ x, ‖x‖ = 1 → P x = zorichPowerMap h d x) ∧
        (∀ x, ‖x‖ = Real.exp (1 / (d : ℝ)) → P x = zorichPowerMap h (3 * d) x) ∧
        (∀ t, 1 ≤ t → t ≤ Real.exp (1 / (d : ℝ)) →
          P (WithLp.toLp 2 ![0, 0, t]) = WithLp.toLp 2 ![0, 0, t ^ (3 * d)]) :=
  ⟨interpDilatation h, one_le_interpDilatation h, fun d hd ↦
    ⟨interpMapP h d, continuousOn_interpMapP h hd, interpMapP_mapsTo h hd, interpMapP_surjOn h hd,
      isQuasiregularOn_interpMapP h hd, fun _ hx ↦ interpMapP_inner h hd hx,
      fun _ hx ↦ interpMapP_outer h hd hx, fun _ h1 h2 ↦ interpMapP_zaxis h hd h1 h2⟩⟩

end ZAxisAndTheorem2

section GeneralizedInterpolation

private lemma smul_inv_mem_roundRing {R s : ℝ} (hR : 0 < R) {x : E3}
    (hx : x ∈ roundRing R (R * s)) : R⁻¹ • x ∈ roundRing 1 s := by
  rw [mem_roundRing_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
  exact ⟨(one_le_inv_mul₀ hR).mpr hx.1, (inv_mul_le_iff₀ hR).mpr hx.2⟩

/-- Outer power-map coefficient $c' = c \cdot R^{-2d}$. -/
noncomputable def interpCoeffNext (c R : ℝ) (d : ℕ) : ℝ := c * R ^ (-(2 * (d : ℤ)))
/-- Definitional equation for `interpCoeffNext`. -/
lemma interpCoeffNext_def (c R : ℝ) (d : ℕ) :
    interpCoeffNext c R d = c * R ^ (-(2 * (d : ℤ))) := rfl
/-- Positivity of `interpCoeffNext c R d` for $c > 0$ and $R > 0$. -/
lemma interpCoeffNext_pos {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (d : ℕ) :
    0 < interpCoeffNext c R d := mul_pos hc (zpow_pos hR _)

private lemma interpCoeffNext_mul_pow_pos {c R : ℝ} (hc : 0 < c) (hR : 0 < R) (d : ℕ) :
    0 < interpCoeffNext c R d * R ^ (3 * d) := mul_pos (interpCoeffNext_pos hc hR d) (pow_pos hR _)

/-- Scaling identity $c' \cdot R^{3d} = c \cdot R^d$ for $R \ne 0$. -/
lemma interpCoeffNext_mul_pow (c : ℝ) {R : ℝ} (hR : R ≠ 0) (d : ℕ) :
    interpCoeffNext c R d * R ^ (3 * d) = c * R ^ d := by
  rw [interpCoeffNext_def, mul_assoc, ← zpow_natCast R (3 * d), ← zpow_add₀ hR,
    show -(2 * (d : ℤ)) + ((3 * d : ℕ) : ℤ) = (d : ℤ) by push_cast; ring, zpow_natCast]

/-- Rescaled interpolation map $F_{R, d, c}(x) = (c' R^{3d}) \cdot P(R^{-1} x)$ on
$A(R, R e^{1/d})$. -/
noncomputable def interpMapGen (h : ZorichBaseMap) (R : ℝ) (d : ℕ) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  (interpCoeffNext c R d * R ^ (3 * d)) • interpMapP h d (R⁻¹ • x)
/-- Definitional equation for `interpMapGen`. -/
lemma interpMapGen_def (h : ZorichBaseMap) (R : ℝ) (d : ℕ) (c : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    interpMapGen h R d c x = (interpCoeffNext c R d * R ^ (3 * d)) • interpMapP h d (R⁻¹ • x) := rfl

/-- `interpMapGen h R d c` maps $A(R, R e^{1/d})$ into $\overline{B(0, c' R^{3d} e^3)}$. -/
theorem interpMapGen_mapsTo (h : ZorichBaseMap) {d : ℕ} {R c : ℝ}
    (hd : Odd d) (hR : 0 < R) (hc : 0 < c) :
    MapsTo (interpMapGen h R d c) (roundRing R (R * Real.exp (1 / (d : ℝ))))
      (closedBall 0 (interpCoeffNext c R d * R ^ (3 * d) * Real.exp 3)) := fun _ hx ↦ by
  have hs := interpCoeffNext_mul_pow_pos hc hR d
  rw [mem_closedBall_zero_iff, interpMapGen_def, norm_smul, Real.norm_eq_abs, abs_of_pos hs]
  exact mul_le_mul_of_nonneg_left
    (mem_closedBall_zero_iff.mp (interpMapP_mapsTo h hd (smul_inv_mem_roundRing hR hx))) hs.le

/-- Surjectivity of `interpMapGen h R d c` onto $\overline{B(0, c' R^{3d} e^3)}$. -/
theorem interpMapGen_surjOn (h : ZorichBaseMap) {d : ℕ} {R c : ℝ}
    (hd : Odd d) (hR : 0 < R) (hc : 0 < c) :
    SurjOn (interpMapGen h R d c) (roundRing R (R * Real.exp (1 / (d : ℝ))))
      (closedBall 0 (interpCoeffNext c R d * R ^ (3 * d) * Real.exp 3)) := fun z hz ↦ by
  set s := interpCoeffNext c R d * R ^ (3 * d); have hs := interpCoeffNext_mul_pow_pos hc hR d
  have hsz : s⁻¹ • z ∈ closedBall 0 (Real.exp 3) := by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs,
      inv_mul_le_iff₀ hs]; exact mem_closedBall_zero_iff.mp hz
  obtain ⟨u, hu, hPu⟩ := interpMapP_surjOn h hd hsz
  refine ⟨R • u, ?_, by rw [interpMapGen_def, inv_smul_smul₀ hR.ne', hPu, smul_inv_smul₀ hs.ne']⟩
  rw [mem_roundRing_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hR]
  exact ⟨by nlinarith [hu.1], mul_le_mul_of_nonneg_left hu.2 hR.le⟩

/-- Exact image identity $F_{R, d, c}(A(R, R e^{1/d})) = \overline{B(0, c' R^{3d} e^3)}$. -/
theorem interpMapGen_image_roundRing (h : ZorichBaseMap) {d : ℕ} {R c : ℝ}
    (hd : Odd d) (hR : 0 < R) (hc : 0 < c) :
    interpMapGen h R d c '' roundRing R (R * Real.exp (1 / (d : ℝ))) =
      closedBall 0 (interpCoeffNext c R d * R ^ (3 * d) * Real.exp 3) :=
  Subset.antisymm (interpMapGen_mapsTo h hd hR hc).image_subset (interpMapGen_surjOn h hd hR hc)

/-- Inner boundary condition for `interpMapGen`: $F_{R, d, c}(x) = c \cdot p_d(x)$ when
$\lVert x \rVert = R$. -/
theorem interpMapGen_inner (h : ZorichBaseMap) {d : ℕ} {R c : ℝ} (hd : Odd d) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = R) :
    interpMapGen h R d c x = c • zorichPowerMap h d x := by
  rw [interpMapGen_def, interpMapP_inner h hd (by rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hR, hx, inv_mul_cancel₀ hR.ne']),
    zorichPowerMap_smul h hd (inv_nonneg.mpr hR.le), smul_smul, interpCoeffNext_mul_pow c hR.ne' d,
    inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero d hR.ne'), mul_one]

/-- Outer boundary condition for `interpMapGen`: $F_{R, d, c}(x) = c' \cdot p_{3d}(x)$ when
$\lVert x \rVert = R e^{1/d}$. -/
theorem interpMapGen_outer (h : ZorichBaseMap) {d : ℕ} {R c : ℝ} (hd : Odd d) (hR : 0 < R)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : ‖x‖ = R * Real.exp (1 / (d : ℝ))) :
    interpMapGen h R d c x = interpCoeffNext c R d • zorichPowerMap h (3 * d) x := by
  rw [interpMapGen_def, interpMapP_outer h hd (by rw [norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hR, hx, inv_mul_cancel_left₀ hR.ne']),
    zorichPowerMap_smul h ((by decide : Odd 3).mul hd) (inv_nonneg.mpr hR.le), smul_smul, inv_pow,
    mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hR.ne'), mul_one]

/-- `interpMapGen h R d c` is globally Lipschitz on $A(R, R e^{1/d})$. -/
theorem lipschitzOnWith_interpMapGen (h : ZorichBaseMap) {d : ℕ} {R c : ℝ} (hd : Odd d)
    (hR : 0 < R) (hc : 0 < c) : ∃ L : ℝ≥0, LipschitzOnWith L (interpMapGen h R d c)
      (roundRing R (R * Real.exp (1 / (d : ℝ)))) := by
  obtain ⟨LP, hLP⟩ := lipschitzOnWith_interpMapP h hd
  set s := interpCoeffNext c R d * R ^ (3 * d); have hs := interpCoeffNext_mul_pow_pos hc hR d
  refine ⟨⟨s * (LP : ℝ) * R⁻¹, by positivity⟩,
    lipschitzOnWith_iff_dist_le_mul.mpr fun x hx y hy ↦ ?_⟩
  rw [interpMapGen_def, interpMapGen_def, dist_smul₀, Real.norm_eq_abs, abs_of_pos hs]
  have hd_le := hLP.dist_le_mul _ (smul_inv_mem_roundRing hR hx) _ (smul_inv_mem_roundRing hR hy)
  rw [dist_smul₀, Real.norm_eq_abs, abs_inv, abs_of_pos hR] at hd_le
  exact (mul_le_mul_of_nonneg_left hd_le hs.le).trans_eq
    (by change s * ((LP : ℝ) * (R⁻¹ * dist x y)) = (s * (LP : ℝ) * R⁻¹) * dist x y; ring)

/-- `interpMapGen h R d c` is continuous on $A(R, R e^{1/d})$. -/
theorem continuousOn_interpMapGen (h : ZorichBaseMap) {d : ℕ} {R c : ℝ} (hd : Odd d) (hR : 0 < R)
    (hc : 0 < c) : ContinuousOn (interpMapGen h R d c) (roundRing R (R * Real.exp (1 / (d : ℝ)))) :=
  (lipschitzOnWith_interpMapGen h hd hR hc).choose_spec.continuousOn

/-- Uniform analytic quasiregularity of `interpMapGen h R d c` on $\mathrm{int}(A(R, R e^{1/d}))$
with dilatation bound `interpDilatation h` independent of $d$, $c$, and $R$. -/
theorem isQuasiregularOn_interpMapGen (h : ZorichBaseMap) {d : ℕ} {R c : ℝ} (hd : Odd d)
    (hR : 0 < R) (hc : 0 < c) : IsKQuasiregularOn (interpDilatation h) (interpMapGen h R d c)
      (interior (roundRing R (R * Real.exp (1 / (d : ℝ))))) := by
  have hdom : {x : E3 | R⁻¹ • x ∈ interior (roundRing 1 (Real.exp (1 / (d : ℝ))))} =
      interior (roundRing R (R * Real.exp (1 / (d : ℝ)))) := by
    ext x; simp only [mem_ofPred_eq, interior_roundRing zero_lt_one, interior_roundRing hR,
      norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hR]
    exact and_congr (one_lt_inv_mul₀ hR) (inv_mul_lt_iff₀ hR)
  exact hdom ▸ (isQuasiregularOn_interpMapP h hd).comp_smul_conj
    (interpCoeffNext_mul_pow_pos hc hR d) (inv_pos.mpr hR)

/-- Uniform upper bound on the maximal dilatation of `interpMapGen h R d c`, independent of $d$,
$c$, and $R$. -/
theorem maxDilatationOn_interpMapGen_le (h : ZorichBaseMap) {d : ℕ} {R c : ℝ} (hd : Odd d)
    (hR : 0 < R) (hc : 0 < c) :
    maxDilatationOn (interpMapGen h R d c) (interior (roundRing R (R * Real.exp (1 / (d : ℝ))))) ≤
      interpDilatation h :=
  maxDilatationOn_le_of_isKQuasiregularOn (isQuasiregularOn_interpMapGen h hd hR hc)

/-- Explicit vertical-axis formula: $F_{R, d, c}(0, 0, t) = (0, 0, c' t^{3d})$ on
$[R, R e^{1/d}]$. -/
theorem interpMapGen_zaxis (h : ZorichBaseMap) {d : ℕ} {R c t : ℝ} (hd : Odd d) (hR : 0 < R)
    (ht1 : R ≤ t) (ht2 : t ≤ R * Real.exp (1 / (d : ℝ))) :
    interpMapGen h R d c (WithLp.toLp 2 ![0, 0, t]) =
      WithLp.toLp 2 ![0, 0, interpCoeffNext c R d * t ^ (3 * d)] := by
  rw [interpMapGen_def, show R⁻¹ • (WithLp.toLp 2 ![0, 0, t] : E3) =
      WithLp.toLp 2 ![0, 0, R⁻¹ * t]
      by ext j; fin_cases j <;> simp,
    interpMapP_zaxis h hd ((one_le_inv_mul₀ hR).mpr ht1) ((inv_mul_le_iff₀ hR).mpr ht2)]
  ext j; fin_cases j <;> simp [interpCoeffNext_def, mul_pow, inv_pow]; field_simp [hR.ne']

/-- There exists a uniform dilatation constant $K \ge 1$ (independent of $d, c, R$) such that for
every odd $d \in \mathbb{N}$ and all $R, c > 0$, letting $c' = c R^{-2d}$, there is a continuous
surjective $K$-quasiregular interpolation $F : A(R, R e^{1/d}) \to \overline{B(0, c' R^{3d} e^3)}$
matching $c p_d$ on $\{\lVert x \rVert = R\}$ and $c' p_{3d}$ on $\{\lVert x \rVert = R e^{1/d}\}$,
with explicit vertical-axis formula. -/
theorem thm_interp_gen (h : ZorichBaseMap) : ∃ K ≥ 1, ∀ (d : ℕ) (R c : ℝ), Odd d → 0 < R → 0 < c →
      ∃ F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        ContinuousOn F (roundRing R (R * Real.exp (1 / (d : ℝ)))) ∧
        MapsTo F (roundRing R (R * Real.exp (1 / (d : ℝ))))
          (closedBall 0 (interpCoeffNext c R d * R ^ (3 * d) * Real.exp 3)) ∧
        SurjOn F (roundRing R (R * Real.exp (1 / (d : ℝ))))
          (closedBall 0 (interpCoeffNext c R d * R ^ (3 * d) * Real.exp 3)) ∧
        IsKQuasiregularOn K F (interior (roundRing R (R * Real.exp (1 / (d : ℝ))))) ∧
        (∀ x, ‖x‖ = R → F x = c • zorichPowerMap h d x) ∧ (∀ x, ‖x‖ = R * Real.exp (1 / (d : ℝ)) →
          F x = interpCoeffNext c R d • zorichPowerMap h (3 * d) x) ∧
        (∀ t, R ≤ t → t ≤ R * Real.exp (1 / (d : ℝ)) → F (WithLp.toLp 2 ![0, 0, t]) =
            WithLp.toLp 2 ![0, 0, interpCoeffNext c R d * t ^ (3 * d)]) :=
  ⟨interpDilatation h, one_le_interpDilatation h, fun d R c hd hR hc ↦
    ⟨interpMapGen h R d c, continuousOn_interpMapGen h hd hR hc, interpMapGen_mapsTo h hd hR hc,
      interpMapGen_surjOn h hd hR hc, isQuasiregularOn_interpMapGen h hd hR hc,
      fun _ hx ↦ interpMapGen_inner h hd hR hx, fun _ hx ↦ interpMapGen_outer h hd hR hx,
      fun _ h1 h2 ↦ interpMapGen_zaxis h hd hR h1 h2⟩⟩

end GeneralizedInterpolation

end Papers.arxiv_2411_10190
