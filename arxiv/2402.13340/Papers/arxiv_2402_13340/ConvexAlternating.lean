module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven van den Broek, Wouter Meulemans,
   Bettina Speckmann, "Greedy Monochromatic Island Partitions", arXiv:2402.13340,
   https://arxiv.org/abs/2402.13340. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13340.Defs
public import Papers.arxiv_2402_13340.FlatTreeGeom

import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Hull
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Alternating Convex Position Lower Bound and Convex Polygon Geometry (Section 3.1)

Formalizes Lemma `lemma:kgon` (`main.tex:462-464`, Dumitrescu–Pach lower bound for alternating
colors in convex position) together with planar convex-polygon boundary/interior characterizations
and extreme-point cyclic ordering used in Section 3.1 (`GreedyIntersections.lean` and
`BoldAugmentation.lean`).

## Main definitions

* `Papers.arxiv_2402_13340.IsCyclicConvexOrder`: strictly counterclockwise cyclic convex position
  of a sequence `p : Fin n → Point`.
* `Papers.arxiv_2402_13340.IsAlternatingCyclicColors`: consecutive vertices in cyclic order have
  distinct colors.
* `Papers.arxiv_2402_13340.toComplex`: canonical identification `Point → ℂ`.

## Main results

* `Papers.arxiv_2402_13340.optPartition_ge_of_alternating_convexPosition`: **Lemma `lemma:kgon`**
  (`main.tex:462-464`): `2k` alternating points in convex position force `Opt_P ≥ k + 1`.
* `Papers.arxiv_2402_13340.IsCyclicConvexOrder.mem_convexHull_iff`: half-plane characterization
  of a strictly convex polygon.
* `Papers.arxiv_2402_13340.IsCyclicConvexOrder.frontier_convexHull_eq`: boundary equals union
  of cyclic edges.
* `Papers.arxiv_2402_13340.isCyclicConvexOrder_of_arg_strictMono`: extreme points ordered by
  polar angle around an interior/base point lie in `IsCyclicConvexOrder`.
* `Papers.arxiv_2402_13340.exists_cyclicConvexOrder_of_generalPosition`: every finite set of
  `≥ 3` points in general position has its convex hull realized by its extreme points in
  `IsCyclicConvexOrder`.
-/

public section

namespace Papers.arxiv_2402_13340

/-! ### `det2` Algebraic Helpers & Complex Polar Identification -/

private lemma det2_anticomm' (a b : Point) : det2 a b = -det2 b a := by
  simp [det2_apply]; ring

private lemma det2_self' (a : Point) : det2 a a = 0 := by
  simp [det2_apply]; ring

private lemma det2_add_left' (a b c : Point) : det2 (a + b) c = det2 a c + det2 b c := by
  simp [det2_apply]; ring

private lemma det2_add_right' (a b c : Point) : det2 a (b + c) = det2 a b + det2 a c := by
  simp [det2_apply]; ring

private lemma det2_sub_left' (a b c : Point) : det2 (a - b) c = det2 a c - det2 b c := by
  simp [det2_apply]; ring

private lemma det2_sub_right' (a b c : Point) : det2 a (b - c) = det2 a b - det2 a c := by
  simp [det2_apply]; ring

private lemma det2_smul_left' (t : ℝ) (a b : Point) : det2 (t • a) b = t * det2 a b := by
  simp [det2_apply]; ring

private lemma det2_smul_right' (t : ℝ) (a b : Point) : det2 a (t • b) = t * det2 a b := by
  simp [det2_apply]; ring

private lemma det2_cyclic (a b c : Point) :
    det2 (b - a) (c - a) = det2 (c - b) (a - b) := by
  simp [det2_apply]; ring

/-- Identification of planar points `Point` with complex numbers `ℂ`. -/
def toComplex (p : Point) : ℂ := ⟨p 0, p 1⟩

@[simp] theorem toComplex_re (p : Point) : (toComplex p).re = p 0 := by unfold toComplex; rfl

@[simp] theorem toComplex_im (p : Point) : (toComplex p).im = p 1 := by unfold toComplex; rfl

theorem toComplex_eq_zero_iff (p : Point) : toComplex p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext c; fin_cases c
    · change p 0 = 0; exact congr_arg Complex.re h
    · change p 1 = 0; exact congr_arg Complex.im h
  · rintro rfl; exact Complex.ext rfl rfl

/-- `det2 a b = ‖toComplex a‖ * ‖toComplex b‖ * Real.sin (arg b - arg a)`. -/
theorem det2_eq_norm_mul_sin_sub_arg (a b : Point) :
    det2 a b = ‖toComplex a‖ * ‖toComplex b‖ *
      Real.sin ((toComplex b).arg - (toComplex a).arg) := by
  have ha_re : (toComplex a).re = ‖toComplex a‖ * Real.cos (toComplex a).arg :=
    (Complex.norm_mul_cos_arg (toComplex a)).symm
  have ha_im : (toComplex a).im = ‖toComplex a‖ * Real.sin (toComplex a).arg :=
    (Complex.norm_mul_sin_arg (toComplex a)).symm
  have hb_re : (toComplex b).re = ‖toComplex b‖ * Real.cos (toComplex b).arg :=
    (Complex.norm_mul_cos_arg (toComplex b)).symm
  have hb_im : (toComplex b).im = ‖toComplex b‖ * Real.sin (toComplex b).arg :=
    (Complex.norm_mul_sin_arg (toComplex b)).symm
  simp only [det2_apply, ← toComplex_re, ← toComplex_im]
  rw [ha_re, ha_im, hb_re, hb_im, Real.sin_sub]
  ring

/-- Triangle membership from nonnegative oriented edge determinants (public re-export for
Section 3.1). -/
theorem mem_convexHull_triangle_of_det2 {p₁ p₂ p₃ b : Point}
    (h1 : 0 ≤ det2 (p₃ - p₂) (b - p₂))
    (h2 : 0 ≤ det2 (b - p₁) (p₃ - p₁))
    (h3 : 0 ≤ det2 (p₂ - p₁) (b - p₁))
    (hD : 0 < det2 (p₂ - p₁) (p₃ - p₁)) :
    b ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := by
  let D := det2 (p₂ - p₁) (p₃ - p₁)
  let w₁ := det2 (p₃ - p₂) (b - p₂) / D
  let w₂ := det2 (b - p₁) (p₃ - p₁) / D
  let w₃ := det2 (p₂ - p₁) (b - p₁) / D
  have hw₁ : 0 ≤ w₁ := div_nonneg h1 hD.le
  have hw₂ : 0 ≤ w₂ := div_nonneg h2 hD.le
  have hw₃ : 0 ≤ w₃ := div_nonneg h3 hD.le
  have hsum_num :
      det2 (p₃ - p₂) (b - p₂) + det2 (b - p₁) (p₃ - p₁) + det2 (p₂ - p₁) (b - p₁) = D := by
    simp only [D, det2_apply, PiLp.sub_apply]; ring
  have hsum : w₁ + w₂ + w₃ = 1 := by
    simp only [w₁, w₂, w₃]
    rw [← add_div, ← add_div, hsum_num, div_self hD.ne']
  have hb_eq : b = w₁ • p₁ + w₂ • p₂ + w₃ • p₃ := by
    ext c; fin_cases c
    · change b 0 = (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₁, w₂, w₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
        eq_div_iff hD.ne']
      simp only [det2_apply, PiLp.sub_apply]; ring
    · change b 1 = (w₁ • p₁ + w₂ • p₂ + w₃ • p₃) 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, w₁, w₂, w₃]
      rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, ← add_div,
        eq_div_iff hD.ne']
      simp only [det2_apply, PiLp.sub_apply]; ring
  rw [hb_eq]
  have hp₁ : p₁ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := subset_convexHull ℝ _ (by simp)
  have hp₂ : p₂ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := subset_convexHull ℝ _ (by simp)
  have hp₃ : p₃ ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) := subset_convexHull ℝ _ (by simp)
  by_cases h12 : w₁ + w₂ = 0
  · have hw₁0 : w₁ = 0 := by linarith
    have hw₂0 : w₂ = 0 := by linarith
    have hw₃1 : w₃ = 1 := by linarith
    simpa [hw₁0, hw₂0, hw₃1] using hp₃
  · have h12pos : 0 < w₁ + w₂ := lt_of_le_of_ne (by linarith) (Ne.symm h12)
    let q := (w₁ / (w₁ + w₂)) • p₁ + (w₂ / (w₁ + w₂)) • p₂
    have hq : q ∈ convexHull ℝ ({p₁, p₂, p₃} : Set Point) :=
      (convex_convexHull ℝ _) hp₁ hp₂ (div_nonneg hw₁ h12pos.le) (div_nonneg hw₂ h12pos.le)
        (by rw [← add_div, div_self h12pos.ne'])
    have hcomb : w₁ • p₁ + w₂ • p₂ + w₃ • p₃ = (w₁ + w₂) • q + w₃ • p₃ := by
      simp only [q, smul_add, smul_smul]
      rw [mul_div_cancel₀ _ h12pos.ne', mul_div_cancel₀ _ h12pos.ne']
    rw [hcomb]
    exact (convex_convexHull ℝ _) hq hp₃ h12pos.le hw₃ (by linarith)

/-! ### Cyclic Convex Position and Alternating Colors -/

/-- A sequence `p : Fin n → Point` is in strictly counterclockwise cyclic convex position if every
strictly increasing triple `i < j < k` is positively oriented. -/
def IsCyclicConvexOrder {n : ℕ} (p : Fin n → Point) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → 0 < det2 (p j - p i) (p k - p i)

theorem isCyclicConvexOrder_iff {n : ℕ} {p : Fin n → Point} :
    IsCyclicConvexOrder p ↔
      ∀ i j k : Fin n, i < j → j < k → 0 < det2 (p j - p i) (p k - p i) :=
  Iff.rfl

/-- Cyclic successor in `Fin n` (`(i + 1) % n`). -/
@[expose] def finNext {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h ↦ by have := i.isLt; omega))⟩

theorem finNext_eq {n : ℕ} (i : Fin n) :
    finNext i = ⟨(i.val + 1) % n,
      Nat.mod_lt _ (Nat.pos_of_ne_zero (fun h ↦ by have := i.isLt; omega))⟩ := rfl

/-- A sequence `p : Fin n → Point` has alternating colors under `col` if every consecutive cyclic
pair `(p i, p (finNext i))` has distinct colors (`main.tex:458-459`). -/
def IsAlternatingCyclicColors {α : Type*} {n : ℕ} (col : Point → α) (p : Fin n → Point) : Prop :=
  ∀ i : Fin n, col (p i) ≠ col (p (finNext i))

theorem isAlternatingCyclicColors_iff {α : Type*} {n : ℕ} {col : Point → α} {p : Fin n → Point} :
    IsAlternatingCyclicColors col p ↔ ∀ i : Fin n, col (p i) ≠ col (p (finNext i)) :=
  Iff.rfl

/-- Any strictly increasing subsequence of an `IsCyclicConvexOrder` is again in
`IsCyclicConvexOrder`. -/
theorem IsCyclicConvexOrder.comp_strictMono {m n : ℕ} {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) {f : Fin m → Fin n} (hf : StrictMono f) :
    IsCyclicConvexOrder (p ∘ f) :=
  fun _ _ _ hij hjk ↦ hp _ _ _ (hf hij) (hf hjk)

/-- For `n ≥ 3`, `IsCyclicConvexOrder p` implies `p` is injective. -/
theorem IsCyclicConvexOrder.injective {n : ℕ} (hn : 3 ≤ n) {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) : Function.Injective p := by
  intro i j hij
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin n, k ≠ i ∧ k ≠ j := by
    by_cases h0 : i.val = 0
    · by_cases h1 : j.val = 1
      · refine ⟨⟨2, by omega⟩, ?_, ?_⟩
        · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
        · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
      · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
        · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
        · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · intro h; have hv := congr_arg Fin.val h; dsimp at hv; omega
      · intro h; have hv := congr_arg Fin.val h; have := Fin.lt_def.mp hlt; dsimp at hv; omega
  have h0 : det2 (p j - p i) (p k - p i) = 0 := by rw [hij, sub_self]; simp [det2_apply]
  rcases lt_or_gt_of_ne hk1 with hki | hik
  · have hpos := hp k i j hki hlt
    have heq : det2 (p i - p k) (p j - p k) = det2 (p j - p i) (p k - p i) :=
      det2_cyclic (p k) (p i) (p j)
    linarith
  · rcases lt_or_gt_of_ne hk2 with hkj | hjk
    · have hpos := hp i k j hik hkj
      have heq : det2 (p k - p i) (p j - p i) = - det2 (p j - p i) (p k - p i) :=
        det2_anticomm' _ _
      linarith
    · have hpos := hp i j k hlt hjk
      linarith

/-- For every edge `(p r, p (finNext r))` of a strictly convex `n`-gon (`n ≥ 3`), every other
vertex `p k` (`k ≠ r`, `k ≠ finNext r`) lies strictly on the positive (left) side. -/
theorem IsCyclicConvexOrder.edge_det2_pos {n : ℕ} {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) (r k : Fin n) (hkr : k ≠ r) (hkn : k ≠ finNext r) :
    0 < det2 (p (finNext r) - p r) (p k - p r) := by
  by_cases hlast : r.val + 1 < n
  · have hnext : finNext r = ⟨r.val + 1, hlast⟩ := by
      ext; simp [finNext, Nat.mod_eq_of_lt hlast]
    rw [hnext]
    rcases lt_or_gt_of_ne hkr with hlt | hgt
    · have h1 : k < r := hlt
      have h2 : r < ⟨r.val + 1, hlast⟩ := Fin.lt_def.mpr (by simp)
      have hpos := hp k r ⟨r.val + 1, hlast⟩ h1 h2
      have heq : det2 (p r - p k) (p ⟨r.val + 1, hlast⟩ - p k) =
          det2 (p ⟨r.val + 1, hlast⟩ - p r) (p k - p r) := det2_cyclic _ _ _
      linarith
    · have h2 : (⟨r.val + 1, hlast⟩ : Fin n) < k := by
        have hne' : k.val ≠ r.val + 1 := fun h ↦ hkn (by rw [hnext]; exact Fin.ext h)
        have hgt' : r.val < k.val := Fin.lt_def.mp hgt
        exact Fin.lt_def.mpr (by dsimp only; omega)
      exact hp r ⟨r.val + 1, hlast⟩ k (Fin.lt_def.mpr (by simp)) h2
  · have hr_eq : r.val + 1 = n := by have := r.isLt; omega
    have hnext : finNext r = ⟨0, by omega⟩ := by ext; simp [finNext, hr_eq]
    rw [hnext]
    have h0k : (⟨0, by omega⟩ : Fin n) < k := by
      have hne0 : k.val ≠ 0 := fun h ↦ hkn (by rw [hnext]; exact Fin.ext h)
      exact Fin.lt_def.mpr (by dsimp only; omega)
    have hkr_lt : k < r := by
      have hner : k.val ≠ r.val := fun h ↦ hkr (Fin.ext h)
      have := k.isLt
      exact Fin.lt_def.mpr (by omega)
    have hpos := hp ⟨0, by omega⟩ k r h0k hkr_lt
    have heq : det2 (p k - p ⟨0, by omega⟩) (p r - p ⟨0, by omega⟩) =
        det2 (p ⟨0, by omega⟩ - p r) (p k - p r) := by
      rw [det2_cyclic, det2_cyclic]
    linarith

/-- Nonnegativity on all vertices for every cyclic edge of a strictly convex `n`-gon. -/
theorem IsCyclicConvexOrder.edge_det2_nonneg {n : ℕ} {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) (r k : Fin n) :
    0 ≤ det2 (p (finNext r) - p r) (p k - p r) := by
  by_cases hkr : k = r
  · rw [hkr, sub_self]; simp [det2_apply]
  · by_cases hkn : k = finNext r
    · rw [hkn, det2_self']
    · exact (hp.edge_det2_pos r k hkr hkn).le

/-- Every point of `IsCyclicConvexOrder p` (`n ≥ 3`) lies in `IsInConvexPosition`. -/
theorem IsCyclicConvexOrder.isInConvexPosition {n : ℕ} (hn : 3 ≤ n) {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) :
    EuclideanGeometry.IsInConvexPosition (Finset.univ.image p) := by
  rw [EuclideanGeometry.isInConvexPosition_iff]
  intro x hx
  rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
  -- Find predecessor `i_prev` (`finNext i_prev = i`) and successor `i_next = finNext i`.
  let i_prev : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  let i_next : Fin n := finNext i
  have hprev_next : finNext i_prev = i := by
    ext; simp only [finNext, i_prev]
    have hi := i.isLt
    by_cases h0 : i.val = 0
    · simp [h0, show n - 1 + 1 = n by omega]
    · have hsub : i.val + n - 1 = (i.val - 1) + n := by omega
      have hlt1 : i.val - 1 < n := by omega
      rw [hsub, Nat.add_mod_right, Nat.mod_eq_of_lt hlt1, show i.val - 1 + 1 = i.val by omega,
        Nat.mod_eq_of_lt hi]
  -- Every `j ≠ i` lies on the `≥ 0` side of `det2 (p i_next - p i_prev) (· - p i_prev)`,
  -- while `p i` lies strictly on the `< 0` side!
  have hpi_neg : det2 (p i_next - p i_prev) (p i - p i_prev) < 0 := by
    have hprev_ne : i_prev ≠ i := by
      intro h
      have hi := i.isLt
      have hv := congr_arg Fin.val h
      simp only [i_prev] at hv
      by_cases h0 : i.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)] at hv; omega
      · rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)] at hv
        omega
    have hnext_ne : i_next ≠ i := by
      intro h; have hv := congr_arg Fin.val h; simp only [i_next, finNext] at hv
      have hi := i.isLt
      by_cases hl : i.val + 1 < n
      · rw [Nat.mod_eq_of_lt hl] at hv; omega
      · have : i.val + 1 = n := by omega
        rw [this, Nat.mod_self] at hv; omega
    have hprev_ne_next : i_next ≠ i_prev := by
      intro h; have hv := congr_arg Fin.val h; simp only [i_next, finNext, i_prev] at hv
      have hi := i.isLt
      by_cases h0 : i.val = 0
      · rw [h0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
      · by_cases hl : i.val + 1 < n
        · rw [Nat.mod_eq_of_lt hl, show i.val + n - 1 = (i.val - 1) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
        · have : i.val + 1 = n := by omega
          rw [this, Nat.mod_self, show i.val + n - 1 = (i.val - 1) + n by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hv; omega
    have hpos := hp.edge_det2_pos i_prev i_next hprev_ne_next
      (by rw [hprev_next]; exact hnext_ne)
    rw [hprev_next] at hpos
    have heq : det2 (p i_next - p i_prev) (p i - p i_prev) =
        - det2 (p i - p i_prev) (p i_next - p i_prev) := det2_anticomm' _ _
    linarith
  have hother_nonneg : ∀ y ∈ ((Finset.univ.image p : Set Point) \ {p i}),
      0 ≤ det2 (p i_next - p i_prev) (y - p i_prev) := by
    intro y hy
    rcases hy with ⟨hy_img, hy_ne⟩
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hy_img
    rcases hy_img with ⟨j, rfl⟩
    have hji : j ≠ i := fun h ↦ hy_ne (by simp [h])
    by_cases hjp : j = i_prev
    · rw [hjp, sub_self]; simp [det2_apply]
    · by_cases hjn : j = i_next
      · rw [hjn, det2_self']
      · -- Show `0 < det2 (p i_next - p i_prev) (p j - p i_prev)` by cyclic order cases!
        -- Compare `(i_prev, i, i_next, j)` in `Fin n`!
        have hi_lt := i.isLt
        have hj_lt := j.isLt
        by_cases h0 : i.val = 0
        · have hp_v : i_prev.val = n - 1 := by
            dsimp only [i_prev]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          have hn_v : i_next.val = 1 := by
            dsimp only [i_next, finNext]; rw [h0, zero_add, Nat.mod_eq_of_lt (by omega)]
          have hj1 : i_next < j := Fin.lt_def.mpr (by
            have h1 : j.val ≠ 0 := fun h ↦ hji (Fin.ext (h.trans h0.symm))
            have h2 : j.val ≠ 1 := fun h ↦ hjn (Fin.ext (h.trans hn_v.symm))
            omega)
          have hjp' : j < i_prev := Fin.lt_def.mpr (by
            have h3 : j.val ≠ n - 1 := fun h ↦ hjp (Fin.ext (h.trans hp_v.symm))
            omega)
          have hpos := hp i_next j i_prev hj1 hjp'
          have heq : det2 (p j - p i_next) (p i_prev - p i_next) =
              det2 (p i_next - p i_prev) (p j - p i_prev) := by rw [det2_cyclic, det2_cyclic]
          linarith
        · by_cases hl : i.val + 1 = n
          · have hp_v : i_prev.val = n - 2 := by
              dsimp only [i_prev]
              rw [show i.val + n - 1 = (n - 2) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hn_v : i_next.val = 0 := by
              dsimp only [i_next, finNext]; rw [hl, Nat.mod_self]
            have hj1 : i_next < j := Fin.lt_def.mpr (by
              have h1 : j.val ≠ 0 := fun h ↦ hjn (Fin.ext (h.trans hn_v.symm))
              omega)
            have hjp' : j < i_prev := Fin.lt_def.mpr (by
              have h2 : j.val ≠ n - 1 := fun h ↦ hji (Fin.ext (by omega))
              have h3 : j.val ≠ n - 2 := fun h ↦ hjp (Fin.ext (h.trans hp_v.symm))
              omega)
            have hpos := hp i_next j i_prev hj1 hjp'
            have heq : det2 (p j - p i_next) (p i_prev - p i_next) =
                det2 (p i_next - p i_prev) (p j - p i_prev) := by rw [det2_cyclic, det2_cyclic]
            linarith
          · have hp_v : i_prev.val = i.val - 1 := by
              dsimp only [i_prev]
              rw [show i.val + n - 1 = (i.val - 1) + n by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]
            have hn_v : i_next.val = i.val + 1 := by
              dsimp only [i_next, finNext]; rw [Nat.mod_eq_of_lt (by omega)]
            have hpn : i_prev < i_next := Fin.lt_def.mpr (by omega)
            rcases lt_or_gt_of_ne hjp with hlt | hgt
            · have hpos := hp j i_prev i_next hlt hpn
              have heq : det2 (p i_prev - p j) (p i_next - p j) =
                  det2 (p i_next - p i_prev) (p j - p i_prev) := det2_cyclic _ _ _
              linarith
            · have hjn_lt : i_next < j := Fin.lt_def.mpr (by
                have h1 : i_prev.val < j.val := Fin.lt_def.mp hgt
                have h2 : j.val ≠ i.val := fun h ↦ hji (Fin.ext h)
                have h3 : j.val ≠ i.val + 1 := fun h ↦ hjn (Fin.ext (h.trans hn_v.symm))
                omega)
              exact (hp i_prev i_next j hpn hjn_lt).le
  intro hmem
  have hconv : Convex ℝ {y : Point | 0 ≤ det2 (p i_next - p i_prev) (y - p i_prev)} := by
    intro a ha b hb u v hu hv huv
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    have hrew : u • a + v • b - p i_prev = u • (a - p i_prev) + v • (b - p i_prev) := by
      ext c; fin_cases c
      · change (u • a + v • b - p i_prev) 0 = (u • (a - p i_prev) + v • (b - p i_prev)) 0
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (p i_prev 0) * huv
      · change (u • a + v • b - p i_prev) 1 = (u • (a - p i_prev) + v • (b - p i_prev)) 1
        simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        linear_combination (p i_prev 1) * huv
    rw [hrew, det2_add_right', det2_smul_right', det2_smul_right']
    nlinarith
  have hge : 0 ≤ det2 (p i_next - p i_prev) (p i - p i_prev) :=
    convexHull_min (fun y hy ↦ hother_nonneg y hy) hconv hmem
  linarith

/-- Crossing-chord intersection lemma: for `a < b < c < d` in `IsCyclicConvexOrder p`, the closed
segments `[p a, p c]` and `[p b, p d]` intersect. -/
theorem IsCyclicConvexOrder.crossing_chords {n : ℕ} {p : Fin n → Point}
    (hp : IsCyclicConvexOrder p) {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    (segment ℝ (p a) (p c) ∩ segment ℝ (p b) (p d)).Nonempty := by
  let D₁ := det2 (p b - p a) (p c - p a)
  let D₂ := det2 (p c - p a) (p d - p a)
  let E₁ := det2 (p b - p a) (p d - p a)
  let E₂ := det2 (p c - p b) (p d - p b)
  have hD₁ : 0 < D₁ := hp a b c hab hbc
  have hD₂ : 0 < D₂ := hp a c d (lt_trans hab hbc) hcd
  have hE₁ : 0 < E₁ := hp a b d hab (lt_trans hbc hcd)
  have hE₂ : 0 < E₂ := hp b c d hbc hcd
  let Δ := D₁ + D₂
  have hΔ : 0 < Δ := by linarith
  have hΔ_eq : E₁ + E₂ = Δ := by simp only [Δ, D₁, D₂, E₁, E₂, det2_apply, PiLp.sub_apply]; ring
  let z : Point := (D₂ / Δ) • p b + (D₁ / Δ) • p d
  have hz_bd : z ∈ segment ℝ (p b) (p d) := by
    refine ⟨D₂ / Δ, D₁ / Δ, div_nonneg hD₂.le hΔ.le, div_nonneg hD₁.le hΔ.le, ?_, rfl⟩
    rw [← add_div, add_comm, div_self hΔ.ne']
  have hz_ac : z ∈ segment ℝ (p a) (p c) := by
    refine ⟨E₂ / Δ, E₁ / Δ, div_nonneg hE₂.le hΔ.le, div_nonneg hE₁.le hΔ.le, ?_, ?_⟩
    · rw [← add_div, add_comm, hΔ_eq, div_self hΔ.ne']
    · ext k; fin_cases k
      · change (E₂ / Δ) * p a 0 + (E₁ / Δ) * p c 0 = (D₂ / Δ) * p b 0 + (D₁ / Δ) * p d 0
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, ← add_div]
        congr 1; simp only [D₁, D₂, E₁, E₂, det2_apply, PiLp.sub_apply]; ring
      · change (E₂ / Δ) * p a 1 + (E₁ / Δ) * p c 1 = (D₂ / Δ) * p b 1 + (D₁ / Δ) * p d 1
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div, div_mul_eq_mul_div,
          ← add_div, ← add_div]
        congr 1; simp only [D₁, D₂, E₁, E₂, det2_apply, PiLp.sub_apply]; ring
  exact ⟨z, hz_ac, hz_bd⟩

/-! ### Lemma `lemma:kgon` (`main.tex:462-464`, Dumitrescu–Pach Lower Bound) -/

/-- Open-path noncrossing monochromatic partition lower bound: any noncrossing partition `P` of
`Fin n` (`n ≥ 1`) with adjacent distinct colors has `n + 1 ≤ 2 * P.card`. -/
private lemma noncrossing_open_alternating_bound {α : Type*} :
    ∀ (n : ℕ), 1 ≤ n →
      ∀ (col : Fin n → α),
        (∀ (i : ℕ) (h : i + 1 < n), col ⟨i, by omega⟩ ≠ col ⟨i + 1, h⟩) →
        ∀ (P : Finset (Finset (Fin n))),
          (∀ B ∈ P, B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, col x = col y) →
          P.biUnion id = Finset.univ →
          (P : Set (Finset (Fin n))).PairwiseDisjoint id →
          (∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ →
            ∀ a ∈ B₁, ∀ c ∈ B₁, ∀ b ∈ B₂, ∀ d ∈ B₂, ¬ (a < b ∧ b < c ∧ c < d)) →
          n + 1 ≤ 2 * P.card := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn col hadj P hmono hcov hdisj hnc
    classical
    by_cases hall1 : ∀ B ∈ P, B.card ≤ 1
    · have hcard_le : n ≤ P.card := by
        calc n = (Finset.univ : Finset (Fin n)).card := by simp
          _ = (P.biUnion id).card := by rw [hcov]
          _ ≤ ∑ B ∈ P, B.card := Finset.card_biUnion_le
          _ ≤ ∑ _B ∈ P, 1 := Finset.sum_le_sum fun B hB ↦ hall1 B hB
          _ = P.card := by simp
      omega
    · push Not at hall1
      obtain ⟨B, hBP, hB_ge2⟩ := hall1
      have hBne : B.Nonempty := (hmono B hBP).1
      let a := B.min' hBne
      have haB : a ∈ B := Finset.min'_mem B hBne
      let B_gt := B.filter (a < ·)
      have hBgt_ne : B_gt.Nonempty := by
        have hsub : B.erase a ⊆ B_gt := by
          intro x hx
          obtain ⟨hne, hxB⟩ := Finset.mem_erase.mp hx
          exact Finset.mem_filter.mpr ⟨hxB, lt_of_le_of_ne (Finset.min'_le B x hxB) (Ne.symm hne)⟩
        have hpos : 0 < (B.erase a).card := by rw [Finset.card_erase_of_mem haB]; omega
        exact (Finset.card_pos.mp hpos).mono hsub
      let b := B_gt.min' hBgt_ne
      have hb_filt : b ∈ B_gt := Finset.min'_mem B_gt hBgt_ne
      have hbB : b ∈ B := (Finset.mem_filter.mp hb_filt).1
      have hab : a < b := (Finset.mem_filter.mp hb_filt).2
      have hB_none_between : ∀ x ∈ B, ¬ (a < x ∧ x < b) := by
        intro x hx ⟨hax, hxb⟩
        have hx_in : x ∈ B_gt := Finset.mem_filter.mpr ⟨hx, hax⟩
        exact not_le_of_gt hxb (Finset.min'_le B_gt x hx_in)
      have hab_gap : a.val + 1 < b.val := by
        have hlt : a.val < b.val := Fin.lt_def.mp hab
        by_contra hle
        have heq : b.val = a.val + 1 := by omega
        have hcol : col a = col b := (hmono B hBP).2 a haB b hbB
        have hneq := hadj a.val (by omega)
        have ha' : (⟨a.val, by omega⟩ : Fin n) = a := Fin.ext rfl
        have hb' : (⟨a.val + 1, by omega⟩ : Fin n) = b := Fin.ext heq.symm
        rw [ha', hb'] at hneq
        exact hneq hcol
      -- Every block `C ∈ P` is either wholly inside `(a, b)` or wholly outside `(a, b)`.
      let P_in := P.filter fun C ↦ ∀ x ∈ C, a < x ∧ x < b
      let P_out := P.filter fun C ↦ ∀ x ∈ C, ¬ (a < x ∧ x < b)
      have hB_out : B ∈ P_out := Finset.mem_filter.mpr ⟨hBP, hB_none_between⟩
      have hP_split : P = P_in ∪ P_out := by
        ext C
        simp only [Finset.mem_union, P_in, P_out, Finset.mem_filter]
        constructor
        · intro hCP
          by_cases hex : ∃ u ∈ C, a < u ∧ u < b
          · left
            refine ⟨hCP, fun v hv ↦ ?_⟩
            by_contra hout
            obtain ⟨u, huC, hau, hub⟩ := hex
            have hCB : C ≠ B := fun h ↦ hB_none_between u (h ▸ huC) ⟨hau, hub⟩
            have hdisjCB : Disjoint C B := hdisj hCP hBP hCB
            have hva : v ≠ a := fun h ↦ Finset.disjoint_left.mp hdisjCB hv (h ▸ haB)
            have hvb : v ≠ b := fun h ↦ Finset.disjoint_left.mp hdisjCB hv (h ▸ hbB)
            rcases lt_or_gt_of_ne hva with hlt | hgt
            · exact hnc C hCP B hBP hCB v hv u huC a haB b hbB ⟨hlt, hau, hub⟩
            · have hbv : b < v := by
                rcases lt_or_gt_of_ne hvb with h1 | h2
                · exact absurd ⟨hgt, h1⟩ hout
                · exact h2
              exact hnc B hBP C hCP hCB.symm a haB b hbB u huC v hv ⟨hau, hub, hbv⟩
          · right; push Not at hex
            exact ⟨hCP, fun x hx ⟨h1, h2⟩ ↦ not_le_of_gt h2 (hex x hx h1)⟩
        · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      have hP_disj_io : Disjoint P_in P_out := by
        rw [Finset.disjoint_left]
        intro C h1 h2
        obtain ⟨hCP, hin⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, hout⟩ := Finset.mem_filter.mp h2
        obtain ⟨x, hx⟩ := (hmono C hCP).1
        exact hout x hx (hin x hx)
      have hP_card_eq : P.card = P_in.card + P_out.card := by
        rw [hP_split, Finset.card_union_of_disjoint hP_disj_io]
      -- Subproblem 1: Open interval `(a, b)` of size `n₁ = b - a - 1 ≥ 1`.
      let n₁ := b.val - a.val - 1
      have hn₁_pos : 1 ≤ n₁ := by omega
      have hn₁_lt : n₁ < n := by have := b.isLt; omega
      let emb₁ : Fin n₁ → Fin n := fun k ↦
        ⟨a.val + 1 + k.val, by have := k.isLt; have := b.isLt; omega⟩
      have hemb₁_mono : StrictMono emb₁ := fun x y hxy ↦
        Fin.lt_def.mpr (by simp only [emb₁]; have := Fin.lt_def.mp hxy; omega)
      let P₁ : Finset (Finset (Fin n₁)) := P_in.image fun C ↦ Finset.univ.filter fun k ↦ emb₁ k ∈ C
      have hP₁_card : P₁.card ≤ P_in.card := Finset.card_image_le
      have hIH₁ : n₁ + 1 ≤ 2 * P₁.card := by
        apply ih n₁ hn₁_lt hn₁_pos (col ∘ emb₁)
        · intro i hi
          have h1 := hadj (a.val + 1 + i) (by have := b.isLt; omega)
          have heq1 : emb₁ ⟨i, by omega⟩ = ⟨a.val + 1 + i, by have := b.isLt; omega⟩ := rfl
          have heq2 : emb₁ ⟨i + 1, hi⟩ = ⟨a.val + 1 + i + 1, by have := b.isLt; omega⟩ := by
            ext; simp [emb₁]; omega
          simpa only [Function.comp_apply, heq1, heq2] using h1
        · intro C' hC'
          rcases Finset.mem_image.mp hC' with ⟨C, hCin, rfl⟩
          obtain ⟨hCP, hCsub⟩ := Finset.mem_filter.mp hCin
          obtain ⟨x, hxC⟩ := (hmono C hCP).1
          obtain ⟨hax, hxb⟩ := hCsub x hxC
          refine ⟨⟨⟨x.val - a.val - 1,
            by have := Fin.lt_def.mp hax; have := Fin.lt_def.mp hxb; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              have : emb₁ ⟨x.val - a.val - 1, by
                have := Fin.lt_def.mp hax; have := Fin.lt_def.mp hxb; omega⟩ = x := by
                ext; simp [emb₁]; have := Fin.lt_def.mp hax; omega
              rwa [this]⟩⟩, fun u hu v hv ↦ ?_⟩
          exact (hmono C hCP).2 _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2
        · ext k
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, P₁, Finset.mem_image]
          have hcov_k : emb₁ k ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
          rcases Finset.mem_biUnion.mp hcov_k with ⟨C, hCP, hkC⟩
          have hCin : C ∈ P_in := by
            rw [hP_split, Finset.mem_union] at hCP
            rcases hCP with h1 | h2
            · exact h1
            · exfalso
              have h1 := (Finset.mem_filter.mp h2).2 (emb₁ k) hkC
              have hklt := k.isLt
              exact h1 ⟨Fin.lt_def.mpr (by dsimp only [emb₁]; omega),
                Fin.lt_def.mpr (by dsimp only [emb₁, n₁] at hklt ⊢; omega)⟩
          exact ⟨_, ⟨C, hCin, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkC⟩⟩
        · intro C₁' hC₁' C₂' hC₂' hne
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁') with ⟨C₁, hC₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂') with ⟨C₂, hC₂, rfl⟩
          have hCne : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          exact Finset.disjoint_left.mp
            (hdisj (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hCne)
            (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
        · intro C₁' hC₁' C₂' hC₂' hne u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hcross
          rcases Finset.mem_image.mp hC₁' with ⟨C₁, hC₁, rfl⟩
          rcases Finset.mem_image.mp hC₂' with ⟨C₂, hC₂, rfl⟩
          have hCne : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
          exact hnc C₁ (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hCne
            (emb₁ u₁) (Finset.mem_filter.mp hu₁).2 (emb₁ v₁) (Finset.mem_filter.mp hv₁).2
            (emb₁ u₂) (Finset.mem_filter.mp hu₂).2 (emb₁ v₂) (Finset.mem_filter.mp hv₂).2
            ⟨hemb₁_mono hcross.1, hemb₁_mono hcross.2.1, hemb₁_mono hcross.2.2⟩
      -- Subproblem 2: Outside `{0..a} ∪ {b+1..n-1}` of size `n₂ = n - (b - a) ≥ 1`.
      let n₂ := n - (b.val - a.val)
      have hn₂_pos : 1 ≤ n₂ := by have := b.isLt; have := Fin.lt_def.mp hab; omega
      have hn₂_lt : n₂ < n := by have := Fin.lt_def.mp hab; omega
      let emb₂ : Fin n₂ → Fin n := fun k ↦
        if hk : k.val ≤ a.val then ⟨k.val, by have := a.isLt; omega⟩
        else ⟨k.val + (b.val - a.val), by have := k.isLt; have := b.isLt; omega⟩
      have hemb₂_mono : StrictMono emb₂ := by
        intro x y hxy
        have hlt : x.val < y.val := Fin.lt_def.mp hxy
        simp only [emb₂]
        split_ifs with hx hy hy
        · exact Fin.lt_def.mpr hlt
        · exact Fin.lt_def.mpr (by dsimp only; have := Fin.lt_def.mp hab; omega)
        · omega
        · exact Fin.lt_def.mpr (by dsimp only; omega)
      let P₂ : Finset (Finset (Fin n₂)) := P_out.image fun C ↦ Finset.univ.filter fun k ↦ emb₂ k ∈ C
      have hP₂_card : P₂.card ≤ P_out.card := Finset.card_image_le
      have hIH₂ : n₂ + 1 ≤ 2 * P₂.card := by
        apply ih n₂ hn₂_lt hn₂_pos (col ∘ emb₂)
        · intro i hi
          by_cases hia : i + 1 ≤ a.val
          · have heq1 : emb₂ ⟨i, by omega⟩ = ⟨i, by have := a.isLt; omega⟩ := by
              simp [emb₂, show i ≤ a.val by omega]
            have heq2 : emb₂ ⟨i + 1, hi⟩ = ⟨i + 1, by have := a.isLt; omega⟩ := by
              simp [emb₂, hia]
            simpa only [Function.comp_apply, heq1, heq2] using hadj i (by have := a.isLt; omega)
          · by_cases hi_eq : i = a.val
            · have heq1 : emb₂ ⟨i, by omega⟩ = a := by
                ext; simp [emb₂, hi_eq]
              have heq2 : emb₂ ⟨i + 1, hi⟩ = ⟨b.val + 1, by have := b.isLt; omega⟩ := by
                ext; simp only [emb₂, show ¬ (i + 1 ≤ a.val) by omega, ↓reduceDIte]
                have := Fin.lt_def.mp hab; omega
              simp only [Function.comp_apply, heq1, heq2]
              rw [(hmono B hBP).2 a haB b hbB]
              have hneq := hadj b.val (by omega)
              have hb' : (⟨b.val, by omega⟩ : Fin n) = b := Fin.ext rfl
              rw [hb'] at hneq
              exact hneq
            · have heq1 : emb₂ ⟨i, by omega⟩ =
                  ⟨i + (b.val - a.val), by have := b.isLt; omega⟩ := by
                simp [emb₂, show ¬ (i ≤ a.val) by omega]
              have heq2 : emb₂ ⟨i + 1, hi⟩ =
                  ⟨i + (b.val - a.val) + 1, by have := b.isLt; omega⟩ := by
                ext; simp only [emb₂, show ¬ (i + 1 ≤ a.val) by omega, ↓reduceDIte]; omega
              simpa only [Function.comp_apply, heq1, heq2] using
                hadj (i + (b.val - a.val)) (by have := b.isLt; omega)
        · intro C' hC'
          rcases Finset.mem_image.mp hC' with ⟨C, hCout, rfl⟩
          obtain ⟨hCP, hCsub⟩ := Finset.mem_filter.mp hCout
          refine ⟨?_, fun u hu v hv ↦
            (hmono C hCP).2 _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2⟩
          by_cases hCB : C = B
          · subst hCB
            refine ⟨⟨a.val, by have := b.isLt; have := Fin.lt_def.mp hab; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
            have : emb₂ ⟨a.val, by have := b.isLt; have := Fin.lt_def.mp hab; omega⟩ = a := by
              ext; simp [emb₂]
            rwa [this]
          · obtain ⟨x, hxC⟩ := (hmono C hCP).1
            have hxb : x ≠ b := fun h ↦ Finset.disjoint_left.mp (hdisj hCP hBP hCB) hxC (h ▸ hbB)
            have hnot_in := hCsub x hxC
            by_cases hxa : x.val ≤ a.val
            · refine ⟨⟨x.val, by have := b.isLt; have := Fin.lt_def.mp hab; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have : emb₂ ⟨x.val, by have := b.isLt; have := Fin.lt_def.mp hab; omega⟩ = x := by
                ext; simp [emb₂, hxa]
              rwa [this]
            · have hx_gt : b.val < x.val := by
                have h1 : a < x := Fin.lt_def.mpr (by omega)
                have h2 : ¬ x < b := fun h ↦ hnot_in ⟨h1, h⟩
                have h3 : b.val ≤ x.val := not_lt.mp h2
                have h4 : x.val ≠ b.val := fun h ↦ hxb (Fin.ext h)
                omega
              refine ⟨⟨x.val - (b.val - a.val),
                by have := x.isLt; have := Fin.lt_def.mp hab; omega⟩,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
              have : emb₂ ⟨x.val - (b.val - a.val),
                  by have := x.isLt; have := Fin.lt_def.mp hab; omega⟩ = x := by
                ext
                simp only [emb₂,
                  show ¬ (x.val - (b.val - a.val) ≤ a.val) by
                    have := Fin.lt_def.mp hab; omega, ↓reduceDIte]
                have := Fin.lt_def.mp hab; omega
              rwa [this]
        · ext k
          simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, P₂, Finset.mem_image]
          have hcov_k : emb₂ k ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
          rcases Finset.mem_biUnion.mp hcov_k with ⟨C, hCP, hkC⟩
          have hCout : C ∈ P_out := by
            rw [hP_split, Finset.mem_union] at hCP
            rcases hCP with h1 | h2
            · exfalso
              obtain ⟨hax, hxb⟩ := (Finset.mem_filter.mp h1).2 (emb₂ k) hkC
              simp only [emb₂] at hax hxb
              split_ifs at hax hxb with hk
              · have := Fin.lt_def.mp hax; dsimp only at this; omega
              · have := Fin.lt_def.mp hxb; dsimp only at this; have := Fin.lt_def.mp hab; omega
            · exact h2
          exact ⟨_, ⟨C, hCout, rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkC⟩⟩
        · intro C₁' hC₁' C₂' hC₂' hne
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁') with ⟨C₁, hC₁, rfl⟩
          rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂') with ⟨C₂, hC₂, rfl⟩
          have hCne : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro k hk₁ hk₂
          exact Finset.disjoint_left.mp
            (hdisj (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hCne)
            (Finset.mem_filter.mp hk₁).2 (Finset.mem_filter.mp hk₂).2
        · intro C₁' hC₁' C₂' hC₂' hne u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hcross
          rcases Finset.mem_image.mp hC₁' with ⟨C₁, hC₁, rfl⟩
          rcases Finset.mem_image.mp hC₂' with ⟨C₂, hC₂, rfl⟩
          have hCne : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
          exact hnc C₁ (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hCne
            (emb₂ u₁) (Finset.mem_filter.mp hu₁).2 (emb₂ v₁) (Finset.mem_filter.mp hv₁).2
            (emb₂ u₂) (Finset.mem_filter.mp hu₂).2 (emb₂ v₂) (Finset.mem_filter.mp hv₂).2
            ⟨hemb₂_mono hcross.1, hemb₂_mono hcross.2.1, hemb₂_mono hcross.2.2⟩
      have hsum_n : n₁ + n₂ + 1 = n := by have := b.isLt; omega
      omega

/-- Cyclic noncrossing monochromatic partition lower bound: any noncrossing partition `P` of a
cyclically alternating `n`-cycle (`n ≥ 2`) satisfies `n + 2 ≤ 2 * P.card`. -/
private lemma noncrossing_cyclic_alternating_bound {α : Type*} {n : ℕ} (hn : 2 ≤ n)
    (col : Fin n → α)
    (hcyc : ∀ i : Fin n, col i ≠ col (finNext i))
    (P : Finset (Finset (Fin n)))
    (hmono : ∀ B ∈ P, B.Nonempty ∧ ∀ x ∈ B, ∀ y ∈ B, col x = col y)
    (hcov : P.biUnion id = Finset.univ)
    (hdisj : (P : Set (Finset (Fin n))).PairwiseDisjoint id)
    (hnc : ∀ B₁ ∈ P, ∀ B₂ ∈ P, B₁ ≠ B₂ →
      ∀ a ∈ B₁, ∀ c ∈ B₁, ∀ b ∈ B₂, ∀ d ∈ B₂, ¬ (a < b ∧ b < c ∧ c < d)) :
    n + 2 ≤ 2 * P.card := by
  classical
  -- Pick the block `B ∈ P` containing `0 : Fin n`, and order its `k = B.card ≥ 1` elements.
  have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
  rcases Finset.mem_biUnion.mp h0_mem with ⟨B, hBP, h0B⟩
  let k := B.card
  have hk_pos : 1 ≤ k := Finset.card_pos.mpr ⟨_, h0B⟩
  let b : Fin k ↪o Fin n := B.orderEmbOfFin rfl
  have hb0 : (b ⟨0, by omega⟩).val = 0 := by
    have hmem : b ⟨0, by omega⟩ ∈ B := Finset.orderEmbOfFin_mem B rfl _
    have hle : b ⟨0, by omega⟩ ≤ ⟨0, by omega⟩ := by
      have hmin : ∀ r : Fin k, b ⟨0, by omega⟩ ≤ b r := fun r ↦
        b.monotone (Fin.le_def.mpr (Nat.zero_le _))
      have h0range : (⟨0, by omega⟩ : Fin n) ∈ Set.range b := by
        rw [Finset.range_orderEmbOfFin]; exact h0B
      rcases h0range with ⟨r, hr⟩
      exact hr ▸ hmin r
    have := Fin.le_def.mp hle; dsimp only at this; omega
  -- Define the `k` open arcs `A r` between `b r` and `b (r + 1)` (with `b k := n`!).
  let endPos (r : Fin k) : ℕ := if h : r.val + 1 < k then (b ⟨r.val + 1, h⟩).val else n
  have hb_lt_end : ∀ r : Fin k, (b r).val + 1 < endPos r := by
    intro r
    have hlt_b : (b r).val < endPos r := by
      simp only [endPos]
      split_ifs with h
      · exact Fin.lt_def.mp (b.strictMono (Fin.lt_def.mpr (by simp)))
      · exact (b r).isLt
    by_contra hle
    have heq : endPos r = (b r).val + 1 := by omega
    have hcol_ne := hcyc (b r)
    have hnext_in_B : finNext (b r) ∈ B := by
      simp only [endPos] at heq
      split_ifs at heq with h
      · have : finNext (b r) = b ⟨r.val + 1, h⟩ := by
          ext; simp [finNext, ← heq, Nat.mod_eq_of_lt (b ⟨r.val + 1, h⟩).isLt]
        rw [this]; exact Finset.orderEmbOfFin_mem B rfl _
      · have : finNext (b r) = ⟨0, by omega⟩ := by
          ext; simp [finNext, ← heq]
        rw [this]; exact h0B
    exact hcol_ne ((hmono B hBP).2 (b r) (Finset.orderEmbOfFin_mem B rfl _) _ hnext_in_B)
  let arcLen (r : Fin k) : ℕ := endPos r - (b r).val - 1
  have harcLen_pos : ∀ r : Fin k, 1 ≤ arcLen r := fun r ↦ by
    have := hb_lt_end r; dsimp only [arcLen]; omega
  let arcSet (r : Fin k) : Finset (Fin n) :=
    Finset.univ.filter fun x ↦ (b r).val < x.val ∧ x.val < endPos r
  let P_arc (r : Fin k) : Finset (Finset (Fin n)) :=
    P.filter fun C ↦ C ⊆ arcSet r
  -- Every `C ∈ P \ {B}` lies inside some unique `arcSet r`.
  have hC_in_arc : ∀ C ∈ P.erase B, ∃ r : Fin k, C ∈ P_arc r := by
    intro C hCe
    obtain ⟨hCB, hCP⟩ := Finset.mem_erase.mp hCe
    obtain ⟨u, huC⟩ := (hmono C hCP).1
    have hu_notB : u ∉ B := fun huB ↦ Finset.disjoint_left.mp (hdisj hCP hBP hCB) huC huB
    -- Find largest `r : Fin k` with `(b r).val < u.val`.
    have hex_le : (Finset.univ.filter fun r : Fin k ↦ (b r).val < u.val).Nonempty := by
      refine ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
      rw [hb0]
      have : u.val ≠ 0 := fun h ↦
        hu_notB ((Fin.ext h.symm : (⟨0, by omega⟩ : Fin n) = u) ▸ h0B)
      omega
    let r := (Finset.univ.filter fun r : Fin k ↦ (b r).val < u.val).max' hex_le
    have hr_lt : (b r).val < u.val :=
      (Finset.mem_filter.mp (Finset.max'_mem _ hex_le)).2
    have hu_lt_end : u.val < endPos r := by
      simp only [endPos]
      split_ifs with h
      · by_contra hge
        push Not at hge
        have hne : u ≠ b ⟨r.val + 1, h⟩ := fun heq ↦
          hu_notB (heq ▸ Finset.orderEmbOfFin_mem B rfl _)
        have hgt : (b ⟨r.val + 1, h⟩).val < u.val :=
          lt_of_le_of_ne hge (fun heq ↦ hne (Fin.ext heq.symm))
        have hmem : (⟨r.val + 1, h⟩ : Fin k) ∈ Finset.univ.filter fun r' : Fin k ↦
            (b r').val < u.val := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        have hle := Fin.le_def.mp (Finset.le_max' _ _ hmem)
        change r.val + 1 ≤ r.val at hle
        omega
      · exact u.isLt
    refine ⟨r, Finset.mem_filter.mpr ⟨hCP, fun v hvC ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ?_⟩⟩⟩
    have hv_notB : v ∉ B := fun hvB ↦ Finset.disjoint_left.mp (hdisj hCP hBP hCB) hvC hvB
    by_contra hout
    -- `v` is outside `((b r).val, endPos r)` while `u` is inside it!
    have hbrB : b r ∈ B := Finset.orderEmbOfFin_mem B rfl r
    by_cases hv_le : v.val ≤ (b r).val
    · have hv_lt : v < b r :=
        Fin.lt_def.mpr (lt_of_le_of_ne hv_le
          (fun h ↦ hv_notB ((Fin.ext h.symm : b r = v) ▸ hbrB)))
      -- If `r.val + 1 < k`, `v < b r < u < b (r + 1)` crosses!
      -- If `r.val + 1 = k`, `b 0 = 0 < v < b r < u` crosses!
      by_cases h : r.val + 1 < k
      · simp only [endPos, h, ↓reduceDIte] at hu_lt_end
        exact hnc C hCP B hBP hCB v hvC u huC (b r) hbrB (b ⟨r.val + 1, h⟩)
          (Finset.orderEmbOfFin_mem B rfl _) ⟨hv_lt, Fin.lt_def.mpr hr_lt, Fin.lt_def.mpr hu_lt_end⟩
      · have h0v : (⟨0, by omega⟩ : Fin n) < v := by
          have : v.val ≠ 0 := fun h0 ↦
            hv_notB ((Fin.ext h0.symm : (⟨0, by omega⟩ : Fin n) = v) ▸ h0B)
          exact Fin.lt_def.mpr (by dsimp only; omega)
        exact hnc B hBP C hCP hCB.symm ⟨0, by omega⟩ h0B (b r) hbrB v hvC u huC
          ⟨h0v, hv_lt, Fin.lt_def.mpr hr_lt⟩
    · have hv_gt : (b r).val < v.val := by omega
      have hge_end : endPos r ≤ v.val := by
        by_contra hlt; exact hout ⟨hv_gt, lt_of_not_ge hlt⟩
      by_cases h : r.val + 1 < k
      · simp only [endPos, h, ↓reduceDIte] at hu_lt_end hge_end
        have hv_gt_next : b ⟨r.val + 1, h⟩ < v :=
          Fin.lt_def.mpr (lt_of_le_of_ne hge_end
            (fun heq ↦ hv_notB
              ((Fin.ext heq : b ⟨r.val + 1, h⟩ = v) ▸ Finset.orderEmbOfFin_mem B rfl _)))
        exact hnc B hBP C hCP hCB.symm (b r) hbrB (b ⟨r.val + 1, h⟩)
          (Finset.orderEmbOfFin_mem B rfl _) u huC v hvC
          ⟨Fin.lt_def.mpr hr_lt, Fin.lt_def.mpr hu_lt_end, hv_gt_next⟩
      · simp only [endPos, h, ↓reduceDIte] at hge_end
        have := v.isLt; omega
  -- Apply the open-path bound to each arc `r : Fin k`.
  have harc_bound : ∀ r : Fin k, arcLen r + 1 ≤ 2 * (P_arc r).card := by
    intro r
    let emb : Fin (arcLen r) → Fin n := fun j ↦
      ⟨(b r).val + 1 + j.val, by
        have hj := j.isLt; dsimp only [arcLen] at hj
        have hle : endPos r ≤ n := by
          simp only [endPos]; split_ifs with h
          · exact (b ⟨r.val + 1, h⟩).isLt.le
          · exact le_rfl
        omega⟩
    have hemb_mono : StrictMono emb := fun x y hxy ↦
      Fin.lt_def.mpr (by simp only [emb]; have := Fin.lt_def.mp hxy; omega)
    let Q : Finset (Finset (Fin (arcLen r))) :=
      (P_arc r).image fun C ↦ Finset.univ.filter fun j ↦ emb j ∈ C
    have hQ_le : Q.card ≤ (P_arc r).card := Finset.card_image_le
    have hIH : arcLen r + 1 ≤ 2 * Q.card := by
      apply noncrossing_open_alternating_bound (arcLen r) (harcLen_pos r) (col ∘ emb)
      · intro i hi
        have hi' : i + 1 < endPos r - (b r).val - 1 := hi
        have hpos_i : (b r).val + 1 + i < n := by
          have hle : endPos r ≤ n := by
            simp only [endPos]; split_ifs with h
            · exact (b ⟨r.val + 1, h⟩).isLt.le
            · exact le_rfl
          omega
        have h1 := hcyc ⟨(b r).val + 1 + i, hpos_i⟩
        have hnext : finNext ⟨(b r).val + 1 + i, hpos_i⟩ = emb ⟨i + 1, hi⟩ := by
          ext; simp only [finNext, emb]
          have hle : endPos r ≤ n := by
            simp only [endPos]; split_ifs with h
            · exact (b ⟨r.val + 1, h⟩).isLt.le
            · exact le_rfl
          rw [Nat.mod_eq_of_lt (by omega)]; omega
        simpa only [Function.comp_apply, hnext] using h1
      · intro C' hC'
        rcases Finset.mem_image.mp hC' with ⟨C, hCarc, rfl⟩
        obtain ⟨hCP, hCsub⟩ := Finset.mem_filter.mp hCarc
        obtain ⟨x, hxC⟩ := (hmono C hCP).1
        obtain ⟨hbx, hxe⟩ := (Finset.mem_filter.mp (hCsub hxC)).2
        refine ⟨⟨⟨x.val - (b r).val - 1, by dsimp only [arcLen]; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩, fun u hu v hv ↦
          (hmono C hCP).2 _ (Finset.mem_filter.mp hu).2 _ (Finset.mem_filter.mp hv).2⟩
        have : emb ⟨x.val - (b r).val - 1, by dsimp only [arcLen]; omega⟩ = x := by
          ext; simp [emb]; omega
        rwa [this]
      · ext j
        simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, Q, Finset.mem_image]
        have hcov_j : emb j ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ _
        rcases Finset.mem_biUnion.mp hcov_j with ⟨C, hCP, hjC⟩
        have hCB : C ≠ B := by
          rintro rfl
          have hj_range : emb j ∈ Set.range b := by rw [Finset.range_orderEmbOfFin]; exact hjC
          rcases hj_range with ⟨r', hr'⟩
          have hj_lt : (b r).val < (b r').val := by rw [hr']; dsimp only [emb]; omega
          have hrr' : r < r' := b.strictMono.lt_iff_lt.mp (Fin.lt_def.mpr hj_lt)
          have hlt_k : r.val + 1 < k := by have := Fin.lt_def.mp hrr'; have := r'.isLt; omega
          have hle_r' : (⟨r.val + 1, hlt_k⟩ : Fin k) ≤ r' :=
            Fin.le_def.mpr (by dsimp only; have := Fin.lt_def.mp hrr'; omega)
          have hge := Fin.le_def.mp (b.monotone hle_r')
          have hj_hi : (emb j).val < endPos r := by
            simp only [emb]; have hj := j.isLt; dsimp only [arcLen] at hj; omega
          simp only [endPos, hlt_k, ↓reduceDIte] at hj_hi
          rw [← hr'] at hj_hi; omega
        obtain ⟨r', hCr'⟩ := hC_in_arc C (Finset.mem_erase.mpr ⟨hCB, hCP⟩)
        have hreq : r' = r := by
          have hj_in := (Finset.mem_filter.mp ((Finset.mem_filter.mp hCr').2 hjC)).2
          have hj_in_r : (b r).val < (emb j).val ∧ (emb j).val < endPos r := by
            simp only [emb]; have hj := j.isLt; dsimp only [arcLen] at hj; omega
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hlt_k : r'.val + 1 < k := by have := Fin.lt_def.mp hlt; have := r.isLt; omega
            have hle : (⟨r'.val + 1, hlt_k⟩ : Fin k) ≤ r :=
              Fin.le_def.mpr (by dsimp only; have := Fin.lt_def.mp hlt; omega)
            have hge := Fin.le_def.mp (b.monotone hle)
            have h1 := hj_in.2; simp only [endPos, hlt_k, ↓reduceDIte] at h1; omega
          · have hlt_k : r.val + 1 < k := by have := Fin.lt_def.mp hgt; have := r'.isLt; omega
            have hle : (⟨r.val + 1, hlt_k⟩ : Fin k) ≤ r' :=
              Fin.le_def.mpr (by dsimp only; have := Fin.lt_def.mp hgt; omega)
            have hge := Fin.le_def.mp (b.monotone hle)
            have h1 := hj_in_r.2; simp only [endPos, hlt_k, ↓reduceDIte] at h1; omega
        exact ⟨_, ⟨C, hreq ▸ hCr', rfl⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC⟩⟩
      · intro C₁' hC₁' C₂' hC₂' hne
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁') with ⟨C₁, hC₁, rfl⟩
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂') with ⟨C₂, hC₂, rfl⟩
        have hCne : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro j hj₁ hj₂
        exact Finset.disjoint_left.mp
          (hdisj (Finset.mem_filter.mp hC₁).1 (Finset.mem_filter.mp hC₂).1 hCne)
          (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2
      · intro C₁' hC₁' C₂' hC₂' hne u₁ hu₁ v₁ hv₁ u₂ hu₂ v₂ hv₂ hcross
        rcases Finset.mem_image.mp hC₁' with ⟨C₁, hC₁, rfl⟩
        rcases Finset.mem_image.mp hC₂' with ⟨C₂, hC₂, rfl⟩
        have hCne : C₁ ≠ C₂ := fun h ↦ hne (by rw [h])
        exact hnc C₁ (Finset.mem_filter.mp hC₁).1 C₂ (Finset.mem_filter.mp hC₂).1 hCne
          (emb u₁) (Finset.mem_filter.mp hu₁).2 (emb v₁) (Finset.mem_filter.mp hv₁).2
          (emb u₂) (Finset.mem_filter.mp hu₂).2 (emb v₂) (Finset.mem_filter.mp hv₂).2
          ⟨hemb_mono hcross.1, hemb_mono hcross.2.1, hemb_mono hcross.2.2⟩
    omega
  -- Sum `arcLen r + 1` over `r : Fin k` (telescopes to `n`!) and relate `∑ (P_arc r).card` to
  -- `P.card - 1`.
  have hsum_len : ∑ r : Fin k, (arcLen r + 1) = n := by
    have hterm : ∀ r : Fin k, arcLen r + 1 = endPos r - (b r).val := fun r ↦ by
      have := hb_lt_end r; dsimp only [arcLen]; omega
    simp_rw [hterm]
    -- Telescope `∑_{r=0}^{k-1} (endPos r - (b r).val) = n - (b 0).val = n`.
    have htele : ∀ m : ℕ, (hm : m ≤ k) →
        ∑ r ∈ Finset.range m,
          ((if h : r + 1 < k then (b ⟨r + 1, h⟩).val else n) -
            (if h' : r < k then (b ⟨r, h'⟩).val else n)) =
        (if h : m < k then (b ⟨m, h⟩).val else n) - (b ⟨0, by omega⟩).val := by
      intro m
      induction m with
      | zero => intro _; simp [show 0 < k by omega]
      | succ j ihj =>
        intro hj
        rw [Finset.sum_range_succ, ihj (by omega)]
        have hj_lt : j < k := by omega
        simp only [hj_lt, ↓reduceDIte]
        have hle1 : (b ⟨0, by omega⟩).val ≤ (b ⟨j, hj_lt⟩).val :=
          Fin.le_def.mp (b.monotone (Fin.le_def.mpr (Nat.zero_le _)))
        have hle2 : (b ⟨j, hj_lt⟩).val ≤ if h : j + 1 < k then (b ⟨j + 1, h⟩).val else n := by
          split_ifs with h
          · exact Fin.le_def.mp (b.monotone (Fin.le_def.mpr (by dsimp only; omega)))
          · exact (b ⟨j, hj_lt⟩).isLt.le
        omega
    have hrew : ∑ r : Fin k, (endPos r - (b r).val) =
        ∑ r ∈ Finset.range k,
          ((if h : r + 1 < k then (b ⟨r + 1, h⟩).val else n) -
            (if h' : r < k then (b ⟨r, h'⟩).val else n)) := by
      rw [← Fin.sum_univ_eq_sum_range (fun r ↦ (if h : r + 1 < k then (b ⟨r + 1, h⟩).val else n) -
        (if h' : r < k then (b ⟨r, h'⟩).val else n))]
      apply Finset.sum_congr rfl
      intro r _
      simp only [endPos, r.isLt, ↓reduceDIte]
    rw [hrew, htele k le_rfl]
    simp only [lt_irrefl, ↓reduceDIte, hb0, Nat.sub_zero]
  have hpw_arc : ((Finset.univ : Finset (Fin k)) : Set (Fin k)).PairwiseDisjoint P_arc := by
    intro r₁ _ r₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro C h1 h2
    obtain ⟨hCP, hsub₁⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hsub₂⟩ := Finset.mem_filter.mp h2
    obtain ⟨x, hxC⟩ := (hmono C hCP).1
    have hx₁ := (Finset.mem_filter.mp (hsub₁ hxC)).2
    have hx₂ := (Finset.mem_filter.mp (hsub₂ hxC)).2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hlt_k : r₁.val + 1 < k := by have := Fin.lt_def.mp hlt; have := r₂.isLt; omega
      have hle := Fin.le_def.mp (b.monotone (show (⟨r₁.val + 1, hlt_k⟩ : Fin k) ≤ r₂ from
        Fin.le_def.mpr (by dsimp only; have := Fin.lt_def.mp hlt; omega)))
      have h1' := hx₁.2; simp only [endPos, hlt_k, ↓reduceDIte] at h1'; omega
    · have hlt_k : r₂.val + 1 < k := by have := Fin.lt_def.mp hgt; have := r₁.isLt; omega
      have hle := Fin.le_def.mp (b.monotone (show (⟨r₂.val + 1, hlt_k⟩ : Fin k) ≤ r₁ from
        Fin.le_def.mpr (by dsimp only; have := Fin.lt_def.mp hgt; omega)))
      have h2' := hx₂.2; simp only [endPos, hlt_k, ↓reduceDIte] at h2'; omega
  have hsub_erase : Finset.univ.biUnion P_arc ⊆ P.erase B := by
    intro C hC
    rcases Finset.mem_biUnion.mp hC with ⟨r, _, hCr⟩
    obtain ⟨hCP, hCsub⟩ := Finset.mem_filter.mp hCr
    refine Finset.mem_erase.mpr ⟨?_, hCP⟩
    rintro rfl
    have h0_in := (Finset.mem_filter.mp (hCsub h0B)).2.1
    dsimp only at h0_in
    omega
  have hsum_P_le : ∑ r : Fin k, (P_arc r).card ≤ P.card - 1 := by
    calc ∑ r : Fin k, (P_arc r).card
        = (Finset.univ.biUnion P_arc).card := (Finset.card_biUnion hpw_arc).symm
      _ ≤ (P.erase B).card := Finset.card_le_card hsub_erase
      _ = P.card - 1 := Finset.card_erase_of_mem hBP
  have hsum_ineq : n ≤ 2 * ∑ r : Fin k, (P_arc r).card := by
    conv_lhs => rw [← hsum_len]
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun r _ ↦ harc_bound r
  have hP_pos : 1 ≤ P.card := Finset.card_pos.mpr ⟨B, hBP⟩
  omega

/-- **Lemma `lemma:kgon`** (`main.tex:462-464`, Dumitrescu–Pach): if an instance `(S, col)`
contains `2k` points (`k ≥ 1`) in strictly convex cyclic position with alternating colors, then
`Opt_P ≥ k + 1`. -/
theorem optPartition_ge_of_alternating_convexPosition {α : Type*} {S : Finset Point}
    {col : Point → α} {k : ℕ} (hk : 1 ≤ k) {p : Fin (2 * k) → Point}
    (hpS : ∀ i, p i ∈ S) (hconv : IsCyclicConvexOrder p)
    (halt : IsAlternatingCyclicColors col p) :
    k + 1 ≤ optPartition S col := by
  classical
  obtain ⟨P, hP, hP_card⟩ := exists_optPartition S col
  rw [← hP_card]
  have hP' := isIslandPartition_iff.mp hP
  -- Restrict `P` to the `2 * k` indices via `I ↦ {i : Fin (2*k) | p i ∈ I}`.
  let restr (I : Finset Point) : Finset (Fin (2 * k)) := Finset.univ.filter fun i ↦ p i ∈ I
  let Q : Finset (Finset (Fin (2 * k))) := (P.image restr).filter Finset.Nonempty
  have hQ_le : Q.card ≤ P.card :=
    (Finset.card_le_card (Finset.filter_subset _ _)).trans Finset.card_image_le
  have h2k_bound : 2 * k + 2 ≤ 2 * Q.card := by
    apply noncrossing_cyclic_alternating_bound (by omega) (col ∘ p) halt Q
    · intro B hB
      obtain ⟨hBimg, hBne⟩ := Finset.mem_filter.mp hB
      rcases Finset.mem_image.mp hBimg with ⟨I, hIP, rfl⟩
      refine ⟨hBne, fun x hx y hy ↦ ?_⟩
      exact (hP'.1 I hIP).isMonochromatic.eq_of_mem
        (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
    · ext i
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true, Q, Finset.mem_filter,
        Finset.mem_image]
      have hiS : p i ∈ P.biUnion id := by rw [hP'.2.1]; exact hpS i
      rcases Finset.mem_biUnion.mp hiS with ⟨I, hIP, hiI⟩
      have hmem : i ∈ restr I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hiI⟩
      exact ⟨restr I, ⟨⟨I, hIP, rfl⟩, ⟨i, hmem⟩⟩, hmem⟩
    · intro B₁ hB₁ B₂ hB₂ hne
      obtain ⟨hB₁img, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hB₁)
      obtain ⟨hB₂img, _⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hB₂)
      rcases Finset.mem_image.mp hB₁img with ⟨I₁, hI₁, rfl⟩
      rcases Finset.mem_image.mp hB₂img with ⟨I₂, hI₂, rfl⟩
      have hIne : I₁ ≠ I₂ := fun h ↦ hne (by rw [h])
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro i hi₁ hi₂
      have hdisj := hP'.2.2 hI₁ hI₂ hIne
      exact Set.disjoint_left.mp hdisj
        (subset_convexHull ℝ _ (Finset.mem_filter.mp hi₁).2)
        (subset_convexHull ℝ _ (Finset.mem_filter.mp hi₂).2)
    · intro B₁ hB₁ B₂ hB₂ hne a ha c hc b hb d hd ⟨hab, hbc, hcd⟩
      obtain ⟨hB₁img, _⟩ := Finset.mem_filter.mp hB₁
      obtain ⟨hB₂img, _⟩ := Finset.mem_filter.mp hB₂
      rcases Finset.mem_image.mp hB₁img with ⟨I₁, hI₁, rfl⟩
      rcases Finset.mem_image.mp hB₂img with ⟨I₂, hI₂, rfl⟩
      have hIne : I₁ ≠ I₂ := fun h ↦ hne (by rw [h])
      obtain ⟨z, hz_ac, hz_bd⟩ := hconv.crossing_chords hab hbc hcd
      have hz₁ : z ∈ convexHull ℝ (I₁ : Set Point) :=
        segment_subset_convexHull (Finset.mem_coe.mpr (Finset.mem_filter.mp ha).2)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hc).2) hz_ac
      have hz₂ : z ∈ convexHull ℝ (I₂ : Set Point) :=
        segment_subset_convexHull (Finset.mem_coe.mpr (Finset.mem_filter.mp hb).2)
          (Finset.mem_coe.mpr (Finset.mem_filter.mp hd).2) hz_bd
      exact Set.disjoint_left.mp (hP'.2.2 hI₁ hI₂ hIne) hz₁ hz₂
  omega

end Papers.arxiv_2402_13340
