module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami, "On approximately
   Convex and Affine Sequences", arXiv:2406.15380 (v1), https://arxiv.org/abs/2406.15380v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Convex.ApproxHermiteHadamard
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Approximately Convex and Affine Real Functions

This module formalizes the real-function preliminaries and the main stability theorem for
`ε`-affine functions from `arXiv:2406.15380v1`:

1. **Mediant / fractional inequalities**: lower and upper bounds on `(∑ i, a i) / (∑ i, b i)` for
   positive denominators over nonempty `Finset`s and `Fin n`.
2. **Slope characterization of `ε`-convexity**: equivalence between two-secant `ε`-slope
   monotonicity `IsSlopeEpsConvexOn` and `Convex.IsEpsConvexOn` on convex subsets of `ℝ`, together
   with automatic nonnegativity `0 ≤ ε` on nontrivial convex domains.
3. **One-dimensional Hyers–Ulam stability**: reduction of three- and four-point convex combinations
   in `ℝ` to two-point chords, yielding a convex (resp. concave) `ε / 2`-approximation to every
   `ε`-convex (resp. `ε`-concave) function on a convex subset of `ℝ` under standard Lean axioms.
4. **Concave–convex affine separation in one dimension**: separation of strict hypographs and
   epigraphs over the interior via geometric Hahn–Banach, extended up to boundary points of any
   convex subset `I ⊆ ℝ`.
5. **Stability of `ε`-affine functions**: equivalence of `IsEpsAffineOn ε I f` with simultaneous
   `ε`-convexity of `f` and `-f`, characterization at `ε = 0`, uniform `ε`-approximation by an
   affine map `ℝ →ᵃ[ℝ] ℝ` (both on `Set ℝ` and on subtypes `I → ℝ`), and a non-affine sinusoidal
   perturbation witness on `[0, ∞)`.

## Main declarations

* `Papers.arxiv_2406_15380.inf'_div_le_sum_div_sum`,
  `Papers.arxiv_2406_15380.sum_div_sum_le_sup'_div`,
  `Papers.arxiv_2406_15380.mediant_mem_Icc_of_nonempty`,
  `Papers.arxiv_2406_15380.mediant_fin_bounds`.
* `Papers.arxiv_2406_15380.IsSlopeEpsConvexOn`,
  `Papers.arxiv_2406_15380.IsEpsConvexOn.nonneg_of_nonempty`,
  `Papers.arxiv_2406_15380.IsSlopeEpsConvexOn.nonneg_of_nontrivial`,
  `Papers.arxiv_2406_15380.isSlopeEpsConvexOn_iff_isEpsConvexOn`,
  `Papers.arxiv_2406_15380.isSlopeEpsConvexOn_iff_isEpsConvexOn_of_nontrivial`.
* `Papers.arxiv_2406_15380.exists_two_point_comb_le_of_three`,
  `Papers.arxiv_2406_15380.exists_two_point_comb_le_of_four`,
  `Papers.arxiv_2406_15380.exists_convexOn_abs_sub_le_half_of_isEpsConvexOn`,
  `Papers.arxiv_2406_15380.exists_concaveOn_abs_sub_le_half_of_isEpsConvexOn_neg`,
  `Papers.arxiv_2406_15380.exists_convexOn_abs_sub_le_half_of_isSlopeEpsConvexOn`.
* `Papers.arxiv_2406_15380.exists_affineMap_between_of_concaveOn_of_convexOn`.
* `Papers.arxiv_2406_15380.IsEpsAffineOn`,
  `Papers.arxiv_2406_15380.isEpsAffineOn_iff_isEpsConvexOn_and_neg`,
  `Papers.arxiv_2406_15380.isEpsAffineOn_zero_iff_exists_affineMap`,
  `Papers.arxiv_2406_15380.exists_affineMap_abs_sub_le_of_isEpsAffineOn_nonneg`,
  `Papers.arxiv_2406_15380.exists_affineMap_abs_sub_le_of_isEpsAffineOn`,
  `Papers.arxiv_2406_15380.exists_affine_subtype_abs_sub_le`,
  `Papers.arxiv_2406_15380.epsAffineOn_sin_perturbation_witness`.

## Source correspondence

Read against `main.tex` (`arXiv:2406.15380v1`):

* Section 1, Lemma 1.2 (Equation `(7)`, lines 224–227): `inf'_div_le_sum_div_sum`,
  `sum_div_sum_le_sup'_div`, `mediant_mem_Icc_of_nonempty`, `mediant_fin_bounds`.
* Section 1, Equation `(8)` (lines 231–234): `IsSlopeEpsConvexOn`,
  `isSlopeEpsConvexOn_iff_isEpsConvexOn`, `isSlopeEpsConvexOn_iff_isEpsConvexOn_of_nontrivial`.
* Section 1, Theorem 1.1, Equations `(4)` (lines 203–207) and Hyers–Ulam stability (lines 140–145):
  `exists_convexOn_abs_sub_le_half_of_isEpsConvexOn`,
  `exists_concaveOn_abs_sub_le_half_of_isEpsConvexOn_neg`,
  `exists_convexOn_abs_sub_le_half_of_isSlopeEpsConvexOn`.
* Section 1, Theorem 1.1, Equation `(5)` (lines 214–215):
  `exists_affineMap_between_of_concaveOn_of_convexOn`.
* Section 1, Theorem 1.1, Equations `(3)` and `(6)` (lines 180–222): `IsEpsAffineOn`,
  `isEpsAffineOn_iff_isEpsConvexOn_and_neg`, `isEpsAffineOn_zero_iff_exists_affineMap`,
  `exists_affineMap_abs_sub_le_of_isEpsAffineOn`, `exists_affine_subtype_abs_sub_le`.

## Formalization Notes

1. **Strictly positive denominators in Lemma 1.2 (`arXiv:2406.15380v1`, lines 117 and 224–227)**:
   `main.tex` defines `ℝ_+` as `[0, ∞)` (line 117), whereas the mediant ratios `a_i / b_i` and
   `(a_1 + ... + a_n) / (b_1 + ... + b_n)` require nonzero denominators.
   `mediant_mem_Icc_of_nonempty` and `mediant_fin_bounds` explicitly assume `0 < b i` (and `0 < n`
   for `Fin n`).
-/

public section

open scoped Affine Topology

namespace Papers.arxiv_2406_15380

/-! ### Mediant / fractional inequalities -/

section Mediant

/-- The minimum ratio `a i / b i` over a nonempty finite set with positive denominators bounds
`(∑ i ∈ s, a i) / (∑ i ∈ s, b i)` from below. -/
theorem inf'_div_le_sum_div_sum {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    s.inf' hs (fun i ↦ a i / b i) ≤ (∑ i ∈ s, a i) / (∑ i ∈ s, b i) := by
  have hsum : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  rw [le_div_iff₀ hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    (le_div_iff₀ (hb i hi)).mp (Finset.inf'_le (fun j ↦ a j / b j) hi)

/-- The maximum ratio `a i / b i` over a nonempty finite set with positive denominators bounds
`(∑ i ∈ s, a i) / (∑ i ∈ s, b i)` from above. -/
theorem sum_div_sum_le_sup'_div {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ≤ s.sup' hs (fun i ↦ a i / b i) := by
  have hsum : 0 < ∑ i ∈ s, b i := Finset.sum_pos hb hs
  rw [div_le_iff₀ hsum, Finset.mul_sum]
  exact Finset.sum_le_sum fun i hi ↦
    (div_le_iff₀ (hb i hi)).mp (Finset.le_sup' (fun j ↦ a j / b j) hi)

/-- Mediant inequality over a nonempty `Finset`: `(∑ i ∈ s, a i) / (∑ i ∈ s, b i)` lies between
the minimum and maximum of `a i / b i` whenever every denominator `b i` is strictly positive. -/
theorem mediant_mem_Icc_of_nonempty {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (a b : ι → ℝ) (hb : ∀ i ∈ s, 0 < b i) :
    s.inf' hs (fun i ↦ a i / b i) ≤ (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ∧
      (∑ i ∈ s, a i) / (∑ i ∈ s, b i) ≤ s.sup' hs (fun i ↦ a i / b i) :=
  ⟨inf'_div_le_sum_div_sum s hs a b hb, sum_div_sum_le_sup'_div s hs a b hb⟩

/-- Specialization of the mediant inequality to `Fin n` for `0 < n` and positive denominators. -/
theorem mediant_fin_bounds {n : ℕ} (hn : 0 < n) (a b : Fin n → ℝ) (hb : ∀ i, 0 < b i) :
    (Finset.univ : Finset (Fin n)).inf'
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun i ↦ a i / b i) ≤
      (∑ i, a i) / (∑ i, b i) ∧
    (∑ i, a i) / (∑ i, b i) ≤
      (Finset.univ : Finset (Fin n)).sup'
        (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun i ↦ a i / b i) :=
  mediant_mem_Icc_of_nonempty Finset.univ
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) a b fun i _ ↦ hb i

end Mediant

/-! ### Slope form of functional `ε`-convexity -/

section SlopeEpsConvex

/-- A function `f : ℝ → ℝ` is slope-`ε`-convex on `I` if for all `x, u, y ∈ I` with `x < u < y`,
`(f u - f x - ε) / (u - x) ≤ (f y - f u + ε) / (y - u)`. -/
def IsSlopeEpsConvexOn (ε : ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x u y : ℝ⦄, x ∈ I → u ∈ I → y ∈ I → x < u → u < y →
    (f u - f x - ε) / (u - x) ≤ (f y - f u + ε) / (y - u)

/-- Unfolding equation for `IsSlopeEpsConvexOn`. -/
theorem isSlopeEpsConvexOn_def (ε : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsSlopeEpsConvexOn ε I f =
      (∀ ⦃x u y : ℝ⦄, x ∈ I → u ∈ I → y ∈ I → x < u → u < y →
        (f u - f x - ε) / (u - x) ≤ (f y - f u + ε) / (y - u)) := by rfl

/-- Characterization of `IsSlopeEpsConvexOn` by three-point secant inequalities. -/
@[simp, grind =]
theorem isSlopeEpsConvexOn_iff (ε : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsSlopeEpsConvexOn ε I f ↔
      ∀ ⦃x u y : ℝ⦄, x ∈ I → u ∈ I → y ∈ I → x < u → u < y →
        (f u - f x - ε) / (u - x) ≤ (f y - f u + ε) / (y - u) := by rfl

/-- Every `ε`-convex function on a nonempty domain satisfies `0 ≤ ε`. -/
theorem IsEpsConvexOn.nonneg_of_nonempty {X : Type*} [AddCommMonoid X] [Module ℝ X]
    {ε : ℝ} {D : Set X} {f : X → ℝ} (hf : Convex.IsEpsConvexOn ε D f) (hne : D.Nonempty) :
    0 ≤ ε := by
  rw [Convex.isEpsConvexOn_iff] at hf
  obtain ⟨x, hx⟩ := hne
  have h := hf hx hx (⟨zero_le_one, le_rfl⟩ : (1 : ℝ) ∈ Set.Icc 0 1)
  simp only [one_smul, sub_self, zero_smul, add_zero, one_mul, zero_mul] at h
  linarith

/-- Every slope-`ε`-convex function on a nontrivial convex subset `I ⊆ ℝ` satisfies `0 ≤ ε`. -/
theorem IsSlopeEpsConvexOn.nonneg_of_nontrivial {ε : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hnt : I.Nontrivial) (hf : IsSlopeEpsConvexOn ε I f) : 0 ≤ ε := by
  by_contra hε
  push Not at hε
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnt
  let a := min x₁ x₂
  let b := max x₁ x₂
  have ha : a ∈ I := by
    rcases min_choice x₁ x₂ with h | h <;> simpa [a, h]
  have hb : b ∈ I := by
    rcases max_choice x₁ x₂ with h | h <;> simpa [b, h]
  have hab : a < b := min_lt_max.mpr hne
  let m := (a + b) / 2
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 ((f b - 2 * f m + f a) / (-2 * ε)))
  have hN1 : (1 : ℝ) ≤ N := (le_max_left _ _).trans hN.le
  have hN_pos : (0 : ℝ) < 2 * (N : ℝ) := by linarith
  let x : ℕ → ℝ := fun j ↦ (1 - (j : ℝ) / (2 * (N : ℝ))) * a + ((j : ℝ) / (2 * (N : ℝ))) * b
  have hx_mem : ∀ j ≤ 2 * N, x j ∈ I := fun j hj ↦ by
    have hj1 : (j : ℝ) / (2 * (N : ℝ)) ≤ 1 := by
      rw [div_le_one hN_pos]
      exact_mod_cast hj
    exact hI ha hb (sub_nonneg.mpr hj1) (div_nonneg (Nat.cast_nonneg j) hN_pos.le)
      (sub_add_cancel 1 _)
  have hx_step : ∀ j : ℕ, x (j + 1) - x j = (b - a) / (2 * (N : ℝ)) := fun j ↦ by
    simp only [x, Nat.cast_add, Nat.cast_one]
    ring
  have hstep_pos : 0 < (b - a) / (2 * (N : ℝ)) := div_pos (sub_pos.mpr hab) hN_pos
  let d : ℕ → ℝ := fun j ↦ f (x (j + 1)) - f (x j)
  have hd_step : ∀ j, j + 2 ≤ 2 * N → d j ≤ d (j + 1) + 2 * ε := fun j hj ↦ by
    have hlt1 : x j < x (j + 1) := by linarith [hx_step j]
    have hlt2 : x (j + 1) < x (j + 2) := by linarith [hx_step (j + 1)]
    have hsl := hf (hx_mem j (by omega)) (hx_mem (j + 1) (by omega)) (hx_mem (j + 2) hj) hlt1 hlt2
    rw [hx_step j, hx_step (j + 1), div_le_div_iff_of_pos_right hstep_pos] at hsl
    dsimp [d]
    linarith
  have hd_iter : ∀ r j, j + r + 1 ≤ 2 * N → d j ≤ d (j + r) + 2 * (r : ℝ) * ε := by
    intro r
    induction r with
    | zero =>
      intro j _
      simp
    | succ r ih =>
      intro j hj
      have h1 := ih j (by omega)
      have h2 := hd_step (j + r) (by omega)
      have heq : j + (r + 1) = j + r + 1 := by omega
      rw [heq, Nat.cast_add, Nat.cast_one]
      linarith
  have hsum_le : ∑ k ∈ Finset.range N, d k ≤
      ∑ k ∈ Finset.range N, (d (k + N) + 2 * (N : ℝ) * ε) :=
    Finset.sum_le_sum fun k hk ↦ by
      have hkN : k < N := Finset.mem_range.mp hk
      exact hd_iter N k (by omega)
  have hsum1 : ∑ k ∈ Finset.range N, d k = f (x N) - f (x 0) :=
    Finset.sum_range_sub (fun k ↦ f (x k)) N
  have hsum2 : ∑ k ∈ Finset.range N, d (k + N) = f (x (2 * N)) - f (x N) := by
    have h := Finset.sum_range_sub (fun k ↦ f (x (k + N))) N
    have h2N : N + N = 2 * N := by omega
    have h0N : 0 + N = N := by omega
    simpa [d, add_right_comm, h2N, h0N] using h
  have hx0 : x 0 = a := by simp [x]
  have hxN : x N = m := by
    have hNne : (N : ℝ) ≠ 0 := by linarith
    dsimp [x, m]
    field_simp [hNne]
    ring
  have hx2N : x (2 * N) = b := by
    have h2Nne : 2 * (N : ℝ) ≠ 0 := hN_pos.ne'
    dsimp [x]
    rw [show ((2 * N : ℕ) : ℝ) = 2 * (N : ℝ) by push_cast; ring, div_self h2Nne]
    ring
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
    hsum1, hsum2, hx0, hxN, hx2N] at hsum_le
  have hdiv : (f b - 2 * f m + f a) / (-2 * ε) < (N : ℝ) :=
    (le_max_right 1 _).trans_lt hN
  have hmul : f b - 2 * f m + f a < (N : ℝ) * (-2 * ε) :=
    (div_lt_iff₀ (by linarith)).mp hdiv
  have hN_sq : (N : ℝ) * (2 * (N : ℝ) * ε) ≤ (N : ℝ) * (2 * ε) := by
    have hprod : 0 ≤ (2 * (-ε)) * (N : ℝ) * ((N : ℝ) - 1) :=
      mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  linarith

private lemma isEpsConvexOn_of_isSlopeEpsConvexOn_ord {ε : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hf : IsSlopeEpsConvexOn ε I f)
    {x y : ℝ} (hx : x ∈ I) (hy : y ∈ I) (hxy : x < y)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    f (t * x + (1 - t) * y) ≤ t * f x + (1 - t) * f y + ε := by
  let u := t * x + (1 - t) * y
  have hu : u ∈ I := hI hx hy ht0.le (sub_nonneg.mpr ht1.le) (add_sub_cancel t 1)
  have hux_eq : u - x = (1 - t) * (y - x) := by dsimp [u]; ring
  have hyu_eq : y - u = t * (y - x) := by dsimp [u]; ring
  have hux : 0 < u - x := by rw [hux_eq]; exact mul_pos (sub_pos.mpr ht1) (sub_pos.mpr hxy)
  have hyu : 0 < y - u := by rw [hyu_eq]; exact mul_pos ht0 (sub_pos.mpr hxy)
  have hsl := hf hx hu hy (sub_pos.mp hux) (sub_pos.mp hyu)
  rw [div_le_div_iff₀ hux hyu, hux_eq, hyu_eq] at hsl
  have hmul : (f u - f x - ε) * t * (y - x) ≤ (f y - f u + ε) * (1 - t) * (y - x) := by
    linarith
  have hcancel := le_of_mul_le_mul_right hmul (sub_pos.mpr hxy)
  linarith

/-- On a convex subset `I ⊆ ℝ` with `0 ≤ ε`, slope `ε`-convexity is equivalent to
`Convex.IsEpsConvexOn ε I f`. -/
theorem isSlopeEpsConvexOn_iff_isEpsConvexOn {ε : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hε : 0 ≤ ε) :
    IsSlopeEpsConvexOn ε I f ↔ Convex.IsEpsConvexOn ε I f := by
  rw [Convex.isEpsConvexOn_iff]
  constructor
  · intro hf x hx y hy t ht
    simp only [smul_eq_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · simp; linarith
    · rcases eq_or_lt_of_le ht.2 with rfl | ht1
      · simp; linarith
      · rcases lt_trichotomy x y with hxy | rfl | hyx
        · exact isEpsConvexOn_of_isSlopeEpsConvexOn_ord hI hf hx hy hxy ht0 ht1
        · rw [show t * x + (1 - t) * x = x by ring, show t * f x + (1 - t) * f x = f x by ring]
          linarith
        · have h := isEpsConvexOn_of_isSlopeEpsConvexOn_ord hI hf hy hx hyx
            (sub_pos.mpr ht1) (by linarith)
          simpa [sub_sub_cancel, add_comm] using h
  · intro hf x u y hx hu hy hxu huy
    have hyx : 0 < y - x := by linarith
    let t := (y - u) / (y - x)
    have ht0 : 0 ≤ t := div_nonneg (sub_pos.mpr huy).le hyx.le
    have ht1 : t ≤ 1 := (div_le_one hyx).mpr (by linarith)
    have h1mt : 1 - t = (u - x) / (y - x) := by
      dsimp [t]
      field_simp [hyx.ne']
      ring
    have hcomb : t • x + (1 - t) • y = u := by
      simp only [smul_eq_mul, h1mt, t]
      field_simp [hyx.ne']
      ring
    have hconv := hf hx hy ⟨ht0, ht1⟩
    rw [hcomb, h1mt] at hconv
    dsimp [t] at hconv
    rw [div_le_div_iff₀ (sub_pos.mpr hxu) (sub_pos.mpr huy)]
    have hmul := mul_le_mul_of_nonneg_right hconv hyx.le
    have hsimp : (((y - u) / (y - x)) * f x + ((u - x) / (y - x)) * f y + ε) * (y - x) =
        (y - u) * f x + (u - x) * f y + (y - x) * ε := by
      field_simp [hyx.ne']
    rw [hsimp] at hmul
    linarith

/-- On a nontrivial convex subset `I ⊆ ℝ`, `IsSlopeEpsConvexOn ε I f` and
`Convex.IsEpsConvexOn ε I f` are equivalent for every `ε : ℝ` with no sign assumption on `ε`. -/
theorem isSlopeEpsConvexOn_iff_isEpsConvexOn_of_nontrivial {ε : ℝ} {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hnt : I.Nontrivial) :
    IsSlopeEpsConvexOn ε I f ↔ Convex.IsEpsConvexOn ε I f := by
  constructor
  · intro hf
    exact (isSlopeEpsConvexOn_iff_isEpsConvexOn hI (hf.nonneg_of_nontrivial hI hnt)).mp hf
  · intro hf
    exact (isSlopeEpsConvexOn_iff_isEpsConvexOn hI (IsEpsConvexOn.nonneg_of_nonempty hf
      hnt.nonempty)).mpr hf

end SlopeEpsConvex

/-! ### One-dimensional Hyers–Ulam stability for `ε`-convex functions -/

section HyersUlam1D

private lemma exists_two_point_le_of_three_ord (f : ℝ → ℝ) {p₁ p₂ p₃ : ℝ}
    (hp₁₂ : p₁ ≤ p₂) (hp₂₃ : p₂ ≤ p₃) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    ∃ y ∈ ({p₁, p₂, p₃} : Set ℝ), ∃ z ∈ ({p₁, p₂, p₃} : Set ℝ), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      t * y + (1 - t) * z = w₁ * p₁ + w₂ * p₂ + w₃ * p₃ ∧
      t * f y + (1 - t) * f z ≤ w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃ := by
  rcases eq_or_lt_of_le (hp₁₂.trans hp₂₃) with hp₁₃_eq | hp₁₃
  · have hp₁₂_eq : p₁ = p₂ := le_antisymm hp₁₂ (hp₂₃.trans hp₁₃_eq.symm.le)
    refine ⟨p₁, by simp, p₁, by simp, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · subst hp₁₂_eq; subst hp₁₃_eq; linear_combination -p₁ * hsum
    · subst hp₁₂_eq; subst hp₁₃_eq
      exact (by linear_combination -(f p₁) * hsum :
        1 * f p₁ + (1 - 1) * f p₁ = w₁ * f p₁ + w₂ * f p₁ + w₃ * f p₁).le
  · have hden : 0 < p₃ - p₁ := sub_pos.mpr hp₁₃
    let lam := (p₂ - p₁) / (p₃ - p₁)
    have hlam0 : 0 ≤ lam := div_nonneg (sub_nonneg.mpr hp₁₂) hden.le
    have hlam1 : lam ≤ 1 := (div_le_one hden).mpr (by linarith)
    have hp₂_eq : (1 - lam) * p₁ + lam * p₃ = p₂ := by dsimp [lam]; field_simp [hden.ne']; ring
    by_cases hchord : (1 - lam) * f p₁ + lam * f p₃ ≤ f p₂
    · let t := w₁ + w₂ * (1 - lam)
      have ht0 : 0 ≤ t := add_nonneg hw₁ (mul_nonneg hw₂ (sub_nonneg.mpr hlam1))
      have h1mt : 1 - t = w₃ + w₂ * lam := by dsimp [t]; linarith
      have ht1 : t ≤ 1 := by
        have : 0 ≤ 1 - t := by rw [h1mt]; exact add_nonneg hw₃ (mul_nonneg hw₂ hlam0)
        linarith
      refine ⟨p₁, by simp, p₃, by simp, t, ⟨ht0, ht1⟩, ?_, ?_⟩
      · rw [h1mt]; linear_combination w₂ * hp₂_eq
      · rw [h1mt]
        linarith [mul_le_mul_of_nonneg_left hchord hw₂]
    · push Not at hchord
      let x := w₁ * p₁ + w₂ * p₂ + w₃ * p₃
      rcases le_or_gt x p₂ with hxp₂ | hp₂x
      · rcases eq_or_lt_of_le hp₁₂ with hp₁₂_eq | hp₁₂_lt
        · subst hp₁₂_eq
          have hw₃0 : w₃ = 0 := by
            have hx_le : w₃ * (p₃ - p₁) ≤ 0 := by
              have hsum_p : (w₁ + w₂ + w₃) * p₁ = p₁ := by rw [hsum, one_mul]
              dsimp [x] at hxp₂; linarith
            exact le_antisymm (nonpos_of_mul_nonpos_left hx_le hden) hw₃
          have hw₁₂ : w₁ + w₂ = 1 := by linarith
          refine ⟨p₁, by simp, p₁, by simp, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
          · subst hw₃0; linear_combination -p₁ * hw₁₂
          · subst hw₃0
            exact (by linear_combination -(f p₁) * hw₁₂ :
              1 * f p₁ + (1 - 1) * f p₁ = w₁ * f p₁ + w₂ * f p₁ + 0 * f p₃).le
        · have hlam_pos : 0 < lam := div_pos (sub_pos.mpr hp₁₂_lt) hden
          let t := w₁ - w₃ * (1 - lam) / lam
          have h1mt : 1 - t = w₂ + w₃ / lam := by
            have hmul := congrArg (lam * ·) hsum
            dsimp [t]; field_simp [hlam_pos.ne']; linear_combination -hmul
          have hcomb : t * p₁ + (1 - t) * p₂ = x := by
            dsimp [x]; rw [h1mt, ← hp₂_eq]; dsimp [t]; field_simp [hlam_pos.ne']; ring
          have ht0 : 0 ≤ t := by
            have htp : 0 ≤ t * (p₂ - p₁) := by
              have hsub : p₂ - (t * p₁ + (1 - t) * p₂) = t * (p₂ - p₁) := by ring
              linarith [hcomb, hxp₂, hsub]
            exact nonneg_of_mul_nonneg_left htp (sub_pos.mpr hp₁₂_lt)
          have ht1 : t ≤ 1 := by
            have : 0 ≤ 1 - t := by rw [h1mt]; positivity
            linarith
          refine ⟨p₁, by simp, p₂, by simp, t, ⟨ht0, ht1⟩, hcomb, ?_⟩
          rw [h1mt]
          have hdiff : (w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃) -
              (t * f p₁ + (w₂ + w₃ / lam) * f p₂) =
              (w₃ / lam) * ((1 - lam) * f p₁ + lam * f p₃ - f p₂) := by
            dsimp [t]; field_simp [hlam_pos.ne']; ring
          have hnn : 0 ≤ (w₃ / lam) * ((1 - lam) * f p₁ + lam * f p₃ - f p₂) :=
            mul_nonneg (div_nonneg hw₃ hlam_pos.le) (sub_pos.mpr hchord).le
          linarith
      · have hxp₃ : x ≤ p₃ := by
          have h1 : w₁ * p₁ ≤ w₁ * p₃ := mul_le_mul_of_nonneg_left (hp₁₂.trans hp₂₃) hw₁
          have h2 : w₂ * p₂ ≤ w₂ * p₃ := mul_le_mul_of_nonneg_left hp₂₃ hw₂
          have h3 : (w₁ + w₂ + w₃) * p₃ = p₃ := by rw [hsum, one_mul]
          dsimp [x]; linarith
        have hp₂₃_lt : p₂ < p₃ := hp₂x.trans_le hxp₃
        have h1lam_pos : 0 < 1 - lam := by
          have hsub : 1 - lam = (p₃ - p₂) / (p₃ - p₁) := by
            dsimp [lam]; field_simp [hden.ne']; ring
          rw [hsub]; exact div_pos (sub_pos.mpr hp₂₃_lt) hden
        let t := w₂ + w₁ / (1 - lam)
        have h1mt : 1 - t = w₃ - w₁ * lam / (1 - lam) := by
          have hmul := congrArg ((1 - lam) * ·) hsum
          dsimp [t]; field_simp [h1lam_pos.ne']; linear_combination -hmul
        have hcomb : t * p₂ + (1 - t) * p₃ = x := by
          dsimp [x]; rw [h1mt, ← hp₂_eq]; dsimp [t]; field_simp [h1lam_pos.ne']; ring
        have ht0 : 0 ≤ t := by dsimp [t]; positivity
        have ht1 : t ≤ 1 := by
          have hsp : 0 ≤ (1 - t) * (p₃ - p₂) := by
            have hsub : (t * p₂ + (1 - t) * p₃) - p₂ = (1 - t) * (p₃ - p₂) := by ring
            linarith [hcomb, hp₂x, hsub]
          linarith [nonneg_of_mul_nonneg_left hsp (sub_pos.mpr hp₂₃_lt)]
        refine ⟨p₂, by simp, p₃, by simp, t, ⟨ht0, ht1⟩, hcomb, ?_⟩
        rw [h1mt]
        have hdiff : (w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃) -
            (t * f p₂ + (w₃ - w₁ * lam / (1 - lam)) * f p₃) =
            (w₁ / (1 - lam)) * ((1 - lam) * f p₁ + lam * f p₃ - f p₂) := by
          dsimp [t]; field_simp [h1lam_pos.ne']; ring
        have hnn : 0 ≤ (w₁ / (1 - lam)) * ((1 - lam) * f p₁ + lam * f p₃ - f p₂) :=
          mul_nonneg (div_nonneg hw₁ h1lam_pos.le) (sub_pos.mpr hchord).le
        linarith

private lemma exists_two_point_le_of_three (f : ℝ → ℝ) (p₁ p₂ p₃ : ℝ) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    ∃ y ∈ ({p₁, p₂, p₃} : Set ℝ), ∃ z ∈ ({p₁, p₂, p₃} : Set ℝ), ∃ t ∈ Set.Icc (0 : ℝ) 1,
      t * y + (1 - t) * z = w₁ * p₁ + w₂ * p₂ + w₃ * p₃ ∧
      t * f y + (1 - t) * f z ≤ w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃ := by
  have hmem3 : ∀ {a b c u : ℝ},
      a ∈ ({p₁, p₂, p₃} : Set ℝ) → b ∈ ({p₁, p₂, p₃} : Set ℝ) →
      c ∈ ({p₁, p₂, p₃} : Set ℝ) → u ∈ ({a, b, c} : Set ℝ) →
      u ∈ ({p₁, p₂, p₃} : Set ℝ) := by
    rintro a b c u ha hb hc (rfl | rfl | rfl) <;> assumption
  rcases le_total p₁ p₂ with h12 | h21
  · rcases le_total p₂ p₃ with h23 | h32
    · exact exists_two_point_le_of_three_ord f h12 h23 hw₁ hw₂ hw₃ hsum
    · rcases le_total p₁ p₃ with h13 | h31
      · obtain ⟨y, hy, z, hz, t, ht, hx, hf_le⟩ :=
          exists_two_point_le_of_three_ord f h13 h32 hw₁ hw₃ hw₂ (by linarith)
        exact ⟨y, hmem3 (by simp) (by simp) (by simp) hy,
          z, hmem3 (by simp) (by simp) (by simp) hz, t, ht, by linarith, by linarith⟩
      · obtain ⟨y, hy, z, hz, t, ht, hx, hf_le⟩ :=
          exists_two_point_le_of_three_ord f h31 h12 hw₃ hw₁ hw₂ (by linarith)
        exact ⟨y, hmem3 (by simp) (by simp) (by simp) hy,
          z, hmem3 (by simp) (by simp) (by simp) hz, t, ht, by linarith, by linarith⟩
  · rcases le_total p₁ p₃ with h13 | h31
    · obtain ⟨y, hy, z, hz, t, ht, hx, hf_le⟩ :=
        exists_two_point_le_of_three_ord f h21 h13 hw₂ hw₁ hw₃ (by linarith)
      exact ⟨y, hmem3 (by simp) (by simp) (by simp) hy,
        z, hmem3 (by simp) (by simp) (by simp) hz, t, ht, by linarith, by linarith⟩
    · rcases le_total p₂ p₃ with h23 | h32
      · obtain ⟨y, hy, z, hz, t, ht, hx, hf_le⟩ :=
          exists_two_point_le_of_three_ord f h23 h31 hw₂ hw₃ hw₁ (by linarith)
        exact ⟨y, hmem3 (by simp) (by simp) (by simp) hy,
          z, hmem3 (by simp) (by simp) (by simp) hz, t, ht, by linarith, by linarith⟩
      · obtain ⟨y, hy, z, hz, t, ht, hx, hf_le⟩ :=
          exists_two_point_le_of_three_ord f h32 h21 hw₃ hw₂ hw₁ (by linarith)
        exact ⟨y, hmem3 (by simp) (by simp) (by simp) hy,
          z, hmem3 (by simp) (by simp) (by simp) hz, t, ht, by linarith, by linarith⟩

/-- Any three-point convex combination in `S ⊆ ℝ` has a two-point chord in `S` with the same
barycenter and no larger convex combination of values of `f`. -/
theorem exists_two_point_comb_le_of_three {S : Set ℝ} (f : ℝ → ℝ) {p₁ p₂ p₃ : ℝ}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S) {w₁ w₂ w₃ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hsum : w₁ + w₂ + w₃ = 1) :
    ∃ y ∈ S, ∃ z ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      t * y + (1 - t) * z = w₁ * p₁ + w₂ * p₂ + w₃ * p₃ ∧
      t * f y + (1 - t) * f z ≤ w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃ := by
  have hsub : ({p₁, p₂, p₃} : Set ℝ) ⊆ S := by
    rintro u (rfl | rfl | rfl) <;> assumption
  obtain ⟨y, hy, z, hz, t, ht, hx, hf_le⟩ :=
    exists_two_point_le_of_three f p₁ p₂ p₃ hw₁ hw₂ hw₃ hsum
  exact ⟨y, hsub hy, z, hsub hz, t, ht, hx, hf_le⟩

/-- Any four-point convex combination in `S ⊆ ℝ` reduces to a two-point chord in `S` with the same
barycenter and no larger convex combination of values of `f`. -/
theorem exists_two_point_comb_le_of_four {S : Set ℝ} (f : ℝ → ℝ) {p₁ p₂ p₃ p₄ : ℝ}
    (hp₁ : p₁ ∈ S) (hp₂ : p₂ ∈ S) (hp₃ : p₃ ∈ S) (hp₄ : p₄ ∈ S) {w₁ w₂ w₃ w₄ : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (hw₃ : 0 ≤ w₃) (hw₄ : 0 ≤ w₄)
    (hsum : w₁ + w₂ + w₃ + w₄ = 1) :
    ∃ y ∈ S, ∃ z ∈ S, ∃ t ∈ Set.Icc (0 : ℝ) 1,
      t * y + (1 - t) * z = w₁ * p₁ + w₂ * p₂ + w₃ * p₃ + w₄ * p₄ ∧
      t * f y + (1 - t) * f z ≤ w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃ + w₄ * f p₄ := by
  let s := w₁ + w₂ + w₃
  have hs0 : 0 ≤ s := by dsimp [s]; linarith
  rcases eq_or_lt_of_le hs0 with hs_eq | hs_pos
  · have hw₁0 : w₁ = 0 := by dsimp [s] at hs_eq; linarith
    have hw₂0 : w₂ = 0 := by dsimp [s] at hs_eq; linarith
    have hw₃0 : w₃ = 0 := by dsimp [s] at hs_eq; linarith
    have hw₄1 : w₄ = 1 := by linarith
    refine ⟨p₄, hp₄, p₄, hp₄, 1, ⟨zero_le_one, le_rfl⟩, ?_, ?_⟩
    · simp [hw₁0, hw₂0, hw₃0, hw₄1]
    · simp [hw₁0, hw₂0, hw₃0, hw₄1]
  · have hsum3 : w₁ / s + w₂ / s + w₃ / s = 1 := by
      rw [← add_div, ← add_div]
      exact div_self hs_pos.ne'
    obtain ⟨u, hu, v, hv, α, hα, huv_x, huv_f⟩ :=
      exists_two_point_comb_le_of_three f hp₁ hp₂ hp₃
        (div_nonneg hw₁ hs_pos.le) (div_nonneg hw₂ hs_pos.le) (div_nonneg hw₃ hs_pos.le) hsum3
    have hux_mul : (s * α) * u + (s * (1 - α)) * v = w₁ * p₁ + w₂ * p₂ + w₃ * p₃ := by
      have h := congrArg (s * ·) huv_x
      field_simp [hs_pos.ne'] at h
      linarith
    have huf_mul : (s * α) * f u + (s * (1 - α)) * f v ≤
        w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃ := by
      have h := mul_le_mul_of_nonneg_left huv_f hs_pos.le
      have hrhs : s * (w₁ / s * f p₁ + w₂ / s * f p₂ + w₃ / s * f p₃) =
          w₁ * f p₁ + w₂ * f p₂ + w₃ * f p₃ := by
        field_simp [hs_pos.ne']
      rw [hrhs] at h
      linarith
    obtain ⟨y, hy, z, hz, t, ht, hyz_x, hyz_f⟩ :=
      exists_two_point_comb_le_of_three f hu hv hp₄
        (mul_nonneg hs_pos.le hα.1) (mul_nonneg hs_pos.le (sub_nonneg.mpr hα.2)) hw₄
        (by dsimp [s]; linarith)
    exact ⟨y, hy, z, hz, t, ht, by linarith, by linarith⟩

/-- One-dimensional Hyers–Ulam stability for `ε`-convex functions: every `ε`-convex function on a
convex subset `I ⊆ ℝ` with `0 ≤ ε` admits a convex function `C` on `I` satisfying
`|f x - C x| ≤ ε / 2` for all `x ∈ I`. -/
theorem exists_convexOn_abs_sub_le_half_of_isEpsConvexOn {I : Set ℝ} (hI : Convex ℝ I)
    {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ} (hf : Convex.IsEpsConvexOn ε I f) :
    ∃ C : ℝ → ℝ, ConvexOn ℝ I C ∧ ∀ x ∈ I, |f x - C x| ≤ ε / 2 := by
  rw [Convex.isEpsConvexOn_iff] at hf
  rcases eq_or_lt_of_le hε with rfl | _
  · refine ⟨f, ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩, fun x _ ↦ by simp⟩
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    simpa only [smul_eq_mul, add_zero] using hf hx hy ⟨ha, by linarith⟩
  · let S : ℝ → Set ℝ := fun x ↦
      { r : ℝ | ∃ y ∈ I, ∃ z ∈ I, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        t * y + (1 - t) * z = x ∧ t * f y + (1 - t) * f z = r }
    let g : ℝ → ℝ := fun x ↦ sInf (S x)
    have hmem_self : ∀ x ∈ I, f x ∈ S x := fun x hx ↦
      ⟨x, hx, x, hx, 1, ⟨zero_le_one, le_rfl⟩, by ring, by ring⟩
    have hbdd : ∀ x ∈ I, BddBelow (S x) := fun x hx ↦ by
      refine ⟨f x - ε, ?_⟩
      rintro r ⟨y, hy, z, hz, t, ht, rfl, rfl⟩
      have h := hf hy hz ht
      simp only [smul_eq_mul] at h
      linarith
    have hg_lo : ∀ x ∈ I, f x - ε ≤ g x := fun x hx ↦ by
      refine le_csInf ⟨f x, hmem_self x hx⟩ ?_
      rintro r ⟨y, hy, z, hz, t, ht, rfl, rfl⟩
      have h := hf hy hz ht
      simp only [smul_eq_mul] at h
      linarith
    have hg_hi : ∀ x ∈ I, g x ≤ f x := fun x hx ↦
      csInf_le (hbdd x hx) (hmem_self x hx)
    have hg_conv : ConvexOn ℝ I g := by
      refine ⟨hI, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
      simp only [smul_eq_mul]
      have hx : a * x₁ + b * x₂ ∈ I := hI hx₁ hx₂ ha hb hab
      refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_
      obtain ⟨r₁, ⟨y₁, hy₁, z₁, hz₁, t₁, ht₁, hx₁_eq, hr₁_eq⟩, hr₁_lt⟩ :=
        exists_lt_of_csInf_lt ⟨f x₁, hmem_self x₁ hx₁⟩ (lt_add_of_pos_right (g x₁) (half_pos hδ))
      obtain ⟨r₂, ⟨y₂, hy₂, z₂, hz₂, t₂, ht₂, hx₂_eq, hr₂_eq⟩, hr₂_lt⟩ :=
        exists_lt_of_csInf_lt ⟨f x₂, hmem_self x₂ hx₂⟩ (lt_add_of_pos_right (g x₂) (half_pos hδ))
      obtain ⟨y, hy, z, hz, t, ht, hcomb_x, hcomb_f⟩ :=
        exists_two_point_comb_le_of_four f hy₁ hz₁ hy₂ hz₂
          (mul_nonneg ha ht₁.1) (mul_nonneg ha (sub_nonneg.mpr ht₁.2))
          (mul_nonneg hb ht₂.1) (mul_nonneg hb (sub_nonneg.mpr ht₂.2))
          (by nlinarith)
      have hcomb_x' : t * y + (1 - t) * z = a * x₁ + b * x₂ := by
        calc
          t * y + (1 - t) * z = a * (t₁ * y₁ + (1 - t₁) * z₁) +
              b * (t₂ * y₂ + (1 - t₂) * z₂) := by linarith
          _ = a * x₁ + b * x₂ := by rw [hx₁_eq, hx₂_eq]
      have hg_le : g (a * x₁ + b * x₂) ≤ t * f y + (1 - t) * f z :=
        csInf_le (hbdd _ hx) ⟨y, hy, z, hz, t, ht, hcomb_x', rfl⟩
      have hr_le : t * f y + (1 - t) * f z ≤ a * r₁ + b * r₂ := by
        calc
          t * f y + (1 - t) * f z ≤
              a * (t₁ * f y₁ + (1 - t₁) * f z₁) +
                b * (t₂ * f y₂ + (1 - t₂) * f z₂) := by linarith
          _ = a * r₁ + b * r₂ := by rw [hr₁_eq, hr₂_eq]
      have hlt_sum : a * r₁ + b * r₂ < a * g x₁ + b * g x₂ + δ := by
        have ha_le : a * r₁ ≤ a * (g x₁ + δ / 2) := mul_le_mul_of_nonneg_left hr₁_lt.le ha
        have hb_le : b * r₂ ≤ b * (g x₂ + δ / 2) := mul_le_mul_of_nonneg_left hr₂_lt.le hb
        nlinarith
      exact (hg_le.trans hr_le).trans_lt hlt_sum
    refine ⟨fun x ↦ g x + ε / 2, hg_conv.add_const (ε / 2), fun x hx ↦ ?_⟩
    rw [abs_le]
    exact ⟨by linarith [hg_hi x hx], by linarith [hg_lo x hx]⟩

/-- Concave counterpart of one-dimensional Hyers–Ulam stability: if `-f` is `ε`-convex on a convex
subset `I ⊆ ℝ` with `0 ≤ ε`, then there exists a concave function `C` on `I` satisfying
`|f x - C x| ≤ ε / 2` for all `x ∈ I`. -/
theorem exists_concaveOn_abs_sub_le_half_of_isEpsConvexOn_neg {I : Set ℝ} (hI : Convex ℝ I)
    {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ} (hf : Convex.IsEpsConvexOn ε I (-f)) :
    ∃ C : ℝ → ℝ, ConcaveOn ℝ I C ∧ ∀ x ∈ I, |f x - C x| ≤ ε / 2 := by
  obtain ⟨C₀, hC₀_conv, hC₀_approx⟩ :=
    exists_convexOn_abs_sub_le_half_of_isEpsConvexOn hI hε hf
  refine ⟨-C₀, hC₀_conv.neg, fun x hx ↦ ?_⟩
  have h := hC₀_approx x hx
  simp only [Pi.neg_apply] at h ⊢
  rwa [show f x - -C₀ x = -(-f x - C₀ x) by ring, abs_neg]

/-- Slope-form corollary of one-dimensional Hyers–Ulam stability: every slope-`ε`-convex function
on a convex subset `I ⊆ ℝ` with `0 ≤ ε` admits a convex `ε / 2`-approximation on `I`. -/
theorem exists_convexOn_abs_sub_le_half_of_isSlopeEpsConvexOn {I : Set ℝ} (hI : Convex ℝ I)
    {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ} (hf : IsSlopeEpsConvexOn ε I f) :
    ∃ C : ℝ → ℝ, ConvexOn ℝ I C ∧ ∀ x ∈ I, |f x - C x| ≤ ε / 2 :=
  exists_convexOn_abs_sub_le_half_of_isEpsConvexOn hI hε
    ((isSlopeEpsConvexOn_iff_isEpsConvexOn hI hε).mp hf)

end HyersUlam1D

/-! ### Epigraph, hypograph, and 1D hyperplane separation -/

section Separation1D

private lemma le_of_open_segment_le {u v : ℝ} (u₀ v₀ : ℝ)
    (hle : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * u + t * u₀ ≤ (1 - t) * v + t * v₀) : u ≤ v := by
  by_contra huv
  push Not at huv
  let d := u - v
  let M := max 0 (v₀ - u₀)
  have hd : 0 < d := sub_pos.mpr huv
  have hM0 : 0 ≤ M := le_max_left 0 _
  let t := d / (2 * (d + M + 1))
  have hden_pos : 0 < 2 * (d + M + 1) := by linarith
  have ht_mem : t ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hd hden_pos, (div_lt_one hden_pos).mpr (by linarith)⟩
  have hseg := hle t ht_mem
  have hineq : (1 - t) * d ≤ t * M := by
    have hM_le : v₀ - u₀ ≤ M := le_max_right 0 _
    nlinarith [ht_mem.1]
  have hmul := mul_le_mul_of_nonneg_right hineq hden_pos.le
  have hlhs : (1 - t) * d * (2 * (d + M + 1)) = d * (d + 2 * M + 2) := by
    dsimp [t]; field_simp [hden_pos.ne']; ring
  have hrhs : t * M * (2 * (d + M + 1)) = d * M := by
    dsimp [t]; field_simp [hden_pos.ne']
  rw [hlhs, hrhs] at hmul
  nlinarith

private lemma isOpen_strictEpigraph_interior {I : Set ℝ} {h : ℝ → ℝ} (hh : ConvexOn ℝ I h) :
    IsOpen { p : ℝ × ℝ | p.1 ∈ interior I ∧ h p.1 < p.2 } := by
  rw [isOpen_iff_mem_nhds]
  rintro p ⟨hp1, hp2⟩
  have hnhds : interior I ∈ 𝓝 p.1 := isOpen_interior.mem_nhds hp1
  have hcont_h : ContinuousAt h p.1 := hh.continuousOn_interior.continuousAt hnhds
  have hcont_diff : ContinuousAt (fun q : ℝ × ℝ ↦ q.2 - h q.1) p :=
    continuousAt_snd.sub (hcont_h.comp continuousAt_fst)
  have hev1 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, q.1 ∈ interior I := continuousAt_fst.eventually hnhds
  have hev2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < q.2 - h q.1 :=
    hcont_diff.eventually (eventually_gt_nhds (sub_pos.mpr hp2))
  filter_upwards [hev1, hev2] with q hq1 hq2
  exact ⟨hq1, sub_pos.mp hq2⟩

private lemma exists_affineMap_between_of_nontrivial {I : Set ℝ} (hI : Convex ℝ I)
    (hnt : I.Nontrivial) {g h : ℝ → ℝ} (hg : ConcaveOn ℝ I g) (hh : ConvexOn ℝ I h)
    (hle : ∀ x ∈ I, g x ≤ h x) :
    ∃ A : ℝ →ᵃ[ℝ] ℝ, ∀ x ∈ I, g x ≤ A x ∧ A x ≤ h x := by
  obtain ⟨x₁, hx₁, x₂, hx₂, hne⟩ := hnt
  let a := min x₁ x₂
  let b := max x₁ x₂
  have ha : a ∈ I := by rcases min_choice x₁ x₂ with h' | h' <;> simpa [a, h']
  have hb : b ∈ I := by rcases max_choice x₁ x₂ with h' | h' <;> simpa [b, h']
  have hab : a < b := min_lt_max.mpr hne
  have hIoo_sub : Set.Ioo a b ⊆ I := fun z hz ↦ by
    have hden : 0 < b - a := sub_pos.mpr hab
    have ht0 : 0 ≤ (b - z) / (b - a) := div_nonneg (sub_pos.mpr hz.2).le hden.le
    have hs0 : 0 ≤ (z - a) / (b - a) := div_nonneg (sub_pos.mpr hz.1).le hden.le
    have hts : (b - z) / (b - a) + (z - a) / (b - a) = 1 := by field_simp [hden.ne']; ring
    have hz_eq : ((b - z) / (b - a)) • a + ((z - a) / (b - a)) • b = z := by
      simp only [smul_eq_mul]; field_simp [hden.ne']; ring
    exact hz_eq ▸ hI ha hb ht0 hs0 hts
  have hIoo_int : Set.Ioo a b ⊆ interior I := interior_maximal hIoo_sub isOpen_Ioo
  let x₀ := (a + b) / 2
  have hx₀_int : x₀ ∈ interior I := hIoo_int ⟨by dsimp [x₀]; linarith, by dsimp [x₀]; linarith⟩
  have hx₀_mem : x₀ ∈ I := interior_subset hx₀_int
  let U : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ interior I ∧ h p.1 < p.2 }
  let V : Set (ℝ × ℝ) := { p : ℝ × ℝ | p.1 ∈ interior I ∧ p.2 < g p.1 }
  have hU_conv : Convex ℝ U := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ α β hα hβ hαβ
    refine ⟨hI.interior hp1 hq1 hα hβ hαβ, ?_⟩
    have hh_le := hh.2 (interior_subset hp1) (interior_subset hq1) hα hβ hαβ
    simp only [smul_eq_mul] at hh_le
    change h (α * p.1 + β * q.1) < α * p.2 + β * q.2
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1; linarith
    · have h1 : α * h p.1 < α * p.2 := mul_lt_mul_of_pos_left hp2 hα_pos
      have h2 : β * h q.1 ≤ β * q.2 := mul_le_mul_of_nonneg_left hq2.le hβ
      linarith
  have hV_conv : Convex ℝ V := by
    rintro p ⟨hp1, hp2⟩ q ⟨hq1, hq2⟩ α β hα hβ hαβ
    refine ⟨hI.interior hp1 hq1 hα hβ hαβ, ?_⟩
    have hg_le := hg.2 (interior_subset hp1) (interior_subset hq1) hα hβ hαβ
    simp only [smul_eq_mul] at hg_le
    change α * p.2 + β * q.2 < g (α * p.1 + β * q.1)
    rcases eq_or_lt_of_le hα with rfl | hα_pos
    · have hβ1 : β = 1 := by linarith
      subst hβ1; linarith
    · have h1 : α * p.2 < α * g p.1 := mul_lt_mul_of_pos_left hp2 hα_pos
      have h2 : β * q.2 ≤ β * g q.1 := mul_le_mul_of_nonneg_left hq2.le hβ
      linarith
  have hU_open : IsOpen U := isOpen_strictEpigraph_interior hh
  have hV_open : IsOpen V := by
    have hopen_neg := isOpen_strictEpigraph_interior hg.neg
    have hhomeo : Continuous (fun p : ℝ × ℝ ↦ (p.1, -p.2)) :=
      continuous_fst.prodMk continuous_snd.neg
    have hpre : V = (fun p : ℝ × ℝ ↦ (p.1, -p.2)) ⁻¹'
        { p : ℝ × ℝ | p.1 ∈ interior I ∧ (-g) p.1 < p.2 } := by
      ext p; simp [V, neg_lt_neg_iff]
    rw [hpre]
    exact hopen_neg.preimage hhomeo
  have hdisj : Disjoint V U := Set.disjoint_left.mpr fun p hpV hpU ↦ by
    linarith [hpV.2, hpU.2, hle p.1 (interior_subset hpV.1)]
  obtain ⟨φ, u, hφV, hφU⟩ :=
    geometric_hahn_banach_open_open hV_conv hV_open hU_conv hU_open hdisj
  let α := φ (1, 0)
  let β := φ (0, 1)
  have hφ_eq : ∀ x y : ℝ, φ (x, y) = α * x + β * y := fun x y ↦ by
    have hdecomp : ((x, y) : ℝ × ℝ) = x • ((1 : ℝ), (0 : ℝ)) + y • ((0 : ℝ), (1 : ℝ)) := by
      ext <;> simp
    rw [hdecomp, map_add, map_smul, map_smul]
    simp only [smul_eq_mul, α, β]
    ring
  have hβ_pos : 0 < β := by
    have h1 := hφU (x₀, h x₀ + 1) ⟨hx₀_int, by linarith⟩
    have h2 := hφV (x₀, g x₀ - 1) ⟨hx₀_int, by linarith⟩
    rw [hφ_eq] at h1 h2
    have hgh : g x₀ ≤ h x₀ := hle x₀ hx₀_mem
    nlinarith
  let m := -α / β
  let c := u / β
  let A : ℝ →ᵃ[ℝ] ℝ :=
    { toFun := fun x ↦ m * x + c
      linear := m • LinearMap.id
      map_vadd' := fun p v ↦ by simp [vadd_eq_add]; ring }
  have hA_apply : ∀ x : ℝ, A x = m * x + c := fun _ ↦ rfl
  have hA_eq_u : ∀ x : ℝ, α * x + β * A x = u := fun x ↦ by
    rw [hA_apply]
    dsimp [m, c]
    field_simp [hβ_pos.ne']
    ring
  have hA_int : ∀ z ∈ interior I, g z ≤ A z ∧ A z ≤ h z := fun z hz ↦ by
    constructor
    · by_contra hlt
      push Not at hlt
      have hv := hφV (z, (A z + g z) / 2) ⟨hz, by linarith⟩
      rw [hφ_eq, ← hA_eq_u z] at hv
      nlinarith
    · by_contra hlt
      push Not at hlt
      have hu := hφU (z, (h z + A z) / 2) ⟨hz, by linarith⟩
      rw [hφ_eq, ← hA_eq_u z] at hu
      nlinarith
  refine ⟨A, fun x hx ↦ ?_⟩
  have hz_int : ∀ t ∈ Set.Ioo (0 : ℝ) 1, (1 - t) * x + t * x₀ ∈ interior I := fun t ht ↦ by
    let z := (1 - t) * x + t * x₀
    let δ := (b - a) / 2
    have hδ_pos : 0 < t * δ := mul_pos ht.1 (by dsimp [δ]; linarith)
    have hsub : Set.Ioo (z - t * δ) (z + t * δ) ⊆ I := fun w hw ↦ by
      let y := x₀ + (w - z) / t
      have hy_Ioo : y ∈ Set.Ioo a b := by
        have hd1 : -δ < (w - z) / t := (lt_div_iff₀ ht.1).mpr (by linarith [hw.1])
        have hd2 : (w - z) / t < δ := (div_lt_iff₀ ht.1).mpr (by linarith [hw.2])
        dsimp [δ] at hd1 hd2
        exact ⟨by dsimp [y, x₀]; linarith, by dsimp [y, x₀]; linarith⟩
      have hw_eq : (1 - t) • x + t • y = w := by
        simp only [smul_eq_mul]
        dsimp [y, z]
        field_simp [ht.1.ne']
        ring
      exact hw_eq ▸ hI hx (hIoo_sub hy_Ioo) (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    exact interior_maximal hsub isOpen_Ioo ⟨by linarith, by linarith⟩
  have hA_aff : ∀ t : ℝ, A ((1 - t) * x + t * x₀) = (1 - t) * A x + t * A x₀ := fun t ↦ by
    simp only [hA_apply]; ring
  refine ⟨le_of_open_segment_le (g x₀) (A x₀) fun t ht ↦ ?_,
    le_of_open_segment_le (A x₀) (h x₀) fun t ht ↦ ?_⟩
  · have hg_conc := hg.2 hx hx₀_mem (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hg_conc
    exact hg_conc.trans ((hA_int _ (hz_int t ht)).1.trans_eq (hA_aff t))
  · have hh_conv := hh.2 hx hx₀_mem (sub_nonneg.mpr ht.2.le) ht.1.le (sub_add_cancel 1 t)
    simp only [smul_eq_mul] at hh_conv
    exact ((hA_aff t).symm.trans_le (hA_int _ (hz_int t ht)).2).trans hh_conv

/-- One-dimensional concave–convex sandwich theorem: if `g` is concave on a convex subset `I ⊆ ℝ`,
`h` is convex on `I`, and `g x ≤ h x` for all `x ∈ I`, then there exists an affine map
`A : ℝ →ᵃ[ℝ] ℝ` such that `g x ≤ A x ≤ h x` for all `x ∈ I`. -/
theorem exists_affineMap_between_of_concaveOn_of_convexOn {I : Set ℝ} (hI : Convex ℝ I)
    {g h : ℝ → ℝ} (hg : ConcaveOn ℝ I g) (hh : ConvexOn ℝ I h)
    (hle : ∀ x ∈ I, g x ≤ h x) :
    ∃ A : ℝ →ᵃ[ℝ] ℝ, ∀ x ∈ I, g x ≤ A x ∧ A x ≤ h x := by
  by_cases hnt : I.Nontrivial
  · exact exists_affineMap_between_of_nontrivial hI hnt hg hh hle
  · rw [Set.not_nontrivial_iff] at hnt
    rcases I.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
    · exact ⟨AffineMap.const ℝ ℝ 0, fun _ hx ↦ False.elim hx⟩
    · refine ⟨AffineMap.const ℝ ℝ (g x₀), fun x hx ↦ ?_⟩
      obtain rfl : x = x₀ := hnt hx hx₀
      exact ⟨le_rfl, hle x hx₀⟩

end Separation1D

/-! ### Functional `ε`-affinity and uniform affine approximation -/

section EpsAffine

private lemma affineMap_combo_eq (A : ℝ →ᵃ[ℝ] ℝ) (x y t : ℝ) :
    A (t * x + (1 - t) * y) = t * A x + (1 - t) * A y := by
  have h1 : t * x + (1 - t) * y = (t • (x - y)) +ᵥ y := by
    simp [vadd_eq_add]; ring
  have h2 : x = (x - y) +ᵥ y := by simp [vadd_eq_add]
  have hAx : A.linear (x - y) = A x - A y := by
    have h := A.map_vadd y (x - y)
    rw [← h2, vadd_eq_add] at h
    linarith
  rw [h1, A.map_vadd, map_smul, vadd_eq_add, smul_eq_mul, hAx]
  ring

/-- A function `f : ℝ → ℝ` is `ε`-affine on `I` if
`|f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y| ≤ ε` for all `x, y ∈ I` and `t ∈ [0, 1]`. -/
def IsEpsAffineOn (ε : ℝ) (I : Set ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
    |f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y| ≤ ε

/-- Unfolding equation for `IsEpsAffineOn`. -/
theorem isEpsAffineOn_def (ε : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsEpsAffineOn ε I f =
      (∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        |f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y| ≤ ε) := by rfl

/-- Pointwise convex-combination characterization of `IsEpsAffineOn`. -/
@[simp, grind =]
theorem isEpsAffineOn_iff (ε : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsEpsAffineOn ε I f ↔
      ∀ ⦃x y : ℝ⦄, x ∈ I → y ∈ I → ∀ ⦃t : ℝ⦄, t ∈ Set.Icc (0 : ℝ) 1 →
        |f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y| ≤ ε := by rfl

/-- A function `f` is `ε`-affine on `I` if and only if both `f` and `-f` are `ε`-convex on `I`. -/
theorem isEpsAffineOn_iff_isEpsConvexOn_and_neg (ε : ℝ) (I : Set ℝ) (f : ℝ → ℝ) :
    IsEpsAffineOn ε I f ↔ Convex.IsEpsConvexOn ε I f ∧ Convex.IsEpsConvexOn ε I (-f) := by
  rw [Convex.isEpsConvexOn_iff, Convex.isEpsConvexOn_iff]
  constructor
  · intro hf
    refine ⟨fun x hx y hy t ht ↦ ?_, fun x hx y hy t ht ↦ ?_⟩
    · have h := (abs_le.mp (hf hx hy ht)).2
      simp only [smul_eq_mul]
      linarith
    · have h := (abs_le.mp (hf hx hy ht)).1
      simp only [smul_eq_mul, Pi.neg_apply]
      linarith
  · rintro ⟨hf₁, hf₂⟩ x y hx hy t ht
    have h₁ := hf₁ hx hy ht
    have h₂ := hf₂ hx hy ht
    simp only [smul_eq_mul, Pi.neg_apply] at h₁ h₂
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- For `0 ≤ ε` on a convex subset `I ⊆ ℝ`, every `ε`-affine function `f` can be uniformly
approximated within `ε` on `I` by an affine map `A : ℝ →ᵃ[ℝ] ℝ`. -/
theorem exists_affineMap_abs_sub_le_of_isEpsAffineOn_nonneg {I : Set ℝ} (hI : Convex ℝ I)
    {ε : ℝ} (hε : 0 ≤ ε) {f : ℝ → ℝ} (hf : IsEpsAffineOn ε I f) :
    ∃ A : ℝ →ᵃ[ℝ] ℝ, ∀ x ∈ I, |f x - A x| ≤ ε := by
  obtain ⟨hf_conv, hf_neg⟩ := (isEpsAffineOn_iff_isEpsConvexOn_and_neg ε I f).mp hf
  obtain ⟨cBar, hcBar_conv, hcBar_bd⟩ :=
    exists_convexOn_abs_sub_le_half_of_isEpsConvexOn hI hε hf_conv
  obtain ⟨cUnder, hcUnder_conc, hcUnder_bd⟩ :=
    exists_concaveOn_abs_sub_le_half_of_isEpsConvexOn_neg hI hε hf_neg
  have hle : ∀ x ∈ I, cUnder x - ε / 2 ≤ cBar x + ε / 2 := fun x hx ↦ by
    have h1 := (abs_le.mp (hcUnder_bd x hx)).1
    have h2 := (abs_le.mp (hcBar_bd x hx)).2
    linarith
  obtain ⟨A, hA⟩ := exists_affineMap_between_of_concaveOn_of_convexOn hI
    (hcUnder_conc.add_const (-(ε / 2))) (hcBar_conv.add_const (ε / 2))
    (fun x hx ↦ by simpa [sub_eq_add_neg] using hle x hx)
  refine ⟨A, fun x hx ↦ ?_⟩
  have hA_lo : cUnder x - ε / 2 ≤ A x := by simpa [sub_eq_add_neg] using (hA x hx).1
  have hA_hi : A x ≤ cBar x + ε / 2 := (hA x hx).2
  have hf_lo : cBar x - ε / 2 ≤ f x := by linarith [(abs_le.mp (hcBar_bd x hx)).1]
  have hf_hi : f x ≤ cUnder x + ε / 2 := by linarith [(abs_le.mp (hcUnder_bd x hx)).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Stability of `ε`-affine functions: for `ε > 0` on a convex subset `I ⊆ ℝ`, every `ε`-affine
function `f` admits an affine map `A : ℝ →ᵃ[ℝ] ℝ` satisfying `|f x - A x| ≤ ε` for all `x ∈ I`. -/
theorem exists_affineMap_abs_sub_le_of_isEpsAffineOn {I : Set ℝ} (hI : Convex ℝ I)
    {ε : ℝ} (hε : 0 < ε) {f : ℝ → ℝ} (hf : IsEpsAffineOn ε I f) :
    ∃ A : ℝ →ᵃ[ℝ] ℝ, ∀ x ∈ I, |f x - A x| ≤ ε :=
  exists_affineMap_abs_sub_le_of_isEpsAffineOn_nonneg hI hε.le hf

/-- On a convex subset `I ⊆ ℝ`, a function `f : ℝ → ℝ` is `0`-affine on `I` if and only if it
agrees on `I` with an affine map `A : ℝ →ᵃ[ℝ] ℝ`. -/
theorem isEpsAffineOn_zero_iff_exists_affineMap {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ} :
    IsEpsAffineOn 0 I f ↔ ∃ A : ℝ →ᵃ[ℝ] ℝ, ∀ x ∈ I, f x = A x := by
  constructor
  · intro hf
    obtain ⟨A, hA⟩ := exists_affineMap_abs_sub_le_of_isEpsAffineOn_nonneg hI le_rfl hf
    exact ⟨A, fun x hx ↦ sub_eq_zero.mp (abs_nonpos_iff.mp (hA x hx))⟩
  · rintro ⟨A, hA⟩ x y hx hy t ht
    have hz : t * x + (1 - t) * y ∈ I := hI hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    rw [hA _ hz, hA x hx, hA y hy, affineMap_combo_eq]
    simp

/-- Subtype-domain formulation of `ε`-affine stability on a nontrivial convex interval `I ⊆ ℝ`:
every `ε`-affine function `f : I → ℝ` (`ε > 0`) admits an affine map `A : ℝ →ᵃ[ℝ] ℝ` with
`|f x - A x.1| ≤ ε` for all `x : I`. -/
theorem exists_affine_subtype_abs_sub_le {I : Set ℝ} (hI : Convex ℝ I) (hIdom : I.Nontrivial)
    {ε : ℝ} (hε : 0 < ε) (f : I → ℝ)
    (hf : ∀ (x y : I) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1),
      |f ⟨t * x.1 + (1 - t) * y.1,
          hI x.2 y.2 ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)⟩ -
        t * f x - (1 - t) * f y| ≤ ε) :
    ∃ A : ℝ →ᵃ[ℝ] ℝ, ∀ x : I, |f x - A x.1| ≤ ε := by
  classical
  let F : ℝ → ℝ := fun x ↦ if hx : x ∈ I then f ⟨x, hx⟩ else 0
  have hF_eq : ∀ x : I, F x.1 = f x := fun x ↦ by
    simp only [F, x.2, ↓reduceDIte]
  have hF_aff : IsEpsAffineOn ε I F := fun x y hx hy t ht ↦ by
    have hz : t * x + (1 - t) * y ∈ I := hI hx hy ht.1 (sub_nonneg.mpr ht.2) (add_sub_cancel t 1)
    have h := hf ⟨x, hx⟩ ⟨y, hy⟩ t ht
    rwa [← hF_eq ⟨x, hx⟩, ← hF_eq ⟨y, hy⟩, ← hF_eq ⟨t * x + (1 - t) * y, hz⟩] at h
  obtain ⟨hF_conv, hF_neg⟩ := (isEpsAffineOn_iff_isEpsConvexOn_and_neg ε I F).mp hF_aff
  obtain ⟨cBar, hcBar_conv, hcBar_bd⟩ :=
    exists_convexOn_abs_sub_le_half_of_isEpsConvexOn hI hε.le hF_conv
  obtain ⟨cUnder, hcUnder_conc, hcUnder_bd⟩ :=
    exists_concaveOn_abs_sub_le_half_of_isEpsConvexOn_neg hI hε.le hF_neg
  have hle : ∀ x ∈ I, cUnder x - ε / 2 ≤ cBar x + ε / 2 := fun x hx ↦ by
    linarith [(abs_le.mp (hcUnder_bd x hx)).1, (abs_le.mp (hcBar_bd x hx)).2]
  obtain ⟨A, hA⟩ := exists_affineMap_between_of_nontrivial hI hIdom
    (hcUnder_conc.add_const (-(ε / 2))) (hcBar_conv.add_const (ε / 2))
    (fun x hx ↦ by simpa [sub_eq_add_neg] using hle x hx)
  refine ⟨A, fun x ↦ ?_⟩
  rw [← hF_eq x]
  have hA_lo : cUnder x.1 - ε / 2 ≤ A x.1 := by simpa [sub_eq_add_neg] using (hA x.1 x.2).1
  have hA_hi : A x.1 ≤ cBar x.1 + ε / 2 := (hA x.1 x.2).2
  have hF_lo : cBar x.1 - ε / 2 ≤ F x.1 := by linarith [(abs_le.mp (hcBar_bd x.1 x.2)).1]
  have hF_hi : F x.1 ≤ cUnder x.1 + ε / 2 := by linarith [(abs_le.mp (hcUnder_bd x.1 x.2)).2]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Non-degenerate witness on `[0, ∞)`: for every `ε > 0`, the sinusoidal perturbation
`x ↦ 3 * x + Real.sin x * (ε / 2)` is `ε`-affine on `[0, ∞)` yet does not coincide with any
affine map on `[0, ∞)`. -/
theorem epsAffineOn_sin_perturbation_witness {ε : ℝ} (hε : 0 < ε) :
    let f : ℝ → ℝ := fun x ↦ 3 * x + Real.sin x * (ε / 2)
    IsEpsAffineOn ε (Set.Ici 0) f ∧
      ¬ ∃ A : ℝ →ᵃ[ℝ] ℝ, ∀ x ∈ Set.Ici (0 : ℝ), f x = A x := by
  intro f
  refine ⟨fun x y _ _ t ht ↦ ?_, ?_⟩
  · have hdiff : f (t * x + (1 - t) * y) - t * f x - (1 - t) * f y =
        (Real.sin (t * x + (1 - t) * y) - t * Real.sin x - (1 - t) * Real.sin y) * (ε / 2) := by
      dsimp [f]; ring
    rw [hdiff, abs_mul, abs_of_pos (half_pos hε)]
    have hs1 : |Real.sin (t * x + (1 - t) * y)| ≤ 1 := Real.abs_sin_le_one _
    have hs2 : |Real.sin x| ≤ 1 := Real.abs_sin_le_one x
    have hs3 : |Real.sin y| ≤ 1 := Real.abs_sin_le_one y
    have htri : |Real.sin (t * x + (1 - t) * y) - t * Real.sin x - (1 - t) * Real.sin y| ≤ 2 := by
      rw [abs_le] at hs1 hs2 hs3 ⊢
      constructor <;> nlinarith [ht.1, ht.2]
    nlinarith
  · rintro ⟨A, hA⟩
    have h0 : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
    have hpi2 : Real.pi / 2 ∈ Set.Ici (0 : ℝ) := (half_pos Real.pi_pos).le
    have hpi : Real.pi ∈ Set.Ici (0 : ℝ) := Real.pi_pos.le
    have hmid : A (Real.pi / 2) = (1 / 2 : ℝ) * A 0 + (1 - 1 / 2 : ℝ) * A Real.pi := by
      have harg : Real.pi / 2 = (1 / 2 : ℝ) * 0 + (1 - 1 / 2 : ℝ) * Real.pi := by ring
      simpa only [← harg] using affineMap_combo_eq A 0 Real.pi (1 / 2)
    rw [← hA 0 h0, ← hA (Real.pi / 2) hpi2, ← hA Real.pi hpi] at hmid
    dsimp [f] at hmid
    rw [Real.sin_zero, Real.sin_pi_div_two, Real.sin_pi] at hmid
    linarith

end EpsAffine

end Papers.arxiv_2406_15380
