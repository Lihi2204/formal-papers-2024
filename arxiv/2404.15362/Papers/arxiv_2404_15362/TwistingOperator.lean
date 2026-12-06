module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Angshuman Robin Goswami, "Decomposition of
   Approximately Monotone and Convex Sequences", arXiv:2404.15362 (v1),
   https://arxiv.org/abs/2404.15362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Convex.Slope
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Twisting Operator on Compact Intervals

Formalization of Section 2 of Angshuman Robin Goswami, *Decomposition of Approximately Monotone
and Convex Sequences* (`arXiv:2404.15362v1`), studying the reflection/twisting operator
`twistOp a b f x = f (a + b - x)` on `[a, b]`.

## Main declarations

- `Papers.arxiv_2404_15362.twistOp`: the twisting operator `twistOp a b f x = f (a + b - x)`.
- `Papers.arxiv_2404_15362.twistOp_involutive`: involution identity
  `twistOp a b (twistOp a b f) = f`.
- `Papers.arxiv_2404_15362.prop7_antitoneOn_twistOp`: Proposition 7 (`P7`).
- `Papers.arxiv_2404_15362.IsPeriodicOnIcc`, `Papers.arxiv_2404_15362.IsShiftPeriodicOnIcc`,
  `Papers.arxiv_2404_15362.isShiftPeriodicOnIcc_of_isPeriodicOnIcc`,
  `Papers.arxiv_2404_15362.prop55_periodicOnIcc_twistOp`,
  `Papers.arxiv_2404_15362.prop55_shiftPeriodicOnIcc_twistOp`: Proposition 55 (`P55`).
- `Papers.arxiv_2404_15362.prop8_evenOn_of_twistOp_eq`: Proposition 8 (`P8`).
- `Papers.arxiv_2404_15362.prop8b_oddOn_of_twistOp_add_eq_zero`: unnumbered Proposition
  (`main.tex:541`, repaired from even to odd).
- `Papers.arxiv_2404_15362.thm11_convexOn_twistOp_tfae`,
  `Papers.arxiv_2404_15362.thm11_global_slope_imp_convexOn`: Theorem 11 (`T11`, repaired with
  interior subgradient domain `(a, b)` in condition `(iii)`).
- `Papers.arxiv_2404_15362.prop14_monotoneOn_slope`: Proposition 14 (`P14`).

## Source correspondence

- `E6543` (`main.tex:507`): `twistOp`, `twistOp_involutive`, `twistOp_comp_self`.
- `P7` (`main.tex:510`): `prop7_antitoneOn_twistOp`.
- `P55` (`main.tex:522`): `IsPeriodicOnIcc`, `IsShiftPeriodicOnIcc`,
  `isShiftPeriodicOnIcc_of_isPeriodicOnIcc`, `prop55_periodicOnIcc_twistOp`,
  `prop55_shiftPeriodicOnIcc_twistOp`.
- `P8` (`main.tex:534`): `prop8_evenOn_of_twistOp_eq`.
- Unnumbered Proposition (`main.tex:541`): `prop8b_oddOn_of_twistOp_add_eq_zero`.
- `T11` (`main.tex:547`): `thm11_convexOn_twistOp_tfae`, `thm11_global_slope_imp_convexOn`.
- `P14` (`main.tex:620`): `prop14_monotoneOn_slope`.
-/

public section

namespace Papers.arxiv_2404_15362

open Set

/-! ### Definition and involution properties of the twisting operator -/

/-- The twisting operator `𝒯_f(x) = f(a + b - x)` associated to endpoints `a, b : ℝ`. -/
@[expose] def twistOp (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  f (a + b - x)

/-- Evaluation lemma for `twistOp`. -/
@[simp]
lemma twistOp_apply (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    twistOp a b f x = f (a + b - x) := rfl

/-- Applying `twistOp a b` twice recovers the original function (`E6543`). -/
@[simp]
lemma twistOp_involutive (a b : ℝ) (f : ℝ → ℝ) :
    twistOp a b (twistOp a b f) = f := by
  ext x
  simp [twistOp]

/-- `twistOp a b` is an involution on `ℝ → ℝ` (`{id, twistOp a b}` is a commutative group of order
2 under composition). -/
lemma twistOp_comp_self (a b : ℝ) :
    twistOp a b ∘ twistOp a b = id := by
  ext f x
  simp [twistOp]

/-- Reflection `x ↦ a + b - x` maps `[a, b]` into itself. -/
lemma sub_mem_Icc_of_mem_Icc {a b x : ℝ} (hx : x ∈ Icc a b) :
    a + b - x ∈ Icc a b :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-- Reflection `x ↦ a + b - x` maps `(a, b)` into itself. -/
lemma sub_mem_Ioo_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Ioo a b) :
    a + b - x ∈ Ioo a b :=
  ⟨by linarith [hx.2], by linarith [hx.1]⟩

/-! ### Monotonicity, periodicity, and symmetry under `twistOp` -/

/-- **Proposition 7 (`P7`)**: If `f` is non-decreasing on `[a, b]`, then `twistOp a b f` is
non-increasing on `[a, b]`. -/
theorem prop7_antitoneOn_twistOp {a b : ℝ} {f : ℝ → ℝ} (hf : MonotoneOn f (Icc a b)) :
    AntitoneOn (twistOp a b f) (Icc a b) := by
  intro x hx y hy hxy
  exact hf (sub_mem_Icc_of_mem_Icc hy) (sub_mem_Icc_of_mem_Icc hx) (by linarith)

/-- Standard restricted `L`-periodicity of `f` on `[a, b]`: whenever `x, x + L ∈ [a, b]`,
`f (x + L) = f x`. -/
@[expose] def IsPeriodicOnIcc (a b L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, x + L ∈ Icc a b → f (x + L) = f x

/-- Shift `L`-periodicity of `f` on `[a, b]` as stated in `main.tex:519`: for every `x ∈ [a, b]`,
there exists a non-zero integer `n` such that `x + n * L ∈ [a, b]` and `f (x + n * L) = f x`.
Satisfiable if and only if `0 < L ≤ (b - a) / 2` (or `L = 0` when `a ≤ b`). -/
@[expose] def IsShiftPeriodicOnIcc (a b L : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ x ∈ Icc a b, ∃ n : ℤ, n ≠ 0 ∧ x + (n : ℝ) * L ∈ Icc a b ∧ f (x + (n : ℝ) * L) = f x

/-- When `0 < L ≤ (b - a) / 2`, restricted `L`-periodicity on `[a, b]` implies shift
`L`-periodicity on `[a, b]`. -/
lemma isShiftPeriodicOnIcc_of_isPeriodicOnIcc {a b L : ℝ} (_hL0 : 0 < L)
    (hL : L ≤ (b - a) / 2) {f : ℝ → ℝ} (hf : IsPeriodicOnIcc a b L f) :
    IsShiftPeriodicOnIcc a b L f := by
  intro x hx
  rcases le_total x ((a + b) / 2) with hle | hge
  · refine ⟨1, one_ne_zero, ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩, ?_⟩
    simpa using hf x hx ⟨by linarith [hx.1], by linarith⟩
  · refine ⟨-1, neg_ne_zero.mpr one_ne_zero,
      ⟨by push_cast; linarith, by push_cast; linarith [hx.2]⟩, ?_⟩
    have hxL : x - L ∈ Icc a b := ⟨by linarith, by linarith [hx.2]⟩
    have hper := hf (x - L) hxL (by convert hx using 1; ring)
    have heq : x + ((-1 : ℤ) : ℝ) * L = x - L := by push_cast; ring
    rw [heq]
    convert hper.symm using 2
    ring

/-- **Proposition 55 (`P55`, restricted periodicity)**: If `f` is `L`-periodic on `[a, b]`,
then `twistOp a b f` is also `L`-periodic on `[a, b]`. -/
theorem prop55_periodicOnIcc_twistOp {a b L : ℝ} {f : ℝ → ℝ} (hf : IsPeriodicOnIcc a b L f) :
    IsPeriodicOnIcc a b L (twistOp a b f) := by
  intro x hx hxL
  have hy : a + b - (x + L) ∈ Icc a b := sub_mem_Icc_of_mem_Icc hxL
  have hyL : (a + b - (x + L)) + L ∈ Icc a b := by
    convert sub_mem_Icc_of_mem_Icc hx using 1
    ring
  have hper := hf (a + b - (x + L)) hy hyL
  simp only [twistOp_apply]
  convert hper.symm using 2
  ring

/-- **Proposition 55 (`P55`, shift periodicity)**: For `0 < L ≤ (b - a) / 2`, if `f` is shift
`L`-periodic on `[a, b]`, then `twistOp a b f` is also shift `L`-periodic on `[a, b]`. -/
theorem prop55_shiftPeriodicOnIcc_twistOp {a b L : ℝ} (_hL0 : 0 < L) (_hL : L ≤ (b - a) / 2)
    {f : ℝ → ℝ} (hf : IsShiftPeriodicOnIcc a b L f) :
    IsShiftPeriodicOnIcc a b L (twistOp a b f) := by
  intro x hx
  obtain ⟨m, hm0, hym, hfm⟩ := hf (a + b - x) (sub_mem_Icc_of_mem_Icc hx)
  refine ⟨-m, neg_ne_zero.mpr hm0, ?_, ?_⟩
  · convert sub_mem_Icc_of_mem_Icc hym using 1
    push_cast
    ring
  · simp only [twistOp_apply]
    convert hfm using 2
    push_cast
    ring

/-- **Proposition 8 (`P8`)**: If `f(x) = f(a + b - x)` for all `x ∈ [a, b]`, then
`g(θ) = f((a + b) / 2 + θ)` is even on `[-(b - a) / 2, (b - a) / 2]`. -/
theorem prop8_evenOn_of_twistOp_eq {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, f x = twistOp a b f x) :
    ∀ θ ∈ Icc (-(b - a) / 2) ((b - a) / 2),
      f ((a + b) / 2 + (-θ)) = f ((a + b) / 2 + θ) := by
  intro θ hθ
  have hx : (a + b) / 2 + (-θ) ∈ Icc a b :=
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hsym := hf ((a + b) / 2 + (-θ)) hx
  simp only [twistOp_apply] at hsym
  convert hsym using 2
  ring

/-- **Unnumbered Proposition after Proposition 8 (`main.tex:541`, repaired)**: If
`f(x) + f(a + b - x) = 0` for all `x ∈ [a, b]`, then `g(θ) = f((a + b) / 2 + θ)` is *odd*
on `[-(b - a) / 2, (b - a) / 2]`. -/
theorem prop8b_oddOn_of_twistOp_add_eq_zero {a b : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x ∈ Icc a b, f x + twistOp a b f x = 0) :
    ∀ θ ∈ Icc (-(b - a) / 2) ((b - a) / 2),
      f ((a + b) / 2 + (-θ)) = -f ((a + b) / 2 + θ) := by
  intro θ hθ
  have hx : (a + b) / 2 + (-θ) ∈ Icc a b :=
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hsym := hf ((a + b) / 2 + (-θ)) hx
  simp only [twistOp_apply] at hsym
  have heq : a + b - ((a + b) / 2 + -θ) = (a + b) / 2 + θ := by ring
  rw [heq] at hsym
  linarith

/-! ### Characterization of convexity via the twisting operator -/

private noncomputable def reflectionAffineMap (a b : ℝ) : ℝ →ᵃ[ℝ] ℝ where
  toFun x := a + b - x
  linear := -LinearMap.id
  map_vadd' p v := by
    change a + b - (v + p) = -v + (a + b - p)
    ring

private lemma convexOn_twistOp_of_convexOn {a b : ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ (Icc a b) f) :
    ConvexOn ℝ (Icc a b) (twistOp a b f) := by
  have hcomp : ConvexOn ℝ ((reflectionAffineMap a b) ⁻¹' Icc a b)
      (f ∘ reflectionAffineMap a b) :=
    hf.comp_affineMap (reflectionAffineMap a b)
  exact hcomp.subset (fun x hx ↦ sub_mem_Icc_of_mem_Icc hx) (convex_Icc a b)

private lemma slope_mono_of_convexOn {a b : ℝ} {g : ℝ → ℝ} (hg : ConvexOn ℝ (Icc a b) g) :
    ∀ x ∈ Icc a b, ∀ u ∈ Icc a b, ∀ y ∈ Icc a b, x < u → u < y →
      (g u - g x) / (u - x) ≤ (g y - g u) / (y - u) := by
  intro x hx u _ y hy hxu huy
  exact hg.slope_mono_adjacent hx hy hxu huy

private lemma exists_interior_slope_of_slope_mono {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hslope : ∀ x ∈ Icc a b, ∀ u ∈ Icc a b, ∀ y ∈ Icc a b, x < u → u < y →
      (g u - g x) / (u - x) ≤ (g y - g u) / (y - u)) :
    ∃ φ : ℝ → ℝ, ∀ u ∈ Ioo a b, ∀ x ∈ Icc a b, g u + (x - u) * φ u ≤ g x := by
  let S : ℝ → Set ℝ := fun u ↦ (fun x ↦ (g u - g x) / (u - x)) '' Ico a u
  refine ⟨fun u ↦ sSup (S u), fun u hu x hx ↦ ?_⟩
  have hSne : (S u).Nonempty := ⟨(g u - g a) / (u - a), a, ⟨le_rfl, hu.1⟩, rfl⟩
  have hSbdd : BddAbove (S u) := by
    refine ⟨(g b - g u) / (b - u), ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact hslope z ⟨hz.1, hz.2.le.trans hu.2.le⟩ u ⟨hu.1.le, hu.2.le⟩ b
      ⟨hab.le, le_rfl⟩ hz.2 hu.2
  rcases lt_trichotomy x u with hxu | rfl | hux
  · have hle : (g u - g x) / (u - x) ≤ sSup (S u) :=
      le_csSup hSbdd ⟨x, ⟨hx.1, hxu⟩, rfl⟩
    have hpos : 0 < u - x := sub_pos.mpr hxu
    rw [div_le_iff₀ hpos] at hle
    linarith
  · simp
  · have hge : sSup (S u) ≤ (g x - g u) / (x - u) := by
      refine csSup_le hSne ?_
      rintro _ ⟨z, hz, rfl⟩
      exact hslope z ⟨hz.1, hz.2.le.trans hu.2.le⟩ u ⟨hu.1.le, hu.2.le⟩ x hx hz.2 hux
    have hpos : 0 < x - u := sub_pos.mpr hux
    rw [le_div_iff₀ hpos] at hge
    linarith

private lemma jensen_of_interior_slope {a b : ℝ} {g : ℝ → ℝ}
    (hφ : ∃ φ : ℝ → ℝ, ∀ u ∈ Ioo a b, ∀ x ∈ Icc a b, g u + (x - u) * φ u ≤ g x) :
    ∀ (n : ℕ) (x : Fin n → ℝ) (t : Fin n → ℝ),
      (∀ i, x i ∈ Icc a b) → (∀ i, 0 ≤ t i) → (∑ i, t i = 1) →
      g (∑ i, t i * x i) ≤ ∑ i, t i * g (x i) := by
  obtain ⟨φ, hφ⟩ := hφ
  intro n x t hx ht hsum
  set u := ∑ i, t i * x i
  have hua : a ≤ u := by
    calc a = ∑ i, t i * a := by rw [← Finset.sum_mul, hsum, one_mul]
      _ ≤ ∑ i, t i * x i := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hx i).1 (ht i)
  have hub : u ≤ b := by
    calc ∑ i, t i * x i ≤ ∑ i, t i * b := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hx i).2 (ht i)
      _ = b := by rw [← Finset.sum_mul, hsum, one_mul]
  rcases eq_or_lt_of_le hua with hau | hau_lt
  · have hzero : ∑ i, t i * (x i - a) = 0 := by
      calc ∑ i, t i * (x i - a) = (∑ i, t i * x i) - (∑ i, t i) * a := by
            simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
        _ = u - 1 * a := by rw [hsum]
        _ = 0 := by linarith
    have hterm : ∀ i ∈ Finset.univ, t i * (x i - a) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
        mul_nonneg (ht i) (sub_nonneg.mpr (hx i).1)).mp hzero
    calc g u = (∑ i, t i) * g u := by rw [hsum, one_mul]
      _ = ∑ i, t i * g u := Finset.sum_mul _ _ _
      _ ≤ ∑ i, t i * g (x i) := by
          refine Finset.sum_le_sum fun i hi ↦ ?_
          rcases mul_eq_zero.mp (hterm i hi) with hti | hxi
          · simp [hti]
          · have : x i = u := by linarith
            rw [this]
  · rcases eq_or_lt_of_le hub with rfl | hub_lt
    · have hzero : ∑ i, t i * (u - x i) = 0 := by
        calc ∑ i, t i * (u - x i) = (∑ i, t i) * u - ∑ i, t i * x i := by
              simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = 1 * u - u := by rw [hsum]
          _ = 0 := by ring
      have hterm : ∀ i ∈ Finset.univ, t i * (u - x i) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦
          mul_nonneg (ht i) (sub_nonneg.mpr (hx i).2)).mp hzero
      calc g u = (∑ i, t i) * g u := by rw [hsum, one_mul]
        _ = ∑ i, t i * g u := Finset.sum_mul _ _ _
        _ ≤ ∑ i, t i * g (x i) := by
            refine Finset.sum_le_sum fun i hi ↦ ?_
            rcases mul_eq_zero.mp (hterm i hi) with hti | hxi
            · simp [hti]
            · have : x i = u := by linarith
              rw [this]
    · have huIoo : u ∈ Ioo a b := ⟨hau_lt, hub_lt⟩
      have hlin : ∑ i, t i * (x i - u) = 0 := by
        calc ∑ i, t i * (x i - u) = (∑ i, t i * x i) - (∑ i, t i) * u := by
              simp [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
          _ = u - 1 * u := by rw [hsum]
          _ = 0 := by ring
      calc g u = (∑ i, t i) * g u := by rw [hsum, one_mul]
        _ = ∑ i, t i * (g u + (x i - u) * φ u) := by
            simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
            have : ∑ i, t i * ((x i - u) * φ u) = (∑ i, t i * (x i - u)) * φ u := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ ↦ by ring
            rw [this, hlin, zero_mul, add_zero]
        _ ≤ ∑ i, t i * g (x i) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hφ u huIoo (x i) (hx i)) (ht i)

private lemma convexOn_of_jensen {a b : ℝ} {g : ℝ → ℝ}
    (hjensen : ∀ (n : ℕ) (x : Fin n → ℝ) (t : Fin n → ℝ),
      (∀ i, x i ∈ Icc a b) → (∀ i, 0 ≤ t i) → (∑ i, t i = 1) →
      g (∑ i, t i * x i) ≤ ∑ i, t i * g (x i)) :
    ConvexOn ℝ (Icc a b) g := by
  refine ⟨convex_Icc a b, fun x hx y hy t₁ t₂ ht₁ ht₂ hsum ↦ ?_⟩
  have hx' : ∀ i : Fin 2, ![x, y] i ∈ Icc a b :=
    Fin.cases hx fun i ↦ by fin_cases i; exact hy
  have ht' : ∀ i : Fin 2, 0 ≤ ![t₁, t₂] i :=
    Fin.cases ht₁ fun i ↦ by fin_cases i; exact ht₂
  have h := hjensen 2 ![x, y] ![t₁, t₂] hx' ht'
    (by simp [Fin.sum_univ_two, hsum])
  simpa [Fin.sum_univ_two, smul_eq_mul] using h

/-- **Theorem 11 (`T11`, repaired)**: For `a < b` and `f : ℝ → ℝ`, convexity of `f` on `[a, b]`,
slope monotonicity of `twistOp a b f` on `[a, b]`, existence of an interior slope function for
`twistOp a b f` on `(a, b)`, Jensen's inequality for `twistOp a b f` on `[a, b]`, and convexity
of `twistOp a b f` on `[a, b]` are pairwise equivalent. -/
theorem thm11_convexOn_twistOp_tfae {a b : ℝ} (hab : a < b) (f : ℝ → ℝ) :
    [ ConvexOn ℝ (Icc a b) f,
      ∀ x ∈ Icc a b, ∀ u ∈ Icc a b, ∀ y ∈ Icc a b, x < u → u < y →
        (twistOp a b f u - twistOp a b f x) / (u - x) ≤
          (twistOp a b f y - twistOp a b f u) / (y - u),
      ∃ φ : ℝ → ℝ, ∀ u ∈ Ioo a b, ∀ x ∈ Icc a b,
        twistOp a b f u + (x - u) * φ u ≤ twistOp a b f x,
      ∀ (n : ℕ) (x : Fin n → ℝ) (t : Fin n → ℝ),
        (∀ i, x i ∈ Icc a b) → (∀ i, 0 ≤ t i) → (∑ i, t i = 1) →
        twistOp a b f (∑ i, t i * x i) ≤ ∑ i, t i * twistOp a b f (x i),
      ConvexOn ℝ (Icc a b) (twistOp a b f)
    ].TFAE := by
  tfae_have 1 → 5 := convexOn_twistOp_of_convexOn
  tfae_have 5 → 2 := slope_mono_of_convexOn
  tfae_have 2 → 3 := exists_interior_slope_of_slope_mono hab
  tfae_have 3 → 4 := jensen_of_interior_slope
  tfae_have 4 → 5 := convexOn_of_jensen
  tfae_have 5 → 1 := fun h ↦ by
    rw [← twistOp_involutive a b f]
    exact convexOn_twistOp_of_convexOn h
  tfae_finish

/-- If `twistOp a b f` admits a global slope function on `[a, b]`, then `f` is convex on
`[a, b]`. -/
theorem thm11_global_slope_imp_convexOn {a b : ℝ} (hab : a < b) {f : ℝ → ℝ}
    (hφ : ∃ φ : ℝ → ℝ, ∀ u ∈ Icc a b, ∀ x ∈ Icc a b,
      twistOp a b f u + (x - u) * φ u ≤ twistOp a b f x) :
    ConvexOn ℝ (Icc a b) f := by
  obtain ⟨φ, hφ⟩ := hφ
  have h3 : ∃ φ : ℝ → ℝ, ∀ u ∈ Ioo a b, ∀ x ∈ Icc a b,
      twistOp a b f u + (x - u) * φ u ≤ twistOp a b f x :=
    ⟨φ, fun u hu x hx ↦ hφ u (Ioo_subset_Icc_self hu) x hx⟩
  exact ((thm11_convexOn_twistOp_tfae hab f).out 3 1).mp h3

/-- **Proposition 14 (`P14`)**: Any slope function `φ` satisfying
`(twistOp a b f) u + (x - u) * φ u ≤ (twistOp a b f) x` for all `x, u ∈ s` is non-decreasing
on `s`. -/
theorem prop14_monotoneOn_slope {a b : ℝ} {f φ : ℝ → ℝ} {s : Set ℝ}
    (hslope : ∀ u ∈ s, ∀ x ∈ s, twistOp a b f u + (x - u) * φ u ≤ twistOp a b f x) :
    MonotoneOn φ s := by
  intro x hx u hu hxu
  rcases eq_or_lt_of_le hxu with rfl | hlt
  · exact le_rfl
  · have h1 := hslope u hu x hx
    have h2 := hslope x hx u hu
    have hpos : 0 < u - x := sub_pos.mpr hlt
    have hprod : 0 ≤ (u - x) * (φ u - φ x) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hprod hpos)

end Papers.arxiv_2404_15362
