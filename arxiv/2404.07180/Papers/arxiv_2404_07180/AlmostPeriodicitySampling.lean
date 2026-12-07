module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luka Milićević, "Good bounds for sets
   lacking skew corners", arXiv:2404.07180, https://arxiv.org/abs/2404.07180v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07180.BohrRegularity

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.MeanInequalities

/-!
# Croot–Sisask Moment Bounds and Smooth Almost-Periodicity Sampling on Bohr Sets

This module develops the discrete Fourier preliminaries and Croot–Sisask sampling infrastructure
for Luka Milićević's paper *Good bounds for sets lacking skew corners* (`arXiv:2404.07180v2`) in
Lean with standard axioms:

1. **Character equivalence and elementary analytical bounds**: identification `freqCharEquiv`
   between `ZMod N` and `AddChar (ZMod N) ℂ`, orthogonality and Parseval identities for
   `BohrSet.freqCharEmb`, chordal subadditivity `norm_freqCharEmb_sum_sub_one_le`, and the
   quadratic exponential lower bound `exp_sub_two_sq_le_one_add`.
2. **Croot–Sisask centered `L^{2p}` moment bound (`croot_sisask_total_moment`)**: uniform-sample
   `2p`-th moment bound for `convDensity A L` scaling linearly in `#L`.
3. **Croot–Sisask sampling and `2m`-fold difference smoothing (`iteratedSub`,
   `card_add_le_two_mul_of_regular`, `exists_smooth_almost_periods`)**: pigeonhole extraction of a
   dense subset `T₀ ⊆ (B₂.dilate lam).carrier` whose `2m`-fold iterated difference set
   `iteratedSub T₀ (2 * m)` consists of `L^{2p}` almost-periods of `convDensity A L`.

## Main declarations

* `Papers.arxiv_2404_07180.freqCharHom`, `Papers.arxiv_2404_07180.freqCharEquiv`,
  `Papers.arxiv_2404_07180.freqCharEmb_bijective`,
  `Papers.arxiv_2404_07180.sum_freqCharEmb`,
  `Papers.arxiv_2404_07180.sum_freqCharEmb_apply`,
  `Papers.arxiv_2404_07180.sum_norm_freqCharEmb_charSum_sq`
* `Papers.arxiv_2404_07180.freqCharEmb_zero_apply`,
  `Papers.arxiv_2404_07180.freqCharEmb_add_apply`,
  `Papers.arxiv_2404_07180.freqCharEmb_neg_apply`,
  `Papers.arxiv_2404_07180.freqCharEmb_sub_apply`,
  `Papers.arxiv_2404_07180.norm_freqCharEmb_add_sub_one_le`,
  `Papers.arxiv_2404_07180.norm_freqCharEmb_neg_sub_one`,
  `Papers.arxiv_2404_07180.norm_freqCharEmb_sum_sub_one_le`,
  `Papers.arxiv_2404_07180.norm_freqCharEmb_apply_sum_sub_one_le`,
  `Papers.arxiv_2404_07180.exp_sub_two_sq_le_one_add`
* `Papers.arxiv_2404_07180.convDensity`, `Papers.arxiv_2404_07180.convDensity_def`,
  `Papers.arxiv_2404_07180.convDensity_neg`, `Papers.arxiv_2404_07180.empDensity`,
  `Papers.arxiv_2404_07180.empDensity_def`,
  `Papers.arxiv_2404_07180.convDensity_mem_Icc`, `Papers.arxiv_2404_07180.sum_convDensity`,
  `Papers.arxiv_2404_07180.croot_sisask_total_moment`
* `Papers.arxiv_2404_07180.iteratedSub`, `Papers.arxiv_2404_07180.sum_sub_mem_iteratedSub`,
  `Papers.arxiv_2404_07180.iteratedSub_mem_bohr_dilate`,
  `Papers.arxiv_2404_07180.card_add_le_two_mul_of_regular`,
  `Papers.arxiv_2404_07180.exists_smooth_almost_periods`

## Source correspondence

* Section 2.2 (`main.tex` lines 371–388): Croot–Sisask sampling and smoothing ingredients used in
  Theorem 7 (`exists_smooth_almost_periods`, `croot_sisask_total_moment`).

## Formalization Notes

None in this file (see `README.md#formalization-notes` for Corollary 2, Lemma 3, Corollary 6,
Theorem 7, and Lemma 10).
-/

@[expose] public section

open Finset
open scoped BigOperators Pointwise

namespace Papers.arxiv_2404_07180

/-! ### 1. Character Equivalence and Elementary Analytical Bounds -/

section Preliminaries

/-- Additive homomorphism sending `r : ZMod N` to the character `BohrSet.freqCharEmb r`. -/
noncomputable def freqCharHom {N : ℕ} [NeZero N] : ZMod N →+ AddChar (ZMod N) ℂ where
  toFun := BohrSet.freqCharEmb
  map_zero' := by
    ext x
    simp [BohrSet.freqCharEmb_apply]
  map_add' r₁ r₂ := by
    ext x
    simp [BohrSet.freqCharEmb_apply, add_mul, AddChar.map_add_eq_mul]

/-- Evaluates `freqCharHom` at a frequency `r : ZMod N`. -/
@[simp]
theorem freqCharHom_apply {N : ℕ} [NeZero N] (r : ZMod N) :
    freqCharHom r = BohrSet.freqCharEmb r := rfl

/-- The frequency character embedding `BohrSet.freqCharEmb : ZMod N → AddChar (ZMod N) ℂ` is
bijective. -/
theorem freqCharEmb_bijective {N : ℕ} [NeZero N] :
    Function.Bijective (BohrSet.freqCharEmb (N := N)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨BohrSet.freqCharEmb.injective, AddChar.card_eq.symm⟩

/-- Additive isomorphism between `ZMod N` and its Pontryagin dual `AddChar (ZMod N) ℂ`. -/
noncomputable def freqCharEquiv {N : ℕ} [NeZero N] : ZMod N ≃+ AddChar (ZMod N) ℂ :=
  AddEquiv.ofBijective freqCharHom freqCharEmb_bijective

/-- Evaluates `freqCharEquiv` at a frequency `r : ZMod N`. -/
@[simp]
theorem freqCharEquiv_apply {N : ℕ} [NeZero N] (r : ZMod N) :
    freqCharEquiv r = BohrSet.freqCharEmb r := rfl

/-- Reindexes a sum over `AddChar (ZMod N) ℂ` as a sum over `r : ZMod N` via
`BohrSet.freqCharEmb`. -/
theorem sum_freqCharEmb {N : ℕ} [NeZero N] {M : Type*} [AddCommMonoid M]
    (f : AddChar (ZMod N) ℂ → M) :
    ∑ r : ZMod N, f (BohrSet.freqCharEmb r) = ∑ ψ : AddChar (ZMod N) ℂ, f ψ :=
  Fintype.sum_equiv freqCharEquiv.toEquiv (fun r ↦ f (BohrSet.freqCharEmb r)) f fun _ ↦ rfl

/-- Dual character orthogonality on `ZMod N` indexed via `BohrSet.freqCharEmb`. -/
theorem sum_freqCharEmb_apply {N : ℕ} [NeZero N] (x : ZMod N) :
    ∑ r : ZMod N, BohrSet.freqCharEmb r x = if x = 0 then (N : ℂ) else 0 := by
  classical
  rw [sum_freqCharEmb (fun ψ ↦ ψ x), AddChar.sum_apply_eq_ite, ZMod.card]

/-- Parseval's identity for subset character sums indexed via `BohrSet.freqCharEmb`. -/
theorem sum_norm_freqCharEmb_charSum_sq {N : ℕ} [NeZero N] (S : Finset (ZMod N)) :
    ∑ r : ZMod N, ‖(BohrSet.freqCharEmb r).charSum S‖ ^ 2 = (N : ℝ) * #S := by
  rw [sum_freqCharEmb (fun ψ ↦ ‖ψ.charSum S‖ ^ 2), AddChar.sum_norm_charSum_sq, ZMod.card]

/-- The zero frequency character evaluates to `1` everywhere. -/
theorem freqCharEmb_zero_apply {N : ℕ} [NeZero N] (x : ZMod N) :
    BohrSet.freqCharEmb (0 : ZMod N) x = 1 := by
  simp [BohrSet.freqCharEmb_apply]

/-- Multiplicativity of `BohrSet.freqCharEmb` in the frequency argument. -/
theorem freqCharEmb_add_apply {N : ℕ} [NeZero N] (r₁ r₂ x : ZMod N) :
    BohrSet.freqCharEmb (r₁ + r₂) x =
      BohrSet.freqCharEmb r₁ x * BohrSet.freqCharEmb r₂ x := by
  simp [BohrSet.freqCharEmb_apply, add_mul, AddChar.map_add_eq_mul]

/-- Negating a frequency conjugates the character value `BohrSet.freqCharEmb r x`. -/
theorem freqCharEmb_neg_apply {N : ℕ} [NeZero N] (r x : ZMod N) :
    BohrSet.freqCharEmb (-r) x = star (BohrSet.freqCharEmb r x) := by
  rw [BohrSet.freqCharEmb_apply, BohrSet.freqCharEmb_apply, neg_mul]
  exact ZMod.stdAddChar.map_neg_eq_conj (r * x)

/-- Subtracting frequencies corresponds to multiplying by the conjugate character value. -/
theorem freqCharEmb_sub_apply {N : ℕ} [NeZero N] (r s x : ZMod N) :
    BohrSet.freqCharEmb (r - s) x =
      BohrSet.freqCharEmb r x * star (BohrSet.freqCharEmb s x) := by
  rw [sub_eq_add_neg, freqCharEmb_add_apply, freqCharEmb_neg_apply]

/-- Chordal subadditivity of `BohrSet.freqCharEmb` under addition of frequencies. -/
theorem norm_freqCharEmb_add_sub_one_le {N : ℕ} [NeZero N] (r₁ r₂ x : ZMod N) :
    ‖BohrSet.freqCharEmb (r₁ + r₂) x - 1‖ ≤
      ‖BohrSet.freqCharEmb r₁ x - 1‖ + ‖BohrSet.freqCharEmb r₂ x - 1‖ := by
  calc
    ‖BohrSet.freqCharEmb (r₁ + r₂) x - 1‖ =
        ‖BohrSet.freqCharEmb r₁ x * (BohrSet.freqCharEmb r₂ x - 1) +
          (BohrSet.freqCharEmb r₁ x - 1)‖ := by
      rw [freqCharEmb_add_apply]; ring_nf
    _ ≤ ‖BohrSet.freqCharEmb r₁ x * (BohrSet.freqCharEmb r₂ x - 1)‖ +
          ‖BohrSet.freqCharEmb r₁ x - 1‖ := norm_add_le _ _
    _ = ‖BohrSet.freqCharEmb r₂ x - 1‖ + ‖BohrSet.freqCharEmb r₁ x - 1‖ := by
      rw [norm_mul, (BohrSet.freqCharEmb r₁).norm_apply, one_mul]
    _ = ‖BohrSet.freqCharEmb r₁ x - 1‖ + ‖BohrSet.freqCharEmb r₂ x - 1‖ := add_comm _ _

/-- Chordal distance to `1` is invariant under frequency negation. -/
theorem norm_freqCharEmb_neg_sub_one {N : ℕ} [NeZero N] (r x : ZMod N) :
    ‖BohrSet.freqCharEmb (-r) x - 1‖ = ‖BohrSet.freqCharEmb r x - 1‖ := by
  rw [freqCharEmb_neg_apply, ← star_one, ← star_sub, norm_star]
  simp

/-- Finite triangle inequality for the chordal distance of a sum of frequencies. -/
theorem norm_freqCharEmb_sum_sub_one_le {N : ℕ} [NeZero N] {ι : Type*} (S : Finset ι)
    (f : ι → ZMod N) (x : ZMod N) :
    ‖BohrSet.freqCharEmb (∑ i ∈ S, f i) x - 1‖ ≤
      ∑ i ∈ S, ‖BohrSet.freqCharEmb (f i) x - 1‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [BohrSet.freqCharEmb_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (norm_freqCharEmb_add_sub_one_le _ _ x).trans (add_le_add le_rfl ih)

/-- Finite triangle inequality for the chordal distance of a character evaluated at a finite
sum of group elements. -/
theorem norm_freqCharEmb_apply_sum_sub_one_le {N : ℕ} [NeZero N] {ι : Type*} (S : Finset ι)
    (r : ZMod N) (g : ι → ZMod N) :
    ‖BohrSet.freqCharEmb r (∑ i ∈ S, g i) - 1‖ ≤
      ∑ i ∈ S, ‖BohrSet.freqCharEmb r (g i) - 1‖ := by
  have hswap : ∀ u : ZMod N, BohrSet.freqCharEmb r u = BohrSet.freqCharEmb u r := fun u ↦ by
    simp [BohrSet.freqCharEmb_apply, mul_comm]
  rw [hswap]
  simpa only [hswap] using norm_freqCharEmb_sum_sub_one_le S g r

private lemma choose_mul_factorial_le_pow :
    ∀ (r k : ℕ), k.choose r * r.factorial ≤ k ^ r
  | 0, _ => by simp
  | r + 1, 0 => by simp
  | r + 1, k + 1 => by
    have h1 : (k + 1).choose (r + 1) * (r + 1).factorial =
        (k + 1) * (k.choose r * r.factorial) := by
      rw [Nat.factorial_succ, ← mul_assoc, ← Nat.add_one_mul_choose_eq, mul_assoc]
    rw [h1, pow_succ']
    refine Nat.mul_le_mul_left (k + 1) ?_
    exact (choose_mul_factorial_le_pow r k).trans (Nat.pow_le_pow_left (Nat.le_succ k) r)

private lemma pow_self_le_three_pow_mul_factorial (r : ℕ) :
    (r : ℝ) ^ r ≤ (3 : ℝ) ^ r * (r.factorial : ℝ) := by
  have hfac_pos : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hterm : (r : ℝ) ^ r / (r.factorial : ℝ) ≤ Real.exp (r : ℝ) := by
    have hsum := Real.sum_le_exp_of_nonneg (Nat.cast_nonneg r) (r + 1)
    refine (Finset.single_le_sum (f := fun i ↦ (r : ℝ) ^ i / (i.factorial : ℝ))
      (fun i _ ↦ div_nonneg (pow_nonneg (Nat.cast_nonneg r) i) (Nat.cast_nonneg _))
      (Finset.mem_range.mpr (Nat.lt_succ_self r))).trans hsum
  have hexp : Real.exp (r : ℝ) ≤ (3 : ℝ) ^ r := by
    rw [show Real.exp (r : ℝ) = (Real.exp 1) ^ r by rw [← Real.exp_nat_mul, mul_one]]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_three.le r
  exact (div_le_iff₀ hfac_pos).mp (hterm.trans hexp)

private lemma choose_mul_pow_two_mul_le {k p r : ℕ} (hrp : r ≤ p) (hpk : p ≤ k) :
    (k.choose r : ℝ) * (r : ℝ) ^ (2 * p) ≤ (3 * (k : ℝ) * (p : ℝ)) ^ p := by
  have hfac_pos : (0 : ℝ) < r.factorial := Nat.cast_pos.mpr (Nat.factorial_pos r)
  have hch : (k.choose r : ℝ) * (r.factorial : ℝ) ≤ (k : ℝ) ^ r := by
    exact_mod_cast choose_mul_factorial_le_pow r k
  have hr_pow : (k.choose r : ℝ) * (r : ℝ) ^ r ≤ (3 * (k : ℝ)) ^ r := by
    have hmul : (k.choose r : ℝ) * (r : ℝ) ^ r * (r.factorial : ℝ) ≤
        (3 * (k : ℝ)) ^ r * (r.factorial : ℝ) := by
      calc
        (k.choose r : ℝ) * (r : ℝ) ^ r * (r.factorial : ℝ) ≤
            (k.choose r : ℝ) * ((3 : ℝ) ^ r * (r.factorial : ℝ)) * (r.factorial : ℝ) := by
          gcongr
          exact pow_self_le_three_pow_mul_factorial r
        _ = ((k.choose r : ℝ) * (r.factorial : ℝ)) * (3 : ℝ) ^ r * (r.factorial : ℝ) := by ring
        _ ≤ (k : ℝ) ^ r * (3 : ℝ) ^ r * (r.factorial : ℝ) := by gcongr
        _ = (3 * (k : ℝ)) ^ r * (r.factorial : ℝ) := by rw [mul_comm (3 : ℝ) (k : ℝ), mul_pow]
    exact le_of_mul_le_mul_right hmul hfac_pos
  have hsplit : 2 * p = r + ((p - r) + p) := by omega
  rw [hsplit, pow_add, ← mul_assoc]
  calc
    ((k.choose r : ℝ) * (r : ℝ) ^ r) * (r : ℝ) ^ (p - r + p)
      ≤ (3 * (k : ℝ)) ^ r * ((3 * (k : ℝ)) ^ (p - r) * (p : ℝ) ^ p) := by
        rw [pow_add]
        refine mul_le_mul hr_pow (mul_le_mul ?_ ?_ (by positivity) (by positivity))
          (by positivity) (by positivity)
        · refine pow_le_pow_left₀ (Nat.cast_nonneg r) ?_ (p - r)
          have hrk : (r : ℝ) ≤ k := Nat.cast_le.mpr (hrp.trans hpk)
          linarith
        · exact pow_le_pow_left₀ (Nat.cast_nonneg r) (Nat.cast_le.mpr hrp) p
    _ = (3 * (k : ℝ) * (p : ℝ)) ^ p := by
        rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hrp, ← mul_pow]

/-- Quadratic exponential lower bound `exp (y - 2 * y ^ 2) ≤ 1 + y` for `-1 / 2 ≤ y`. -/
theorem exp_sub_two_sq_le_one_add {y : ℝ} (hy : -1 / 2 ≤ y) :
    Real.exp (y - 2 * y ^ 2) ≤ 1 + y := by
  have hy_pos : 0 < 1 + y := by linarith
  have hpoly : 1 ≤ (1 + y) * (1 - y + 2 * y ^ 2) := by
    have hident : (1 + y) * (1 - y + 2 * y ^ 2) = 1 + y ^ 2 * (1 + 2 * y) := by ring
    have hnn : 0 ≤ y ^ 2 * (1 + 2 * y) := mul_nonneg (sq_nonneg y) (by linarith)
    linarith
  have hexp1 : 1 - y + 2 * y ^ 2 ≤ Real.exp (2 * y ^ 2 - y) := by
    linarith [Real.add_one_le_exp (2 * y ^ 2 - y)]
  have hprod : 1 ≤ (1 + y) * Real.exp (2 * y ^ 2 - y) :=
    hpoly.trans (mul_le_mul_of_nonneg_left hexp1 hy_pos.le)
  have hmul := mul_le_mul_of_nonneg_right hprod (Real.exp_pos (y - 2 * y ^ 2)).le
  rw [one_mul, mul_assoc, ← Real.exp_add,
    show 2 * y ^ 2 - y + (y - 2 * y ^ 2) = 0 by ring, Real.exp_zero, mul_one] at hmul
  exact hmul

end Preliminaries

/-! ### 2. Croot–Sisask Centered `L^{2p}` Moment Bound on `ZMod N` -/

section CrootSisaskMoment

/-- Normalized convolution density `(#A)⁻¹ * ∑ a ∈ A, 1_L (-a - w)` of `A` and `L` at
`w : ZMod N`. -/
noncomputable def convDensity {N : ℕ} (A L : Finset (ZMod N)) (w : ZMod N) : ℝ :=
  (#A : ℝ)⁻¹ * ∑ a ∈ A, if -a - w ∈ L then (1 : ℝ) else 0

/-- Definitional unfolding of `convDensity`. -/
theorem convDensity_def {N : ℕ} (A L : Finset (ZMod N)) (w : ZMod N) :
    convDensity A L w = (#A : ℝ)⁻¹ * ∑ a ∈ A, if -a - w ∈ L then (1 : ℝ) else 0 :=
  rfl

/-- Evaluates `convDensity (-Z) D w` as `(#Z)⁻¹ * ∑ z ∈ Z, 1_D (z - w)`. -/
theorem convDensity_neg {N : ℕ} (Z D : Finset (ZMod N)) (w : ZMod N) :
    convDensity (-Z) D w = (#Z : ℝ)⁻¹ * ∑ z ∈ Z, if z - w ∈ D then (1 : ℝ) else 0 := by
  classical
  rw [convDensity_def, Finset.card_neg, Finset.neg_def,
    Finset.sum_image (fun _ _ _ _ h ↦ neg_injective h)]
  refine congrArg ((#Z : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun z _ ↦ ?_)
  rw [neg_neg, sub_eq_add_neg]

/-- Empirical convolution density `k⁻¹ * ∑ i, 1_L (-(x i) - w)` of a `k`-tuple `x : Fin k → A`
and `L` at `w : ZMod N`. -/
noncomputable def empDensity {N k : ℕ} (A L : Finset (ZMod N))
    (x : Fin k → A) (w : ZMod N) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, if -(x i).1 - w ∈ L then (1 : ℝ) else 0

/-- Definitional unfolding of `empDensity`. -/
theorem empDensity_def {N k : ℕ} (A L : Finset (ZMod N)) (x : Fin k → A) (w : ZMod N) :
    empDensity A L x w = (k : ℝ)⁻¹ * ∑ i : Fin k, if -(x i).1 - w ∈ L then (1 : ℝ) else 0 :=
  rfl

/-- For nonempty `A`, `convDensity A L w` lies in `[0, 1]`. -/
theorem convDensity_mem_Icc {N : ℕ} {A L : Finset (ZMod N)} (hA : A.Nonempty)
    (w : ZMod N) : convDensity A L w ∈ Set.Icc (0 : ℝ) 1 := by
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  refine ⟨mul_nonneg (inv_nonneg.mpr hApos.le)
    (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num), ?_⟩
  calc
    convDensity A L w ≤ (#A : ℝ)⁻¹ * ∑ _a ∈ A, (1 : ℝ) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num)
        (inv_nonneg.mpr hApos.le)
    _ = 1 := by simp [hApos.ne']

/-- Total mass of `convDensity A L` over `ZMod N` equals `#L` when `A` is nonempty. -/
theorem sum_convDensity {N : ℕ} [NeZero N] {A L : Finset (ZMod N)} (hA : A.Nonempty) :
    ∑ w : ZMod N, convDensity A L w = (#L : ℝ) := by
  classical
  have hApos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  simp only [convDensity, ← Finset.mul_sum]
  rw [Finset.sum_comm]
  have hinner : ∀ a : ZMod N,
      (∑ w : ZMod N, if -a - w ∈ L then (1 : ℝ) else 0) = (#L : ℝ) := fun a ↦ by
    have heq := Fintype.sum_equiv (Equiv.subLeft (-a))
      (fun w ↦ if -a - w ∈ L then (1 : ℝ) else 0)
      (fun u ↦ if u ∈ L then (1 : ℝ) else 0) (fun _ ↦ rfl)
    rw [heq, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]
  simp_rw [hinner]
  simp [hApos.ne']

private lemma croot_sisask_pointwise_moment {N k p : ℕ}
    {A L : Finset (ZMod N)} (hA : A.Nonempty) (hp : 1 ≤ p) (hpk : p ≤ k) (w : ZMod N) :
    ∑ x : Fin k → A, (empDensity A L x w - convDensity A L w) ^ (2 * p) ≤
      (#A : ℝ) ^ k * (6 * (p : ℝ) / (k : ℝ)) ^ p * convDensity A L w := by
  classical
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hp hpk)
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA.card_pos
  have hμ_Icc := convDensity_mem_Icc (L := L) hA w
  let X : ZMod N → ℝ := fun a ↦ (if -a - w ∈ L then (1 : ℝ) else 0) - convDensity A L w
  have hX_abs : ∀ a : ZMod N, |X a| ≤ 1 := fun a ↦ by
    dsimp [X]
    split_ifs <;> exact abs_le.mpr ⟨by linarith [hμ_Icc.2], by linarith [hμ_Icc.1]⟩
  have hX_mean : ∑ a ∈ A, X a = 0 := by
    simp only [X, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, convDensity]
    field_simp [hA_pos.ne']
    ring
  have hX_sq : ∑ a ∈ A, (X a) ^ 2 ≤ (#A : ℝ) * convDensity A L w := by
    have hind_sq : ∀ a : ZMod N,
        (if -a - w ∈ L then (1 : ℝ) else 0) ^ 2 = if -a - w ∈ L then (1 : ℝ) else 0 := fun a ↦ by
      split_ifs <;> norm_num
    have hsum_ind : ∑ a ∈ A, (if -a - w ∈ L then (1 : ℝ) else 0) =
        (#A : ℝ) * convDensity A L w := by
      dsimp [convDensity]; field_simp [hA_pos.ne']
    have hexpand : ∑ a ∈ A, (X a) ^ 2 =
        (#A : ℝ) * convDensity A L w - (#A : ℝ) * (convDensity A L w) ^ 2 := by
      calc
        ∑ a ∈ A, (X a) ^ 2 = ∑ a ∈ A, ((if -a - w ∈ L then (1 : ℝ) else 0) -
            2 * convDensity A L w * (if -a - w ∈ L then (1 : ℝ) else 0) +
            (convDensity A L w) ^ 2) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          dsimp [X]
          linear_combination hind_sq a
        _ = (#A : ℝ) * convDensity A L w - (#A : ℝ) * (convDensity A L w) ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_ind,
            Finset.sum_const, nsmul_eq_mul]
          ring
    rw [hexpand]
    nlinarith [sq_nonneg (convDensity A L w)]
  have hX_pow_ge2 : ∀ {c : ℕ}, 2 ≤ c → |∑ a ∈ A, (X a) ^ c| ≤ (#A : ℝ) * convDensity A L w := by
    intro c hc
    calc
      |∑ a ∈ A, (X a) ^ c| ≤ ∑ a ∈ A, |(X a) ^ c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ A, (X a) ^ 2 := by
          refine Finset.sum_le_sum fun a _ ↦ ?_
          rw [abs_pow, ← sq_abs]
          exact pow_le_pow_of_le_one (abs_nonneg _) (hX_abs a) hc
      _ ≤ (#A : ℝ) * convDensity A L w := hX_sq
  have hX_pow_all : ∀ c : ℕ, |∑ a ∈ A, (X a) ^ c| ≤ (#A : ℝ) := fun c ↦ by
    calc
      |∑ a ∈ A, (X a) ^ c| ≤ ∑ a ∈ A, |(X a) ^ c| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _a ∈ A, (1 : ℝ) := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) (hX_abs a)
      _ = (#A : ℝ) := by simp
  let mult : (Fin (2 * p) → Fin k) → Fin k → ℕ :=
    fun α i ↦ #(Finset.univ.filter fun j : Fin (2 * p) ↦ α j = i)
  have hsum_X : ∑ x : Fin k → A, (∑ i : Fin k, X (x i).1) ^ (2 * p) =
      ∑ α : Fin (2 * p) → Fin k, ∏ i : Fin k, ∑ a ∈ A, (X a) ^ (mult α i) := by
    have hpow : ∀ x : Fin k → A,
        (∑ i : Fin k, X (x i).1) ^ (2 * p) =
          ∑ α : Fin (2 * p) → Fin k, ∏ j : Fin (2 * p), X (x (α j)).1 := fun x ↦ by
      simpa [Finset.prod_const] using
        (Fintype.prod_sum (fun (_ : Fin (2 * p)) (i : Fin k) ↦ X (x i).1))
    simp_rw [hpow]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    have hfib : ∀ x : Fin k → A,
        ∏ j : Fin (2 * p), X (x (α j)).1 = ∏ i : Fin k, (X (x i).1) ^ (mult α i) := fun x ↦ by
      rw [← Finset.prod_fiberwise_of_maps_to (g := α) (t := Finset.univ)
        (fun _ _ ↦ Finset.mem_univ _)]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      have heq : ∏ j ∈ Finset.univ.filter (fun j ↦ α j = i), X (x (α j)).1 =
          ∏ _j ∈ Finset.univ.filter (fun j ↦ α j = i), X (x i).1 :=
        Finset.prod_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]
      rw [heq, Finset.prod_const]
    simp_rw [hfib]
    have hprod_sum : ∑ x : Fin k → A, ∏ i : Fin k, X (x i).1 ^ mult α i =
        ∏ i : Fin k, ∑ x : A, X x.1 ^ mult α i :=
      (Fintype.prod_sum fun (i : Fin k) (x : A) ↦ X x.1 ^ mult α i).symm
    rw [hprod_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact Finset.sum_coe_sort A fun a ↦ (X a) ^ (mult α i)
  let Good : Finset (Fin (2 * p) → Fin k) := Finset.univ.filter fun α ↦ ∀ i, mult α i ≠ 1
  have hterm_zero : ∀ α ∉ Good, (∏ i : Fin k, ∑ a ∈ A, (X a) ^ (mult α i)) = 0 := by
    intro α hα
    simp only [Good, Finset.mem_filter, Finset.mem_univ, true_and, not_forall, not_not] at hα
    obtain ⟨i, hi⟩ := hα
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    simp only [hi, pow_one, hX_mean]
  have hterm_good : ∀ α ∈ Good,
      (∏ i : Fin k, ∑ a ∈ A, (X a) ^ (mult α i)) ≤ (#A : ℝ) ^ k * convDensity A L w := by
    intro α hα
    have hα' : ∀ i : Fin k, mult α i ≠ 1 := (Finset.mem_filter.mp hα).2
    let i₀ : Fin k := α ⟨0, by omega⟩
    have hi₀_ge2 : 2 ≤ mult α i₀ := by
      have hpos : 0 < mult α i₀ := Finset.card_pos.mpr
        ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
      have hne1 := hα' i₀
      omega
    calc
      (∏ i : Fin k, ∑ a ∈ A, (X a) ^ (mult α i))
        ≤ |∏ i : Fin k, ∑ a ∈ A, (X a) ^ (mult α i)| := le_abs_self _
      _ = ∏ i : Fin k, |∑ a ∈ A, (X a) ^ (mult α i)| := Finset.abs_prod _ _
      _ = |∑ a ∈ A, (X a) ^ (mult α i₀)| *
            ∏ i ∈ Finset.univ.erase i₀, |∑ a ∈ A, (X a) ^ (mult α i)| :=
          (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)).symm
      _ ≤ ((#A : ℝ) * convDensity A L w) * ∏ _i ∈ Finset.univ.erase i₀, (#A : ℝ) :=
          mul_le_mul (hX_pow_ge2 hi₀_ge2)
            (Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _)
              fun i _ ↦ hX_pow_all (mult α i))
            (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
            (mul_nonneg hA_pos.le hμ_Icc.1)
      _ = (#A : ℝ) ^ k * convDensity A L w := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
            Finset.card_univ, Fintype.card_fin]
          have hk1 : 1 + (k - 1) = k := Nat.add_sub_of_le (le_trans hp hpk)
          calc
            (#A : ℝ) * convDensity A L w * (#A : ℝ) ^ (k - 1) =
                ((#A : ℝ) ^ 1 * (#A : ℝ) ^ (k - 1)) * convDensity A L w := by ring
            _ = (#A : ℝ) ^ k * convDensity A L w := by rw [← pow_add, hk1]
  have hGood_card : (#Good : ℝ) ≤ (6 * (k : ℝ) * (p : ℝ)) ^ p := by
    have hsub : Good ⊆ (Finset.Icc 1 p).biUnion fun r ↦
        ((Finset.univ : Finset (Fin k)).powersetCard r).biUnion fun J ↦
          Fintype.piFinset fun _ : Fin (2 * p) ↦ J := by
      intro α hα
      have hα' : ∀ i : Fin k, mult α i ≠ 1 := (Finset.mem_filter.mp hα).2
      let J := Finset.univ.image α
      have hJ_ne : J.Nonempty := ⟨α ⟨0, by omega⟩, Finset.mem_image_of_mem α (Finset.mem_univ _)⟩
      have hJ_le : #J ≤ p := by
        have hsum_mult : ∑ i ∈ J, mult α i = 2 * p := by
          have htot : ∑ i : Fin k, mult α i = 2 * p := by
            simpa [mult] using
              (Finset.card_eq_sum_card_fiberwise (f := α) (s := Finset.univ) (t := Finset.univ)
                (fun _ _ ↦ Finset.mem_univ _)).symm
          rw [← htot]
          refine Finset.sum_subset (Finset.subset_univ J) fun i _ hiJ ↦ ?_
          rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
          intro j _ hji
          exact hiJ (hji ▸ Finset.mem_image_of_mem α (Finset.mem_univ j))
        have hge2 : 2 * #J ≤ ∑ i ∈ J, mult α i := by
          calc
            2 * #J = ∑ _i ∈ J, 2 := by simp [mul_comm]
            _ ≤ ∑ i ∈ J, mult α i := Finset.sum_le_sum fun i hi ↦ by
                obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
                have hpos : 0 < mult α (α j) := Finset.card_pos.mpr
                  ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
                have hne1 := hα' (α j)
                omega
        omega
      rw [Finset.mem_biUnion]
      refine ⟨#J, Finset.mem_Icc.mpr ⟨hJ_ne.card_pos, hJ_le⟩, ?_⟩
      rw [Finset.mem_biUnion]
      exact ⟨J, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ J, rfl⟩,
        Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_image_of_mem α (Finset.mem_univ j)⟩
    have hcard_nat : #Good ≤ ∑ r ∈ Finset.Icc 1 p, k.choose r * r ^ (2 * p) := by
      refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
      refine Finset.sum_le_sum fun r _ ↦ Finset.card_biUnion_le.trans ?_
      have hinner : ∀ J ∈ (Finset.univ : Finset (Fin k)).powersetCard r,
          #(Fintype.piFinset fun _ : Fin (2 * p) ↦ J) = r ^ (2 * p) := fun J hJ ↦ by
        simp [(Finset.mem_powersetCard.mp hJ).2]
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_powersetCard,
        Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    calc
      (#Good : ℝ) ≤ ∑ r ∈ Finset.Icc 1 p, ((k.choose r : ℝ) * (r : ℝ) ^ (2 * p)) := by
        exact_mod_cast hcard_nat
      _ ≤ ∑ _r ∈ Finset.Icc 1 p, (3 * (k : ℝ) * (p : ℝ)) ^ p :=
        Finset.sum_le_sum fun r hr ↦ choose_mul_pow_two_mul_le (Finset.mem_Icc.mp hr).2 hpk
      _ = (p : ℝ) * (3 * (k : ℝ) * (p : ℝ)) ^ p := by simp
      _ ≤ (2 : ℝ) ^ p * (3 * (k : ℝ) * (p : ℝ)) ^ p := by
        gcongr
        exact_mod_cast p.lt_two_pow_self.le
      _ = (6 * (k : ℝ) * (p : ℝ)) ^ p := by rw [← mul_pow]; ring_nf
  have hraw : ∑ x : Fin k → A, (∑ i : Fin k, X (x i).1) ^ (2 * p) ≤
      (6 * (k : ℝ) * (p : ℝ)) ^ p * ((#A : ℝ) ^ k * convDensity A L w) := by
    rw [hsum_X, ← Finset.sum_subset (Finset.subset_univ Good) fun α _ hα ↦ hterm_zero α hα]
    calc
      ∑ α ∈ Good, ∏ i : Fin k, ∑ a ∈ A, (X a) ^ (mult α i)
        ≤ ∑ _α ∈ Good, (#A : ℝ) ^ k * convDensity A L w := Finset.sum_le_sum hterm_good
      _ = (#Good : ℝ) * ((#A : ℝ) ^ k * convDensity A L w) := by simp
      _ ≤ (6 * (k : ℝ) * (p : ℝ)) ^ p * ((#A : ℝ) ^ k * convDensity A L w) :=
        mul_le_mul_of_nonneg_right hGood_card (mul_nonneg (by positivity) hμ_Icc.1)
  have hdiff : ∀ x : Fin k → A,
      empDensity A L x w - convDensity A L w = (k : ℝ)⁻¹ * ∑ i : Fin k, X (x i).1 := fun x ↦ by
    simp only [empDensity, X, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk_pos.ne']
  simp_rw [hdiff, mul_pow, ← Finset.mul_sum]
  calc
    (k : ℝ)⁻¹ ^ (2 * p) * ∑ x : Fin k → A, (∑ i : Fin k, X (x i).1) ^ (2 * p)
      ≤ (k : ℝ)⁻¹ ^ (2 * p) *
          ((6 * (k : ℝ) * (p : ℝ)) ^ p * ((#A : ℝ) ^ k * convDensity A L w)) :=
        mul_le_mul_of_nonneg_left hraw (by positivity)
    _ = (#A : ℝ) ^ k * (6 * (p : ℝ) / (k : ℝ)) ^ p * convDensity A L w := by
        rw [show 2 * p = p + p by omega, pow_add, ← mul_assoc]
        have hfactor : (k : ℝ)⁻¹ ^ p * (k : ℝ)⁻¹ ^ p * (6 * (k : ℝ) * (p : ℝ)) ^ p =
            (6 * (p : ℝ) / (k : ℝ)) ^ p := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          field_simp [hk_pos.ne']
        linear_combination hfactor * ((#A : ℝ) ^ k * convDensity A L w)

/-- **Croot–Sisask centered `L^{2p}` moment bound** on `ZMod N`: summing the `2p`-th moment
over `w : ZMod N` and `k`-tuples from nonempty `A` yields at most
`(#A) ^ k * (6 * p / k) ^ p * #L`. -/
theorem croot_sisask_total_moment {N k p : ℕ} [NeZero N]
    {A L : Finset (ZMod N)} (hA : A.Nonempty) (hp : 1 ≤ p) (hpk : p ≤ k) :
    ∑ x : Fin k → A, ∑ w : ZMod N, (empDensity A L x w - convDensity A L w) ^ (2 * p) ≤
      (#A : ℝ) ^ k * (6 * (p : ℝ) / (k : ℝ)) ^ p * (#L : ℝ) := by
  rw [Finset.sum_comm]
  calc
    ∑ w : ZMod N, ∑ x : Fin k → A, (empDensity A L x w - convDensity A L w) ^ (2 * p)
      ≤ ∑ w : ZMod N, (#A : ℝ) ^ k * (6 * (p : ℝ) / (k : ℝ)) ^ p * convDensity A L w :=
        Finset.sum_le_sum fun w _ ↦ croot_sisask_pointwise_moment hA hp hpk w
    _ = (#A : ℝ) ^ k * (6 * (p : ℝ) / (k : ℝ)) ^ p * ∑ w : ZMod N, convDensity A L w := by
        rw [← Finset.mul_sum]
    _ = (#A : ℝ) ^ k * (6 * (p : ℝ) / (k : ℝ)) ^ p * (#L : ℝ) := by
        rw [sum_convDensity hA]

end CrootSisaskMoment

/-! ### 3. Croot–Sisask Sampling in `B_λ` and `2m`-Fold Difference Smoothing -/

section CrootSisaskSampling

/-- The `n`-fold iterated difference set `iteratedSub T n`, given by `{0}` at `n = 0` and
`iteratedSub T n + (T - T)` at `n + 1`. -/
def iteratedSub {G : Type*} [AddCommGroup G] [DecidableEq G]
    (T : Finset G) : ℕ → Finset G
  | 0 => {0}
  | n + 1 => iteratedSub T n + (T - T)

/-- Base case `iteratedSub T 0 = {0}`. -/
@[simp]
theorem iteratedSub_zero {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) :
    iteratedSub T 0 = {0} :=
  rfl

/-- Recursive step `iteratedSub T (n + 1) = iteratedSub T n + (T - T)`. -/
@[simp]
theorem iteratedSub_succ {G : Type*} [AddCommGroup G] [DecidableEq G] (T : Finset G) (n : ℕ) :
    iteratedSub T (n + 1) = iteratedSub T n + (T - T) :=
  rfl

/-- Any `n`-fold sum of pairwise differences `(u i).1 - (u i).2` of elements in `T` lies in
`iteratedSub T n`. -/
theorem sum_sub_mem_iteratedSub {G : Type*} [AddCommGroup G] [DecidableEq G]
    {T : Finset G} (n : ℕ) (u : Fin n → T × T) :
    (∑ i : Fin n, ((u i).1.1 - (u i).2.1)) ∈ iteratedSub T n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ]
    have hmem := Finset.add_mem_add (ih fun i ↦ u i.succ) (Finset.sub_mem_sub (u 0).1.2 (u 0).2.2)
    rw [add_comm (∑ i : Fin n, ((u i.succ).1.1 - (u i.succ).2.1))] at hmem
    exact hmem

/-- Every element of `iteratedSub T n` lies in `(B₂.dilate (2 * n * lam)).carrier` whenever
`T ⊆ (B₂.dilate lam).carrier` and `0 ≤ lam`. -/
theorem iteratedSub_mem_bohr_dilate {N : ℕ} [NeZero N] {B₂ : BohrSet N}
    {lam : ℝ} (hlam : 0 ≤ lam) {T : Finset (ZMod N)} (hT : T ⊆ (B₂.dilate lam).carrier) :
    ∀ (n : ℕ) {b : ZMod N}, b ∈ iteratedSub T n →
      b ∈ (B₂.dilate (2 * (n : ℝ) * lam)).carrier
  | 0, b, hb => by
    have hb0 : b = 0 := Finset.mem_singleton.mp hb
    subst hb0
    exact (B₂.dilate _).zero_mem_carrier
  | n + 1, b, hb => by
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hb
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_sub.mp hb₂
    have hb₁' := iteratedSub_mem_bohr_dilate hlam hT n hb₁
    have ht₁₂ : t₁ - t₂ ∈ (B₂.dilate (2 * lam)).carrier := by
      have hsum := B₂.mem_dilate_sub hlam hlam (hT ht₁) (hT ht₂)
      rwa [show lam + lam = 2 * lam by ring] at hsum
    have hmem := B₂.mem_dilate_add (by positivity) (by positivity) hb₁' ht₁₂
    simpa [Nat.cast_add, Nat.cast_one, mul_add, add_mul, mul_assoc] using hmem

/-- Doubling bound for `A + (B₂.dilate lam).carrier`: whenever `B₂` is regular, `A ⊆ B₂.carrier`,
`0 < lam ≤ 1`, and `12 * B₂.rank * lam ≤ 1`, we have
`#(A + (B₂.dilate lam).carrier) ≤ 2 * #B₂.carrier`. -/
theorem card_add_le_two_mul_of_regular {N : ℕ} [NeZero N] {B₂ : BohrSet N}
    (hreg : B₂.IsRegular) {A : Finset (ZMod N)} (hA_sub : A ⊆ B₂.carrier)
    {lam : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hlam_12 : 12 * (B₂.rank : ℝ) * lam ≤ 1) :
    (#(A + (B₂.dilate lam).carrier) : ℝ) ≤ 2 * (#B₂.carrier : ℝ) := by
  let S : Finset (ZMod N) := (B₂.dilate lam).carrier
  have hlam1 : |lam| ≤ 1 := by rwa [abs_of_pos hlam_pos]
  have h12 : 12 * (B₂.rank : ℝ) * |lam| ≤ 1 := by rwa [abs_of_pos hlam_pos]
  have hreg_u := (hreg lam hlam1 h12).2
  rw [abs_of_pos hlam_pos] at hreg_u
  have hsub : A + S ⊆ (B₂.dilate (1 + lam)).carrier := by
    rintro z hz
    obtain ⟨a, ha, s, hs, rfl⟩ := Finset.mem_add.mp hz
    have ha1 : a ∈ (B₂.dilate 1).carrier := by simpa [BohrSet.dilate_one] using hA_sub ha
    exact B₂.mem_dilate_add zero_le_one hlam_pos.le ha1 hs
  have hcard_le : (#(A + S) : ℝ) ≤ (#(B₂.dilate (1 + lam)).carrier : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  have hmul_le : (1 + 12 * (B₂.rank : ℝ) * lam) * (#B₂.carrier : ℝ) ≤ 2 * (#B₂.carrier : ℝ) :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact hcard_le.trans (hreg_u.trans hmul_le)

private lemma sum_pow_convDensity_shift_le_of_step {N : ℕ} [NeZero N]
    {A L : Finset (ZMod N)} {g : ZMod N → ℝ} {p : ℕ} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 ≤ δ)
    (h1 : ∑ w : ZMod N, (g (w + (0 : ZMod N)) - convDensity A L w) ^ (2 * p) ≤ δ ^ (2 * p))
    {t : ZMod N}
    (ht : ∑ w : ZMod N, (g (w + t) - convDensity A L w) ^ (2 * p) ≤ δ ^ (2 * p)) :
    ∑ w : ZMod N, (convDensity A L (w + t) - convDensity A L w) ^ (2 * p) ≤
      (2 * δ) ^ (2 * p) := by
  have _ := hδ
  have hshift : ∑ w : ZMod N, (g (w + t) - convDensity A L (w + t)) ^ (2 * p) =
      ∑ w : ZMod N, (g (w + (0 : ZMod N)) - convDensity A L w) ^ (2 * p) :=
    Fintype.sum_equiv (Equiv.addRight t) _ _ fun w ↦ by simp
  have h1' : ∑ w : ZMod N, (g (w + t) - convDensity A L (w + t)) ^ (2 * p) ≤ δ ^ (2 * p) :=
    hshift ▸ h1
  have htri : ∀ w : ZMod N,
      (convDensity A L (w + t) - convDensity A L w) ^ (2 * p) ≤
        2 ^ (2 * p - 1) * ((g (w + t) - convDensity A L w) ^ (2 * p) +
          (g (w + t) - convDensity A L (w + t)) ^ (2 * p)) := fun w ↦ by
    have ha : (convDensity A L (w + t) - convDensity A L w) ^ (2 * p) =
        |(g (w + t) - convDensity A L w) - (g (w + t) - convDensity A L (w + t))| ^ (2 * p) := by
      rw [← Even.pow_abs (even_two_mul p)]
      congr 1; abel_nf
    have hle : |(g (w + t) - convDensity A L w) - (g (w + t) - convDensity A L (w + t))| ≤
        |g (w + t) - convDensity A L w| + |g (w + t) - convDensity A L (w + t)| :=
      abs_sub _ _
    have hpow := pow_le_pow_left₀ (abs_nonneg _) hle (2 * p)
    have hconv : (|g (w + t) - convDensity A L w| +
          |g (w + t) - convDensity A L (w + t)|) ^ (2 * p) ≤
        2 ^ (2 * p - 1) * (|g (w + t) - convDensity A L w| ^ (2 * p) +
          |g (w + t) - convDensity A L (w + t)| ^ (2 * p)) := by
      simpa using add_pow_le (abs_nonneg _) (abs_nonneg _) (2 * p)
    rw [Even.pow_abs (even_two_mul p), Even.pow_abs (even_two_mul p)] at hconv
    exact ha.symm ▸ (hpow.trans hconv)
  calc
    ∑ w : ZMod N, (convDensity A L (w + t) - convDensity A L w) ^ (2 * p)
      ≤ ∑ w : ZMod N, 2 ^ (2 * p - 1) * ((g (w + t) - convDensity A L w) ^ (2 * p) +
          (g (w + t) - convDensity A L (w + t)) ^ (2 * p)) :=
        Finset.sum_le_sum fun w _ ↦ htri w
    _ = 2 ^ (2 * p - 1) * ((∑ w : ZMod N, (g (w + t) - convDensity A L w) ^ (2 * p)) +
          ∑ w : ZMod N, (g (w + t) - convDensity A L (w + t)) ^ (2 * p)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ ≤ 2 ^ (2 * p - 1) * (δ ^ (2 * p) + δ ^ (2 * p)) := by
        gcongr
    _ = (2 * δ) ^ (2 * p) := by
        have hp_exp : (2 : ℝ) ^ (2 * p - 1) * (2 : ℝ) = (2 : ℝ) ^ (2 * p) := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega)]
        calc
          (2 : ℝ) ^ (2 * p - 1) * (δ ^ (2 * p) + δ ^ (2 * p))
            = (2 : ℝ) ^ (2 * p - 1) * 2 * δ ^ (2 * p) := by ring
          _ = (2 : ℝ) ^ (2 * p) * δ ^ (2 * p) := by rw [hp_exp]
          _ = (2 * δ) ^ (2 * p) := by rw [mul_pow]

private lemma sum_pow_convDensity_iteratedSub {N : ℕ} [NeZero N]
    {A L : Finset (ZMod N)} {T₀ : Finset (ZMod N)} {p : ℕ} (hp : 1 ≤ p)
    {δ : ℝ} (hδ : 0 ≤ δ)
    (hstep : ∀ t₁ ∈ T₀, ∀ t₂ ∈ T₀,
      ∑ w : ZMod N, (convDensity A L (w + (t₁ - t₂)) - convDensity A L w) ^ (2 * p) ≤
        δ ^ (2 * p)) :
    ∀ (n : ℕ) {b : ZMod N}, b ∈ iteratedSub T₀ n →
      ∑ w : ZMod N, (convDensity A L (w + b) - convDensity A L w) ^ (2 * p) ≤
        ((n : ℝ) * δ) ^ (2 * p) := by
  intro n
  induction n with
  | zero =>
    intro b hb
    have hb0 : b = 0 := Finset.mem_singleton.mp hb
    subst hb0
    have h0 : 0 ^ (2 * p) = (0 : ℝ) := zero_pow (by omega)
    simp [h0]
  | succ n ih =>
    intro b hb
    obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := Finset.mem_add.mp hb
    obtain ⟨t₁, ht₁, t₂, ht₂, rfl⟩ := Finset.mem_sub.mp hb₂
    have h1 := ih hb₁
    have h2 := hstep t₁ ht₁ t₂ ht₂
    have hshift : ∑ w : ZMod N, (convDensity A L (w + b₁ + (t₁ - t₂)) -
          convDensity A L (w + b₁)) ^ (2 * p) =
        ∑ u : ZMod N, (convDensity A L (u + (t₁ - t₂)) - convDensity A L u) ^ (2 * p) :=
      Fintype.sum_equiv (Equiv.addRight b₁) _ _ fun w ↦ by simp
    have hsq1 : ∑ w : ZMod N, (convDensity A L (w + b₁ + (t₁ - t₂)) -
          convDensity A L (w + b₁)) ^ (2 * p) ≤ δ ^ (2 * p) := hshift ▸ h2
    let u : ZMod N → ℝ := fun w ↦ convDensity A L (w + b₁ + (t₁ - t₂)) - convDensity A L (w + b₁)
    let v : ZMod N → ℝ := fun w ↦ convDensity A L (w + b₁) - convDensity A L w
    have huv_eq : ∀ w : ZMod N,
        (convDensity A L (w + (b₁ + (t₁ - t₂))) - convDensity A L w) ^ (2 * p) =
          (u w + v w) ^ (2 * p) := fun w ↦ by
      dsimp [u, v]
      rw [← add_assoc]
      ring_nf
    simp_rw [huv_eq]
    have h2p_pos : 0 < 2 * p := by omega
    have h2p_ge1 : (1 : ℝ) ≤ (2 * p : ℕ) := by exact_mod_cast h2p_pos
    have hLp := Real.Lp_add_le (s := (Finset.univ : Finset (ZMod N))) (f := u) (g := v) h2p_ge1
    rw [one_div] at hLp
    have hu_rpow : (∑ w : ZMod N, ‖u w‖ ^ ((2 * p : ℕ) : ℝ)) ^ ((2 * p : ℕ) : ℝ)⁻¹ ≤ δ := by
      have heq : ∑ w : ZMod N, ‖u w‖ ^ ((2 * p : ℕ) : ℝ) = ∑ w : ZMod N, (u w) ^ (2 * p) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Real.rpow_natCast, Real.norm_eq_abs, Even.pow_abs (even_two_mul p)]
      rw [heq]
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg (even_two_mul p) _)
        hsq1 (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast, Real.rpow_rpow_inv hδ (by positivity)]
    have hv_rpow : (∑ w : ZMod N, ‖v w‖ ^ ((2 * p : ℕ) : ℝ)) ^ ((2 * p : ℕ) : ℝ)⁻¹ ≤
        (n : ℝ) * δ := by
      have heq : ∑ w : ZMod N, ‖v w‖ ^ ((2 * p : ℕ) : ℝ) = ∑ w : ZMod N, (v w) ^ (2 * p) := by
        refine Finset.sum_congr rfl fun w _ ↦ ?_
        rw [Real.rpow_natCast, Real.norm_eq_abs, Even.pow_abs (even_two_mul p)]
      rw [heq]
      refine (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg (even_two_mul p) _)
        h1 (by positivity)).trans_eq ?_
      rw [← Real.rpow_natCast,
        Real.rpow_rpow_inv (mul_nonneg (Nat.cast_nonneg n) hδ) (by positivity)]
    have hsum_rpow :
        (∑ w : ZMod N, ‖u w + v w‖ ^ ((2 * p : ℕ) : ℝ)) ^ ((2 * p : ℕ) : ℝ)⁻¹ ≤
          ((n + 1 : ℕ) : ℝ) * δ := by
      refine hLp.trans ?_
      have hadd := add_le_add hu_rpow hv_rpow
      have harith : δ + (n : ℝ) * δ = ((n + 1 : ℕ) : ℝ) * δ := by push_cast; ring
      exact hadd.trans_eq harith
    have h2p_nn : (0 : ℝ) ≤ (2 * p : ℕ) := Nat.cast_nonneg _
    have hpow := Real.rpow_le_rpow (by positivity) hsum_rpow h2p_nn
    rw [Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)] at hpow
    have hlhs_eq : ∑ w : ZMod N, (u w + v w) ^ (2 * p) =
        ∑ w : ZMod N, ‖u w + v w‖ ^ ((2 * p : ℕ) : ℝ) := by
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Real.rpow_natCast, Real.norm_eq_abs, Even.pow_abs (even_two_mul p)]
    rw [hlhs_eq]
    refine hpow.trans_eq ?_
    rw [Real.rpow_natCast]

private noncomputable def empDensityAS {N k : ℕ} (L S : Finset (ZMod N)) (A : Finset (ZMod N))
    (u : Fin k → ↥(A + S)) (w : ZMod N) : ℝ :=
  (k : ℝ)⁻¹ * ∑ i : Fin k, if -(u i).1 - w ∈ L then (1 : ℝ) else 0

private lemma fib_2p_sum_le {N k p : ℕ} [NeZero N] {A L S : Finset (ZMod N)}
    (hA_ne : A.Nonempty) (hp : 1 ≤ p) (hpk : p ≤ k) (s : S) :
    ∑ u : Fin k → ↥(A + S),
      (if ∀ i : Fin k, (u i).1 - s.1 ∈ A then
        ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p) else 0) ≤
      (#A : ℝ) ^ k * ((6 * (p : ℝ) / (k : ℝ)) ^ p * (#L : ℝ)) := by
  classical
  have hmom_tot := croot_sisask_total_moment (L := L) hA_ne hp hpk
  let f : (Fin k → A) → (Fin k → ↥(A + S)) := fun x i ↦
    ⟨(x i).1 + s.1, Finset.add_mem_add (x i).2 s.2⟩
  have hf_inj : Function.Injective f := fun x₁ x₂ heq ↦ by
    ext i
    exact add_right_cancel (congrArg Subtype.val (congrFun heq i))
  have hmap : ∀ u : Fin k → ↥(A + S),
      (if ∀ i : Fin k, (u i).1 - s.1 ∈ A then
        ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p) else 0) =
      if u ∈ (Finset.univ : Finset (Fin k → A)).image f then
        ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p) else 0 := by
    intro u
    congr 1
    refine propext ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · rw [Finset.mem_image]
      refine ⟨fun i ↦ ⟨(u i).1 - s.1, hu i⟩, Finset.mem_univ _, ?_⟩
      ext i; simp [f, sub_add_cancel]
    · rw [Finset.mem_image] at hu
      obtain ⟨x, _, rfl⟩ := hu
      intro i; simp [f]
  simp_rw [hmap, Finset.sum_ite_mem, Finset.univ_inter]
  rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ hf_inj h)]
  have hpt : ∀ x : Fin k → A,
      ∑ w : ZMod N, (empDensityAS L S A (f x) (w - s.1) - convDensity A L w) ^ (2 * p) =
      ∑ w : ZMod N, (empDensity A L x w - convDensity A L w) ^ (2 * p) := by
    intro x
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    have hg_eq : empDensityAS L S A (f x) (w - s.1) = empDensity A L x w := by
      simp only [empDensityAS, empDensity, f]
      refine congrArg ((k : ℝ)⁻¹ * ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      have harith : -((x i).1 + s.1) - (w - s.1) = -(x i).1 - w := by ring
      rw [harith]
    rw [hg_eq]
  simp_rw [hpt]
  linarith only [hmom_tot]

private lemma fib_card_sum_eq {N k : ℕ} {A S : Finset (ZMod N)} :
    ∑ u : Fin k → ↥(A + S),
      (#(Finset.univ.filter fun s : S ↦ ∀ i : Fin k, (u i).1 - s.1 ∈ A) : ℝ) =
      (#S : ℝ) * (#A : ℝ) ^ k := by
  classical
  have hswap : ∑ u : Fin k → ↥(A + S),
        (#(Finset.univ.filter fun s : S ↦ ∀ i : Fin k, (u i).1 - s.1 ∈ A) : ℝ) =
      ∑ s : S, ∑ u : Fin k → ↥(A + S),
        (if ∀ i : Fin k, (u i).1 - s.1 ∈ A then (1 : ℝ) else 0) := by
    have hnat : ∑ u : Fin k → ↥(A + S),
          #(Finset.univ.filter fun s : S ↦ ∀ i : Fin k, (u i).1 - s.1 ∈ A) =
        ∑ s : S, ∑ u : Fin k → ↥(A + S),
          (if ∀ i : Fin k, (u i).1 - s.1 ∈ A then 1 else 0) := by
      simp_rw [Finset.card_filter]
      exact Finset.sum_comm (s := (Finset.univ : Finset (Fin k → ↥(A + S))))
        (t := (Finset.univ : Finset S))
    have hnatR : ((∑ u : Fin k → ↥(A + S),
          #(Finset.univ.filter fun s : S ↦ ∀ i : Fin k, (u i).1 - s.1 ∈ A) : ℕ) : ℝ) =
        ((∑ s : S, ∑ u : Fin k → ↥(A + S),
          (if ∀ i : Fin k, (u i).1 - s.1 ∈ A then 1 else 0) : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast at hnatR
    exact hnatR
  rw [hswap]
  have hinner : ∀ s : S,
      ∑ u : Fin k → ↥(A + S), (if ∀ i : Fin k, (u i).1 - s.1 ∈ A then (1 : ℝ) else 0) =
        (#A : ℝ) ^ k := fun s ↦ by
    let f : (Fin k → A) → (Fin k → ↥(A + S)) := fun x i ↦
      ⟨(x i).1 + s.1, Finset.add_mem_add (x i).2 s.2⟩
    have hf_inj : Function.Injective f := fun x₁ x₂ heq ↦ by
      ext i
      exact add_right_cancel (congrArg Subtype.val (congrFun heq i))
    have hmap : ∀ u : Fin k → ↥(A + S),
        (if ∀ i : Fin k, (u i).1 - s.1 ∈ A then (1 : ℝ) else 0) =
        if u ∈ (Finset.univ : Finset (Fin k → A)).image f then (1 : ℝ) else 0 := by
      intro u; congr 1
      refine propext ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
      · rw [Finset.mem_image]
        exact ⟨fun i ↦ ⟨(u i).1 - s.1, hu i⟩, Finset.mem_univ _, by ext i; simp [f]⟩
      · rw [Finset.mem_image] at hu; obtain ⟨x, _, rfl⟩ := hu; intro i; simp [f]
    simp_rw [hmap, Finset.sum_ite_mem, Finset.univ_inter]
    rw [Finset.sum_image (fun x₁ _ x₂ _ h ↦ hf_inj h)]
    simp
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]

private lemma pair_shift_convDensity_bound {N : ℕ} [NeZero N]
    {A L T₀ : Finset (ZMod N)} {g₀ : ZMod N → ℝ} {p : ℕ} (hp : 1 ≤ p)
    {M δ₀ : ℝ} (hδ₀_nn : 0 ≤ δ₀) (hδ₀_pow : δ₀ ^ (2 * p) = 2 * M)
    (hg₀_bound : ∀ t ∈ T₀, ∑ w : ZMod N, (g₀ (w - t) - convDensity A L w) ^ (2 * p) ≤ 2 * M)
    {t₁ t₂ : ZMod N} (ht₁ : t₁ ∈ T₀) (ht₂ : t₂ ∈ T₀) :
    ∑ w : ZMod N, (convDensity A L (w + (t₁ - t₂)) - convDensity A L w) ^ (2 * p) ≤
      (2 * δ₀) ^ (2 * p) := by
  let g₁ : ZMod N → ℝ := fun u ↦ g₀ (u - t₁)
  have h1 : ∑ w : ZMod N, (g₁ (w + (0 : ZMod N)) - convDensity A L w) ^ (2 * p) ≤
      δ₀ ^ (2 * p) := by
    rw [hδ₀_pow]
    have ht := hg₀_bound t₁ ht₁
    refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans_le ht
    dsimp [g₁]; rw [add_zero]
  have h2 : ∑ w : ZMod N, (g₁ (w + (t₁ - t₂)) - convDensity A L w) ^ (2 * p) ≤
      δ₀ ^ (2 * p) := by
    rw [hδ₀_pow]
    have ht := hg₀_bound t₂ ht₂
    refine (Finset.sum_congr rfl fun w _ ↦ ?_).trans_le ht
    dsimp [g₁]; rw [show w + (t₁ - t₂) - t₁ = w - t₂ by ring]
  exact sum_pow_convDensity_shift_le_of_step hp hδ₀_nn h1 h2

/-- **Croot–Sisask almost-periodicity sampling**: given a regular Bohr set `B₂`, a nonempty
subset `A ⊆ B₂.carrier` of relative density `γ = #A / #B₂.carrier`, any finite target `L`,
dilation parameter `lam` with `0 < lam ≤ 1` and `12 * B₂.rank * lam ≤ 1`, error parameter
`0 < ε`, and integer parameters `1 ≤ m`, `1 ≤ p ≤ k` satisfying `6 * p / k ≤ (ε / (8 * m)) ^ 2`,
there exists `T₀ ⊆ (B₂.dilate lam).carrier` with
`#T₀ ≥ (2 : ℝ)⁻¹ * (2 / γ) ^ (-k) * #(B₂.dilate lam).carrier` such that every
`b ∈ iteratedSub T₀ (2 * m)` satisfies
`∑ w, (convDensity A L (w + b) - convDensity A L w) ^ (2 * p) ≤ 2 * (ε / 2) ^ (2 * p) * #L`. -/
theorem exists_smooth_almost_periods {N : ℕ} [NeZero N] {B₂ : BohrSet N}
    (hreg : B₂.IsRegular)
    {A L : Finset (ZMod N)} (hA_sub : A ⊆ B₂.carrier) (hA_ne : A.Nonempty)
    {γ : ℝ} (hγ : (#A : ℝ) = γ * (#B₂.carrier : ℝ))
    {lam ε : ℝ} (hlam_pos : 0 < lam) (hlam_le : lam ≤ 1)
    (hlam_12 : 12 * (B₂.rank : ℝ) * lam ≤ 1) (hε0 : 0 < ε)
    {m p k : ℕ} (hm : 1 ≤ m) (hp : 1 ≤ p) (hpk : p ≤ k)
    (hkp : 6 * (p : ℝ) / (k : ℝ) ≤ (ε / (8 * (m : ℝ))) ^ 2) :
    let S : Finset (ZMod N) := (B₂.dilate lam).carrier
    ∃ T₀ : Finset (ZMod N), T₀ ⊆ S ∧
      (#T₀ : ℝ) ≥ (2 : ℝ)⁻¹ * (2 / γ) ^ (-(k : ℤ)) * (#S : ℝ) ∧
      ∀ b ∈ iteratedSub T₀ (2 * m),
        ∑ w : ZMod N, (convDensity A L (w + b) - convDensity A L w) ^ (2 * p) ≤
          2 * (ε / 2) ^ (2 * p) * (#L : ℝ) := by
  classical
  intro S
  have _ := hε0
  have hA_pos : (0 : ℝ) < #A := Nat.cast_pos.mpr hA_ne.card_pos
  have hB₂_pos : (0 : ℝ) < #B₂.carrier := Nat.cast_pos.mpr B₂.card_carrier_pos
  have hγ_pos : 0 < γ := by nlinarith
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hS_ne : S.Nonempty := (B₂.dilate lam).carrier_nonempty
  have hS_pos : (0 : ℝ) < #S := Nat.cast_pos.mpr hS_ne.card_pos
  have hcard_AS : (#(A + S) : ℝ) ≤ 2 * (#B₂.carrier : ℝ) :=
    card_add_le_two_mul_of_regular hreg hA_sub hlam_pos hlam_le hlam_12
  let M : ℝ := (6 * (p : ℝ) / (k : ℝ)) ^ p * (#L : ℝ)
  have hM_nn : 0 ≤ M := by dsimp [M]; positivity
  let Fset : (Fin k → ↥(A + S)) → Finset S := fun u ↦
    Finset.univ.filter fun s : S ↦ ∀ i : Fin k, (u i).1 - s.1 ∈ A
  let Gset : (Fin k → ↥(A + S)) → Finset S := fun u ↦
    (Fset u).filter fun s : S ↦
      ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p) ≤ 2 * M
  have hfib_sum : ∑ u : Fin k → ↥(A + S), (#(Fset u) : ℝ) = (#S : ℝ) * (#A : ℝ) ^ k :=
    fib_card_sum_eq
  have hbad_sum : ∑ u : Fin k → ↥(A + S), ((#(Fset u) : ℝ) - (#(Gset u) : ℝ)) ≤
      (2 : ℝ)⁻¹ * (#S : ℝ) * (#A : ℝ) ^ k := by
    let Bad : (Fin k → ↥(A + S)) → Finset S := fun u ↦
      (Fset u).filter fun s : S ↦
        2 * M < ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p)
    have hsplit : ∀ u : Fin k → ↥(A + S),
        (#(Fset u) : ℝ) - (#(Gset u) : ℝ) = (#(Bad u) : ℝ) := fun u ↦ by
      have hdisj : Disjoint (Gset u) (Bad u) :=
        Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ not_lt_of_ge h1 h2
      have hunion : Gset u ∪ Bad u = Fset u := by
        ext s
        simp only [Gset, Bad, Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro (⟨h1, _⟩ | ⟨h1, _⟩) <;> exact h1
        · intro hsF
          rcases le_or_gt
            (∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p))
            (2 * M) with hle | hgt
          · exact Or.inl ⟨hsF, hle⟩
          · exact Or.inr ⟨hsF, hgt⟩
      have hcard : #(Gset u) + #(Bad u) = #(Fset u) := by
        rw [← Finset.card_union_of_disjoint hdisj, hunion]
      have hcardR : (#(Gset u) : ℝ) + (#(Bad u) : ℝ) = (#(Fset u) : ℝ) := by
        exact_mod_cast hcard
      linarith only [hcardR]
    simp_rw [hsplit]
    rcases eq_or_lt_of_le hM_nn with hM0 | hM_pos
    · have hzero : ∀ u s, s ∈ Bad u → False := fun u s hs ↦ by
        obtain ⟨hsF, hs_gt⟩ := Finset.mem_filter.mp hs
        have htot_s := fib_2p_sum_le (L := L) hA_ne hp hpk s
        have hu_mem : ∑ w : ZMod N,
            (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p) ≤
            (#A : ℝ) ^ k * M := by
          refine (Finset.single_le_sum (f := fun u' : Fin k → ↥(A + S) ↦
            if ∀ i : Fin k, (u' i).1 - s.1 ∈ A then
              ∑ w : ZMod N, (empDensityAS L S A u' (w - s.1) - convDensity A L w) ^ (2 * p)
            else 0)
            (fun u' _ ↦ by
              split_ifs
              · exact Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg (even_two_mul p) _
              · exact le_rfl)
            (Finset.mem_univ u)).trans_eq' ?_ |>.trans htot_s
          simp [(Finset.mem_filter.mp hsF).2]
        rw [← hM0, mul_zero] at hu_mem hs_gt
        linarith
      have hsum0 : ∑ u : Fin k → ↥(A + S), (#(Bad u) : ℝ) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          have hmt : Bad u = ∅ := Finset.eq_empty_of_forall_notMem fun s hs ↦ hzero u s hs
          simp [hmt]
      rw [hsum0]
      positivity
    · have hmarkov : ∀ u : Fin k → ↥(A + S),
          (2 * M) * (#(Bad u) : ℝ) ≤ ∑ s ∈ Fset u,
            ∑ w : ZMod N,
              (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p) := fun u ↦ by
        calc
          (2 * M) * (#(Bad u) : ℝ) = ∑ _s ∈ Bad u, (2 * M) := by
            rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          _ ≤ ∑ s ∈ Bad u,
                ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p) :=
              Finset.sum_le_sum fun s hs ↦ (Finset.mem_filter.mp hs).2.le
          _ ≤ ∑ s ∈ Fset u,
                ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦
                Finset.sum_nonneg fun _ _ ↦ Even.pow_nonneg (even_two_mul p) _
      have hsum_markov : (2 * M) * ∑ u : Fin k → ↥(A + S), (#(Bad u) : ℝ) ≤
          (#S : ℝ) * ((#A : ℝ) ^ k * M) := by
        rw [Finset.mul_sum]
        calc
          ∑ u : Fin k → ↥(A + S), (2 * M) * (#(Bad u) : ℝ)
            ≤ ∑ u : Fin k → ↥(A + S), ∑ s ∈ Fset u,
                ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p) :=
              Finset.sum_le_sum fun u _ ↦ hmarkov u
          _ = ∑ u : Fin k → ↥(A + S), ∑ s : S,
                (if ∀ i : Fin k, (u i).1 - s.1 ∈ A then
                  ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p)
                else 0) := by
              refine Finset.sum_congr rfl fun u _ ↦ ?_
              rw [← Finset.sum_filter]
          _ = ∑ s : S, ∑ u : Fin k → ↥(A + S),
                (if ∀ i : Fin k, (u i).1 - s.1 ∈ A then
                  ∑ w : ZMod N, (empDensityAS L S A u (w - s.1) - convDensity A L w) ^ (2 * p)
                else 0) := Finset.sum_comm
          _ ≤ ∑ _s : S, (#A : ℝ) ^ k * M :=
              Finset.sum_le_sum fun s _ ↦ fib_2p_sum_le (L := L) hA_ne hp hpk s
          _ = (#S : ℝ) * ((#A : ℝ) ^ k * M) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
      have h2M_pos : 0 < 2 * M := by positivity
      calc
        ∑ u : Fin k → ↥(A + S), (#(Bad u) : ℝ)
          ≤ ((#S : ℝ) * ((#A : ℝ) ^ k * M)) / (2 * M) := (le_div_iff₀' h2M_pos).mpr hsum_markov
        _ = (2 : ℝ)⁻¹ * (#S : ℝ) * (#A : ℝ) ^ k := by field_simp [hM_pos.ne']
  have hgood_sum : (2 : ℝ)⁻¹ * (#S : ℝ) * (#A : ℝ) ^ k ≤
      ∑ u : Fin k → ↥(A + S), (#(Gset u) : ℝ) := by
    have hsub_eq : ∑ u : Fin k → ↥(A + S), ((#(Fset u) : ℝ) - (#(Gset u) : ℝ)) =
        (∑ u : Fin k → ↥(A + S), (#(Fset u) : ℝ)) -
          (∑ u : Fin k → ↥(A + S), (#(Gset u) : ℝ)) :=
      Finset.sum_sub_distrib (fun u ↦ (#(Fset u) : ℝ)) (fun u ↦ (#(Gset u) : ℝ))
    linarith only [hfib_sum, hbad_sum, hsub_eq]
  have hAS_ne : (A + S).Nonempty := Finset.Nonempty.add hA_ne hS_ne
  let a0 : ↥(A + S) := ⟨hAS_ne.choose, hAS_ne.choose_spec⟩
  have hU_ne : (Finset.univ : Finset (Fin k → ↥(A + S))).Nonempty :=
    ⟨fun _ ↦ a0, Finset.mem_univ _⟩
  have hcard_U : (#(Finset.univ : Finset (Fin k → ↥(A + S))) : ℝ) = (#(A + S) : ℝ) ^ k := by
    simp
  have hAS_le_mul : (#(A + S) : ℝ) ≤ (2 / γ) * (#A : ℝ) := by
    have hmul : (2 / γ) * (#A : ℝ) = 2 * (#B₂.carrier : ℝ) := by
      rw [hγ]; field_simp [hγ_pos.ne']
    linarith [hcard_AS, hmul]
  have hU_pow_le : (#(A + S) : ℝ) ^ k ≤ (2 / γ) ^ k * (#A : ℝ) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hAS_le_mul k
  have havg_u : ∑ _u : Fin k → ↥(A + S),
      ((2 : ℝ)⁻¹ * (2 / γ) ^ (-(k : ℤ)) * (#S : ℝ)) ≤
      ∑ u : Fin k → ↥(A + S), (#(Gset u) : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard_U]
    have h2γ_pos : 0 < 2 / γ := by positivity
    have hzpow : (2 / γ) ^ (-(k : ℤ)) = ((2 / γ) ^ k)⁻¹ := by
      rw [zpow_neg, zpow_natCast]
    have hc_nn : 0 ≤ (2 : ℝ)⁻¹ * (2 / γ) ^ (-(k : ℤ)) * (#S : ℝ) := by positivity
    have hstep1 : (#(A + S) : ℝ) ^ k * ((2 : ℝ)⁻¹ * (2 / γ) ^ (-(k : ℤ)) * (#S : ℝ)) ≤
        ((2 / γ) ^ k * (#A : ℝ) ^ k) * ((2 : ℝ)⁻¹ * (2 / γ) ^ (-(k : ℤ)) * (#S : ℝ)) :=
      mul_le_mul_of_nonneg_right hU_pow_le hc_nn
    have hstep2 : ((2 / γ) ^ k * (#A : ℝ) ^ k) * ((2 : ℝ)⁻¹ * (2 / γ) ^ (-(k : ℤ)) * (#S : ℝ)) =
        (2 : ℝ)⁻¹ * (#S : ℝ) * (#A : ℝ) ^ k := by
      rw [hzpow]
      field_simp [pow_ne_zero k h2γ_pos.ne']
    exact (hstep1.trans_eq hstep2).trans hgood_sum
  obtain ⟨u₀, _, hu₀⟩ := Finset.exists_le_of_sum_le hU_ne havg_u
  let T₀ : Finset (ZMod N) := (Gset u₀).image Subtype.val
  have hT₀_sub : T₀ ⊆ S := by
    intro t ht
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp ht
    exact s.2
  have hT₀_card : (#T₀ : ℝ) = (#(Gset u₀) : ℝ) := by
    dsimp [T₀]
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
  refine ⟨T₀, hT₀_sub, by linarith only [hu₀, hT₀_card], ?_⟩
  let g₀ : ZMod N → ℝ := empDensityAS L S A u₀
  let δ₀ : ℝ := (2 * M) ^ (((2 * p : ℕ) : ℝ)⁻¹)
  have hδ₀_nn : 0 ≤ δ₀ := by dsimp [δ₀]; positivity
  have hδ₀_pow : δ₀ ^ (2 * p) = 2 * M := by
    dsimp [δ₀]
    rw [← Real.rpow_natCast, Real.rpow_inv_rpow (by positivity) (by positivity)]
  have hg₀_bound : ∀ t ∈ T₀,
      ∑ w : ZMod N, (g₀ (w - t) - convDensity A L w) ^ (2 * p) ≤ 2 * M := by
    intro t ht
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp ht
    exact (Finset.mem_filter.mp hs).2
  have hstep : ∀ t₁ ∈ T₀, ∀ t₂ ∈ T₀,
      ∑ w : ZMod N, (convDensity A L (w + (t₁ - t₂)) - convDensity A L w) ^ (2 * p) ≤
        (2 * δ₀) ^ (2 * p) := fun t₁ ht₁ t₂ ht₂ ↦
    pair_shift_convDensity_bound hp hδ₀_nn hδ₀_pow hg₀_bound ht₁ ht₂
  intro b hb
  have hiter := sum_pow_convDensity_iteratedSub hp (by positivity : 0 ≤ 2 * δ₀) hstep (2 * m) hb
  have hM_le : M ≤ (ε / (8 * (m : ℝ))) ^ (2 * p) * (#L : ℝ) := by
    dsimp [M]
    have hpow_p : (6 * (p : ℝ) / (k : ℝ)) ^ p ≤ ((ε / (8 * (m : ℝ))) ^ 2) ^ p :=
      pow_le_pow_left₀ (by positivity) hkp p
    have h2p : ((ε / (8 * (m : ℝ))) ^ 2) ^ p = (ε / (8 * (m : ℝ))) ^ (2 * p) := by
      rw [← pow_mul]
    rw [h2p] at hpow_p
    exact mul_le_mul_of_nonneg_right hpow_p (Nat.cast_nonneg _)
  have hlhs_eq : (((2 * m : ℕ) : ℝ) * (2 * δ₀)) ^ (2 * p) = (4 * (m : ℝ)) ^ (2 * p) * (2 * M) := by
    push_cast
    rw [show (2 : ℝ) * (m : ℝ) * (2 * δ₀) = (4 * (m : ℝ)) * δ₀ by ring, mul_pow, hδ₀_pow]
  have hstep_le : (4 * (m : ℝ)) ^ (2 * p) * (2 * M) ≤
      (4 * (m : ℝ)) ^ (2 * p) * (2 * ((ε / (8 * (m : ℝ))) ^ (2 * p) * (#L : ℝ))) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hM_le zero_le_two) (by positivity)
  have hrhs_eq : (4 * (m : ℝ)) ^ (2 * p) * (2 * ((ε / (8 * (m : ℝ))) ^ (2 * p) * (#L : ℝ))) =
      2 * (ε / 2) ^ (2 * p) * (#L : ℝ) := by
    have heq : (4 * (m : ℝ)) * (ε / (8 * (m : ℝ))) = ε / 2 := by
      field_simp [hm_pos.ne']; ring
    calc
      (4 * (m : ℝ)) ^ (2 * p) * (2 * ((ε / (8 * (m : ℝ))) ^ (2 * p) * (#L : ℝ)))
        = 2 * ((4 * (m : ℝ)) ^ (2 * p) * (ε / (8 * (m : ℝ))) ^ (2 * p)) * (#L : ℝ) := by ring
      _ = 2 * ((4 * (m : ℝ)) * (ε / (8 * (m : ℝ)))) ^ (2 * p) * (#L : ℝ) := by rw [← mul_pow]
      _ = 2 * (ε / 2) ^ (2 * p) * (#L : ℝ) := by rw [heq]
  exact hiter.trans (hlhs_eq.symm ▸ (hstep_le.trans_eq hrhs_eq))

end CrootSisaskSampling

end Papers.arxiv_2404_07180
