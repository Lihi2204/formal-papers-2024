module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bela Bajnok, "The spanning number and the
   independence number of a subset of an abelian group", arXiv:2406.04011 (v1),
   https://arxiv.org/abs/2406.04011. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_04011.SphericalDesignBounds
public import Papers.arxiv_2406_04011.TightIndependence

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments
import TauCeti.RingTheory.MvPolynomial.Homogeneous

/-!
# Torus Spherical `t`-Designs from `t`-Independent Sets

Formalization of Section 4 Part 2 (`\label{X_n(A)}`, Theorem `\label{connect}`, and Corollary
`\label{1,2,3}`) of Béla Bajnok, *"The spanning number and the independence number of a subset of
an abelian group"* (`arXiv:2406.04011v1`), together with compiling counterexamples for the two
source statement discrepancies documented in `README.md#formalization-notes`:

1. **Torus point configuration**: `torusDesignVec`, `torusDesignPoint`, `torusDesignSet`,
   constant-fiber equivalence `isSphericalDesignSet_torusDesignSet_iff`, and injectivity when a
   unit lies in `a`.
2. **Independence-to-design connection (repaired)**: `isSphericalDesign_torusDesignPoint_one` (no
   distinctness needed at $t = 1$), `isSphericalDesign_torusDesignPoint_of_le_three`, and
   `isSphericalDesignSet_torusDesignSet_of_le_three` (adding pairwise distinctness modulo $n$ for
   $t \in \{2, 3\}$).
3. **Explicit infinite families (repaired)**: nonexistence bounds and explicit torus $t$-designs
   for $t = 1, 2, 3$ (using $a_i = 2i - 1$ in part 3(b)), including subsets of `fiveModSixSet` when
   $p \mid n$ and $p \equiv 5 \pmod 6$.
4. **Source discrepancy counterexamples**: `erratum_connect_counterexample`,
   `erratum_connect_injective_int_counterexample`, `erratum_cor18_even_counterexample`, and
   `erratum_cor18_odd_counterexample`.

## Main declarations

* `Papers.«arxiv-2406.04011».torusDesignPoint`, `Papers.«arxiv-2406.04011».torusDesignSet`:
  $m$-plane torus point configurations $X_n(A) \subset S^d$ for odd $d$.
* `Papers.«arxiv-2406.04011».isSphericalDesign_torusDesignPoint_of_le_three`,
  `Papers.«arxiv-2406.04011».isSphericalDesignSet_torusDesignSet_of_le_three`: spherical $t$-design
  construction from $t$-independent subsets of $\mathbb{Z}_n$ ($1 \le t \le 3$).
* `Papers.«arxiv-2406.04011».isSphericalDesign_torus_one`,
  `Papers.«arxiv-2406.04011».isSphericalDesign_torus_two`,
  `Papers.«arxiv-2406.04011».isSphericalDesign_torus_three_even`,
  `Papers.«arxiv-2406.04011».isSphericalDesign_torus_three_odd`,
  `Papers.«arxiv-2406.04011».exists_torus_three_design_of_dvd_fiveModSix`: explicit infinite
  families of spherical $1$-, $2$-, and $3$-designs on odd-dimensional spheres.

## Source correspondence

* Equation (`\label{X_n(A)}`): `torusDesignVec`, `torusDesignPoint`, `torusDesignSet`,
  `isSphericalDesignSet_torusDesignSet_iff`.
* Theorem 17 (`\label{connect}`): `isSphericalDesign_torusDesignPoint_one`,
  `isSphericalDesign_torusDesignPoint_of_le_three`,
  `isSphericalDesignSet_torusDesignSet_of_le_three`, `erratum_connect_counterexample`,
  `erratum_connect_injective_int_counterexample`.
* Corollary 18 (`\label{1,2,3}`): `no_isSphericalDesign_one_of_eq_one`,
  `isSphericalDesign_torus_one`, `no_isSphericalDesign_two_of_le`, `isSphericalDesign_torus_two`,
  `no_isSphericalDesign_three_of_le`, `isSphericalDesign_torus_three_even`,
  `isSphericalDesign_torus_three_odd`, `isSphericalDesign_torus_of_subset_fiveModSixSet`,
  `exists_torus_three_design_of_dvd_fiveModSix`, `erratum_cor18_even_counterexample`,
  `erratum_cor18_odd_counterexample`.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Metric MvPolynomial Set TauCeti TauCeti.Probability
open scoped RealInnerProductSpace Topology

namespace Papers.arxiv_2406_04011

/-! ### 1. Torus Configuration `X_n(A)` (`\label{X_n(A)}`) -/

/-- The `j`-th vector of the torus configuration $X_n(A) \subset \mathbb{R}^{d+1}$ for odd $d$
and $m = (d + 1) / 2$: pairs $(\cos(2\pi j a_i / n), \sin(2\pi j a_i / n)) / \sqrt{m}$. -/
def torusDesignVec {d : ℕ} (hd : Odd d) (n : ℕ) (a : Fin ((d + 1) / 2) → ℤ) (j : Fin n) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  let m := (d + 1) / 2
  WithLp.toLp 2 fun r : Fin (d + 1) ↦
    let i : Fin m := ⟨r.val / 2, by have ⟨k, hk⟩ := hd; omega⟩
    let θ : ℝ := 2 * Real.pi * (j : ℝ) * (a i : ℝ) / n
    (Real.sqrt (m : ℝ))⁻¹ * if r.val % 2 = 0 then Real.cos θ else Real.sin θ

/-- Definitional unfolding of `torusDesignVec`. -/
theorem torusDesignVec_def {d : ℕ} (hd : Odd d) (n : ℕ) (a : Fin ((d + 1) / 2) → ℤ)
    (j : Fin n) :
    torusDesignVec hd n a j =
      let m := (d + 1) / 2
      WithLp.toLp 2 fun r : Fin (d + 1) ↦
        let i : Fin m := ⟨r.val / 2, by have ⟨k, hk⟩ := hd; omega⟩
        let θ : ℝ := 2 * Real.pi * (j : ℝ) * (a i : ℝ) / n
        (Real.sqrt (m : ℝ))⁻¹ * if r.val % 2 = 0 then Real.cos θ else Real.sin θ := rfl

/-- Coordinate evaluation of `torusDesignVec`. -/
@[simp, grind =]
theorem torusDesignVec_apply {d : ℕ} (hd : Odd d) (n : ℕ) (a : Fin ((d + 1) / 2) → ℤ)
    (j : Fin n) (r : Fin (d + 1)) :
    torusDesignVec hd n a j r =
      (Real.sqrt (((d + 1) / 2 : ℕ) : ℝ))⁻¹ *
        if r.val % 2 = 0 then
          Real.cos (2 * Real.pi * (j : ℝ) *
            (a ⟨r.val / 2, by have ⟨k, hk⟩ := hd; omega⟩ : ℝ) / n)
        else
          Real.sin (2 * Real.pi * (j : ℝ) *
            (a ⟨r.val / 2, by have ⟨k, hk⟩ := hd; omega⟩ : ℝ) / n) := rfl

/-- Every vector `torusDesignVec hd n a j` has unit Euclidean norm. -/
theorem norm_torusDesignVec {d : ℕ} (hd : Odd d) (n : ℕ)
    (a : Fin ((d + 1) / 2) → ℤ) (j : Fin n) :
    ‖torusDesignVec hd n a j‖ = 1 := by
  let m := (d + 1) / 2
  have ⟨k, hkd⟩ := hd
  have hm_eq : m = k + 1 := by dsimp [m]; omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  let e : Fin m × Fin 2 ≃ Fin (d + 1) :=
    { toFun := fun p ↦ ⟨2 * p.1.1 + p.2.1, by omega⟩
      invFun := fun r ↦ (⟨r.1 / 2, by omega⟩, ⟨r.1 % 2, by omega⟩)
      left_inv := fun ⟨⟨i, hi⟩, ⟨b, hb⟩⟩ ↦ by ext <;> simp <;> omega
      right_inv := fun ⟨r, hr⟩ ↦ by ext; simp; omega }
  have hsq : ‖torusDesignVec hd n a j‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs]
    rw [← Equiv.sum_comp e (fun r ↦ torusDesignVec hd n a j r ^ 2), Fintype.sum_prod_type]
    have hterm (i : Fin m) :
        ∑ b : Fin 2, torusDesignVec hd n a j (e (i, b)) ^ 2 = (m : ℝ)⁻¹ := by
      rw [Fin.sum_univ_two]
      have h0 : (e (i, 0)).val / 2 = i.1 ∧ (e (i, 0)).val % 2 = 0 := by simp [e]
      have h1 : (e (i, 1)).val / 2 = i.1 ∧ (e (i, 1)).val % 2 = 1 := by
        refine ⟨?_, ?_⟩ <;> simp [e]; omega
      have hi0 : (⟨(e (i, 0)).val / 2, by omega⟩ : Fin m) = i := Fin.ext h0.1
      have hi1 : (⟨(e (i, 1)).val / 2, by omega⟩ : Fin m) = i := Fin.ext h1.1
      rw [torusDesignVec_apply, torusDesignVec_apply, hi0, hi1]
      simp only [h0.2, ↓reduceIte, h1.2, one_ne_zero]
      have hsq_rt : ((Real.sqrt m)⁻¹) ^ 2 = (m : ℝ)⁻¹ := by
        rw [inv_pow, Real.sq_sqrt hm_pos.le]
      calc
        ((Real.sqrt m)⁻¹ * Real.cos _) ^ 2 + ((Real.sqrt m)⁻¹ * Real.sin _) ^ 2
            = ((Real.sqrt m)⁻¹) ^ 2 * (Real.cos _ ^ 2 + Real.sin _ ^ 2) := by ring
        _ = (m : ℝ)⁻¹ * 1 := by rw [hsq_rt, Real.cos_sq_add_sin_sq]
        _ = (m : ℝ)⁻¹ := mul_one _
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ hm_pos.ne'
  nlinarith [norm_nonneg (torusDesignVec hd n a j)]

/-- The `j`-th point of $X_n(A)$ on the unit sphere $S^d$ (`Quadrature.UnitSphere d`). -/
def torusDesignPoint {d : ℕ} (hd : Odd d) (n : ℕ) (a : Fin ((d + 1) / 2) → ℤ) (j : Fin n) :
    Quadrature.UnitSphere d :=
  ⟨torusDesignVec hd n a j, mem_sphere_zero_iff_norm.mpr (norm_torusDesignVec hd n a j)⟩

/-- Definitional unfolding of `torusDesignPoint`. -/
theorem torusDesignPoint_def {d : ℕ} (hd : Odd d) (n : ℕ) (a : Fin ((d + 1) / 2) → ℤ)
    (j : Fin n) :
    torusDesignPoint hd n a j =
      ⟨torusDesignVec hd n a j, mem_sphere_zero_iff_norm.mpr (norm_torusDesignVec hd n a j)⟩ :=
  rfl

/-- Coordinate evaluation of `torusDesignPoint`. -/
@[simp, grind =]
theorem coe_torusDesignPoint_apply {d : ℕ} (hd : Odd d) (n : ℕ)
    (a : Fin ((d + 1) / 2) → ℤ) (j : Fin n) (r : Fin (d + 1)) :
    (torusDesignPoint hd n a j : EuclideanSpace ℝ (Fin (d + 1))) r =
      torusDesignVec hd n a j r := rfl

/-- The finite subset $X_n(A) \subset S^d$ generated by `torusDesignPoint hd n a`. -/
def torusDesignSet {d : ℕ} (hd : Odd d) (n : ℕ) (a : Fin ((d + 1) / 2) → ℤ) :
    Finset (Quadrature.UnitSphere d) :=
  Finset.univ.image (torusDesignPoint hd n a)

/-- Definitional unfolding of `torusDesignSet`. -/
theorem torusDesignSet_def {d : ℕ} (hd : Odd d) (n : ℕ) (a : Fin ((d + 1) / 2) → ℤ) :
    torusDesignSet hd n a = Finset.univ.image (torusDesignPoint hd n a) := rfl

private lemma torusDesignPoint_eq_iff {d : ℕ} (hd : Odd d) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin ((d + 1) / 2) → ℤ) (j₁ j₂ : Fin n) :
    torusDesignPoint hd n a j₁ = torusDesignPoint hd n a j₂ ↔
      ∀ i : Fin ((d + 1) / 2), ((j₁ : ZMod n) - (j₂ : ZMod n)) * (a i : ZMod n) = 0 := by
  let m := (d + 1) / 2
  have hd_eq : d + 1 = 2 * m := by rcases id hd with ⟨k, hk⟩; dsimp [m]; omega
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hsqrt_ne : (Real.sqrt m)⁻¹ ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr hm_pos).ne'
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have h2pi_ne : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  constructor
  · intro heq i
    let r₀ : Fin (d + 1) := ⟨2 * i.1, by omega⟩
    let r₁ : Fin (d + 1) := ⟨2 * i.1 + 1, by omega⟩
    have h0 := congrArg (fun x : Quadrature.UnitSphere d ↦
      (x : EuclideanSpace ℝ (Fin (d + 1))) r₀) heq
    have h1 := congrArg (fun x : Quadrature.UnitSphere d ↦
      (x : EuclideanSpace ℝ (Fin (d + 1))) r₁) heq
    have hi0 : (⟨r₀.1 / 2, by omega⟩ : Fin m) = i := Fin.ext (by simp [r₀])
    have hi1 : (⟨r₁.1 / 2, by omega⟩ : Fin m) = i := Fin.ext (by simp [r₁]; omega)
    have hmod0 : r₀.1 % 2 = 0 := by simp [r₀]
    have hmod1 : r₁.1 % 2 = 1 := by simp [r₁]
    rw [coe_torusDesignPoint_apply hd, torusDesignVec_apply hd,
      coe_torusDesignPoint_apply hd, torusDesignVec_apply hd] at h0 h1
    rw [hi0] at h0
    rw [hi1] at h1
    simp only [hmod0, ↓reduceIte, hmod1, one_ne_zero] at h0 h1
    have hcos := mul_left_cancel₀ hsqrt_ne h0
    have hsin := mul_left_cancel₀ hsqrt_ne h1
    have hexp : Complex.exp (((2 * Real.pi * (j₁ : ℝ) * (a i : ℝ) / n : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((2 * Real.pi * (j₂ : ℝ) * (a i : ℝ) / n : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ext_iff]
      simp only [Complex.add_re, Complex.add_im, Complex.cos_ofReal_re, Complex.cos_ofReal_im,
        Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.mul_re, Complex.mul_im,
        Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero, zero_add]
      exact ⟨hcos, hsin⟩
    obtain ⟨q, hq⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
    have hre : 2 * Real.pi * (j₁ : ℝ) * (a i : ℝ) / n =
        2 * Real.pi * (j₂ : ℝ) * (a i : ℝ) / n + (q : ℝ) * (2 * Real.pi) := by
      simpa [Complex.add_im, Complex.mul_im] using congrArg Complex.im hq
    have hdvd : (n : ℤ) ∣ ((j₁ : ℤ) - j₂) * a i := ⟨q, by
      have hmul : 2 * Real.pi * (((j₁ : ℤ) - j₂) * a i : ℤ) = 2 * Real.pi * ((n : ℤ) * q) := by
        have hmul_n := congrArg (· * (n : ℝ)) hre
        rw [add_mul, div_mul_cancel₀ _ hn_pos.ne', div_mul_cancel₀ _ hn_pos.ne'] at hmul_n
        push_cast; linarith
      exact_mod_cast mul_left_cancel₀ h2pi_ne hmul⟩
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
    push_cast at hdvd
    exact hdvd
  · intro hall
    apply Subtype.ext; ext r
    let i : Fin m := ⟨r.1 / 2, by omega⟩
    have hi := hall i
    have hdvd : (n : ℤ) ∣ ((j₁ : ℤ) - j₂) * a i := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; exact hi
    obtain ⟨q, hq⟩ := hdvd
    have hdiff : 2 * Real.pi * (j₁ : ℝ) * (a i : ℝ) / n =
        2 * Real.pi * (j₂ : ℝ) * (a i : ℝ) / n + (q : ℝ) * (2 * Real.pi) := by
      have hqR : ((j₁ : ℝ) - j₂) * (a i : ℝ) = (n : ℝ) * (q : ℝ) := by exact_mod_cast hq
      have hnum : 2 * Real.pi * (j₁ : ℝ) * (a i : ℝ) =
          2 * Real.pi * (j₂ : ℝ) * (a i : ℝ) + (q : ℝ) * (2 * Real.pi) * (n : ℝ) := by
        calc
          2 * Real.pi * (j₁ : ℝ) * (a i : ℝ)
              = 2 * Real.pi * (((j₁ : ℝ) - j₂) * (a i : ℝ)) +
                  2 * Real.pi * (j₂ : ℝ) * (a i : ℝ) := by ring
          _ = 2 * Real.pi * ((n : ℝ) * (q : ℝ)) + 2 * Real.pi * (j₂ : ℝ) * (a i : ℝ) := by rw [hqR]
          _ = 2 * Real.pi * (j₂ : ℝ) * (a i : ℝ) + (q : ℝ) * (2 * Real.pi) * (n : ℝ) := by ring
      rw [hnum, add_div, mul_div_cancel_right₀ _ hn_pos.ne']
    rw [coe_torusDesignPoint_apply hd, torusDesignVec_apply hd,
      coe_torusDesignPoint_apply hd, torusDesignVec_apply hd]
    congr 1; split_ifs
    · rw [hdiff, Real.cos_add_int_mul_two_pi]
    · rw [hdiff, Real.sin_add_int_mul_two_pi]

/-- Every point in `torusDesignSet hd n a` has the exact same fiber cardinality under
`torusDesignPoint hd n a`. -/
theorem card_filter_torusDesignPoint {d : ℕ} (hd : Odd d) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin ((d + 1) / 2) → ℤ) :
    let K := (Finset.univ : Finset (Fin n)).filter
      fun k : Fin n ↦ ∀ i, (k : ZMod n) * (a i : ZMod n) = 0
    ∀ z ∈ torusDesignSet hd n a,
      #(Finset.univ.filter fun j : Fin n ↦ torusDesignPoint hd n a j = z) = #K := by
  classical
  have : NeZero n := ⟨by omega⟩
  intro K z hz
  rw [torusDesignSet_def] at hz
  obtain ⟨j₀, _, rfl⟩ := Finset.mem_image.mp hz
  refine Finset.card_bij
    (fun j _ ↦ ⟨((j : ZMod n) - (j₀ : ZMod n)).val, ZMod.val_lt _⟩)
    (fun j hj ↦ ?_)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by
      have hval := congrArg Fin.val h
      dsimp only at hval
      have heq : (j₁ : ZMod n) - (j₀ : ZMod n) = (j₂ : ZMod n) - (j₀ : ZMod n) :=
        ZMod.val_injective n hval
      have hj12 : (j₁ : ZMod n) = (j₂ : ZMod n) := sub_left_inj.mp heq
      simpa [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] using
        congrArg ZMod.val hj12))
    (fun k hk ↦ ⟨⟨((k : ZMod n) + (j₀ : ZMod n)).val, ZMod.val_lt _⟩, ?_, ?_⟩)
  · rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, fun i ↦ ?_⟩
    simp only [ZMod.natCast_zmod_val]
    exact (torusDesignPoint_eq_iff hd hn a j j₀).mp hj.2 i
  · rw [Finset.mem_filter] at hk ⊢
    refine ⟨Finset.mem_univ _, (torusDesignPoint_eq_iff hd hn a _ j₀).mpr fun i ↦ ?_⟩
    simp only [ZMod.natCast_zmod_val, add_sub_cancel_right]
    exact hk.2 i
  · ext
    simp only [ZMod.natCast_zmod_val, add_sub_cancel_right]
    exact ZMod.val_natCast_of_lt k.isLt

/-- Bridge between set-based and indexed spherical $t$-designs for `torusDesignSet`. -/
theorem isSphericalDesignSet_torusDesignSet_iff {d t : ℕ} (hd : Odd d) {n : ℕ} (hn : 1 ≤ n)
    (a : Fin ((d + 1) / 2) → ℤ) :
    IsSphericalDesignSet d t (torusDesignSet hd n a) ↔
      Quadrature.IsSphericalDesign d t (torusDesignPoint hd n a) := by
  classical
  let K := (Finset.univ : Finset (Fin n)).filter
    fun k : Fin n ↦ ∀ i, (k : ZMod n) * (a i : ZMod n) = 0
  have hK_pos : 1 ≤ #K := Finset.card_pos.mpr
    ⟨⟨0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
  rw [torusDesignSet_def]
  exact isSphericalDesignSet_image_of_equal_fibers d t n #K hn hK_pos (torusDesignPoint hd n a)
    (card_filter_torusDesignPoint hd hn a)

/-- If some generator `(a i₀ : ZMod n)` is a unit in `ZMod n`, then `torusDesignPoint hd n a`
is injective and `torusDesignSet hd n a` has cardinality `n`. -/
theorem torusDesignPoint_injective_of_isUnit {d : ℕ} (hd : Odd d) (n : ℕ) (hn : 1 ≤ n)
    (a : Fin ((d + 1) / 2) → ℤ) (i₀ : Fin ((d + 1) / 2)) (hu : IsUnit (a i₀ : ZMod n)) :
    Function.Injective (torusDesignPoint hd n a) ∧ #(torusDesignSet hd n a) = n := by
  have : NeZero n := ⟨by omega⟩
  have hinj : Function.Injective (torusDesignPoint hd n a) := by
    intro j₁ j₂ hj
    have hmul := ((torusDesignPoint_eq_iff hd hn a j₁ j₂).mp hj) i₀
    have hsub : (j₁ : ZMod n) - (j₂ : ZMod n) = 0 := hu.mul_left_eq_zero.mp hmul
    have heq := congrArg ZMod.val (sub_eq_zero.mp hsub)
    rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at heq
    exact Fin.ext heq
  refine ⟨hinj, ?_⟩
  rw [torusDesignSet_def, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-! ### 2. Independence-to-Design Connection (Theorem `\label{connect}`, Repaired) -/

private noncomputable def omegaExp (n : ℕ) (c : ℤ) (j : Fin n) : ℂ :=
  Complex.exp (((2 * Real.pi * (c : ℝ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I)

private lemma omegaExp_add (n : ℕ) (c₁ c₂ : ℤ) (j : Fin n) :
    omegaExp n (c₁ + c₂) j = omegaExp n c₁ j * omegaExp n c₂ j := by
  dsimp only [omegaExp]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma sum_omegaExp {n : ℕ} (hn : 1 ≤ n) (c : ℤ) :
    ∑ j : Fin n, omegaExp n c j = if (c : ZMod n) = 0 then (n : ℂ) else 0 := by
  have hterm (j : Fin n) : omegaExp n c j =
      (Real.cos (2 * Real.pi * (c : ℤ) * (j : ℝ) / n) : ℂ) +
        (Real.sin (2 * Real.pi * (c : ℤ) * (j : ℝ) / n) : ℂ) * Complex.I := by
    dsimp only [omegaExp]
    rw [Complex.exp_mul_I]
    push_cast
    rfl
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [← Complex.ofReal_sum, ← Complex.ofReal_sum,
    sum_cos_two_pi_div_eq_zero n hn c, sum_sin_two_pi_div_eq_zero n hn c]
  split_ifs <;> simp

private noncomputable def torusExpCoeff (m b : ℕ) (s : ℤ) : ℂ :=
  if b = 0 then ((Real.sqrt m : ℂ)⁻¹) / 2 else s * ((Real.sqrt m : ℂ)⁻¹) / (2 * Complex.I)

private lemma ofReal_torusDesignPoint {d : ℕ} (hd : Odd d) (n : ℕ)
    (a : Fin ((d + 1) / 2) → ℤ) (j : Fin n) (r : Fin (d + 1)) :
    let m := (d + 1) / 2
    let i : Fin m := ⟨r.val / 2, by have ⟨k, hk⟩ := hd; omega⟩
    ((torusDesignPoint hd n a j : EuclideanSpace ℝ (Fin (d + 1))) r : ℂ) =
      torusExpCoeff m (r.val % 2) 1 * omegaExp n (a i) j +
        torusExpCoeff m (r.val % 2) (-1) * omegaExp n (-a i) j := by
  dsimp only
  let m := (d + 1) / 2
  have hd_eq : d + 1 = 2 * m := by rcases id hd with ⟨k, hk⟩; dsimp [m]; omega
  let i : Fin m := ⟨r.val / 2, by omega⟩
  let θ : ℝ := 2 * Real.pi * (j : ℝ) * (a i : ℝ) / n
  have h1 : omegaExp n (a i) j = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [omegaExp]
    rw [show (((2 * Real.pi * ((a i : ℤ) : ℝ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I) =
      (θ : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring, Complex.exp_mul_I]
    push_cast; rfl
  have h2 : omegaExp n (-a i) j = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by
    dsimp only [omegaExp]
    rw [show (((2 * Real.pi * ((-a i : ℤ) : ℝ) * (j : ℝ) / n : ℝ) : ℂ) * Complex.I) =
      ((-θ : ℝ) : ℂ) * Complex.I by dsimp only [θ]; push_cast; ring, Complex.exp_mul_I]
    push_cast; rw [Complex.cos_neg, Complex.sin_neg]; ring
  rw [coe_torusDesignPoint_apply hd, torusDesignVec_apply hd, Complex.ofReal_mul,
    Complex.ofReal_inv]
  change (Real.sqrt (m : ℝ) : ℂ)⁻¹ *
      ((if r.val % 2 = 0 then Real.cos θ else Real.sin θ : ℝ) : ℂ) =
    torusExpCoeff m (r.val % 2) 1 * omegaExp n (a i) j +
      torusExpCoeff m (r.val % 2) (-1) * omegaExp n (-a i) j
  by_cases hb : r.val % 2 = 0
  · simp only [hb, ↓reduceIte, torusExpCoeff, h1, h2]
    ring
  · simp only [hb, ↓reduceIte, torusExpCoeff, h1, h2, Int.cast_one, one_mul, Int.cast_neg,
      neg_mul]
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    field_simp [hI]
    ring

private lemma finsupp_eq_list_sum {σ : Type*} (s : σ →₀ ℕ) :
    ∃ l : List σ, l.length = s.sum (fun _ e ↦ e) ∧ s = (l.map fun i ↦ Finsupp.single i 1).sum := by
  classical
  induction s using Finsupp.induction with
  | zero => exact ⟨[], by simp, by simp⟩
  | single_add i e s hi he ih =>
    obtain ⟨l, hlen, hsum⟩ := ih
    refine ⟨List.replicate e i ++ l, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, hlen]
      rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl), Finsupp.sum_single_index rfl]
    · simp only [List.map_append, List.sum_append, ← hsum, List.map_replicate, List.sum_replicate]
      have hrep : e • Finsupp.single i 1 = Finsupp.single i e := by
        ext j; simp [Finsupp.single_apply]
      rw [hrep]

private lemma integral_sphereEval_X_eq_zero (d : ℕ) (r : Fin (d + 1)) :
    ∫ y : Quadrature.UnitSphere d, (y : EuclideanSpace ℝ (Fin (d + 1))) r
      ∂(Quadrature.sphereProbMeasure d) = 0 := by
  let negS : Quadrature.UnitSphere d → Quadrature.UnitSphere d := fun y ↦
    ⟨-(y : EuclideanSpace ℝ (Fin (d + 1))),
      mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩
  have hmap : (Quadrature.sphereProbMeasure d).map negS = Quadrature.sphereProbMeasure d := by
    rw [Quadrature.sphereProbMeasure_def]
    exact (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin (d + 1)))).map_uniformSphereMeasure
  have hmeas : AEMeasurable negS (Quadrature.sphereProbMeasure d) :=
    (continuous_subtype_val.neg.subtype_mk _).measurable.aemeasurable
  have hint : Integrable (fun y : Quadrature.UnitSphere d ↦ (y : EuclideanSpace ℝ (Fin (d + 1))) r)
      ((Quadrature.sphereProbMeasure d).map negS) := by
    rw [hmap]
    have hcont : Continuous (fun y : Quadrature.UnitSphere d ↦
        (y : EuclideanSpace ℝ (Fin (d + 1))) r) :=
      (EuclideanSpace.proj r).continuous.comp continuous_subtype_val
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : ∫ y : Quadrature.UnitSphere d, (y : EuclideanSpace ℝ (Fin (d + 1))) r
      ∂(Quadrature.sphereProbMeasure d) =
      ∫ y : Quadrature.UnitSphere d, (negS y : EuclideanSpace ℝ (Fin (d + 1))) r
        ∂(Quadrature.sphereProbMeasure d) := by
    have hm := integral_map hmeas hint.aestronglyMeasurable
    rwa [hmap] at hm
  have hneg : ∫ y : Quadrature.UnitSphere d, (negS y : EuclideanSpace ℝ (Fin (d + 1))) r
      ∂(Quadrature.sphereProbMeasure d) =
      -∫ y : Quadrature.UnitSphere d, (y : EuclideanSpace ℝ (Fin (d + 1))) r
        ∂(Quadrature.sphereProbMeasure d) := by
    have hpt (y : Quadrature.UnitSphere d) :
        (negS y : EuclideanSpace ℝ (Fin (d + 1))) r = -(y : EuclideanSpace ℝ (Fin (d + 1))) r := rfl
    simp_rw [hpt, integral_neg]
  linarith

private lemma integral_sphereEval_X_mul_X_mul_X_eq_zero (d : ℕ) (r₁ r₂ r₃ : Fin (d + 1)) :
    ∫ y : Quadrature.UnitSphere d,
      (y : EuclideanSpace ℝ (Fin (d + 1))) r₁ *
        (y : EuclideanSpace ℝ (Fin (d + 1))) r₂ *
        (y : EuclideanSpace ℝ (Fin (d + 1))) r₃ ∂(Quadrature.sphereProbMeasure d) = 0 := by
  let negS : Quadrature.UnitSphere d → Quadrature.UnitSphere d := fun y ↦
    ⟨-(y : EuclideanSpace ℝ (Fin (d + 1))),
      mem_sphere_zero_iff_norm.mpr (by simp [mem_sphere_zero_iff_norm.mp y.2])⟩
  have hmap : (Quadrature.sphereProbMeasure d).map negS = Quadrature.sphereProbMeasure d := by
    rw [Quadrature.sphereProbMeasure_def]
    exact (LinearIsometryEquiv.neg ℝ
      (E := EuclideanSpace ℝ (Fin (d + 1)))).map_uniformSphereMeasure
  have hmeas : AEMeasurable negS (Quadrature.sphereProbMeasure d) :=
    (continuous_subtype_val.neg.subtype_mk _).measurable.aemeasurable
  let g : Quadrature.UnitSphere d → ℝ := fun y ↦
    (y : EuclideanSpace ℝ (Fin (d + 1))) r₁ *
      (y : EuclideanSpace ℝ (Fin (d + 1))) r₂ *
      (y : EuclideanSpace ℝ (Fin (d + 1))) r₃
  have hg_cont : Continuous g :=
    (((EuclideanSpace.proj r₁).continuous.comp continuous_subtype_val).mul
      ((EuclideanSpace.proj r₂).continuous.comp continuous_subtype_val)).mul
      ((EuclideanSpace.proj r₃).continuous.comp continuous_subtype_val)
  have hint : Integrable g ((Quadrature.sphereProbMeasure d).map negS) := by
    rw [hmap]
    exact hg_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : ∫ y, g y ∂(Quadrature.sphereProbMeasure d) =
      ∫ y, g (negS y) ∂(Quadrature.sphereProbMeasure d) := by
    have hm := integral_map hmeas hint.aestronglyMeasurable
    rwa [hmap] at hm
  have hneg : ∫ y, g (negS y) ∂(Quadrature.sphereProbMeasure d) =
      -∫ y, g y ∂(Quadrature.sphereProbMeasure d) := by
    have hpt (y : Quadrature.UnitSphere d) : g (negS y) = -g y := by
      simp only [g, negS, PiLp.neg_apply]; ring
    simp_rw [hpt, integral_neg]
  linarith

private lemma zmod_sum_two_ne_zero {n t : ℕ} {m : ℕ} {a : Fin m → ℤ}
    (hA : IsIndependent (ZMod n) t (Finset.univ.image fun i ↦ (a i : ZMod n)))
    (hinj : Function.Injective fun i ↦ (a i : ZMod n))
    (ht : 2 ≤ t) (i₁ i₂ : Fin m) (hi₁₂ : i₁ ≠ i₂) (ε₁ ε₂ : ℤ)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) :
    ((ε₁ * a i₁ + ε₂ * a i₂ : ℤ) : ZMod n) ≠ 0 := by
  classical
  let A := Finset.univ.image fun i ↦ (a i : ZMod n)
  let x₁ : A := ⟨(a i₁ : ZMod n), Finset.mem_image_of_mem _ (Finset.mem_univ i₁)⟩
  let x₂ : A := ⟨(a i₂ : ZMod n), Finset.mem_image_of_mem _ (Finset.mem_univ i₂)⟩
  have hx₁₂ : x₁ ≠ x₂ := fun h ↦ hi₁₂ (hinj (congrArg Subtype.val h))
  let c : A → ℤ := fun x ↦ if x = x₁ then ε₁ else if x = x₂ then ε₂ else 0
  have hc_norm : ∑ x : A, (c x).natAbs ≤ t := by
    have ha1 : (c x₁).natAbs = 1 := by rcases hε₁ with rfl | rfl <;> simp [c]
    have ha2 : (c x₂).natAbs = 1 := by
      rcases hε₂ with rfl | rfl <;> simp [c, hx₁₂.symm]
    have hsum : ∑ x : A, (c x).natAbs = (c x₁).natAbs + (c x₂).natAbs := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₁),
        ← Finset.add_sum_erase (Finset.univ.erase x₁) _
          (Finset.mem_erase.mpr ⟨hx₁₂.symm, Finset.mem_univ x₂⟩)]
      have h0 : ∑ x ∈ (Finset.univ.erase x₁).erase x₂, (c x).natAbs = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
          have hx2 := (Finset.mem_erase.mp hx).1
          simp [c, hx1, hx2]
      rw [h0, add_zero]
    rw [hsum, ha1, ha2]; exact ht
  intro h0
  have hsum_z : ∑ x : A, c x • (x : ZMod n) = 0 := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x₁),
      ← Finset.add_sum_erase (Finset.univ.erase x₁) _
        (Finset.mem_erase.mpr ⟨hx₁₂.symm, Finset.mem_univ x₂⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase x₁).erase x₂, c x • (x : ZMod n) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hx1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hx2 := (Finset.mem_erase.mp hx).1
        simp [c, hx1, hx2]
    have h1 : c x₁ = ε₁ := by simp [c]
    have h2 : c x₂ = ε₂ := by simp [c, hx₁₂.symm]
    rw [hrest, add_zero, h1, h2]
    push_cast at h0
    simpa [x₁, x₂, zsmul_eq_mul, add_assoc] using h0
  have hc0 := hA c hsum_z hc_norm x₁
  simp only [c, ↓reduceIte] at hc0
  rcases hε₁ with rfl | rfl <;> omega

private lemma zmod_sum_three_ne_zero {n t : ℕ} {m : ℕ} {a : Fin m → ℤ}
    (hA : IsIndependent (ZMod n) t (Finset.univ.image fun i ↦ (a i : ZMod n)))
    (ht : 3 ≤ t) (i₁ i₂ i₃ : Fin m) (ε₁ ε₂ ε₃ : ℤ)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hε₃ : ε₃ = 1 ∨ ε₃ = -1) :
    ((ε₁ * a i₁ + ε₂ * a i₂ + ε₃ * a i₃ : ℤ) : ZMod n) ≠ 0 := by
  classical
  let A := Finset.univ.image fun i ↦ (a i : ZMod n)
  let x₁ : A := ⟨(a i₁ : ZMod n), Finset.mem_image_of_mem _ (Finset.mem_univ i₁)⟩
  let x₂ : A := ⟨(a i₂ : ZMod n), Finset.mem_image_of_mem _ (Finset.mem_univ i₂)⟩
  let x₃ : A := ⟨(a i₃ : ZMod n), Finset.mem_image_of_mem _ (Finset.mem_univ i₃)⟩
  let c : A → ℤ := fun x ↦
    (if x = x₁ then ε₁ else 0) + (if x = x₂ then ε₂ else 0) + (if x = x₃ then ε₃ else 0)
  have hc_norm : ∑ x : A, (c x).natAbs ≤ t := by
    have hpt (x : A) : (c x).natAbs ≤
        (if x = x₁ then 1 else 0) + (if x = x₂ then 1 else 0) + (if x = x₃ then 1 else 0) := by
      have ha1 : (if x = x₁ then ε₁ else 0).natAbs = if x = x₁ then 1 else 0 := by
        rcases hε₁ with rfl | rfl <;> split_ifs <;> simp
      have ha2 : (if x = x₂ then ε₂ else 0).natAbs = if x = x₂ then 1 else 0 := by
        rcases hε₂ with rfl | rfl <;> split_ifs <;> simp
      have ha3 : (if x = x₃ then ε₃ else 0).natAbs = if x = x₃ then 1 else 0 := by
        rcases hε₃ with rfl | rfl <;> split_ifs <;> simp
      dsimp [c]; omega
    calc
      ∑ x : A, (c x).natAbs ≤ ∑ x : A, ((if x = x₁ then 1 else 0) +
          (if x = x₂ then 1 else 0) + (if x = x₃ then 1 else 0)) :=
        Finset.sum_le_sum fun x _ ↦ hpt x
      _ = 3 := by simp [Finset.sum_add_distrib, Finset.sum_ite_eq']
      _ ≤ t := ht
  intro h0
  have hsum_z : ∑ x : A, c x • (x : ZMod n) = 0 := by
    have hite (b : A) (ε : ℤ) :
        (∑ x : A, (if x = b then ε else 0) • (x : ZMod n)) = ε • (b : ZMod n) := by
      rw [Finset.sum_eq_single b (fun x _ hx ↦ by simp [hx])
        (fun hm ↦ False.elim (hm (Finset.mem_univ b)))]
      simp
    simp only [c, add_smul, Finset.sum_add_distrib, hite]
    push_cast at h0
    simpa [x₁, x₂, x₃, zsmul_eq_mul] using h0
  have hzero : ∑ x : A, c x = 0 := Finset.sum_eq_zero fun x _ ↦ hA c hsum_z hc_norm x
  have hodd : ∑ x : A, c x = ε₁ + ε₂ + ε₃ := by
    simp [c, Finset.sum_add_distrib, Finset.sum_ite_eq']
  rw [hodd] at hzero
  omega

/-- If `1 ≤ t ≤ 3`, `d` is odd, `n ≥ 1`, and `A = {a₁, ..., a_m}` is `t`-independent in `ZMod n`
(with pairwise distinct residues modulo `n` when `2 ≤ t`), then `torusDesignPoint hd n a` is a
spherical `t`-design on `S^d`. -/
theorem isSphericalDesign_torusDesignPoint_of_le_three
    {t d n : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) (hd : Odd d) (hn : 1 ≤ n)
    (a : Fin ((d + 1) / 2) → ℤ)
    (hA : IsIndependent (ZMod n) t (Finset.univ.image fun i ↦ (a i : ZMod n)))
    (hinj : 2 ≤ t → Function.Injective fun i ↦ (a i : ZMod n)) :
    Quadrature.IsSphericalDesign d t (torusDesignPoint hd n a) := by
  classical
  let m := (d + 1) / 2
  have hd_eq : d + 1 = 2 * m := by rcases id hd with ⟨k, hk⟩; dsimp [m]; omega
  have hm_pos : 1 ≤ m := by dsimp [m]; omega
  have hm_real_pos : (0 : ℝ) < m := by exact_mod_cast hm_pos
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hA1 : IsIndependent (ZMod n) 1 (Finset.univ.image fun i ↦ (a i : ZMod n)) := hA.anti ht1
  have ha_ne0 (i : Fin m) : (a i : ZMod n) ≠ 0 := fun h0 ↦
    hA1.zero_notMem le_rfl (h0 ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i))
  rw [Quadrature.isSphericalDesign_iff]
  refine ⟨hn, fun P hP ↦ ?_⟩
  have has : P = ∑ s ∈ P.support, P.coeff s • monomial s (1 : ℝ) := by
    conv_lhs => rw [P.as_sum]
    exact Finset.sum_congr rfl fun s _ ↦ by simp [smul_monomial]
  have hterm (s : Fin (d + 1) →₀ ℕ) (hs : s ∈ P.support) :
      ∫ y, sphereEval (monomial s (1 : ℝ)) y ∂(Quadrature.sphereProbMeasure d) =
        (n : ℝ)⁻¹ * ∑ j : Fin n,
          sphereEval (monomial s (1 : ℝ)) (torusDesignPoint hd n a j) := by
    have hs_le : s.sum (fun _ e ↦ e) ≤ t := (le_totalDegree hs).trans hP
    obtain ⟨l, hlen, hsum⟩ := finsupp_eq_list_sum s
    have hlen_le : l.length ≤ 3 := hlen ▸ hs_le.trans ht3
    have hX_mon (r : Fin (d + 1)) : monomial (Finsupp.single r 1) (1 : ℝ) = X r := rfl
    rcases l with _ | ⟨r₁, _ | ⟨r₂, _ | ⟨r₃, _ | ⟨r₄, l'⟩⟩⟩⟩
    · have hs0 : s = 0 := by simpa using hsum
      rw [hs0, monomial_zero', map_one]
      simp [integral_const, hn_ne]
    · have hs1 : s = Finsupp.single r₁ 1 := by simpa using hsum
      rw [hs1, hX_mon]
      have hLHS : ∫ y, sphereEval (X r₁) y ∂(Quadrature.sphereProbMeasure d) = 0 := by
        simpa [sphereEval_apply] using integral_sphereEval_X_eq_zero d r₁
      have hRHS : ∑ j : Fin n, sphereEval (X r₁) (torusDesignPoint hd n a j) = 0 := by
        let i : Fin m := ⟨r₁.1 / 2, by omega⟩
        simp_rw [sphereEval_apply, eval_X, coe_torusDesignPoint_apply hd, torusDesignVec_apply hd]
        rw [← Finset.mul_sum]
        have ha0 : ((a i : ℤ) : ZMod n) ≠ 0 := ha_ne0 i
        by_cases hb : r₁.1 % 2 = 0
        · simp only [hb, ↓reduceIte]
          have hcos_eq :
              (∑ j : Fin n, Real.cos (2 * Real.pi * (a i : ℤ) * (j : ℝ) / n)) = 0 := by
            rw [sum_cos_two_pi_div_eq_zero n hn (a i),
              ite_eq_right_iff.mpr (fun h ↦ absurd h ha0)]
          have hcos_sum :
              ∑ j : Fin n, Real.cos (2 * Real.pi * (j : ℝ) * (a i : ℝ) / n) = 0 := by
            have hcongr (j : Fin n) :
                Real.cos (2 * Real.pi * (j : ℝ) * (a i : ℝ) / n) =
                  Real.cos (2 * Real.pi * (a i : ℤ) * (j : ℝ) / n) := by
              congr 1; ring
            simp_rw [hcongr]; exact hcos_eq
          change _ * ∑ j : Fin n, Real.cos (2 * Real.pi * (j : ℝ) * (a i : ℝ) / n) = 0
          rw [hcos_sum, mul_zero]
        · simp only [hb, ↓reduceIte]
          have hsin_eq := sum_sin_two_pi_div_eq_zero n hn (a i)
          have hsin_sum :
              ∑ j : Fin n, Real.sin (2 * Real.pi * (j : ℝ) * (a i : ℝ) / n) = 0 := by
            have hcongr (j : Fin n) :
                Real.sin (2 * Real.pi * (j : ℝ) * (a i : ℝ) / n) =
                  Real.sin (2 * Real.pi * (a i : ℤ) * (j : ℝ) / n) := by
              congr 1; ring
            simp_rw [hcongr]; exact hsin_eq
          change _ * ∑ j : Fin n, Real.sin (2 * Real.pi * (j : ℝ) * (a i : ℝ) / n) = 0
          rw [hsin_sum, mul_zero]
      rw [hLHS, hRHS, mul_zero]
    · have ht2 : 2 ≤ t := by simp only [List.length_cons, List.length_nil] at hlen; omega
      have hs2 : s = Finsupp.single r₁ 1 + Finsupp.single r₂ 1 := by simpa [add_assoc] using hsum
      have hmon : monomial s (1 : ℝ) = X r₁ * X r₂ := by
        rw [hs2, ← one_mul (1 : ℝ), ← monomial_mul_monomial, hX_mon, hX_mon]
      rw [hmon]
      let E := EuclideanSpace ℝ (Fin (d + 1))
      have hLHS : ∫ y, sphereEval (X r₁ * X r₂) y ∂(Quadrature.sphereProbMeasure d) =
          if r₁ = r₂ then (2 * m : ℝ)⁻¹ else 0 := by
        have heval (y : Quadrature.UnitSphere d) : sphereEval (X r₁ * X r₂) y =
            ⟪EuclideanSpace.single r₁ (1 : ℝ), (y : E)⟫ *
              ⟪EuclideanSpace.single r₂ (1 : ℝ), (y : E)⟫ := by
          simp [sphereEval_apply, EuclideanSpace.inner_single_left]
        simp_rw [heval, Quadrature.sphereProbMeasure_def,
          TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
          EuclideanSpace.inner_single_left, PiLp.single_apply,
          finrank_euclideanSpace_fin, hd_eq]
        split_ifs with h
        · simp
        · simp
      have hRHS_c : (∑ j : Fin n,
          (sphereEval (X r₁ * X r₂) (torusDesignPoint hd n a j) : ℂ)) =
          if r₁ = r₂ then (n : ℂ) * (2 * (m : ℂ))⁻¹ else 0 := by
        let i₁ : Fin m := ⟨r₁.1 / 2, by omega⟩
        let i₂ : Fin m := ⟨r₂.1 / 2, by omega⟩
        let u₁ := torusExpCoeff m (r₁.1 % 2)
        let u₂ := torusExpCoeff m (r₂.1 % 2)
        have hpt (j : Fin n) :
            (sphereEval (X r₁ * X r₂) (torusDesignPoint hd n a j) : ℂ) =
              u₁ 1 * u₂ 1 * omegaExp n (a i₁ + a i₂) j +
                u₁ 1 * u₂ (-1) * omegaExp n (a i₁ + -a i₂) j +
                u₁ (-1) * u₂ 1 * omegaExp n (-a i₁ + a i₂) j +
                u₁ (-1) * u₂ (-1) * omegaExp n (-a i₁ + -a i₂) j := by
          simp only [sphereEval_apply, eval_mul, eval_X, Complex.ofReal_mul]
          rw [ofReal_torusDesignPoint, ofReal_torusDesignPoint]
          dsimp only [u₁, u₂, i₁, i₂]
          simp_rw [omegaExp_add]
          ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_omegaExp hn]
        by_cases hi : i₁ = i₂
        · have hA2 := hA.anti ht2
          have ha2_ne0 : ((2 * a i₁ : ℤ) : ZMod n) ≠ 0 := by
            have hmem : ((a i₁ : ℤ) : ZMod n) ∈ Finset.univ.image fun i ↦ (a i : ZMod n) :=
              Finset.mem_image_of_mem _ (Finset.mem_univ i₁)
            have h2 := (isIndependent_two_iff.mp hA2).2.1 _ hmem
            push_cast at h2 ⊢
            simpa [two_nsmul, two_mul] using h2
          have ha12_p : ((a i₁ + a i₂ : ℤ) : ZMod n) ≠ 0 := by
            rw [← hi]; simpa [two_mul] using ha2_ne0
          have ha12_m : ((-a i₁ + -a i₂ : ℤ) : ZMod n) ≠ 0 := by
            have hneg : ((-a i₁ + -a i₂ : ℤ) : ZMod n) = -((2 * a i₁ : ℤ) : ZMod n) := by
              rw [← hi]; push_cast; ring
            rw [hneg]
            exact neg_ne_zero.mpr ha2_ne0
          have ha12_0 : ((a i₁ + -a i₂ : ℤ) : ZMod n) = 0 := by
            rw [← hi, add_neg_cancel, Int.cast_zero]
          have ha21_0 : ((-a i₁ + a i₂ : ℤ) : ZMod n) = 0 := by
            rw [← hi, neg_add_cancel, Int.cast_zero]
          simp only [ite_eq_right_iff.mpr (fun h ↦ absurd h ha12_p),
            ite_eq_right_iff.mpr (fun h ↦ absurd h ha12_m), ha12_0, ha21_0, ↓reduceIte,
            mul_zero, zero_add, add_zero]
          have hsqrt_ne : (Real.sqrt m : ℂ) ≠ 0 := by
            exact_mod_cast (Real.sqrt_pos.mpr hm_real_pos).ne'
          have hsqrt_sq : (Real.sqrt m : ℂ) ^ 2 = m := by
            rw [← Complex.ofReal_pow, Real.sq_sqrt hm_real_pos.le]; push_cast; rfl
          have hm_c : (m : ℂ) ≠ 0 := by exact_mod_cast hm_real_pos.ne'
          have hI : Complex.I ≠ 0 := Complex.I_ne_zero
          by_cases hr12 : r₁ = r₂
          · subst hr12
            simp only [↓reduceIte]
            by_cases hb : r₁.1 % 2 = 0
            · simp only [u₁, u₂, torusExpCoeff, hb, ↓reduceIte]
              field_simp [hsqrt_ne, hm_c]; rw [hsqrt_sq]; ring
            · simp only [u₁, u₂, torusExpCoeff, hb, ↓reduceIte, Int.cast_one, one_mul,
                Int.cast_neg, neg_mul]
              field_simp [hsqrt_ne, hI, hm_c]; rw [hsqrt_sq]; simp [Complex.I_sq]; ring
          · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr12)]
            have hmod : (r₁.1 % 2 = 0 ∧ r₂.1 % 2 ≠ 0) ∨ (r₁.1 % 2 ≠ 0 ∧ r₂.1 % 2 = 0) := by
              have hdiv : r₁.1 / 2 = r₂.1 / 2 := congrArg Fin.val hi
              have hne : r₁.1 ≠ r₂.1 := fun h ↦ hr12 (Fin.ext h)
              omega
            rcases hmod with ⟨hb1, hb2⟩ | ⟨hb1, hb2⟩ <;>
              simp only [u₁, u₂, torusExpCoeff, hb1, hb2, ↓reduceIte] <;> ring
        · have hr12 : r₁ ≠ r₂ := fun h ↦ hi (Fin.ext (by simp [i₁, i₂, h]))
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hr12)]
          have hz11 := zmod_sum_two_ne_zero hA (hinj ht2) ht2 i₁ i₂ hi 1 1
            (Or.inl rfl) (Or.inl rfl)
          have hz1n := zmod_sum_two_ne_zero hA (hinj ht2) ht2 i₁ i₂ hi 1 (-1)
            (Or.inl rfl) (Or.inr rfl)
          have hzn1 := zmod_sum_two_ne_zero hA (hinj ht2) ht2 i₁ i₂ hi (-1) 1
            (Or.inr rfl) (Or.inl rfl)
          have hznn := zmod_sum_two_ne_zero hA (hinj ht2) ht2 i₁ i₂ hi (-1) (-1)
            (Or.inr rfl) (Or.inr rfl)
          simp only [one_mul, neg_one_mul] at hz11 hz1n hzn1 hznn
          push_cast at hz11 hz1n hzn1 hznn
          simp [hz11, hz1n, hzn1, hznn]
      have hRHS_r : ∑ j : Fin n, sphereEval (X r₁ * X r₂) (torusDesignPoint hd n a j) =
          if r₁ = r₂ then (n : ℝ) * (2 * m : ℝ)⁻¹ else 0 := by
        apply Complex.ofReal_injective
        rw [Complex.ofReal_sum, hRHS_c]
        split_ifs <;> push_cast <;> simp
      rw [hLHS, hRHS_r]
      split_ifs
      · rw [← mul_assoc, inv_mul_cancel₀ hn_ne, one_mul]
      · simp
    · have ht3' : 3 ≤ t := by simp only [List.length_cons, List.length_nil] at hlen; omega
      have hs3 : s = Finsupp.single r₁ 1 + Finsupp.single r₂ 1 + Finsupp.single r₃ 1 := by
        simpa [add_assoc] using hsum
      have hmon : monomial s (1 : ℝ) = X r₁ * X r₂ * X r₃ := by
        rw [hs3, ← one_mul (1 : ℝ), ← monomial_mul_monomial, hX_mon r₃,
          ← one_mul (1 : ℝ), ← monomial_mul_monomial, hX_mon r₁, hX_mon r₂]
      rw [hmon]
      have hLHS : ∫ y, sphereEval (X r₁ * X r₂ * X r₃) y ∂(Quadrature.sphereProbMeasure d) = 0 := by
        simpa [sphereEval_apply, mul_assoc] using
          integral_sphereEval_X_mul_X_mul_X_eq_zero d r₁ r₂ r₃
      have hRHS_c : (∑ j : Fin n,
          (sphereEval (X r₁ * X r₂ * X r₃) (torusDesignPoint hd n a j) : ℂ)) = 0 := by
        let i₁ : Fin m := ⟨r₁.1 / 2, by omega⟩
        let i₂ : Fin m := ⟨r₂.1 / 2, by omega⟩
        let i₃ : Fin m := ⟨r₃.1 / 2, by omega⟩
        let u₁ := torusExpCoeff m (r₁.1 % 2)
        let u₂ := torusExpCoeff m (r₂.1 % 2)
        let u₃ := torusExpCoeff m (r₃.1 % 2)
        have hpt (j : Fin n) :
            (sphereEval (X r₁ * X r₂ * X r₃) (torusDesignPoint hd n a j) : ℂ) =
              u₁ 1 * u₂ 1 * u₃ 1 * omegaExp n (a i₁ + a i₂ + a i₃) j +
              u₁ 1 * u₂ 1 * u₃ (-1) * omegaExp n (a i₁ + a i₂ + -a i₃) j +
              u₁ 1 * u₂ (-1) * u₃ 1 * omegaExp n (a i₁ + -a i₂ + a i₃) j +
              u₁ 1 * u₂ (-1) * u₃ (-1) * omegaExp n (a i₁ + -a i₂ + -a i₃) j +
              u₁ (-1) * u₂ 1 * u₃ 1 * omegaExp n (-a i₁ + a i₂ + a i₃) j +
              u₁ (-1) * u₂ 1 * u₃ (-1) * omegaExp n (-a i₁ + a i₂ + -a i₃) j +
              u₁ (-1) * u₂ (-1) * u₃ 1 * omegaExp n (-a i₁ + -a i₂ + a i₃) j +
              u₁ (-1) * u₂ (-1) * u₃ (-1) * omegaExp n (-a i₁ + -a i₂ + -a i₃) j := by
          simp only [sphereEval_apply, eval_mul, eval_X, Complex.ofReal_mul]
          rw [ofReal_torusDesignPoint, ofReal_torusDesignPoint, ofReal_torusDesignPoint]
          dsimp only [u₁, u₂, u₃, i₁, i₂, i₃]
          simp_rw [omegaExp_add]
          ring
        simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, sum_omegaExp hn]
        have hne (ε₁ ε₂ ε₃ : ℤ) (h1 : ε₁ = 1 ∨ ε₁ = -1) (h2 : ε₂ = 1 ∨ ε₂ = -1)
            (h3 : ε₃ = 1 ∨ ε₃ = -1) :
            (if ((ε₁ * a i₁ + ε₂ * a i₂ + ε₃ * a i₃ : ℤ) : ZMod n) = 0 then (n : ℂ) else 0) = 0 :=
          ite_eq_right_iff.mpr fun h0 ↦
            absurd h0 (zmod_sum_three_ne_zero hA ht3' i₁ i₂ i₃ ε₁ ε₂ ε₃ h1 h2 h3)
        have hppp := hne 1 1 1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        have hppm := hne 1 1 (-1) (Or.inl rfl) (Or.inl rfl) (Or.inr rfl)
        have hpmp := hne 1 (-1) 1 (Or.inl rfl) (Or.inr rfl) (Or.inl rfl)
        have hpmm := hne 1 (-1) (-1) (Or.inl rfl) (Or.inr rfl) (Or.inr rfl)
        have hmpp := hne (-1) 1 1 (Or.inr rfl) (Or.inl rfl) (Or.inl rfl)
        have hmpm := hne (-1) 1 (-1) (Or.inr rfl) (Or.inl rfl) (Or.inr rfl)
        have hmmp := hne (-1) (-1) 1 (Or.inr rfl) (Or.inr rfl) (Or.inl rfl)
        have hmmm := hne (-1) (-1) (-1) (Or.inr rfl) (Or.inr rfl) (Or.inr rfl)
        simp only [one_mul, neg_one_mul] at hppp hppm hpmp hpmm hmpp hmpm hmmp hmmm
        rw [hppp, hppm, hpmp, hpmm, hmpp, hmpm, hmmp, hmmm]; ring
      have hRHS_r :
          ∑ j : Fin n, sphereEval (X r₁ * X r₂ * X r₃) (torusDesignPoint hd n a j) = 0 := by
        apply Complex.ofReal_injective; rw [Complex.ofReal_sum, hRHS_c, Complex.ofReal_zero]
      rw [hLHS, hRHS_r, mul_zero]
    · simp only [List.length_cons] at hlen_le; omega
  have hL : ∫ y, sphereEval P y ∂(Quadrature.sphereProbMeasure d) =
      ∑ s ∈ P.support, P.coeff s *
        ∫ y, sphereEval (monomial s (1 : ℝ)) y ∂(Quadrature.sphereProbMeasure d) := by
    conv_lhs => rw [has]
    simp only [map_sum, map_smul, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hint (s : Fin (d + 1) →₀ ℕ) :
        Integrable (fun y : Quadrature.UnitSphere d ↦
          P.coeff s * sphereEval (monomial s (1 : ℝ)) y) (Quadrature.sphereProbMeasure d) :=
      ((sphereEval (monomial s (1 : ℝ))).continuous.const_mul
        (P.coeff s)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum P.support fun s _ ↦ hint s]
    exact Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
  have hR : (n : ℝ)⁻¹ * ∑ j : Fin n, sphereEval P (torusDesignPoint hd n a j) =
      ∑ s ∈ P.support, P.coeff s *
        ((n : ℝ)⁻¹ * ∑ j : Fin n, sphereEval (monomial s (1 : ℝ)) (torusDesignPoint hd n a j)) := by
    conv_lhs => rw [has]
    simp only [map_sum, map_smul, ContinuousMap.coe_sum, ContinuousMap.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [← Finset.mul_sum]; ring
  rw [hL, hR]
  exact Finset.sum_congr rfl fun s hs ↦ by rw [hterm s hs]

/-- At $t = 1$, `1`-independence of the image $\{a_1, \dots, a_m\} \subseteq \mathbb{Z}_n$
implies `torusDesignPoint hd n a` is a spherical `1`-design on $S^d$ without distinctness modulo
$n$. -/
theorem isSphericalDesign_torusDesignPoint_one
    {d n : ℕ} (hd : Odd d) (hn : 1 ≤ n) (a : Fin ((d + 1) / 2) → ℤ)
    (hA : IsIndependent (ZMod n) 1 (Finset.univ.image fun i ↦ (a i : ZMod n))) :
    Quadrature.IsSphericalDesign d 1 (torusDesignPoint hd n a) :=
  isSphericalDesign_torusDesignPoint_of_le_three le_rfl (by omega) hd hn a hA (fun h ↦ by omega)

/-- Set-based counterpart of `isSphericalDesign_torusDesignPoint_of_le_three`: for `1 ≤ t ≤ 3`,
`torusDesignSet hd n a` is a spherical `t`-design on `S^d`. -/
theorem isSphericalDesignSet_torusDesignSet_of_le_three
    {t d n : ℕ} (ht1 : 1 ≤ t) (ht3 : t ≤ 3) (hd : Odd d) (hn : 1 ≤ n)
    (a : Fin ((d + 1) / 2) → ℤ)
    (hA : IsIndependent (ZMod n) t (Finset.univ.image fun i ↦ (a i : ZMod n)))
    (hinj : 2 ≤ t → Function.Injective fun i ↦ (a i : ZMod n)) :
    IsSphericalDesignSet d t (torusDesignSet hd n a) :=
  (isSphericalDesignSet_torusDesignSet_iff hd hn a).mpr
    (isSphericalDesign_torusDesignPoint_of_le_three ht1 ht3 hd hn a hA hinj)

/-! ### 3. Explicit Infinite Families (Corollary `\label{1,2,3}`, Repaired) -/

/-- There is no $1$-point spherical $1$-design on $S^d$. -/
theorem no_isSphericalDesign_one_of_eq_one (d : ℕ) :
    (¬ ∃ x : Fin 1 → Quadrature.UnitSphere d, Quadrature.IsSphericalDesign d 1 x) ∧
      (¬ ∃ X : Finset (Quadrature.UnitSphere d), IsSphericalDesignSet d 1 X ∧ #X = 1) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨X, hX, hc⟩ ↦ ?_⟩
  · have hb := card_ge_dgsBound_of_isSphericalDesign d 1 1 hx
    rw [dgsBound_one] at hb; omega
  · have hb := card_ge_dgsBound_of_isSphericalDesignSet d 1 hX
    rw [dgsBound_one, hc] at hb; omega

/-- For odd $d$ and $n \ge 2$, taking $a_i = 1$ gives an $n$-point spherical $1$-design $X_n(A)$
on $S^d$. -/
theorem isSphericalDesign_torus_one {d n : ℕ} (hd : Odd d) (hn : 2 ≤ n) :
    let a : Fin ((d + 1) / 2) → ℤ := fun _ ↦ 1
    Quadrature.IsSphericalDesign d 1 (torusDesignPoint hd n a) ∧
      IsSphericalDesignSet d 1 (torusDesignSet hd n a) ∧
      Function.Injective (torusDesignPoint hd n a) ∧
      #(torusDesignSet hd n a) = n := by
  have ⟨k, hkd⟩ := hd
  have hm_pos : 1 ≤ (d + 1) / 2 := by omega
  let a : Fin ((d + 1) / 2) → ℤ := fun _ ↦ 1
  have himg : (Finset.univ.image fun i : Fin ((d + 1) / 2) ↦ (a i : ZMod n)) = {1} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, a]
    exact ⟨fun ⟨_, h⟩ ↦ by simpa using h.symm, fun h ↦ ⟨⟨0, hm_pos⟩, by simp [h]⟩⟩
  have hind : IsIndependent (ZMod n) 1 (Finset.univ.image fun i ↦ (a i : ZMod n)) :=
    himg ▸ isIndependent_zmod_singleton_one (n := n) (t := 1) hn
  have hu := torusDesignPoint_injective_of_isUnit hd n (by omega) a ⟨0, hm_pos⟩
    (by simp [a])
  exact ⟨isSphericalDesign_torusDesignPoint_one hd (by omega) a hind,
    (isSphericalDesignSet_torusDesignSet_iff hd (by omega) a).mpr
      (isSphericalDesign_torusDesignPoint_one hd (by omega) a hind), hu.1, hu.2⟩

/-- For $n \le d + 1$, there is no $n$-point spherical $2$-design on $S^d$. -/
theorem no_isSphericalDesign_two_of_le {d n : ℕ} (hn : n ≤ d + 1) :
    (¬ ∃ x : Fin n → Quadrature.UnitSphere d, Quadrature.IsSphericalDesign d 2 x) ∧
      (¬ ∃ X : Finset (Quadrature.UnitSphere d), IsSphericalDesignSet d 2 X ∧ #X = n) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨X, hX, hc⟩ ↦ ?_⟩
  · have hb := card_ge_dgsBound_of_isSphericalDesign d 2 n hx
    rw [dgsBound_two] at hb; omega
  · have hb := card_ge_dgsBound_of_isSphericalDesignSet d 2 hX
    rw [dgsBound_two, hc] at hb; omega

/-- For odd $d$ and $n \ge d + 2$, taking $a_i = i + 1$ ($0 \le i < m$, i.e. $1, 2, \dots, m$)
gives an $n$-point spherical $2$-design on $S^d$. -/
theorem isSphericalDesign_torus_two {d n : ℕ} (hd : Odd d) (hn : d + 2 ≤ n) :
    let a : Fin ((d + 1) / 2) → ℤ := fun i ↦ (i.1 + 1 : ℕ)
    Quadrature.IsSphericalDesign d 2 (torusDesignPoint hd n a) ∧
      IsSphericalDesignSet d 2 (torusDesignSet hd n a) ∧
      Function.Injective (torusDesignPoint hd n a) ∧
      #(torusDesignSet hd n a) = n := by
  have ⟨k, hkd⟩ := hd
  have hm_eq : (d + 1) / 2 = k + 1 := by omega
  have hm_pos : 1 ≤ (d + 1) / 2 := by omega
  have : NeZero n := ⟨by omega⟩
  let a : Fin ((d + 1) / 2) → ℤ := fun i ↦ (i.1 + 1 : ℕ)
  have hinj : Function.Injective fun i ↦ (a i : ZMod n) := fun i₁ i₂ h ↦ by
    have h1 : i₁.1 + 1 < n := by omega
    have h2 : i₂.1 + 1 < n := by omega
    have hval := congrArg ZMod.val (by simpa [a] using h :
      ((i₁.1 + 1 : ℕ) : ZMod n) = ((i₂.1 + 1 : ℕ) : ZMod n))
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact Fin.ext (by omega)
  have hind : IsIndependent (ZMod n) 2 (Finset.univ.image fun i ↦ (a i : ZMod n)) := by
    rw [isIndependent_two_iff]
    have hmem_bnd : ∀ z ∈ Finset.univ.image (fun i : Fin ((d + 1) / 2) ↦ (a i : ZMod n)),
        1 ≤ z.val ∧ z.val ≤ (d + 1) / 2 := fun z hz ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      have hlt : i.1 + 1 < n := by omega
      have hv : ((a i : ℤ) : ZMod n).val = i.1 + 1 := by
        simpa [a] using ZMod.val_natCast_of_lt hlt
      rw [hv]; exact ⟨by omega, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · intro h0; have := hmem_bnd 0 h0; simp at this
    · intro z hz h2z
      have hb := hmem_bnd z hz
      have hdvd : n ∣ 2 * z.val := by
        rw [← ZMod.natCast_eq_zero_iff]; simpa [two_nsmul, two_mul] using h2z
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
    · rw [Finset.disjoint_left]; intro z hz₁ hz₂
      obtain ⟨w, hw, hzw⟩ := Finset.mem_image.mp hz₂
      have hb1 := hmem_bnd z hz₁
      have hb2 := hmem_bnd w hw
      have hdvd : n ∣ z.val + w.val := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast; rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
        exact eq_neg_iff_add_eq_zero.mp hzw.symm
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) hdvd
  have hdes := isSphericalDesign_torusDesignPoint_of_le_three (by omega) (by omega) hd (by omega)
    a hind (fun _ ↦ hinj)
  have hu := torusDesignPoint_injective_of_isUnit hd n (by omega) a ⟨0, hm_pos⟩
    (by simp [a])
  exact ⟨hdes, (isSphericalDesignSet_torusDesignSet_iff hd (by omega) a).mpr hdes, hu.1, hu.2⟩

/-- For $n \le 2 d + 1$, there is no $n$-point spherical $3$-design on $S^d$. -/
theorem no_isSphericalDesign_three_of_le {d n : ℕ} (hn : n ≤ 2 * d + 1) :
    (¬ ∃ x : Fin n → Quadrature.UnitSphere d, Quadrature.IsSphericalDesign d 3 x) ∧
      (¬ ∃ X : Finset (Quadrature.UnitSphere d), IsSphericalDesignSet d 3 X ∧ #X = n) := by
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun ⟨X, hX, hc⟩ ↦ ?_⟩
  · have hb := card_ge_dgsBound_of_isSphericalDesign d 3 n hx
    rw [dgsBound_three] at hb; omega
  · have hb := card_ge_dgsBound_of_isSphericalDesignSet d 3 hX
    rw [dgsBound_three, hc] at hb; omega

/-- For odd $d$ and even $n \ge 2 d + 2$, taking $a_i = 2 i - 1$ for $1 \le i \le m$ (0-indexed
`2 * i.1 + 1`, i.e. $1, 3, \dots, 2 m - 1$) gives an $n$-point spherical $3$-design on $S^d$. -/
theorem isSphericalDesign_torus_three_even {d n : ℕ} (hd : Odd d) (hev : Even n)
    (hn : 2 * d + 2 ≤ n) :
    let a : Fin ((d + 1) / 2) → ℤ := fun i ↦ (2 * i.1 + 1 : ℕ)
    Quadrature.IsSphericalDesign d 3 (torusDesignPoint hd n a) ∧
      IsSphericalDesignSet d 3 (torusDesignSet hd n a) ∧
      Function.Injective (torusDesignPoint hd n a) ∧
      #(torusDesignSet hd n a) = n := by
  have ⟨k, hkd⟩ := hd
  have hm_pos : 1 ≤ (d + 1) / 2 := by omega
  have : NeZero n := ⟨by omega⟩
  let a : Fin ((d + 1) / 2) → ℤ := fun i ↦ (2 * i.1 + 1 : ℕ)
  have hinj : Function.Injective fun i ↦ (a i : ZMod n) := fun i₁ i₂ h ↦ by
    have h1 : 2 * i₁.1 + 1 < n := by omega
    have h2 : 2 * i₂.1 + 1 < n := by omega
    have hval := congrArg ZMod.val (by simpa [a] using h :
      ((2 * i₁.1 + 1 : ℕ) : ZMod n) = ((2 * i₂.1 + 1 : ℕ) : ZMod n))
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact Fin.ext (by omega)
  have hsub : (Finset.univ.image fun i : Fin ((d + 1) / 2) ↦ (a i : ZMod n)) ⊆ oddLtHalfSet n := by
    intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [oddLtHalfSet_def]; refine Finset.mem_image.mpr ⟨2 * i.1 + 1, ?_, by simp [a]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  have hind : IsIndependent (ZMod n) 3 (Finset.univ.image fun i ↦ (a i : ZMod n)) :=
    (isIndependent_oddLtHalfSet (n := n) hev).subset hsub
  have hdes := isSphericalDesign_torusDesignPoint_of_le_three (by omega) le_rfl hd (by omega)
    a hind (fun _ ↦ hinj)
  have hu := torusDesignPoint_injective_of_isUnit hd n (by omega) a ⟨0, hm_pos⟩ (by simp [a])
  exact ⟨hdes, (isSphericalDesignSet_torusDesignSet_iff hd (by omega) a).mpr hdes, hu.1, hu.2⟩

/-- For odd $d$ and $n \ge 3 d + 3$, taking $a_i = 2 i - 1$ for $1 \le i \le m$ (0-indexed
`2 * i.1 + 1`, i.e. $1, 3, \dots, 2 m - 1$) gives an $n$-point spherical $3$-design on $S^d$. -/
theorem isSphericalDesign_torus_three_odd {d n : ℕ} (hd : Odd d) (hn : 3 * d + 3 ≤ n) :
    let a : Fin ((d + 1) / 2) → ℤ := fun i ↦ (2 * i.1 + 1 : ℕ)
    Quadrature.IsSphericalDesign d 3 (torusDesignPoint hd n a) ∧
      IsSphericalDesignSet d 3 (torusDesignSet hd n a) ∧
      Function.Injective (torusDesignPoint hd n a) ∧
      #(torusDesignSet hd n a) = n := by
  have ⟨k, hkd⟩ := hd
  have hm_pos : 1 ≤ (d + 1) / 2 := by omega
  have : NeZero n := ⟨by omega⟩
  let a : Fin ((d + 1) / 2) → ℤ := fun i ↦ (2 * i.1 + 1 : ℕ)
  have hinj : Function.Injective fun i ↦ (a i : ZMod n) := fun i₁ i₂ h ↦ by
    have h1 : 2 * i₁.1 + 1 < n := by omega
    have h2 : 2 * i₂.1 + 1 < n := by omega
    have hval := congrArg ZMod.val (by simpa [a] using h :
      ((2 * i₁.1 + 1 : ℕ) : ZMod n) = ((2 * i₂.1 + 1 : ℕ) : ZMod n))
    rw [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hval
    exact Fin.ext (by omega)
  have hsub : (Finset.univ.image fun i : Fin ((d + 1) / 2) ↦ (a i : ZMod n)) ⊆ oddLtThirdSet n := by
    intro z hz; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    rw [oddLtThirdSet_def]; refine Finset.mem_image.mpr ⟨2 * i.1 + 1, ?_, by simp [a]⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  have hind : IsIndependent (ZMod n) 3 (Finset.univ.image fun i ↦ (a i : ZMod n)) :=
    (isIndependent_oddLtThirdSet (n := n)).subset hsub
  have hdes := isSphericalDesign_torusDesignPoint_of_le_three (by omega) le_rfl hd (by omega)
    a hind (fun _ ↦ hinj)
  have hu := torusDesignPoint_injective_of_isUnit hd n (by omega) a ⟨0, hm_pos⟩ (by simp [a])
  exact ⟨hdes, (isSphericalDesignSet_torusDesignSet_iff hd (by omega) a).mpr hdes, hu.1, hu.2⟩

/-- For odd $d$ and $n \ge 1$ with a divisor $p \equiv 5 \pmod 6$, any $(d + 1) / 2$ distinct
elements of `fiveModSixSet n p` give a spherical $3$-design on $S^d$. -/
theorem isSphericalDesign_torus_of_subset_fiveModSixSet {d n p : ℕ} (hd : Odd d) (hn : 1 ≤ n)
    (hdvd : p ∣ n) (hp6 : p % 6 = 5) (a : Fin ((d + 1) / 2) → ℤ)
    (hinj : Function.Injective fun i ↦ (a i : ZMod n))
    (hsub : ∀ i, (a i : ZMod n) ∈ fiveModSixSet n p) :
    Quadrature.IsSphericalDesign d 3 (torusDesignPoint hd n a) ∧
      IsSphericalDesignSet d 3 (torusDesignSet hd n a) := by
  have : NeZero n := ⟨by omega⟩
  have hsub_fin : (Finset.univ.image fun i ↦ (a i : ZMod n)) ⊆ fiveModSixSet n p := fun z hz ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz; exact hsub i
  have hind : IsIndependent (ZMod n) 3 (Finset.univ.image fun i ↦ (a i : ZMod n)) :=
    (isIndependent_fiveModSixSet (n := n) hdvd hp6).subset hsub_fin
  have hdes := isSphericalDesign_torusDesignPoint_of_le_three (by omega) le_rfl hd hn a hind
    (fun _ ↦ hinj)
  exact ⟨hdes, (isSphericalDesignSet_torusDesignSet_iff hd hn a).mpr hdes⟩

/-- Existence of an $n$-point $3$-design on $S^d$ via `fiveModSixSet n p` whenever
$p \mid n$, $p \equiv 5 \pmod 6$, and $\frac{p}{p + 1}(3 d + 3) \le n$. -/
theorem exists_torus_three_design_of_dvd_fiveModSix {d n p : ℕ} (hd : Odd d) (hn : 1 ≤ n)
    (hdvd : p ∣ n) (hp6 : p % 6 = 5)
    (hbound : (p : ℝ) / ((p : ℝ) + 1) * (3 * (d : ℝ) + 3) ≤ (n : ℝ)) :
    ∃ a : Fin ((d + 1) / 2) → ℤ,
      (∀ i, (a i : ZMod n) ∈ fiveModSixSet n p) ∧
      Quadrature.IsSphericalDesign d 3 (torusDesignPoint hd n a) ∧
      IsSphericalDesignSet d 3 (torusDesignSet hd n a) ∧
      Function.Injective (torusDesignPoint hd n a) ∧
      #(torusDesignSet hd n a) = n := by
  classical
  have : NeZero n := ⟨by omega⟩
  let m := (d + 1) / 2
  have ⟨k, hkd⟩ := hd
  have hm_eq : m = k + 1 := by dsimp [m]; omega
  have hp5 : 5 ≤ p := by omega
  have hp1_pos : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hnat_bnd : p * (3 * d + 3) ≤ n * (p + 1) := by
    have hr := (div_le_iff₀ hp1_pos).mp <| by
      simpa [div_mul_eq_mul_div] using hbound
    have hr' : ((p * (3 * d + 3) : ℕ) : ℝ) ≤ ((n * (p + 1) : ℕ) : ℝ) := by
      push_cast; linarith
    exact_mod_cast hr'
  have hm_le : m ≤ #(fiveModSixSet n p) := by
    rw [card_fiveModSixSet hdvd hp6]
    have h6p : 6 * p * ((n / p) * ((p + 1) / 6)) = (p * (n / p)) * (6 * ((p + 1) / 6)) := by ring
    have hp_mul : p * (n / p) = n := Nat.mul_div_cancel' hdvd
    have hp1_mul : 6 * ((p + 1) / 6) = p + 1 := by omega
    rw [hp_mul, hp1_mul] at h6p
    have hm2 : 2 * m = d + 1 := by dsimp [m]; omega
    have hm6p : 6 * p * m = p * (3 * d + 3) := by
      rw [show 6 * p * m = p * (3 * (2 * m)) by ring, hm2]; ring
    nlinarith
  have h1_mem : (1 : ZMod n) ∈ fiveModSixSet n p := by
    rw [fiveModSixSet_def]; refine Finset.mem_image.mpr ⟨(0, 0), ?_, by simp⟩
    have hnp_pos : 0 < n / p := Nat.div_pos (Nat.le_of_dvd hn hdvd) (by omega)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hnp_pos, Finset.mem_range.mpr (by omega)⟩
  let R := (fiveModSixSet n p).erase (1 : ZMod n)
  have hm1_le : m - 1 ≤ #R := by
    rw [Finset.card_erase_of_mem h1_mem]; omega
  obtain ⟨S₀, hS₀_sub, hS₀_card⟩ := Finset.exists_subset_card_eq hm1_le
  let S : Finset (ZMod n) := insert (1 : ZMod n) S₀
  have h1_nmem : (1 : ZMod n) ∉ S₀ := fun h ↦ (Finset.mem_erase.mp (hS₀_sub h)).1 rfl
  have hS_sub : S ⊆ fiveModSixSet n p :=
    Finset.insert_subset h1_mem (hS₀_sub.trans (Finset.erase_subset _ _))
  have hS_card : #S = m := by rw [Finset.card_insert_of_notMem h1_nmem, hS₀_card]; omega
  let e : Fin m ≃ S := (S.equivFin.trans (finCongr hS_card)).symm
  let a : Fin m → ℤ := fun i ↦ ((e i : ZMod n).val : ℤ)
  have hmod (i : Fin m) : (a i : ZMod n) = (e i : ZMod n) := by
    dsimp only [a]; rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hinj : Function.Injective fun i ↦ (a i : ZMod n) := fun i₁ i₂ h ↦ by
    dsimp only at h
    rw [hmod, hmod] at h; exact e.injective (Subtype.ext h)
  have hsub (i : Fin m) : (a i : ZMod n) ∈ fiveModSixSet n p := hmod i ▸ hS_sub (e i).2
  obtain ⟨hdes, hset⟩ := isSphericalDesign_torus_of_subset_fiveModSixSet hd hn hdvd hp6 a hinj hsub
  let i₀ : Fin m := e.symm ⟨1, Finset.mem_insert_self _ _⟩
  have hu := torusDesignPoint_injective_of_isUnit hd n hn a i₀ (by
    rw [hmod i₀]; change IsUnit ((e (e.symm ⟨1, _⟩) : ZMod n)); simp)
  exact ⟨a, hsub, hdes, hset, hu.1, hu.2⟩

/-! ### 4. Compiling Counterexamples for Source Discrepancies (`README.md#formalization-notes`) -/

/-- Counterexample without distinctness modulo `n`: for `d = 3`, `n = 5`, `t = 2`, and
`a = ![1, 1]`, the image `{1} ⊆ ZMod 5` is `2`-independent, yet `torusDesignPoint`
(`X_5(![1, 1])`) is not a spherical `2`-design on `S^3`. -/
theorem erratum_connect_counterexample :
    let a : Fin ((3 + 1) / 2) → ℤ := ![1, 1]
    IsIndependent (ZMod 5) 2 (Finset.univ.image fun i ↦ (a i : ZMod 5)) ∧
      ¬ Quadrature.IsSphericalDesign 3 2 (torusDesignPoint (by decide : Odd 3) 5 a) ∧
      ¬ IsSphericalDesignSet 3 2 (torusDesignSet (by decide : Odd 3) 5 a) := by
  let a : Fin ((3 + 1) / 2) → ℤ := ![1, 1]
  have himg : (Finset.univ.image fun i : Fin ((3 + 1) / 2) ↦ (a i : ZMod 5)) = {1} := by
    ext x; simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact hi.symm, fun h ↦ ⟨0, by simp [a, h]⟩⟩
  have hind : IsIndependent (ZMod 5) 2 (Finset.univ.image fun i ↦ (a i : ZMod 5)) :=
    himg ▸ isIndependent_zmod_singleton_one (n := 5) (t := 2) (by omega)
  let P : MvPolynomial (Fin 4) ℝ := (X 0 - X 2) ^ 2
  have hP_deg : P.totalDegree ≤ 2 := by
    refine (totalDegree_pow _ 2).trans ?_
    have hsub : (X 0 - X 2 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))
    omega
  have hP_int : ∫ y, sphereEval P y ∂(Quadrature.sphereProbMeasure 3) = 1 / 2 := by
    let E := EuclideanSpace ℝ (Fin 4)
    have hev (y : Quadrature.UnitSphere 3) : sphereEval P y =
        ⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ * ⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ -
          2 * (⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ *
            ⟪EuclideanSpace.single 2 (1 : ℝ), (y : E)⟫) +
          ⟪EuclideanSpace.single 2 (1 : ℝ), (y : E)⟫ *
            ⟪EuclideanSpace.single 2 (1 : ℝ), (y : E)⟫ := by
      simp [P, sphereEval_apply, EuclideanSpace.inner_single_left]; ring
    have hint (r₁ r₂ : Fin 4) : Integrable (fun y : Quadrature.UnitSphere 3 ↦
        ⟪EuclideanSpace.single r₁ (1 : ℝ), (y : E)⟫ *
          ⟪EuclideanSpace.single r₂ (1 : ℝ), (y : E)⟫) (Quadrature.sphereProbMeasure 3) :=
      ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint1 : Integrable (fun y : Quadrature.UnitSphere 3 ↦
        ⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ * ⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ -
          2 * (⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ *
            ⟪EuclideanSpace.single 2 (1 : ℝ), (y : E)⟫)) (Quadrature.sphereProbMeasure 3) :=
      (hint 0 0).sub ((hint 0 2).const_mul 2)
    simp_rw [hev]
    rw [integral_add hint1 (hint 2 2), integral_sub (hint 0 0) ((hint 0 2).const_mul 2),
      integral_const_mul]
    simp_rw [Quadrature.sphereProbMeasure_def,
      TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      EuclideanSpace.inner_single_left, PiLp.single_apply, finrank_euclideanSpace_fin]
    norm_num
  have hP_sum : ∑ j : Fin 5, sphereEval P (torusDesignPoint (by decide : Odd 3) 5 a j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [P, map_pow, map_sub, ContinuousMap.coe_pow, ContinuousMap.coe_sub, Pi.pow_apply,
      Pi.sub_apply, sphereEval_apply, eval_X, coe_torusDesignPoint_apply, torusDesignVec_apply]
    have ha0 : a 0 = 1 := rfl
    have ha1 : a 1 = 1 := rfl
    rw [show (⟨(0 : Fin 4).1 / 2, by decide⟩ : Fin 2) = 0 by rfl,
      show (⟨(2 : Fin 4).1 / 2, by decide⟩ : Fin 2) = 1 by rfl, ha0, ha1]
    simp
  have hno : ¬ Quadrature.IsSphericalDesign 3 2 (torusDesignPoint (by decide : Odd 3) 5 a) := by
    intro hdes
    have heq := (Quadrature.isSphericalDesign_iff 3 2 _).mp hdes |>.2 P hP_deg
    rw [hP_int, hP_sum, mul_zero] at heq
    norm_num at heq
  exact ⟨hind, hno, fun hs ↦
    hno ((isSphericalDesignSet_torusDesignSet_iff (by decide) (by omega) a).mp hs)⟩

/-- Distinct-integer counterexample (`a = ![1, 6]`) when residues modulo `n` collide: `a` is
injective over `ℤ` and its image `{1} ⊆ ZMod 5` is `2`-independent, yet `X_5(![1, 6])` is not a
spherical `2`-design on `S^3`. -/
theorem erratum_connect_injective_int_counterexample :
    let a : Fin ((3 + 1) / 2) → ℤ := ![1, 6]
    Function.Injective a ∧
      IsIndependent (ZMod 5) 2 (Finset.univ.image fun i ↦ (a i : ZMod 5)) ∧
      ¬ Quadrature.IsSphericalDesign 3 2 (torusDesignPoint (by decide : Odd 3) 5 a) ∧
      ¬ IsSphericalDesignSet 3 2 (torusDesignSet (by decide : Odd 3) 5 a) := by
  let a : Fin ((3 + 1) / 2) → ℤ := ![1, 6]
  let a₀ : Fin ((3 + 1) / 2) → ℤ := ![1, 1]
  have hinj : Function.Injective a := by
    intro i j hij; by_contra hne; revert hij hne; fin_cases i <;> fin_cases j <;> decide
  have hmod : (fun i : Fin ((3 + 1) / 2) ↦ (a i : ZMod 5)) =
      fun i ↦ (a₀ i : ZMod 5) := by
    ext i; fin_cases i <;> decide
  have hpt : torusDesignPoint (by decide : Odd 3) 5 a =
      torusDesignPoint (by decide : Odd 3) 5 a₀ := by
    funext j; apply Subtype.ext; ext r
    have h6 : 2 * Real.pi * (j : ℝ) * 6 / 5 =
        2 * Real.pi * (j : ℝ) * 1 / 5 + ((j.val : ℤ) : ℝ) * (2 * Real.pi) := by
      push_cast; ring
    rw [coe_torusDesignPoint_apply, torusDesignVec_apply,
      coe_torusDesignPoint_apply, torusDesignVec_apply]
    congr 1
    fin_cases r
    · rfl
    · rfl
    · dsimp [a, a₀]; push_cast; rw [h6, Real.cos_add_int_mul_two_pi]
    · dsimp [a, a₀]; push_cast; rw [h6, Real.sin_add_int_mul_two_pi]
  have hset : torusDesignSet (by decide : Odd 3) 5 a =
      torusDesignSet (by decide : Odd 3) 5 a₀ := by
    rw [torusDesignSet_def, torusDesignSet_def, hpt]
  obtain ⟨hind₀, hno₀, hnoset₀⟩ := erratum_connect_counterexample
  exact ⟨hinj, hmod ▸ hind₀, hpt ▸ hno₀, hset ▸ hnoset₀⟩

/-- Even-$n$ counterexample for `a_i = 2i + 1` ($1 \le i \le m$): at `d = 3` (`m = 2`) and
`n = 8 = 2d + 2`, `a = ![3, 5]` does not yield a spherical `3`-design on `S^3`. -/
theorem erratum_cor18_even_counterexample :
    let a : Fin ((3 + 1) / 2) → ℤ := fun i ↦ (2 * (i.1 + 1) + 1 : ℕ)
    ¬ Quadrature.IsSphericalDesign 3 3 (torusDesignPoint (by decide : Odd 3) 8 a) ∧
      ¬ IsSphericalDesignSet 3 3 (torusDesignSet (by decide : Odd 3) 8 a) := by
  let a : Fin ((3 + 1) / 2) → ℤ := fun i ↦ (2 * (i.1 + 1) + 1 : ℕ)
  let P : MvPolynomial (Fin 4) ℝ := (X 0 - X 2) ^ 2
  have hP_deg : P.totalDegree ≤ 3 := by
    refine (totalDegree_pow _ 2).trans ?_
    have hsub : (X 0 - X 2 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 :=
      (totalDegree_sub _ _).trans (max_le (by simp [totalDegree_X]) (by simp [totalDegree_X]))
    omega
  have hP_int : ∫ y, sphereEval P y ∂(Quadrature.sphereProbMeasure 3) = 1 / 2 := by
    let E := EuclideanSpace ℝ (Fin 4)
    have hev (y : Quadrature.UnitSphere 3) : sphereEval P y =
        ⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ * ⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ -
          2 * (⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ *
            ⟪EuclideanSpace.single 2 (1 : ℝ), (y : E)⟫) +
          ⟪EuclideanSpace.single 2 (1 : ℝ), (y : E)⟫ *
            ⟪EuclideanSpace.single 2 (1 : ℝ), (y : E)⟫ := by
      simp [P, sphereEval_apply, EuclideanSpace.inner_single_left]; ring
    have hint (r₁ r₂ : Fin 4) : Integrable (fun y : Quadrature.UnitSphere 3 ↦
        ⟪EuclideanSpace.single r₁ (1 : ℝ), (y : E)⟫ *
          ⟪EuclideanSpace.single r₂ (1 : ℝ), (y : E)⟫) (Quadrature.sphereProbMeasure 3) :=
      ((continuous_const.inner continuous_subtype_val).mul
        (continuous_const.inner continuous_subtype_val)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hint1 : Integrable (fun y : Quadrature.UnitSphere 3 ↦
        ⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ * ⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ -
          2 * (⟪EuclideanSpace.single 0 (1 : ℝ), (y : E)⟫ *
            ⟪EuclideanSpace.single 2 (1 : ℝ), (y : E)⟫)) (Quadrature.sphereProbMeasure 3) :=
      (hint 0 0).sub ((hint 0 2).const_mul 2)
    simp_rw [hev]
    rw [integral_add hint1 (hint 2 2), integral_sub (hint 0 0) ((hint 0 2).const_mul 2),
      integral_const_mul]
    simp_rw [Quadrature.sphereProbMeasure_def,
      TauCeti.Probability.integral_inner_mul_inner_uniformSphereMeasure,
      EuclideanSpace.inner_single_left, PiLp.single_apply, finrank_euclideanSpace_fin]
    norm_num
  have hP_sum : ∑ j : Fin 8, sphereEval P (torusDesignPoint (by decide : Odd 3) 8 a j) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    simp only [P, map_pow, map_sub, ContinuousMap.coe_pow, ContinuousMap.coe_sub, Pi.pow_apply,
      Pi.sub_apply, sphereEval_apply, eval_X, coe_torusDesignPoint_apply, torusDesignVec_apply]
    have ha0 : (a ⟨(0 : Fin 4).1 / 2, by decide⟩ : ℝ) = 3 := by simp [a]
    have ha1 : (a ⟨(2 : Fin 4).1 / 2, by decide⟩ : ℝ) = 5 := by simp [a]
    have hm0 : (0 : Fin 4).1 % 2 = 0 := rfl
    have hm2 : (2 : Fin 4).1 % 2 = 0 := rfl
    simp only [hm0, hm2, ↓reduceIte, ha0, ha1]
    push_cast
    have hcos : Real.cos (2 * Real.pi * (j : ℝ) * 5 / 8) =
        Real.cos (2 * Real.pi * (j : ℝ) * 3 / 8) := by
      have harg : 2 * Real.pi * (j : ℝ) * 5 / 8 =
          ((j : ℤ) : ℝ) * (2 * Real.pi) - 2 * Real.pi * (j : ℝ) * 3 / 8 := by push_cast; ring
      rw [harg, Real.cos_int_mul_two_pi_sub]
    rw [hcos, sub_self, zero_pow two_ne_zero]
  have hno : ¬ Quadrature.IsSphericalDesign 3 3 (torusDesignPoint (by decide : Odd 3) 8 a) := by
    intro hdes
    have heq := (Quadrature.isSphericalDesign_iff 3 3 _).mp hdes |>.2 P hP_deg
    rw [hP_int, hP_sum, mul_zero] at heq
    norm_num at heq
  exact ⟨hno, fun hs ↦
    hno ((isSphericalDesignSet_torusDesignSet_iff (by decide) (by omega) a).mp hs)⟩

/-- Odd-$n$ counterexample for `a_i = 2i + 1` ($1 \le i \le m$): at `d = 3` (`m = 2`) and
`n = 13 ≥ 3d + 3 = 12`, `a = ![3, 5]` fails at the degree-3 polynomial
`X 0 * (X 2 ^ 2 - X 3 ^ 2) - X 1 * (2 * X 2 * X 3)`. -/
theorem erratum_cor18_odd_counterexample :
    let a : Fin ((3 + 1) / 2) → ℤ := fun i ↦ (2 * (i.1 + 1) + 1 : ℕ)
    ¬ Quadrature.IsSphericalDesign 3 3 (torusDesignPoint (by decide : Odd 3) 13 a) ∧
      ¬ IsSphericalDesignSet 3 3 (torusDesignSet (by decide : Odd 3) 13 a) := by
  let a : Fin ((3 + 1) / 2) → ℤ := fun i ↦ (2 * (i.1 + 1) + 1 : ℕ)
  let P : MvPolynomial (Fin 4) ℝ := X 0 * (X 2 ^ 2 - X 3 ^ 2) - X 1 * (X 2 * X 3 + X 2 * X 3)
  have hP_deg : P.totalDegree ≤ 3 := by
    have hx (r : Fin 4) : (X r : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 1 := by simp [totalDegree_X]
    have h2 : (X 2 ^ 2 - X 3 ^ 2 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 2 :=
      (totalDegree_sub _ _).trans (max_le ((totalDegree_pow _ 2).trans (by have := hx 2; omega))
        ((totalDegree_pow _ 2).trans (by have := hx 3; omega)))
    have ht1 : (X 0 * (X 2 ^ 2 - X 3 ^ 2) : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 3 :=
      (totalDegree_mul _ _).trans (by have := hx 0; omega)
    have h23 : (X 2 * X 3 + X 2 * X 3 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 2 := by
      have hm : (X 2 * X 3 : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 2 :=
        (totalDegree_mul _ _).trans (by have := hx 2; have := hx 3; omega)
      exact (totalDegree_add _ _).trans (max_le hm hm)
    have ht2 : (X 1 * (X 2 * X 3 + X 2 * X 3) : MvPolynomial (Fin 4) ℝ).totalDegree ≤ 3 :=
      (totalDegree_mul _ _).trans (by have := hx 1; omega)
    exact (totalDegree_sub _ _).trans (max_le ht1 ht2)
  have hP_int : ∫ y, sphereEval P y ∂(Quadrature.sphereProbMeasure 3) = 0 := by
    have hev (y : Quadrature.UnitSphere 3) : sphereEval P y =
        (y : EuclideanSpace ℝ (Fin 4)) 0 * (y : EuclideanSpace ℝ (Fin 4)) 2 *
            (y : EuclideanSpace ℝ (Fin 4)) 2 -
          (y : EuclideanSpace ℝ (Fin 4)) 0 * (y : EuclideanSpace ℝ (Fin 4)) 3 *
            (y : EuclideanSpace ℝ (Fin 4)) 3 -
          2 * ((y : EuclideanSpace ℝ (Fin 4)) 1 * (y : EuclideanSpace ℝ (Fin 4)) 2 *
            (y : EuclideanSpace ℝ (Fin 4)) 3) := by
      simp only [P, map_sub, map_mul, map_pow, map_add, ContinuousMap.coe_sub,
        ContinuousMap.coe_mul, ContinuousMap.coe_pow, ContinuousMap.coe_add, Pi.sub_apply,
        Pi.mul_apply, Pi.pow_apply, Pi.add_apply, sphereEval_apply, eval_X]
      ring
    have hint (r₁ r₂ r₃ : Fin 4) : Integrable (fun y : Quadrature.UnitSphere 3 ↦
        (y : EuclideanSpace ℝ (Fin 4)) r₁ * (y : EuclideanSpace ℝ (Fin 4)) r₂ *
          (y : EuclideanSpace ℝ (Fin 4)) r₃) (Quadrature.sphereProbMeasure 3) := by
      let g : Quadrature.UnitSphere 3 → ℝ := fun y ↦
        (y : EuclideanSpace ℝ (Fin 4)) r₁ * (y : EuclideanSpace ℝ (Fin 4)) r₂ *
          (y : EuclideanSpace ℝ (Fin 4)) r₃
      have hg : Continuous g :=
        (((EuclideanSpace.proj r₁).continuous.comp continuous_subtype_val).mul
          ((EuclideanSpace.proj r₂).continuous.comp continuous_subtype_val)).mul
          ((EuclideanSpace.proj r₃).continuous.comp continuous_subtype_val)
      exact hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint1 : Integrable (fun y : Quadrature.UnitSphere 3 ↦
        (y : EuclideanSpace ℝ (Fin 4)) 0 * (y : EuclideanSpace ℝ (Fin 4)) 2 *
            (y : EuclideanSpace ℝ (Fin 4)) 2 -
          (y : EuclideanSpace ℝ (Fin 4)) 0 * (y : EuclideanSpace ℝ (Fin 4)) 3 *
            (y : EuclideanSpace ℝ (Fin 4)) 3) (Quadrature.sphereProbMeasure 3) :=
      (hint 0 2 2).sub (hint 0 3 3)
    simp_rw [hev]
    rw [integral_sub hint1 ((hint 1 2 3).const_mul 2),
      integral_sub (hint 0 2 2) (hint 0 3 3), integral_const_mul,
      integral_sphereEval_X_mul_X_mul_X_eq_zero, integral_sphereEval_X_mul_X_mul_X_eq_zero,
      integral_sphereEval_X_mul_X_mul_X_eq_zero]
    ring
  have hP_pos : 0 < ∑ j : Fin 13, sphereEval P (torusDesignPoint (by decide : Odd 3) 13 a j) := by
    have hpt (j : Fin 13) : sphereEval P (torusDesignPoint (by decide : Odd 3) 13 a j) =
        ((Real.sqrt 2)⁻¹) ^ 3 := by
      simp only [P, map_sub, map_mul, map_pow, map_add, ContinuousMap.coe_sub,
        ContinuousMap.coe_mul, ContinuousMap.coe_pow, ContinuousMap.coe_add, Pi.sub_apply,
        Pi.mul_apply, Pi.pow_apply, Pi.add_apply, sphereEval_apply, eval_X,
        coe_torusDesignPoint_apply, torusDesignVec_apply]
      have ha0 : (a ⟨(0 : Fin 4).1 / 2, by decide⟩ : ℝ) = 3 := by simp [a]
      have ha1 : (a ⟨(1 : Fin 4).1 / 2, by decide⟩ : ℝ) = 3 := by simp [a]
      have ha2 : (a ⟨(2 : Fin 4).1 / 2, by decide⟩ : ℝ) = 5 := by simp [a]
      have ha3 : (a ⟨(3 : Fin 4).1 / 2, by decide⟩ : ℝ) = 5 := by simp [a]
      have hm0 : (0 : Fin 4).1 % 2 = 0 := rfl
      have hm1 : (1 : Fin 4).1 % 2 = 1 := rfl
      have hm2 : (2 : Fin 4).1 % 2 = 0 := rfl
      have hm3 : (3 : Fin 4).1 % 2 = 1 := rfl
      simp only [hm0, hm1, hm2, hm3, ↓reduceIte, one_ne_zero, ha0, ha1, ha2, ha3]
      push_cast
      set φ := 2 * Real.pi * (j : ℝ) / 13
      have h3 : 2 * Real.pi * (j : ℝ) * 3 / 13 = 3 * φ := by dsimp [φ]; ring
      have h5 : 2 * Real.pi * (j : ℝ) * 5 / 13 = 5 * φ := by dsimp [φ]; ring
      rw [h3, h5]
      have hcos_sum : Real.cos (3 * φ) * (Real.cos (5 * φ) ^ 2 - Real.sin (5 * φ) ^ 2) -
          Real.sin (3 * φ) * (2 * Real.cos (5 * φ) * Real.sin (5 * φ)) = 1 := by
        rw [← Real.cos_two_mul', show 2 * Real.cos (5 * φ) * Real.sin (5 * φ) =
          Real.sin (2 * (5 * φ)) by rw [Real.sin_two_mul]; ring,
          ← Real.cos_add, show 3 * φ + 2 * (5 * φ) = ((j.val : ℤ) : ℝ) * (2 * Real.pi) by
            dsimp [φ]; push_cast; ring, Real.cos_int_mul_two_pi]
      calc
        _ = ((Real.sqrt 2)⁻¹) ^ 3 * (Real.cos (3 * φ) * (Real.cos (5 * φ) ^ 2 -
            Real.sin (5 * φ) ^ 2) -
            Real.sin (3 * φ) * (2 * Real.cos (5 * φ) * Real.sin (5 * φ))) := by ring
        _ = ((Real.sqrt 2)⁻¹) ^ 3 := by rw [hcos_sum, mul_one]
    simp_rw [hpt, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    positivity
  have hno : ¬ Quadrature.IsSphericalDesign 3 3 (torusDesignPoint (by decide : Odd 3) 13 a) := by
    intro hdes
    have heq := (Quadrature.isSphericalDesign_iff 3 3 _).mp hdes |>.2 P hP_deg
    rw [hP_int] at heq
    have hpos_r : 0 < ((13 : ℕ) : ℝ)⁻¹ * ∑ j : Fin 13,
        sphereEval P (torusDesignPoint (by decide : Odd 3) 13 a j) := by positivity
    linarith
  exact ⟨hno, fun hs ↦
    hno ((isSphericalDesignSet_torusDesignSet_iff (by decide) (by omega) a).mp hs)⟩

end Papers.arxiv_2406_04011

end
