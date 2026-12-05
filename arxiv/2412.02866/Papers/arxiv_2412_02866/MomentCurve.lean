module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrew Suk, Ethan Patrick White, "A note on
   the no-$(d+2)$-on-a-sphere problem", arXiv:2412.02866 (v1), https://arxiv.org/abs/2412.02866v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Prime.Defs
public import Papers.arxiv_2412_02866.Defs

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.NumberTheory.Bertrand

/-!
# Modular Moment Curve Construction in $[n]^d$

This module formalizes the modular moment curve construction and the $\Omega(n)$ lower bound for
point sets in $[n]^d$ with no $d + 1$ points on a hyperplane and no $2 d$ points on a sphere from
Section 4 of Andrew Suk and Ethan Patrick White, *"A note on the no-$(d+2)$-on-a-sphere problem"*
(`arXiv:2412.02866v1`), under standard Lean axioms:

1. **Modular moment curve in $[p]^d$**: for an integer modulus $p$ and parameter $x \in \mathbb{N}$,
   we define `intModularMomentPoint d p x = fun j ↦ ((x ^ (j.1 + 1)) % p : ℤ)`, its Euclidean
   embedding `modularMomentPoint d p x`, and the truncated curve
   `modularMomentCurve d p = (Finset.Icc 1 (p / (4 * d))).image (modularMomentPoint d p)`, together
   with `fullModularMomentCurve d p` on $\{1, \dots, p - 1\}$. When $p$ is prime and $d \ge 1$,
   `modularMomentCurve d p ⊆ latticeCube d p` and `#(modularMomentCurve d p) = p / (4 * d)`.
2. **No $d + 1$ points on a hyperplane**: reducing the $(d + 1) \times (d + 1)$ integer matrix with
   rows $(1, q_1(s_k), \dots, q_d(s_k))$ modulo $p$ yields the Vandermonde matrix of pairwise
   distinct elements $(s_k \bmod p) \in \mathbb{F}_p$. Non-vanishing of its determinant modulo $p$
   gives affine independence over $\mathbb{R}$ (`noKOnHyperplane_modularMomentCurve`,
   `noKOnHyperplane_fullModularMomentCurve`).
3. **No $2 d$ points on a sphere**: given $2 d$ points of `modularMomentCurve d p` on a Euclidean
   sphere $S(c, r) \subset \mathbb{R}^d$, clearing denominators via the adjugate of the first
   $d + 1$ rows produces an integer polynomial relation whose reduction modulo $p$ has degree
   $2 d$, leading coefficient $\Delta \not\equiv 0 \pmod{p}$, vanishing $X^{2 d - 1}$ coefficient
   (since $d \ge 2$), and $2 d$ distinct roots $s_1, \dots, s_{2 d} \in \mathbb{F}_p$. Factoring
   into linear factors forces $\sum_{k=1}^{2 d} s_k \equiv 0 \pmod{p}$, contradicting
   $0 < \sum_{k=1}^{2 d} s_k \le 2 d \lfloor p / (4 d) \rfloor \le p / 2 < p$
   (`noKOnSphere_modularMomentCurve`, together with `noKOnSphere_fullModularMomentCurve` for
   $2 d + 1$ points on $\{1, \dots, p - 1\}$).
4. **$\Omega(n)$ construction for all $n$ via Bertrand's postulate**: combining the prime case with
   Bertrand's postulate (`Nat.exists_prime_lt_and_le_two_mul`) yields $P \subseteq [n]^d$ of size
   at least $\frac{1}{16 d} n$ with no $d + 1$ points on a hyperplane and no $2 d$ points on a
   sphere (`exists_modularMoment_omega_bound`,
   `exists_subset_latticeCube_noKOnHyperplane_noKOnSphere`).

## Main declarations

* `Papers.arxiv_2412_02866.intModularMomentPoint`,
  `Papers.arxiv_2412_02866.modularMomentPoint`,
  `Papers.arxiv_2412_02866.modularMomentCurve`,
  `Papers.arxiv_2412_02866.fullModularMomentCurve`
* `Papers.arxiv_2412_02866.modularMomentCurve_subset_latticeCube`,
  `Papers.arxiv_2412_02866.card_modularMomentCurve`
* `Papers.arxiv_2412_02866.noKOnHyperplane_fullModularMomentCurve`,
  `Papers.arxiv_2412_02866.noKOnHyperplane_modularMomentCurve`
* `Papers.arxiv_2412_02866.noKOnSphere_fullModularMomentCurve`,
  `Papers.arxiv_2412_02866.noKOnSphere_modularMomentCurve`
* `Papers.arxiv_2412_02866.exists_modularMoment_omega_bound`,
  `Papers.arxiv_2412_02866.exists_subset_latticeCube_noKOnHyperplane_noKOnSphere`

## Source correspondence

From `main.tex` (`arXiv:2412.02866v1`):

* Section 4, line 348 (modular moment curve $(x, x^2, \dots, x^d) \bmod n$ with no $d + 1$ points
  on a hyperplane and no $2 d + 1$ points on a sphere):
  `fullModularMomentCurve`, `noKOnHyperplane_fullModularMomentCurve`,
  `noKOnSphere_fullModularMomentCurve`.
* Section 4, Theorem 4.1 (`\label{mcurve}`, lines 353--372): `modularMomentCurve`,
  `modularMomentCurve_subset_latticeCube`, `card_modularMomentCurve`,
  `noKOnHyperplane_modularMomentCurve`, `noKOnSphere_modularMomentCurve`,
  `exists_modularMoment_omega_bound`, `exists_subset_latticeCube_noKOnHyperplane_noKOnSphere`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_02866

open scoped Finset Matrix

/-! ### 1. Modular moment curve in $[p]^d$ -/

/-- Integer coordinates of the modular moment-curve point
$(x \bmod p, x^2 \bmod p, \dots, x^d \bmod p) \in \mathbb{Z}^d$. -/
def intModularMomentPoint (d p x : ℕ) : Fin d → ℤ :=
  fun j ↦ ((x ^ (j.1 + 1)) % p : ℤ)

/-- Definitional unfolding of `intModularMomentPoint`. -/
theorem intModularMomentPoint_def (d p x : ℕ) :
    intModularMomentPoint d p x = fun j ↦ ((x ^ (j.1 + 1)) % p : ℤ) := by
  rfl

/-- Coordinate evaluation of `intModularMomentPoint`. -/
@[simp, grind =]
theorem intModularMomentPoint_apply (d p x : ℕ) (j : Fin d) :
    intModularMomentPoint d p x j = ((x ^ (j.1 + 1)) % p : ℤ) := by
  rfl

/-- Natural-number remainder form of `intModularMomentPoint`. -/
theorem intModularMomentPoint_eq_natCast_mod (d p x : ℕ) (j : Fin d) :
    intModularMomentPoint d p x j = ((x ^ (j.1 + 1) % p : ℕ) : ℤ) := by
  simp [intModularMomentPoint]

/-- Euclidean modular moment-curve point in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def modularMomentPoint (d p x : ℕ) : EuclideanSpace ℝ (Fin d) :=
  intToEuclidean d (intModularMomentPoint d p x)

/-- Definitional unfolding of `modularMomentPoint`. -/
theorem modularMomentPoint_def (d p x : ℕ) :
    modularMomentPoint d p x = intToEuclidean d (intModularMomentPoint d p x) := by
  rfl

/-- Coordinate evaluation of `modularMomentPoint` in `EuclideanSpace ℝ (Fin d)`. -/
@[simp, grind =]
theorem modularMomentPoint_ofLp (d p x : ℕ) (j : Fin d) :
    (modularMomentPoint d p x).ofLp j = (((x ^ (j.1 + 1)) % p : ℤ) : ℝ) := by
  rw [modularMomentPoint_def, intToEuclidean_ofLp, intModularMomentPoint_apply]

/-- The truncated modular moment curve in $\mathbb{R}^d$, consisting of `modularMomentPoint d p x`
for $1 \le x \le \lfloor p / (4 d) \rfloor$. -/
noncomputable def modularMomentCurve (d p : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.Icc 1 (p / (4 * d))).image (modularMomentPoint d p)

/-- Definitional unfolding of `modularMomentCurve`. -/
theorem modularMomentCurve_def (d p : ℕ) :
    modularMomentCurve d p = (Finset.Icc 1 (p / (4 * d))).image (modularMomentPoint d p) := by
  rfl

/-- Membership characterization for `modularMomentCurve`. -/
@[simp, grind =]
theorem mem_modularMomentCurve {d p : ℕ} {q : EuclideanSpace ℝ (Fin d)} :
    q ∈ modularMomentCurve d p ↔
      ∃ x, (1 ≤ x ∧ x ≤ p / (4 * d)) ∧ modularMomentPoint d p x = q := by
  simp [modularMomentCurve]

/-- Interval membership characterization for `modularMomentCurve`. -/
theorem mem_modularMomentCurve_iff_mem_Icc {d p : ℕ} {q : EuclideanSpace ℝ (Fin d)} :
    q ∈ modularMomentCurve d p ↔
      ∃ x ∈ Finset.Icc 1 (p / (4 * d)), modularMomentPoint d p x = q := by
  simp [modularMomentCurve]

/-- The full nonzero modular moment curve in $\mathbb{R}^d$, consisting of
`modularMomentPoint d p x` for $1 \le x \le p - 1$. -/
noncomputable def fullModularMomentCurve (d p : ℕ) : Finset (EuclideanSpace ℝ (Fin d)) :=
  (Finset.Icc 1 (p - 1)).image (modularMomentPoint d p)

/-- Definitional unfolding of `fullModularMomentCurve`. -/
theorem fullModularMomentCurve_def (d p : ℕ) :
    fullModularMomentCurve d p = (Finset.Icc 1 (p - 1)).image (modularMomentPoint d p) := by
  rfl

/-- Membership characterization for `fullModularMomentCurve`. -/
@[simp, grind =]
theorem mem_fullModularMomentCurve {d p : ℕ} {q : EuclideanSpace ℝ (Fin d)} :
    q ∈ fullModularMomentCurve d p ↔
      ∃ x, (1 ≤ x ∧ x ≤ p - 1) ∧ modularMomentPoint d p x = q := by
  simp [fullModularMomentCurve]

/-- For $d \ge 1$, the truncated modular moment curve is contained in `fullModularMomentCurve`. -/
theorem modularMomentCurve_subset_fullModularMomentCurve {d p : ℕ} (hd : 1 ≤ d) :
    modularMomentCurve d p ⊆ fullModularMomentCurve d p := by
  refine Finset.image_subset_image fun x hx ↦ ?_
  rw [Finset.mem_Icc] at hx ⊢
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp at hx; omega
  · have := Nat.div_lt_self hp (by omega : 1 < 4 * d); omega

/-- Reduction modulo $p$ of the $j$-th coordinate of `intModularMomentPoint d p x` equals
$(x \bmod p)^{j + 1}$ in `ZMod p`. -/
private lemma intModularMomentPoint_cast_zmod (d p x : ℕ) (j : Fin d) :
    (intModularMomentPoint d p x j : ZMod p) = (x : ZMod p) ^ (j.1 + 1) := by
  rw [intModularMomentPoint_eq_natCast_mod, Int.cast_natCast,
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr (Nat.mod_mod _ _), Nat.cast_pow]

/-- Natural numbers strictly below $p$ have distinct images in `ZMod p`. -/
private lemma zmod_natCast_injOn_Iio (p : ℕ) :
    Set.InjOn (fun x : ℕ ↦ (x : ZMod p)) {x : ℕ | x < p} := by
  intro x₁ hx₁ x₂ hx₂ heq
  have hmod := (ZMod.natCast_eq_natCast_iff' x₁ x₂ p).mp heq
  rwa [Nat.mod_eq_of_lt hx₁, Nat.mod_eq_of_lt hx₂] at hmod

/-- For prime $p$ and $1 \le x < p$, `intModularMomentPoint d p x` belongs to `intGridCube d p`
(with every coordinate in $\{1, \dots, p - 1\}$). -/
theorem intModularMomentPoint_mem_intGridCube {d p x : ℕ} (hp : Nat.Prime p)
    (hx₁ : 1 ≤ x) (hx₂ : x < p) :
    intModularMomentPoint d p x ∈ intGridCube d p := by
  rw [mem_intGridCube]
  intro j
  rw [intModularMomentPoint_eq_natCast_mod]
  have hndvd_x : ¬ p ∣ x := fun hdvd ↦ by have := Nat.le_of_dvd (by omega) hdvd; omega
  have hmod_ne : x ^ (j.1 + 1) % p ≠ 0 :=
    mt Nat.dvd_iff_mod_eq_zero.mpr (mt hp.dvd_of_dvd_pow hndvd_x)
  exact ⟨by exact_mod_cast Nat.pos_of_ne_zero hmod_ne,
    by exact_mod_cast (Nat.mod_lt _ hp.pos).le⟩

/-- For prime $p$, `fullModularMomentCurve d p` is contained in `latticeCube d p`. -/
theorem fullModularMomentCurve_subset_latticeCube {d p : ℕ} (hp : Nat.Prime p) :
    fullModularMomentCurve d p ⊆ latticeCube d p := by
  intro q hq
  obtain ⟨x, ⟨hx₁, hx₂⟩, rfl⟩ := mem_fullModularMomentCurve.mp hq
  rw [modularMomentPoint_def, intToEuclidean_mem_latticeCube]
  exact intModularMomentPoint_mem_intGridCube hp hx₁ (by have := hp.pos; omega)

/-- For $d \ge 1$ and prime $p$, `modularMomentCurve d p` is contained in `latticeCube d p`. -/
theorem modularMomentCurve_subset_latticeCube {d p : ℕ} (hd : 1 ≤ d) (hp : Nat.Prime p) :
    modularMomentCurve d p ⊆ latticeCube d p :=
  (modularMomentCurve_subset_fullModularMomentCurve hd).trans
    (fullModularMomentCurve_subset_latticeCube hp)

/-- For $d \ge 1$ and $x < p$, the $0$-th coordinate of `intModularMomentPoint d p x` is $x$. -/
theorem intModularMomentPoint_zero_coord {d p x : ℕ} (hd : 1 ≤ d) (hx : x < p) :
    intModularMomentPoint d p x ⟨0, hd⟩ = (x : ℤ) := by
  rw [intModularMomentPoint_eq_natCast_mod]
  simp [Nat.mod_eq_of_lt hx]

/-- For $d \ge 1$, `modularMomentPoint d p` is injective on $\{x \in \mathbb{N} \mid x < p\}$. -/
theorem injOn_modularMomentPoint_Iio {d p : ℕ} (hd : 1 ≤ d) :
    Set.InjOn (modularMomentPoint d p) {x : ℕ | x < p} := by
  intro x₁ hx₁ x₂ hx₂ heq
  have h0 := congr_fun (intToEuclidean_injective d heq) ⟨0, hd⟩
  rw [intModularMomentPoint_zero_coord hd hx₁, intModularMomentPoint_zero_coord hd hx₂] at h0
  exact Nat.cast_injective h0

/-- For $d \ge 1$ and $p \ge 1$, `fullModularMomentCurve d p` has cardinality $p - 1$. -/
@[simp]
theorem card_fullModularMomentCurve {d p : ℕ} (hd : 1 ≤ d) (hp : 1 ≤ p) :
    #(fullModularMomentCurve d p) = p - 1 := by
  have hinj : Set.InjOn (modularMomentPoint d p) (Finset.Icc 1 (p - 1) : Set ℕ) :=
    (injOn_modularMomentPoint_Iio hd).mono fun x hx ↦
      Nat.lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 (Nat.sub_lt hp zero_lt_one)
  rw [fullModularMomentCurve_def, Finset.card_image_of_injOn hinj, Nat.card_Icc]
  omega

/-- For $d \ge 1$ and prime $p$, `#(modularMomentCurve d p) = p / (4 * d)`. -/
@[simp]
theorem card_modularMomentCurve {d p : ℕ} (hd : 1 ≤ d) (hp : Nat.Prime p) :
    #(modularMomentCurve d p) = p / (4 * d) := by
  have hlt : p / (4 * d) < p := Nat.div_lt_self hp.pos (by omega)
  have hinj : Set.InjOn (modularMomentPoint d p) (Finset.Icc 1 (p / (4 * d)) : Set ℕ) :=
    (injOn_modularMomentPoint_Iio hd).mono fun x hx ↦ (Finset.mem_Icc.mp hx).2.trans_lt hlt
  rw [modularMomentCurve_def, Finset.card_image_of_injOn hinj, Nat.card_Icc, Nat.add_sub_cancel]

/-! ### 2. Vandermonde determinant and no $d + 1$ points on a hyperplane -/

/-- The $(d + 1) \times (d + 1)$ integer matrix whose $k$-th row is
$(1, q_1(s_k), \dots, q_d(s_k))$ for parameters `s : Fin (d + 1) → ℕ`. -/
private def momentVandermondeInt (d p : ℕ) (s : Fin (d + 1) → ℕ) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ :=
  Matrix.of fun k ↦ Fin.cases 1 (fun j ↦ intModularMomentPoint d p (s k) j)

/-- Reducing `momentVandermondeInt d p s` modulo $p$ recovers `Matrix.vandermonde` over `ZMod p`. -/
private lemma map_zmod_momentVandermondeInt (d p : ℕ) (s : Fin (d + 1) → ℕ) :
    (Int.castRingHom (ZMod p)).mapMatrix (momentVandermondeInt d p s) =
      Matrix.vandermonde (fun k ↦ (s k : ZMod p)) := by
  ext k j
  exact Fin.cases (by simp [momentVandermondeInt]) (fun _ ↦ by simp [momentVandermondeInt]) j

/-- When $p$ is prime and $s_0, \dots, s_d < p$ are pairwise distinct, the determinant of
`momentVandermondeInt d p s` is nonzero modulo $p$. -/
private lemma det_momentVandermondeInt_zmod_ne_zero {d p : ℕ} (hp : Nat.Prime p)
    {s : Fin (d + 1) → ℕ} (hs_inj : Function.Injective s) (hs_lt : ∀ k, s k < p) :
    ((momentVandermondeInt d p s).det : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have hcast :
      ((momentVandermondeInt d p s).det : ZMod p) =
        (Matrix.vandermonde (fun k ↦ (s k : ZMod p))).det := by
    have hm := RingHom.map_det (Int.castRingHom (ZMod p)) (momentVandermondeInt d p s)
    rw [map_zmod_momentVandermondeInt] at hm
    simpa using hm
  rw [hcast, Matrix.det_vandermonde_ne_zero_iff]
  exact fun k₁ k₂ heq ↦ hs_inj (zmod_natCast_injOn_Iio p (hs_lt k₁) (hs_lt k₂) heq)

/-- Extracting an indexed injective parameter tuple from a subset of an `Icc` image of
`modularMomentPoint`. -/
private lemma exists_param_tuple_of_subset_image {d p b m : ℕ}
    {T : Finset (EuclideanSpace ℝ (Fin d))}
    (hT : T ⊆ (Finset.Icc 1 b).image (modularMomentPoint d p)) (hcard : #T = m) :
    ∃ (e : T ≃ Fin m) (s : Fin m → ℕ),
      Function.Injective s ∧
      (∀ k, 1 ≤ s k ∧ s k ≤ b) ∧
      (∀ k, modularMomentPoint d p (s k) ∈ T) ∧
      ∀ x : T, modularMomentPoint d p (s (e x)) = x.1 := by
  classical
  let e : T ≃ Fin m := Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard])
  have hex : ∀ k : Fin m, ∃ n ∈ Finset.Icc 1 b, modularMomentPoint d p n = (e.symm k).1 :=
    fun k ↦ by simpa using Finset.mem_image.mp (hT (e.symm k).2)
  let s : Fin m → ℕ := fun k ↦ (hex k).choose
  have hs_mem : ∀ k, 1 ≤ s k ∧ s k ≤ b := fun k ↦ Finset.mem_Icc.mp (hex k).choose_spec.1
  have hs_pt : ∀ k, modularMomentPoint d p (s k) = (e.symm k).1 := fun k ↦ (hex k).choose_spec.2
  have hs_in_T : ∀ k, modularMomentPoint d p (s k) ∈ T := fun k ↦ hs_pt k ▸ (e.symm k).2
  have hs_inj : Function.Injective s := fun k₁ k₂ heq ↦
    e.symm.injective (Subtype.ext (by rw [← hs_pt k₁, heq, hs_pt k₂]))
  exact ⟨e, s, hs_inj, hs_mem, hs_in_T, fun x ↦ by rw [hs_pt (e x), e.symm_apply_apply]⟩

/-- Any $d + 1$ pairwise distinct parameters $s_k < p$ (with $p$ prime) give affinely independent
points `modularMomentPoint d p (s k)` in `EuclideanSpace ℝ (Fin d)`. -/
private lemma affineIndependent_modularMomentPoint {d p : ℕ} (hp : Nat.Prime p)
    {s : Fin (d + 1) → ℕ} (hs_inj : Function.Injective s) (hs_lt : ∀ k, s k < p) :
    AffineIndependent ℝ (fun k : Fin (d + 1) ↦ modularMomentPoint d p (s k)) := by
  have hdet_zmod := det_momentVandermondeInt_zmod_ne_zero hp hs_inj hs_lt
  have hdet_int : (momentVandermondeInt d p s).det ≠ 0 :=
    fun h0 ↦ hdet_zmod (by rw [h0, Int.cast_zero])
  have hdet_real : ((momentVandermondeInt d p s).det : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hdet_int
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
    (Int.castRingHom ℝ).mapMatrix (momentVandermondeInt d p s)
  have hV_det : Vᵀ.det ≠ 0 := by
    rw [Matrix.det_transpose]
    have hm := RingHom.map_det (Int.castRingHom ℝ) (momentVandermondeInt d p s)
    dsimp only [V]; rw [← hm]; simpa using hdet_real
  intro fs w hw₀ hw_vsub i₀ hi₀
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw₀ 0,
    Finset.weightedVSubOfPoint_apply] at hw_vsub
  simp only [vsub_eq_sub, sub_zero] at hw_vsub
  classical
  let w' : Fin (d + 1) → ℝ := fun k ↦ if k ∈ fs then w k else 0
  have hw'_sum : ∑ k : Fin (d + 1), w' k = 0 := by
    simpa [w', Finset.sum_ite_mem, Finset.univ_inter] using hw₀
  have hw'_vec : ∑ k : Fin (d + 1), w' k • modularMomentPoint d p (s k) = 0 := by
    have hite : (∑ k : Fin (d + 1), w' k • modularMomentPoint d p (s k)) =
        ∑ k ∈ fs, w k • modularMomentPoint d p (s k) := by
      simp [w', ite_smul, Finset.sum_ite_mem]
    rw [hite, hw_vsub]
  have hmul : Vᵀ *ᵥ w' = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.zero_apply]
    refine Fin.cases (by simpa [V, momentVandermondeInt] using hw'_sum) (fun m ↦ ?_) j
    have hm := congr_fun (congr_arg WithLp.ofLp hw'_vec) m
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, WithLp.ofLp_zero, Pi.zero_apply] at hm
    simpa [V, momentVandermondeInt, modularMomentPoint_ofLp, mul_comm] using hm
  have hadj : Vᵀ.det • w' = 0 := by
    calc
      Vᵀ.det • w' = (Vᵀ.adjugate * Vᵀ) *ᵥ w' := by
        rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
      _ = Vᵀ.adjugate *ᵥ (Vᵀ *ᵥ w') := (Matrix.mulVec_mulVec _ _ _).symm
      _ = 0 := by rw [hmul, Matrix.mulVec_zero]
  have hi := congr_fun hadj i₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_eq_zero] at hi
  simpa [w', hi₀] using hi.resolve_left hV_det

/-- For $d \ge 1$ and prime $p$, no $d + 1$ points of `fullModularMomentCurve d p` lie on a common
hyperplane. -/
theorem noKOnHyperplane_fullModularMomentCurve {d p : ℕ} (hd : 1 ≤ d) (hp : Nat.Prime p) :
    NoKOnHyperplane d (d + 1) (fullModularMomentCurve d p) := by
  rw [noKOnHyperplane_iff]
  intro T hT hcard hH
  have hbp : p - 1 < p := by have := hp.pos; omega
  obtain ⟨e, s, hs_inj, hs_mem, _, hs_eq⟩ := exists_param_tuple_of_subset_image hT hcard
  have haff_s :=
    affineIndependent_modularMomentPoint hp hs_inj fun k ↦ (hs_mem k).2.trans_lt hbp
  have haff_T : AffineIndependent ℝ ((↑) : T → EuclideanSpace ℝ (Fin d)) := by
    have hcomp := haff_s.comp_embedding e.toEmbedding
    have hfun : ((fun k : Fin (d + 1) ↦ modularMomentPoint d p (s k)) ∘ e.toEmbedding) =
        ((↑) : T → EuclideanSpace ℝ (Fin d)) := funext fun x ↦ hs_eq x
    rwa [hfun] at hcomp
  exact ((not_affineIndependent_iff_liesOnHyperplane hd hcard).mpr hH) haff_T

/-- For $d \ge 2$ and prime $p$, no $d + 1$ points of `modularMomentCurve d p` lie on a common
hyperplane. -/
theorem noKOnHyperplane_modularMomentCurve {d p : ℕ} (hd : 2 ≤ d) (hp : Nat.Prime p) :
    NoKOnHyperplane d (d + 1) (modularMomentCurve d p) :=
  (noKOnHyperplane_fullModularMomentCurve (by omega) hp).mono
    (modularMomentCurve_subset_fullModularMomentCurve (by omega))

/-! ### 3. Adjugate elimination and no $2 d$ points on a sphere -/

/-- Given $m \ge d + 1$ points `modularMomentPoint d p (s k)` ($s_k < p$ pairwise distinct, $p$
prime) on a Euclidean sphere in $\mathbb{R}^d$, there exist $\Delta \ne 0$ and
$B_0, \dots, B_{d-1}, C_0$ in `ZMod p` such that every $(s_k \bmod p)$ is a root in `ZMod p` of
$\sum_{j=1}^d \Delta X^{2 j} - \sum_{j=1}^d B_{j-1} X^j - C_0$. -/
private lemma exists_zmod_sphere_poly_of_cospherical {d p m : ℕ} (hp : Nat.Prime p)
    (hm : d + 1 ≤ m) {s : Fin m → ℕ} (hs_inj : Function.Injective s) (hs_lt : ∀ k, s k < p)
    {c : EuclideanSpace ℝ (Fin d)} {r : ℝ}
    (hsph : ∀ k : Fin m, modularMomentPoint d p (s k) ∈ Metric.sphere c r) :
    ∃ (Δ : ZMod p) (B : Fin d → ZMod p) (C₀ : ZMod p),
      Δ ≠ 0 ∧
      ∀ k : Fin m,
        (Polynomial.eval (s k : ZMod p)
          ((∑ j : Fin d, Polynomial.C Δ * Polynomial.X ^ (2 * (j.1 + 1))) -
            (∑ j : Fin d, Polynomial.C (B j) * Polynomial.X ^ (j.1 + 1)) -
            Polynomial.C C₀)) = 0 := by
  let q : Fin m → Fin d → ℤ := fun k ↦ intModularMomentPoint d p (s k)
  let c₀ : ℝ := r ^ 2 - ‖c‖ ^ 2
  let b : Fin d → ℝ := fun j ↦ 2 * c.ofLp j
  have hlin : ∀ k : Fin m,
      c₀ + ∑ j : Fin d, b j * (q k j : ℝ) = ∑ j : Fin d, (q k j : ℝ) ^ 2 := by
    intro k
    have hdist : dist (intToEuclidean d (q k)) c = r := by
      simpa [modularMomentPoint_def, q] using Metric.mem_sphere.mp (hsph k)
    have hsq : ∑ j : Fin d, ((q k j : ℝ) - c.ofLp j) ^ 2 = r ^ 2 := by
      rw [← hdist, dist_eq_norm, EuclideanSpace.real_norm_sq_eq]; simp [intToEuclidean_ofLp]
    have hnorm_c : ‖c‖ ^ 2 = ∑ j : Fin d, (c.ofLp j) ^ 2 := EuclideanSpace.real_norm_sq_eq c
    have hexp : ∑ j : Fin d, ((q k j : ℝ) - c.ofLp j) ^ 2 =
        (∑ j : Fin d, (q k j : ℝ) ^ 2) - (∑ j : Fin d, b j * (q k j : ℝ)) +
          (∑ j : Fin d, (c.ofLp j) ^ 2) := by
      simp only [b, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    dsimp only [c₀]; linarith
  let ι : Fin (d + 1) ↪ Fin m := Fin.castLEEmb hm
  let s₀ : Fin (d + 1) → ℕ := fun i ↦ s (ι i)
  let V : Matrix (Fin (d + 1)) (Fin (d + 1)) ℤ := momentVandermondeInt d p s₀
  let Δℤ : ℤ := V.det
  have hΔ_ne : (Δℤ : ZMod p) ≠ 0 :=
    det_momentVandermondeInt_zmod_ne_zero hp (hs_inj.comp ι.injective) fun i ↦ hs_lt (ι i)
  let u : Fin (d + 1) → ℝ := Fin.cases c₀ b
  let rhs : Fin (d + 1) → ℤ := fun i ↦ ∑ j : Fin d, (q (ι i) j) ^ 2
  let VR : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ := (Int.castRingHom ℝ).mapMatrix V
  have hVR_mul : VR *ᵥ u = fun i ↦ (rhs i : ℝ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_succ]
    have h0 : VR i 0 * u 0 = c₀ := by simp [VR, V, momentVandermondeInt, u]
    have hsucc : (∑ j : Fin d, VR i j.succ * u j.succ) =
        ∑ j : Fin d, b j * (q (ι i) j : ℝ) :=
      Finset.sum_congr rfl fun j _ ↦ by simp [VR, V, momentVandermondeInt, s₀, q, u, mul_comm]
    rw [h0, hsucc, hlin (ι i)]; simp [rhs]
  let Uℤ : Fin (d + 1) → ℤ := V.adjugate *ᵥ rhs
  have hΔ_u : ∀ idx : Fin (d + 1), (Δℤ : ℝ) * u idx = (Uℤ idx : ℝ) := by
    have hVR_det : VR.det = (Δℤ : ℝ) := by
      have hm := RingHom.map_det (Int.castRingHom ℝ) V
      dsimp only [VR, Δℤ]; rw [← hm]; simp
    have hvec : (Δℤ : ℝ) • u = VR.adjugate *ᵥ fun i ↦ (rhs i : ℝ) := by
      calc
        (Δℤ : ℝ) • u = (VR.det • (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ)) *ᵥ u := by
          rw [hVR_det, Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = (VR.adjugate * VR) *ᵥ u := by rw [Matrix.adjugate_mul]
        _ = VR.adjugate *ᵥ (VR *ᵥ u) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = VR.adjugate *ᵥ fun i ↦ (rhs i : ℝ) := by rw [hVR_mul]
    intro idx
    have hidx := congr_fun hvec idx
    rw [(RingHom.map_adjugate (Int.castRingHom ℝ) V).symm] at hidx
    simpa [Uℤ, Matrix.mulVec, dotProduct] using hidx
  let C₀ℤ : ℤ := Uℤ 0
  let Bℤ : Fin d → ℤ := fun j ↦ Uℤ j.succ
  have hC₀ : (Δℤ : ℝ) * c₀ = (C₀ℤ : ℝ) := hΔ_u 0
  have hB : ∀ j : Fin d, (Δℤ : ℝ) * b j = (Bℤ j : ℝ) := fun j ↦ hΔ_u j.succ
  have hint_rel : ∀ k : Fin m,
      Δℤ * (∑ j : Fin d, (q k j) ^ 2) - (∑ j : Fin d, Bℤ j * q k j) - C₀ℤ = 0 := by
    intro k
    apply Int.cast_injective (α := ℝ)
    push_cast
    have hmul_lin := congr_arg ((Δℤ : ℝ) * ·) (hlin k)
    have hdistrib : (Δℤ : ℝ) * (c₀ + ∑ j : Fin d, b j * (q k j : ℝ)) =
        (C₀ℤ : ℝ) + ∑ j : Fin d, (Bℤ j : ℝ) * (q k j : ℝ) := by
      rw [mul_add, hC₀, Finset.mul_sum]
      exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ by rw [← mul_assoc, hB j])
    linarith
  refine ⟨(Δℤ : ZMod p), fun j ↦ (Bℤ j : ZMod p), (C₀ℤ : ZMod p), hΔ_ne, fun k ↦ ?_⟩
  have hzmod := congr_arg (fun z : ℤ ↦ (z : ZMod p)) (hint_rel k)
  push_cast at hzmod
  have hq_zmod : ∀ j : Fin d, (q k j : ZMod p) = (s k : ZMod p) ^ (j.1 + 1) :=
    intModularMomentPoint_cast_zmod d p (s k)
  simp only [Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_C_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
  have hsum1 : (∑ j : Fin d, (Δℤ : ZMod p) * (s k : ZMod p) ^ (2 * (j.1 + 1))) =
      (Δℤ : ZMod p) * ∑ j : Fin d, (q k j : ZMod p) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hq_zmod j, ← pow_mul, mul_comm 2]
  have hsum2 : (∑ j : Fin d, (Bℤ j : ZMod p) * (s k : ZMod p) ^ (j.1 + 1)) =
      ∑ j : Fin d, (Bℤ j : ZMod p) * (q k j : ZMod p) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hq_zmod j]
  rw [hsum1, hsum2]
  exact hzmod

/-- Degree and top two coefficients of the modular sphere polynomial
$P(X) = \sum_{j=1}^d \Delta X^{2 j} - \sum_{j=1}^d B_j X^j - C_0$ for $d \ge 2$. -/
private lemma sphereModPoly_coeff_properties {R : Type*} [CommRing R] {d : ℕ} (hd : 2 ≤ d)
    (Δ : R) (B : Fin d → R) (C₀ : R) :
    let P : Polynomial R :=
      (∑ j : Fin d, Polynomial.C Δ * Polynomial.X ^ (2 * (j.1 + 1))) -
        (∑ j : Fin d, Polynomial.C (B j) * Polynomial.X ^ (j.1 + 1)) -
        Polynomial.C C₀
    P.natDegree ≤ 2 * d ∧ P.coeff (2 * d) = Δ ∧ P.coeff (2 * d - 1) = 0 := by
  intro P
  have hcoeff : ∀ n : ℕ, P.coeff n =
      (∑ j : Fin d, if n = 2 * (j.1 + 1) then Δ else 0) -
        (∑ j : Fin d, if n = j.1 + 1 then B j else 0) -
        (if n = 0 then C₀ else 0) :=
    fun n ↦ by simp [P, Polynomial.coeff_C]
  refine ⟨Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_, ?_, ?_⟩
  · rw [hcoeff n,
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sub_zero, sub_zero]
  · rw [hcoeff (2 * d)]
    let jLast : Fin d := ⟨d - 1, by omega⟩
    have hs1 : (∑ j : Fin d, if 2 * d = 2 * (j.1 + 1) then Δ else 0) = Δ := by
      rw [Finset.sum_eq_single jLast]
      · exact ite_eq_left_iff.mpr fun h ↦ absurd (by dsimp [jLast]; omega) h
      · exact fun j _ hj ↦ ite_eq_right_iff.mpr fun heq ↦
          False.elim (hj (Fin.ext (by dsimp [jLast]; omega)))
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_univ jLast))
    rw [hs1,
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sub_zero, sub_zero]
  · rw [hcoeff (2 * d - 1),
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      Finset.sum_eq_zero fun j _ ↦ ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
      ite_eq_right_iff.mpr fun h ↦ absurd h (by omega), sub_zero, sub_zero]

/-- For $d \ge 2$ and prime $p$, no $2 d + 1$ points of `fullModularMomentCurve d p` lie on a
common sphere in $\mathbb{R}^d$. -/
theorem noKOnSphere_fullModularMomentCurve {d p : ℕ} (hd : 2 ≤ d) (hp : Nat.Prime p) :
    NoKOnSphere d (2 * d + 1) (fullModularMomentCurve d p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [noKOnSphere_iff]
  intro T hT hcard hLS
  obtain ⟨S, hS, hTS⟩ := liesOnSphere_iff.mp hLS
  obtain ⟨c, r, _, rfl⟩ := isSphere_iff.mp hS
  have hbp : p - 1 < p := by have := hp.pos; omega
  obtain ⟨_, s, hs_inj, hs_mem, hs_in_T, _⟩ := exists_param_tuple_of_subset_image hT hcard
  have hs_lt : ∀ k, s k < p := fun k ↦ (hs_mem k).2.trans_lt hbp
  obtain ⟨Δ, B, C₀, hΔ_ne, heval⟩ :=
    exists_zmod_sphere_poly_of_cospherical hp (by omega) hs_inj hs_lt fun k ↦ hTS (hs_in_T k)
  set P : Polynomial (ZMod p) :=
    (∑ j : Fin d, Polynomial.C Δ * Polynomial.X ^ (2 * (j.1 + 1))) -
      (∑ j : Fin d, Polynomial.C (B j) * Polynomial.X ^ (j.1 + 1)) -
      Polynomial.C C₀
  obtain ⟨hP_deg, hP_top, _⟩ := sphereModPoly_coeff_properties hd Δ B C₀
  change P.natDegree ≤ 2 * d at hP_deg
  change P.coeff (2 * d) = Δ at hP_top
  let rZ : Fin (2 * d + 1) → ZMod p := fun k ↦ (s k : ZMod p)
  have hrZ_inj : Function.Injective rZ := fun k₁ k₂ heq ↦
    hs_inj (zmod_natCast_injOn_Iio p (hs_lt k₁) (hs_lt k₂) heq)
  have hP_zero : P = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero P hrZ_inj heval
      (by rw [Fintype.card_fin]; omega)
  exact hΔ_ne (by rw [← hP_top, hP_zero, Polynomial.coeff_zero])

/-- For $d \ge 2$ and prime $p$, no $2 d$ points of `modularMomentCurve d p` lie on a common sphere
in $\mathbb{R}^d$. -/
theorem noKOnSphere_modularMomentCurve {d p : ℕ} (hd : 2 ≤ d) (hp : Nat.Prime p) :
    NoKOnSphere d (2 * d) (modularMomentCurve d p) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [noKOnSphere_iff]
  intro T hT hcard hLS
  obtain ⟨S, hS, hTS⟩ := liesOnSphere_iff.mp hLS
  obtain ⟨c, r, _, rfl⟩ := isSphere_iff.mp hS
  have hbp : p / (4 * d) < p := Nat.div_lt_self hp.pos (by omega)
  obtain ⟨_, s, hs_inj, hs_mem, hs_in_T, _⟩ := exists_param_tuple_of_subset_image hT hcard
  have hs_lt : ∀ k, s k < p := fun k ↦ (hs_mem k).2.trans_lt hbp
  obtain ⟨Δ, B, C₀, hΔ_ne, heval⟩ :=
    exists_zmod_sphere_poly_of_cospherical hp (by omega) hs_inj hs_lt fun k ↦ hTS (hs_in_T k)
  let P : Polynomial (ZMod p) :=
    (∑ j : Fin d, Polynomial.C Δ * Polynomial.X ^ (2 * (j.1 + 1))) -
      (∑ j : Fin d, Polynomial.C (B j) * Polynomial.X ^ (j.1 + 1)) -
      Polynomial.C C₀
  obtain ⟨hP_deg, hP_top, hP_sub⟩ := sphereModPoly_coeff_properties hd Δ B C₀
  let rZ : Fin (2 * d) → ZMod p := fun k ↦ (s k : ZMod p)
  have hrZ_inj : Function.Injective rZ := fun k₁ k₂ heq ↦
    hs_inj (zmod_natCast_injOn_Iio p (hs_lt k₁) (hs_lt k₂) heq)
  let M : Polynomial (ZMod p) := ∏ k : Fin (2 * d), (Polynomial.X - Polynomial.C (rZ k))
  let Q : Polynomial (ZMod p) := Polynomial.C Δ * M
  have hM_monic : M.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun k _ ↦ Polynomial.monic_X_sub_C _
  have hM_deg : M.natDegree = 2 * d := by simp [M]
  have hM_top : M.coeff (2 * d) = 1 := hM_deg ▸ hM_monic.leadingCoeff
  have hdiff_deg : (P - Q).natDegree ≤ 2 * d - 1 := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
    rcases eq_or_lt_of_le (by omega : 2 * d ≤ n) with rfl | hgt
    · rw [hP_top, hM_top, mul_one, sub_self]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (hP_deg.trans_lt hgt),
        Polynomial.coeff_eq_zero_of_natDegree_lt (hM_deg.trans_lt hgt), mul_zero, sub_self]
  have hdiff_eval : ∀ k : Fin (2 * d), (P - Q).eval (rZ k) = 0 := fun k ↦ by
    have hM_eval : M.eval (rZ k) = 0 := by
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
    rw [Polynomial.eval_sub, heval k, Polynomial.eval_mul, Polynomial.eval_C, hM_eval,
      mul_zero, sub_self]
  have hPQ : P = Q :=
    sub_eq_zero.mp
      (Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero (P - Q) hrZ_inj hdiff_eval
        (by rw [Fintype.card_fin]; omega))
  have hM_sub : M.coeff (2 * d - 1) = -∑ k : Fin (2 * d), rZ k := by
    simpa [M] using
      Polynomial.prod_X_sub_C_coeff_card_pred (Finset.univ : Finset (Fin (2 * d))) rZ
        (by simp; omega)
  have hsum_zmod_zero : ∑ k : Fin (2 * d), rZ k = 0 := by
    have hcoeff_eq : P.coeff (2 * d - 1) = Q.coeff (2 * d - 1) := by rw [hPQ]
    rw [hP_sub, Polynomial.coeff_C_mul, hM_sub] at hcoeff_eq
    exact neg_eq_zero.mp ((mul_eq_zero.mp hcoeff_eq.symm).resolve_left hΔ_ne)
  have hdvd : p ∣ ∑ k : Fin (2 * d), s k := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sum]
    exact hsum_zmod_zero
  have hsum_ge : 2 * d ≤ ∑ k : Fin (2 * d), s k := by
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ (hs_mem k).1
  have hsum_le : ∑ k : Fin (2 * d), s k ≤ (2 * d) * (p / (4 * d)) := by
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ (hs_mem k).2
  have hdiv_pos : 1 ≤ p / (4 * d) := by have := hs_mem ⟨0, by omega⟩; omega
  have hmul_div : (4 * d) * (p / (4 * d)) ≤ p := Nat.mul_div_le p (4 * d)
  have hsum_lt_p : ∑ k : Fin (2 * d), s k < p := by nlinarith
  have hp_le_sum : p ≤ ∑ k : Fin (2 * d), s k := Nat.le_of_dvd (by omega) hdvd
  omega

/-! ### 4. $\Omega(n)$ construction via Bertrand's postulate -/

/-- Explicit-constant modular moment curve bound: for every $d \ge 2$ and every $n \in \mathbb{N}$,
there exists $P \subseteq [n]^d$ with $\#P \ge \frac{1}{16 d} n$, no $d + 1$ points on a
hyperplane, and no $2 d$ points on a sphere. -/
theorem exists_modularMoment_omega_bound {d : ℕ} (hd : 2 ≤ d) (n : ℕ) :
    ∃ P ⊆ latticeCube d n,
      (1 / (16 * (d : ℝ))) * (n : ℝ) ≤ (#P : ℝ) ∧
        NoKOnHyperplane d (d + 1) P ∧ NoKOnSphere d (2 * d) P := by
  have hd_pos : (0 : ℝ) < 16 * (d : ℝ) := by positivity
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · exact ⟨∅, Finset.empty_subset _, by simp,
      noKOnHyperplane_of_card_lt (by simp), noKOnSphere_of_card_lt (by simp; omega)⟩
  · by_cases hn_small : n < 8 * d
    · let P : Finset (EuclideanSpace ℝ (Fin d)) := {intToEuclidean d (fun _ ↦ 1)}
      have hP_sub : P ⊆ latticeCube d n :=
        Finset.singleton_subset_iff.mpr (intToEuclidean_ones_mem hn_pos)
      have hP_card : #P = 1 := Finset.card_singleton _
      have hbound : (1 / (16 * (d : ℝ))) * (n : ℝ) ≤ (#P : ℝ) := by
        rw [hP_card, Nat.cast_one, div_mul_eq_mul_div, one_mul, div_le_one hd_pos]
        exact_mod_cast (by omega : n ≤ 16 * d)
      exact ⟨P, hP_sub, hbound,
        noKOnHyperplane_of_card_lt (by rw [hP_card]; omega),
        noKOnSphere_of_card_lt (by rw [hP_card]; omega)⟩
    · push Not at hn_small
      obtain ⟨p, hp_prime, hp_gt, hp_le⟩ :=
        Nat.exists_prime_lt_and_le_two_mul (n / 2) (by omega)
      have hp_le_n : p ≤ n := hp_le.trans (Nat.mul_div_le n 2)
      let P := modularMomentCurve d p
      have hP_sub : P ⊆ latticeCube d n :=
        (modularMomentCurve_subset_latticeCube (by omega) hp_prime).trans (latticeCube_mono hp_le_n)
      have hP_card : #P = p / (4 * d) := card_modularMomentCurve (by omega) hp_prime
      have hq_pos : 1 ≤ p / (4 * d) := Nat.div_pos (by omega) (by omega)
      have hp_lt_8dq : p < (8 * d) * (p / (4 * d)) := by
        have hdiv := Nat.div_add_mod p (4 * d)
        have hrem := Nat.mod_lt p (by omega : 0 < 4 * d)
        nlinarith
      have hn_lt_2p : n < 2 * p := by omega
      have hn_le_16dq : n ≤ (16 * d) * (p / (4 * d)) := by nlinarith
      have hbound : (1 / (16 * (d : ℝ))) * (n : ℝ) ≤ (#P : ℝ) := by
        rw [hP_card, one_div, inv_mul_le_iff₀ hd_pos]
        exact_mod_cast hn_le_16dq
      exact ⟨P, hP_sub, hbound,
        noKOnHyperplane_modularMomentCurve hd hp_prime,
        noKOnSphere_modularMomentCurve hd hp_prime⟩

/-- For every fixed integer $d \ge 2$, there exists a constant $c > 0$ such that for all
$n \in \mathbb{N}$, the $d$-dimensional lattice cube $[n]^d$ contains a subset of size at least
$c n$ with no $d + 1$ points on a hyperplane and no $2 d$ points on a sphere. -/
theorem exists_subset_latticeCube_noKOnHyperplane_noKOnSphere {d : ℕ} (hd : 2 ≤ d) :
    ∃ c > (0 : ℝ), ∀ n : ℕ,
      ∃ P ⊆ latticeCube d n,
        c * (n : ℝ) ≤ (#P : ℝ) ∧
          NoKOnHyperplane d (d + 1) P ∧ NoKOnSphere d (2 * d) P :=
  ⟨1 / (16 * (d : ℝ)), by positivity, exists_modularMoment_omega_bound hd⟩

end Papers.arxiv_2412_02866
