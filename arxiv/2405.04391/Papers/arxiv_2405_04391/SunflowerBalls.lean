module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Thomas Karam, "On small densities defined without pseudorandomness", arXiv:2405.04391 (v1),
   https://arxiv.org/abs/2405.04391. Original paper copyright (c) 2024 Thomas Karam, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Additive.CubeAnticoncentration
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Factorial.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sunflowers and Bounded-Radius Balls of Linear Forms on Combinatorial Cubes

This module formalizes Sections 3.1 and 3.2 of Thomas Karam, *"On small densities defined without
pseudorandomness"* (`arXiv:2405.04391v1`), establishing exponential and stretched-exponential
upper bounds on the uniform density in `S ^ n ⊆ (Fin n → ZMod p)` of conjunctions of linear-form
membership conditions `(φ i) x ∈ E i` when the forms either constitute a sunflower or lie inside a
support-distance ball of bounded radius.

All declarations in this module live in `Papers.arxiv_2405_04391`.

## Main declarations

* `IsLinearFormSunflower`, `isLinearFormSunflower_def`, `isLinearFormSunflower_iff`,
  `IsLinearFormSunflower.mono`, `IsLinearFormSunflower.of_add`, `isLinearFormSunflower_empty`,
  `isLinearFormSunflower_singleton`: sunflowers of `ZMod p`-linear forms with pairwise disjoint
  petal supports `(φ i - φ₀).zmodSupport`.
* `cubeDensity_le_of_sunflower`, `cubeDensity_fin_le_of_sunflower`: exponentially small cube
  density `≤ p * (1 - Finset.minNonzeroCubeProb p S) ^ k` for sunflowers whose petals exceed the
  translation-invariant Cauchy--Davenport sumset threshold.
* `exists_sunflower_subset_of_ball`, `exists_sunflower_from_ball`: Erdős--Rado sunflower
  extraction inside support-distance balls of radius `r` in `(Fin n → ZMod p) →ₗ[ZMod p] ZMod p`.
* `exists_petal_subset_card_pred_of_sep`, `cubeDensity_mem_le_pow_of_ball`,
  `cubeDensity_mem_le_of_ball`, `cubeDensity_le_pow_of_ball`, `cubeDensity_le_of_ball`:
  petal-pruning lemma and stretched-exponential cube density bounds for pairwise-separated
  families of linear forms contained in a support ball.
* `cubeDensity_le_of_ball_witness_zmod_three`: concrete non-vacuity witness on `ZMod 3`.

## Source correspondence

* Section 3, Definition of sunflower (`main.tex`, lines 260--262) ↔
  `IsLinearFormSunflower`.
* Section 3.1, `\label{sunflower case}` (`lines 270--277`) ↔ `cubeDensity_le_of_sunflower`,
  `cubeDensity_fin_le_of_sunflower`.
* Section 3.2, `\label{sunflowers from balls}` (`lines 284--292`) ↔
  `exists_sunflower_subset_of_ball`, `exists_sunflower_from_ball`.
* Section 3.2, `\label{corollary after balls case}` (`lines 296--298`) ↔
  `cubeDensity_mem_le_pow_of_ball`, `cubeDensity_mem_le_of_ball`, `cubeDensity_le_pow_of_ball`,
  `cubeDensity_le_of_ball`.

## Formalization Notes

Three statement adjustments relative to `arXiv:2405.04391v1` (verified by concrete counterexamples
in `Papers/arxiv_2405_04391/Errata.lean` and documented in `README.md#formalization-notes`):

1. **Translation-invariant sumset threshold in `\label{sunflower case}`**: Conditioning on
   `φ₀ x = y` shifts each target set `E i` to `E i - {y}`. Because `Finset.sumsetThreshold S E`
   can be `0` when `0 ∈ S \ E` while `Finset.sumsetThreshold S (E - {y}) > 0` (witnessed in
   `Papers/arxiv_2405_04391/Errata.lean`), the petal support lower bound uses
   `Finset.transSumsetThreshold S (E i)` together with the standing assumption `2 ≤ S.card`.
2. **Shifted sunflower center and `t ^ (r + 1)` bound in `\label{sunflowers from balls}`**: Fixing
   a shared nonzero coordinate coefficient `u` in the inductive step replaces `φ i` by `φ i - u x_z`
   and shifts the center from `φ₀` to `φ₀ + u x_z` (witnessed in
   `Papers/arxiv_2405_04391/Errata.lean`). Moreover, at `r = 0` extracting a subset of size `t`
   requires `t ≤ k`, whereas `p ^ 0 * 0! * t ^ 0 = 1` (also witnessed in
   `Papers/arxiv_2405_04391/Errata.lean`); the threshold `p ^ r * r! * t ^ (r + 1) ≤ k` suffices
   for all `r ≥ 0`.
3. **Pairwise separation and `1 / (r + 1)` exponent in `\label{corollary after balls case}`**:
   Because the extracted sunflower has a shifted center `φ₀'`, identical forms `φ i = proj 0`
   collapse to `0` around `φ₀'` with constant cube density `1 / 2` independent of `k` (witnessed
   in `Papers/arxiv_2405_04391/Errata.lean`). Adding the `1 / (r + 1)` exponent matching
   `t ^ (r + 1)` and the pairwise separation `2 * max_u L*(S, E_u) - 1 ≤ |Z(φ_j - φ_i)|` (`i ≠ j`)
   from Section 3.3 ensures via the triangle inequality that at most one petal has support strictly
   smaller than `max_u L*(S, E_u)` relative to `φ₀'`.
-/

public section

namespace Papers.arxiv_2405_04391

open LinearMap
open scoped BigOperators

/-! ### Sunflowers of Linear Forms -/

section SunflowerDef

variable {p n : ℕ} {ι : Type*}

/-- A finite family `φ` of `ZMod p`-linear forms indexed by `I : Finset ι` constitutes a
sunflower with center `φ₀` if the petal coordinate supports `(φ i - φ₀).zmodSupport` for `i ∈ I`
are pairwise disjoint. -/
def IsLinearFormSunflower (I : Finset ι) (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) : Prop :=
  (I : Set ι).Pairwise fun i j ↦ Disjoint (φ i - φ₀).zmodSupport (φ j - φ₀).zmodSupport

/-- Definitional unfolding of `IsLinearFormSunflower`. -/
theorem isLinearFormSunflower_def (I : Finset ι) (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsLinearFormSunflower I φ₀ φ =
      ((I : Set ι).Pairwise fun i j ↦
        Disjoint (φ i - φ₀).zmodSupport (φ j - φ₀).zmodSupport) := by rfl

/-- Characterization of `IsLinearFormSunflower` in terms of pairwise disjoint petal supports. -/
@[simp, grind =]
theorem isLinearFormSunflower_iff (I : Finset ι) (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsLinearFormSunflower I φ₀ φ ↔
      (I : Set ι).Pairwise fun i j ↦
        Disjoint (φ i - φ₀).zmodSupport (φ j - φ₀).zmodSupport := by
  rw [isLinearFormSunflower_def]

/-- Subset monotonicity for `IsLinearFormSunflower`. -/
theorem IsLinearFormSunflower.mono {I J : Finset ι}
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (h : IsLinearFormSunflower J φ₀ φ) (hIJ : I ⊆ J) :
    IsLinearFormSunflower I φ₀ φ :=
  Set.Pairwise.mono (Finset.coe_subset.mpr hIJ) h

/-- Adding a common center `φ₀` to a family `φ` with pairwise disjoint supports yields a sunflower
with center `φ₀`. -/
theorem IsLinearFormSunflower.of_add {I : Finset ι}
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (h : (I : Set ι).Pairwise fun i j ↦ Disjoint (φ i).zmodSupport (φ j).zmodSupport) :
    IsLinearFormSunflower I φ₀ (fun i ↦ φ₀ + φ i) := by
  simpa [add_sub_cancel_left] using h

/-- The empty index set trivially forms a linear-form sunflower around any center. -/
theorem isLinearFormSunflower_empty (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsLinearFormSunflower (∅ : Finset ι) φ₀ φ := by simp

/-- Any singleton index set forms a linear-form sunflower around any center. -/
theorem isLinearFormSunflower_singleton (i : ι) (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    (φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) :
    IsLinearFormSunflower ({i} : Finset ι) φ₀ φ := by simp

end SunflowerDef

/-! ### Exponentially Small Cube Densities from Sunflowers -/

section SunflowerDensity

private lemma cubeDensity_le_of_sunflower_nonempty {p n : ℕ} [Fact p.Prime] {ι : Type*}
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) {I : Finset ι} (hI : I.Nonempty)
    {E : ι → Finset (ZMod p)} (hE : ∀ i ∈ I, E i ≠ Finset.univ)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsun : IsLinearFormSunflower I φ₀ φ)
    (hsupp : ∀ i ∈ I,
      (I.sup' hI fun j ↦ Finset.transSumsetThreshold S (E j)) ≤ (φ i - φ₀).zmodSupport.card) :
    Finset.cubeDensity S (fun x ↦ ∀ i ∈ I, φ i x ∈ E i) ≤
      (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^ I.card := by
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  rw [Finset.cubeDensity_eq_sum_filter S (fun x ↦ ∀ i ∈ I, φ i x ∈ E i) (fun x ↦ φ₀ x)]
  have hterm : ∀ y : ZMod p,
      Finset.cubeDensity S (fun x ↦ (∀ i ∈ I, φ i x ∈ E i) ∧ φ₀ x = y) ≤
        (1 - Finset.minNonzeroCubeProb p S) ^ I.card := fun y ↦ by
    have hmono : Finset.cubeDensity S (fun x ↦ (∀ i ∈ I, φ i x ∈ E i) ∧ φ₀ x = y) ≤
        Finset.cubeDensity S (fun x ↦ ∀ i ∈ I, (φ i - φ₀) x ∈ (E i).image (· - y)) :=
      Finset.cubeDensity_mono fun x _ ⟨hxE, hxy⟩ i hi ↦ by
        rw [LinearMap.sub_apply, hxy]; exact Finset.mem_image_of_mem (· - y) (hxE i hi)
    have hprod : Finset.cubeDensity S (fun x ↦ ∀ i ∈ I, (φ i - φ₀) x ∈ (E i).image (· - y)) =
        ∏ i ∈ I, Finset.cubeDensity S (fun x ↦ (φ i - φ₀) x ∈ (E i).image (· - y)) :=
      Finset.cubeDensity_forall_mem_eq_prod hSne I (fun i ↦ (φ i - φ₀).zmodSupport)
        ((isLinearFormSunflower_iff I φ₀ φ).mp hsun)
        (fun i x ↦ (φ i - φ₀) x ∈ (E i).image (· - y)) fun i _ x₁ x₂ hx12 ↦ by
          rw [eq_of_eqOn_zmodSupport (φ i - φ₀) fun k hk ↦ hx12 k hk]
    refine hmono.trans (hprod.trans_le ?_)
    refine (Finset.prod_le_prod₀ (fun _ _ ↦ Finset.cubeDensity_nonneg S _) fun i hi ↦ ?_).trans_eq
      (Finset.prod_const _)
    exact cubeDensity_mem_le_one_sub_of_transSumsetThreshold_le hS (hE i hi)
      ((Finset.le_sup' (fun j ↦ Finset.transSumsetThreshold S (E j)) hi).trans (hsupp i hi)) y
  exact (Finset.sum_le_sum fun y _ ↦ hterm y).trans_eq
    (by rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul])

/-- Upper bound on the cube density of a conjunction of strict-subset constraints `φ i x ∈ E i`
(`i ∈ I`) when `φ` forms a sunflower with center `φ₀` and every petal support `(φ i - φ₀)` has
size at least the maximum translation-invariant sumset threshold over `I`. -/
theorem cubeDensity_le_of_sunflower {p n : ℕ} [Fact p.Prime] {ι : Type*}
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) {I : Finset ι}
    {E : ι → Finset (ZMod p)} (hE : ∀ i ∈ I, E i ≠ Finset.univ)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsun : IsLinearFormSunflower I φ₀ φ)
    (hsupp : ∀ i ∈ I,
      (I.sup fun j ↦ Finset.transSumsetThreshold S (E j)) ≤ (φ i - φ₀).zmodSupport.card) :
    Finset.cubeDensity S (fun x ↦ ∀ i ∈ I, φ i x ∈ E i) ≤
      (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^ I.card := by
  rcases I.eq_empty_or_nonempty with rfl | hI
  · simp only [Finset.card_empty, pow_zero, mul_one]
    exact (Finset.cubeDensity_le_one S _).trans (by exact_mod_cast (Fact.out : p.Prime).one_lt.le)
  · exact cubeDensity_le_of_sunflower_nonempty hS hI hE hsun fun i hi ↦ by
      rw [Finset.sup'_eq_sup]; exact hsupp i hi

/-- `Fin k`-indexed sunflower cube-density bound for shifted forms `φ₀ + φ i` (`1 ≤ k`). -/
theorem cubeDensity_fin_le_of_sunflower {p n k : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {E : Fin k → Finset (ZMod p)} (hE : ∀ i, E i ≠ Finset.univ)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsun : IsLinearFormSunflower Finset.univ φ₀ (fun i ↦ φ₀ + φ i))
    (hsupp : ∀ i,
      (Finset.univ.sup fun j ↦ Finset.transSumsetThreshold S (E j)) ≤ (φ i).zmodSupport.card) :
    Finset.cubeDensity S (fun x ↦ ∀ i, (φ₀ + φ i) x ∈ E i) ≤
      (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^ k := by
  have hI : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  have hbound := cubeDensity_le_of_sunflower_nonempty hS hI (fun i _ ↦ hE i) hsun fun i _ ↦ by
    rw [Finset.sup'_eq_sup, add_sub_cancel_left]; exact hsupp i
  simpa [Finset.card_univ, Fintype.card_fin] using hbound

end SunflowerDensity

/-! ### Extracting Sunflowers from Support-Distance Balls -/

section SunflowerFromBall

private lemma isLinearFormSunflower_insert {p n : ℕ} {ι : Type*} [DecidableEq ι]
    {M : Finset ι} {i : ι} {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hM : IsLinearFormSunflower M φ₀ φ)
    (hi : ∀ j ∈ M, Disjoint (φ i - φ₀).zmodSupport (φ j - φ₀).zmodSupport) :
    IsLinearFormSunflower (insert i M) φ₀ φ := by
  rw [isLinearFormSunflower_iff, Finset.coe_insert, Set.pairwise_insert]
  exact ⟨hM, fun j hj _ ↦ ⟨hi j hj, (hi j hj).symm⟩⟩

private lemma zmodSupport_sub_add_smul_proj_subset_erase {p n : ℕ}
    (φ φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p) (z : Fin n) (u : ZMod p)
    (hu : (φ - φ₀) (Pi.single z 1) = u) :
    (φ - (φ₀ + u • LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) z)).zmodSupport ⊆
      (φ - φ₀).zmodSupport.erase z := by
  intro w hw
  rw [mem_zmodSupport_iff] at hw
  have hval : (φ - (φ₀ + u • LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) z))
      (Pi.single w 1) =
        (φ - φ₀) (Pi.single w 1) - u * Pi.single (M := fun _ : Fin n ↦ ZMod p) w 1 z := by
    simp [sub_add_eq_sub_sub, smul_eq_mul]
  rw [hval] at hw
  have hwz : w ≠ z := by rintro rfl; simp [hu] at hw
  have h0 : Pi.single (M := fun _ : Fin n ↦ ZMod p) w 1 z = 0 := Pi.single_eq_of_ne' hwz 1
  exact Finset.mem_erase.mpr ⟨hwz, (mem_zmodSupport_iff (φ - φ₀) w).mpr (by simpa [h0] using hw)⟩

private lemma exists_fiber_ge_of_mul_le {α β : Type*} [DecidableEq β]
    {s : Finset α} {P : Finset β} {N : ℕ} (g : {x // x ∈ s} → β)
    (hg : ∀ x : {x // x ∈ s}, g x ∈ P) (hN : 0 < N) (hs : 0 < s.card)
    (hmul : P.card * N ≤ s.card) :
    ∃ y ∈ P, N ≤ ({x ∈ s.attach | g x = y}).card := by
  obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp hs
  have hP_pos : 0 < P.card := Finset.card_pos.mpr ⟨g ⟨i₁, hi₁⟩, hg ⟨i₁, hi₁⟩⟩
  by_contra hall
  push Not at hall
  have hsum_eq : s.attach.card = ∑ y ∈ P, ({x ∈ s.attach | g x = y}).card :=
    Finset.card_eq_sum_card_fiberwise fun x _ ↦ hg x
  have hsum_le : ∑ y ∈ P, ({x ∈ s.attach | g x = y}).card ≤ P.card * (N - 1) :=
    (Finset.sum_le_sum fun y hy ↦ Nat.le_sub_one_of_lt (hall y hy)).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
  rw [Finset.card_attach] at hsum_eq
  have hlt_PN : P.card * (N - 1) < P.card * N :=
    Nat.mul_lt_mul_of_pos_left (Nat.sub_one_lt hN.ne') hP_pos
  omega

private lemma mul_card_le_sdiff_of_ball_bound {p t r z u_card i_card : ℕ}
    (hp2 : 2 ≤ p) (ht : 1 ≤ t) (hz : z ≤ t - 1) (hu : u_card ≤ (t - 1) * (r + 1))
    (hcard : p ^ (r + 1) * (r + 1).factorial * t ^ (r + 2) ≤ i_card + z) :
    let N := p ^ r * r.factorial * t ^ (r + 1)
    u_card * (p - 1) * N ≤ i_card ∧ 0 < N ∧ 0 < i_card := by
  intro N
  have hN_ge_t : t ≤ N := by
    have ht_pow : t ≤ t ^ (r + 1) := by
      rw [pow_succ']; exact Nat.le_mul_of_pos_right t (Nat.one_le_pow r t ht)
    calc
      t = 1 * 1 * t := by ring
      _ ≤ p ^ r * r.factorial * t ^ (r + 1) := Nat.mul_le_mul
          (Nat.mul_le_mul (Nat.one_le_pow r p (by omega)) (Nat.factorial_pos r)) ht_pow
  have hN_pos : 0 < N := lt_of_lt_of_le ht hN_ge_t
  have hfac_eq : p * (r + 1) * t * N = p ^ (r + 1) * (r + 1).factorial * t ^ (r + 2) := by
    dsimp [N]; rw [pow_succ, Nat.factorial_succ, pow_succ]; ring
  have hpr_ge : 2 ≤ p * (r + 1) := by nlinarith
  have hprN : t ≤ p * (r + 1) * N := by nlinarith
  have hP_le : u_card * (p - 1) ≤ (t - 1) * (r + 1) * p :=
    (Nat.mul_le_mul_right _ hu).trans (Nat.mul_le_mul_left _ (Nat.sub_le p 1))
  have hsum_le : u_card * (p - 1) * N + z ≤ p * (r + 1) * t * N := by
    calc
      u_card * (p - 1) * N + z
          ≤ (t - 1) * (r + 1) * p * N + (t - 1) :=
            Nat.add_le_add (Nat.mul_le_mul_right N hP_le) hz
      _ ≤ (t - 1) * (p * (r + 1) * N) + p * (r + 1) * N := by
            rw [show (t - 1) * (r + 1) * p * N = (t - 1) * (p * (r + 1) * N) by ring]; omega
      _ = p * (r + 1) * t * N := by
            rw [show (t - 1) * (p * (r + 1) * N) + p * (r + 1) * N =
              ((t - 1) + 1) * (p * (r + 1) * N) by ring, show t - 1 + 1 = t by omega]; ring
  have hi_pos : 0 < i_card := by
    have h1 : 2 * t ≤ p * (r + 1) * t := Nat.mul_le_mul_right t hpr_ge
    have h2 : p * (r + 1) * t ≤ p * (r + 1) * t * N := Nat.le_mul_of_pos_right _ hN_pos
    omega
  exact ⟨by omega, hN_pos, hi_pos⟩

private lemma exists_smaller_ball_or_sunflower {p n t r : ℕ} [Fact p.Prime] {ι : Type*}
    (ht : 1 ≤ t) {I₀ : Finset ι} (hI₀ : I₀.Nonempty)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsupp : ∀ i ∈ I₀, (φ i - φ₀).zmodSupport.card ≤ r + 1)
    (hcard : p ^ (r + 1) * (r + 1).factorial * t ^ (r + 2) ≤ I₀.card) :
    (∃ I ⊆ I₀, I.card = t ∧ IsLinearFormSunflower I φ₀ φ) ∨
      ∃ J ⊆ I₀, ∃ φ₀_next : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
        J.Nonempty ∧ p ^ r * r.factorial * t ^ (r + 1) ≤ J.card ∧
          ∀ i ∈ J, (φ i - φ₀_next).zmodSupport.card ≤ r := by
  classical
  let 𝒞 : Finset (Finset ι) := I₀.powerset.filter fun S ↦ IsLinearFormSunflower S φ₀ φ
  obtain ⟨i_init, hi_init⟩ := hI₀
  obtain ⟨M, hM_mem, hM_max⟩ := 𝒞.exists_max_image Finset.card ⟨{i_init}, Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hi_init),
      isLinearFormSunflower_singleton i_init φ₀ φ⟩⟩
  have hM_sub : M ⊆ I₀ := Finset.mem_powerset.mp (Finset.mem_filter.mp hM_mem).1
  have hM_sun : IsLinearFormSunflower M φ₀ φ := (Finset.mem_filter.mp hM_mem).2
  have hnot_disj : ∀ i ∈ I₀, i ∉ M →
      ¬ ∀ j ∈ M, Disjoint (φ i - φ₀).zmodSupport (φ j - φ₀).zmodSupport := fun i hiI₀ hiM hd ↦ by
    have hle := hM_max (insert i M) (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.insert_subset hiI₀ hM_sub),
        isLinearFormSunflower_insert hM_sun hd⟩)
    rw [Finset.card_insert_of_notMem hiM] at hle; omega
  by_cases htM : t ≤ M.card
  · obtain ⟨I, hIM, hI_card⟩ := Finset.exists_subset_card_eq htM
    exact Or.inl ⟨I, hIM.trans hM_sub, hI_card, hM_sun.mono hIM⟩
  · right
    have hM_lt : M.card < t := Nat.lt_of_not_le htM
    let Z₀ : Finset ι := I₀.filter fun i ↦ (φ i - φ₀).zmodSupport = ∅
    have hZ₀_le : Z₀.card ≤ t - 1 := (Finset.card_le_card (s := Z₀) (t := M) fun i hiZ ↦ by
      obtain ⟨hiI₀, hi0⟩ := Finset.mem_filter.mp hiZ
      by_contra hiM
      exact hnot_disj i hiI₀ hiM fun _ _ ↦ by rw [hi0]; exact Finset.disjoint_empty_left _).trans
      (by omega)
    let I₁ : Finset ι := I₀ \ Z₀
    let U : Finset (Fin n) := M.biUnion fun j ↦ (φ j - φ₀).zmodSupport
    have hU_card : U.card ≤ (t - 1) * (r + 1) :=
      Finset.card_biUnion_le.trans (((Finset.sum_le_sum fun j hj ↦ hsupp j (hM_sub hj)).trans_eq
        (by rw [Finset.sum_const, smul_eq_mul])).trans (Nat.mul_le_mul_right _ (by omega)))
    have hinter : ∀ i ∈ I₁, ((φ i - φ₀).zmodSupport ∩ U).Nonempty := fun i hi₁ ↦ by
      obtain ⟨hiI₀, hiZ⟩ := Finset.mem_sdiff.mp hi₁
      have hne_emp : (φ i - φ₀).zmodSupport ≠ ∅ := fun h0 ↦ hiZ (Finset.mem_filter.mpr ⟨hiI₀, h0⟩)
      rw [Finset.not_disjoint_iff_nonempty_inter.symm]; intro hdisj
      by_cases hiM : i ∈ M
      · exact hne_emp ((Finset.inter_self _).symm.trans (Finset.disjoint_iff_inter_eq_empty.mp
          (hdisj.mono_right (Finset.subset_biUnion_of_mem (fun k ↦ (φ k - φ₀).zmodSupport) hiM))))
      · exact hnot_disj i hiI₀ hiM fun j hjM ↦
          hdisj.mono_right (Finset.subset_biUnion_of_mem (fun k ↦ (φ k - φ₀).zmodSupport) hjM)
    have hsplit : I₁.card + Z₀.card = I₀.card :=
      Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ I₀)
    obtain ⟨hmul, hN_pos, hI₁_pos⟩ := mul_card_le_sdiff_of_ball_bound
      (Fact.out : p.Prime).two_le ht hZ₀_le hU_card (hsplit ▸ hcard)
    let P : Finset (Fin n × ZMod p) := U ×ˢ (Finset.univ : Finset (ZMod p)).erase 0
    have hP_eq : P.card = U.card * (p - 1) := by
      rw [Finset.card_product, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card]
    let g : {x // x ∈ I₁} → Fin n × ZMod p := fun x ↦
      let z := (hinter x.1 x.2).choose
      (z, (φ x.1 - φ₀) (Pi.single z 1))
    have hg_mem : ∀ x : {x // x ∈ I₁}, g x ∈ P := fun x ↦ by
      obtain ⟨hz_supp, hz_U⟩ := Finset.mem_inter.mp (hinter x.1 x.2).choose_spec
      exact Finset.mem_product.mpr ⟨hz_U, Finset.mem_erase.mpr
        ⟨(mem_zmodSupport_iff (φ x.1 - φ₀) _).mp hz_supp, Finset.mem_univ _⟩⟩
    obtain ⟨zu, _, hfiber⟩ := exists_fiber_ge_of_mul_le g hg_mem hN_pos hI₁_pos (hP_eq ▸ hmul)
    let J : Finset ι := ({x ∈ I₁.attach | g x = zu}).map ⟨Subtype.val, Subtype.val_injective⟩
    have hJ_card : p ^ r * r.factorial * t ^ (r + 1) ≤ J.card := by simpa [J] using hfiber
    have hJ_sub : J ⊆ I₀ := fun i hiJ ↦ by
      obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hiJ; exact (Finset.mem_sdiff.mp x.2).1
    let φ₀_next : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p :=
      φ₀ + zu.2 • LinearMap.proj (R := ZMod p) (φ := fun _ : Fin n ↦ ZMod p) zu.1
    refine ⟨J, hJ_sub, φ₀_next, Finset.card_pos.mp (lt_of_lt_of_le hN_pos hJ_card), hJ_card,
      fun i hiJ ↦ ?_⟩
    have hiI₀ : i ∈ I₀ := hJ_sub hiJ
    obtain ⟨x, hx_mem, rfl⟩ := Finset.mem_map.mp hiJ
    dsimp only [Function.Embedding.coeFn_mk] at hiI₀ ⊢
    have hg_eq : g x = zu := (Finset.mem_filter.mp hx_mem).2
    let z := (hinter x.1 x.2).choose
    have hz1 : z = zu.1 := congrArg Prod.fst hg_eq
    have hz2 : (φ x.1 - φ₀) (Pi.single z 1) = zu.2 := congrArg Prod.snd hg_eq
    have hz_supp : zu.1 ∈ (φ x.1 - φ₀).zmodSupport :=
      hz1 ▸ (Finset.mem_inter.mp (hinter x.1 x.2).choose_spec).1
    rw [hz1] at hz2
    have hle1 : (φ x.1 - φ₀_next).zmodSupport.card ≤
        ((φ x.1 - φ₀).zmodSupport.erase zu.1).card :=
      Finset.card_le_card (zmodSupport_sub_add_smul_proj_subset_erase (φ x.1) φ₀ zu.1 zu.2 hz2)
    rw [Finset.card_erase_of_mem hz_supp] at hle1
    have hle2 : (φ x.1 - φ₀).zmodSupport.card ≤ r + 1 := hsupp x.1 hiI₀
    have hpos_supp : 1 ≤ (φ x.1 - φ₀).zmodSupport.card := Finset.card_pos.mpr ⟨zu.1, hz_supp⟩
    omega

private lemma exists_sunflower_subset_of_ball_pos {p n t r : ℕ} [Fact p.Prime] {ι : Type*}
    (ht : 1 ≤ t) {I₀ : Finset ι} (hI₀ : I₀.Nonempty)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsupp : ∀ i ∈ I₀, (φ i - φ₀).zmodSupport.card ≤ r)
    (hcard : p ^ r * r.factorial * t ^ (r + 1) ≤ I₀.card) :
    ∃ I ⊆ I₀, ∃ φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
      I.card = t ∧ IsLinearFormSunflower I φ₀' φ := by
  induction r generalizing I₀ φ₀ with
  | zero =>
    obtain ⟨I, hI_sub, hI_card⟩ :=
      Finset.exists_subset_card_eq (by simpa using hcard : t ≤ I₀.card)
    refine ⟨I, hI_sub, φ₀, hI_card, (isLinearFormSunflower_iff I φ₀ φ).mpr fun i hi _ _ _ ↦ ?_⟩
    have hi0 : (φ i - φ₀).zmodSupport = ∅ :=
      Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero (hsupp i (hI_sub hi)))
    dsimp only; rw [hi0]; exact Finset.disjoint_empty_left _
  | succ r ih =>
    rcases exists_smaller_ball_or_sunflower ht hI₀ hsupp hcard with
      ⟨I, hI_sub, hI_card, hsun⟩ | ⟨J, hJ_sub, φ₀_next, hJ_ne, hJ_card, hJ_supp⟩
    · exact ⟨I, hI_sub, φ₀, hI_card, hsun⟩
    · obtain ⟨I, hIJ, φ₀', hI_card, hsun⟩ := ih hJ_ne hJ_supp hJ_card
      exact ⟨I, hIJ.trans hJ_sub, φ₀', hI_card, hsun⟩

/-- Erdős--Rado sunflower extraction inside a support-distance ball of radius `r`: if a finite
subfamily `I₀` of `ZMod p`-linear forms lies within support distance `r` of `φ₀` and satisfies
`p ^ r * r.factorial * t ^ (r + 1) ≤ I₀.card`, then `I₀` contains a `t`-element sunflower `I`
around some center `φ₀'`. -/
theorem exists_sunflower_subset_of_ball {p n t r : ℕ} [Fact p.Prime] {ι : Type*}
    {I₀ : Finset ι} {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsupp : ∀ i ∈ I₀, (φ i - φ₀).zmodSupport.card ≤ r)
    (hcard : p ^ r * r.factorial * t ^ (r + 1) ≤ I₀.card) :
    ∃ I ⊆ I₀, ∃ φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p,
      I.card = t ∧ IsLinearFormSunflower I φ₀' φ := by
  rcases Nat.eq_zero_or_pos t with rfl | ht
  · exact ⟨∅, Finset.empty_subset _, φ₀, Finset.card_empty, isLinearFormSunflower_empty φ₀ φ⟩
  · have hp_pos : 0 < p ^ r := pow_pos (Fact.out : p.Prime).pos r
    have hfac_pos : 0 < r.factorial := Nat.factorial_pos r
    have ht_pos : 0 < t ^ (r + 1) := pow_pos ht (r + 1)
    have hI₀ : I₀.Nonempty := Finset.card_pos.mp ((by positivity : 0 < _).trans_le hcard)
    exact exists_sunflower_subset_of_ball_pos ht hI₀ hsupp hcard

/-- `Fin k`-indexed sunflower extraction from a support-distance ball of radius `r` (`1 ≤ t`,
`1 ≤ k`). -/
theorem exists_sunflower_from_ball {p n t k r : ℕ} [Fact p.Prime] (ht : 1 ≤ t) (hk : 1 ≤ k)
    (φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p)
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsupp : ∀ i, (φ i).zmodSupport.card ≤ r)
    (hk_bound : p ^ r * r.factorial * t ^ (r + 1) ≤ k) :
    ∃ (I : Finset (Fin k)) (φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p),
      I.card = t ∧ IsLinearFormSunflower I φ₀' (fun i ↦ φ₀ + φ i) := by
  have hI₀ : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  obtain ⟨I, _, φ₀', hI_card, hsun⟩ :=
    exists_sunflower_subset_of_ball_pos (φ₀ := φ₀) (φ := fun i ↦ φ₀ + φ i) ht hI₀
      (fun i _ ↦ by simpa [add_sub_cancel_left] using hsupp i)
      (by simpa [Finset.card_univ, Fintype.card_fin] using hk_bound)
  exact ⟨I, φ₀', hI_card, hsun⟩

end SunflowerFromBall

/-! ### Cube Density Bounds for Pairwise-Separated Support Balls -/

section BallDensity

/-- Given a nonempty sunflower `I ⊆ J` around center `φ₀'` within a pairwise `(2 * L - 1)`-separated
family on `J`, dropping at most one short petal yields a subset `I' ⊆ J` of size `I.card - 1`
which remains a sunflower around `φ₀'` and has every petal support of size at least `L`. -/
theorem exists_petal_subset_card_pred_of_sep {p n L : ℕ} {ι : Type*}
    {J I : Finset ι} (hIJ : I ⊆ J) (hI : I.Nonempty)
    {φ₀' : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsun : IsLinearFormSunflower I φ₀' φ)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → 2 * L - 1 ≤ (φ j - φ i).zmodSupport.card) :
    ∃ I' ⊆ J, I'.card = I.card - 1 ∧ IsLinearFormSunflower I' φ₀' φ ∧
      ∀ i ∈ I', L ≤ (φ i - φ₀').zmodSupport.card := by
  classical
  by_cases hbad : ∃ i₀ ∈ I, (φ i₀ - φ₀').zmodSupport.card < L
  · obtain ⟨i₀, hi₀I, hi₀_lt⟩ := hbad
    refine ⟨I.erase i₀, (Finset.erase_subset i₀ I).trans hIJ, Finset.card_erase_of_mem hi₀I,
      hsun.mono (Finset.erase_subset i₀ I), fun i hi ↦ ?_⟩
    obtain ⟨hne, hiI⟩ := Finset.mem_erase.mp hi
    by_contra hlt; push Not at hlt
    have htri : (φ i - φ i₀).zmodSupport.card ≤
        (φ i - φ₀').zmodSupport.card + (φ i₀ - φ₀').zmodSupport.card := by
      rw [show φ i - φ i₀ = (φ i - φ₀') - (φ i₀ - φ₀') by abel]
      exact card_zmodSupport_sub_le _ _
    have hge := hsep i₀ (hIJ hi₀I) i (hIJ hiI) hne.symm
    omega
  · push Not at hbad
    obtain ⟨i₀, hi₀I⟩ := hI
    exact ⟨I.erase i₀, (Finset.erase_subset i₀ I).trans hIJ, Finset.card_erase_of_mem hi₀I,
      hsun.mono (Finset.erase_subset i₀ I), fun i hi ↦ hbad i (Finset.mem_of_mem_erase hi)⟩

private lemma cubeDensity_mem_le_pow_of_ball_aux {p n r : ℕ} [Fact p.Prime] {ι : Type*}
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) {J : Finset ι} (hJ : J.Nonempty)
    {E : ι → Finset (ZMod p)} (hE : ∀ i ∈ J, E i ≠ Finset.univ)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsupp : ∀ i ∈ J, (φ i - φ₀).zmodSupport.card ≤ r)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      2 * (J.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
        (φ j - φ i).zmodSupport.card)
    (ht : 1 ≤ ⌊((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
      (1 / ((r + 1 : ℕ) : ℝ))⌋₊) :
    Finset.cubeDensity S (fun x ↦ ∀ i ∈ J, φ i x ∈ E i) ≤
      (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^
        (⌊((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
          (1 / ((r + 1 : ℕ) : ℝ))⌋₊ - 1) := by
  set D : ℝ := (p : ℝ) ^ r * (r.factorial : ℝ)
  set M : ℝ := (J.card : ℝ) / D
  set t : ℕ := ⌊M ^ (1 / ((r + 1 : ℕ) : ℝ))⌋₊
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hD_pos : 0 < D := mul_pos (pow_pos hp_pos r) (by exact_mod_cast Nat.factorial_pos r)
  have hM_pos : 0 < M := div_pos (Nat.cast_pos.mpr hJ.card_pos) hD_pos
  have hr1_ne : ((r + 1 : ℕ) : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.succ_pos r)).ne'
  have ht_pow_le_M : (t : ℝ) ^ (r + 1) ≤ M := by
    calc
      (t : ℝ) ^ (r + 1) ≤ (M ^ (1 / ((r + 1 : ℕ) : ℝ))) ^ (r + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg t) (Nat.floor_le (Real.rpow_nonneg hM_pos.le _)) _
      _ = M ^ ((1 / ((r + 1 : ℕ) : ℝ)) * ((r + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
      _ = M := by rw [one_div_mul_cancel hr1_ne, Real.rpow_one]
  have hcard : p ^ r * r.factorial * t ^ (r + 1) ≤ J.card := (Nat.cast_le (α := ℝ)).mp <| by
    have hmul : D * (t : ℝ) ^ (r + 1) ≤ (J.card : ℝ) := by
      rw [mul_comm]; exact (le_div_iff₀ hD_pos).mp ht_pow_le_M
    push_cast; simpa [D] using hmul
  obtain ⟨I, hIJ, φ₀', hI_card, hsun⟩ := exists_sunflower_subset_of_ball_pos ht hJ hsupp hcard
  obtain ⟨I', hI'J, hI'_card, hsun', hsupp'⟩ :=
    exists_petal_subset_card_pred_of_sep hIJ (Finset.card_pos.mp (by omega)) hsun hsep
  refine (Finset.cubeDensity_mono fun _ _ hx i hi ↦ hx i (hI'J hi)).trans ?_
  have hbound := cubeDensity_le_of_sunflower hS (fun i hi ↦ hE i (hI'J hi)) hsun' fun i hi ↦
    (Finset.sup_mono hI'J).trans (hsupp' i hi)
  rwa [hI'_card, hI_card] at hbound

/-- Integer-floor cube-density upper bound for a finite family `J : Finset ι` of
pairwise-separated `ZMod p`-linear forms contained in a support-distance ball of radius `r` around
`φ₀`. -/
theorem cubeDensity_mem_le_pow_of_ball {p n r : ℕ} [Fact p.Prime] {ι : Type*}
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) {J : Finset ι}
    {E : ι → Finset (ZMod p)} (hE : ∀ i ∈ J, E i ≠ Finset.univ)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsupp : ∀ i ∈ J, (φ i - φ₀).zmodSupport.card ≤ r)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      2 * (J.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
        (φ j - φ i).zmodSupport.card)
    (ht : 1 ≤ ⌊((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
      (1 / ((r + 1 : ℕ) : ℝ))⌋₊) :
    Finset.cubeDensity S (fun x ↦ ∀ i ∈ J, φ i x ∈ E i) ≤
      (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^
        (⌊((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
          (1 / ((r + 1 : ℕ) : ℝ))⌋₊ - 1) := by
  have hJ : J.Nonempty := by
    by_contra hJ0; rw [Finset.not_nonempty_iff_eq_empty] at hJ0
    simp only [hJ0, Finset.card_empty, CharP.cast_eq_zero, zero_div, one_div, Nat.cast_add,
      Nat.cast_one, Nat.one_le_floor_iff] at ht
    rw [Real.zero_rpow (inv_ne_zero (Nat.cast_add_one_ne_zero r))] at ht; linarith
  exact cubeDensity_mem_le_pow_of_ball_aux hS hJ hE hsupp hsep ht

private lemma pow_one_sub_le_exp_of_two_le {β x : ℝ} (hβ_nonneg : 0 ≤ β) (hβ_le_one : β ≤ 1)
    (hx : 2 ≤ x) :
    (1 - β) ^ (⌊x⌋₊ - 1) ≤ Real.exp (-β * (x - 2)) := by
  have ht2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
  have hlt : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have hsub_le : x - 2 ≤ ((⌊x⌋₊ - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ ⌊x⌋₊), Nat.cast_one]; linarith
  have h1 : 1 - β ≤ Real.exp (-β) := by linarith [Real.add_one_le_exp (-β)]
  calc
    (1 - β) ^ (⌊x⌋₊ - 1) ≤ (Real.exp (-β)) ^ (⌊x⌋₊ - 1) := pow_le_pow_left₀ (by linarith) h1 _
    _ = Real.exp (-β * ((⌊x⌋₊ - 1 : ℕ) : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
    _ ≤ Real.exp (-β * (x - 2)) := Real.exp_le_exp.mpr (by nlinarith)

private lemma le_mul_exp_of_lt_two {p : ℕ} [Fact p.Prime] {d β x : ℝ} (hd : d ≤ 1)
    (hβ : 0 ≤ β) (hx : x < 2) :
    d ≤ (p : ℝ) * Real.exp (-β * (x - 2)) := by
  have hexp : 1 ≤ Real.exp (-β * (x - 2)) := Real.one_le_exp (by nlinarith)
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  nlinarith

/-- Unconditional stretched-exponential cube-density bound for any finite family `J : Finset ι` of
pairwise-separated `ZMod p`-linear forms contained in a support-distance ball of radius `r` around
`φ₀`. -/
theorem cubeDensity_mem_le_of_ball {p n r : ℕ} [Fact p.Prime] {ι : Type*}
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card) {J : Finset ι}
    {E : ι → Finset (ZMod p)} (hE : ∀ i ∈ J, E i ≠ Finset.univ)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : ι → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsupp : ∀ i ∈ J, (φ i - φ₀).zmodSupport.card ≤ r)
    (hsep : ∀ i ∈ J, ∀ j ∈ J, i ≠ j →
      2 * (J.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
        (φ j - φ i).zmodSupport.card) :
    Finset.cubeDensity S (fun x ↦ ∀ i ∈ J, φ i x ∈ E i) ≤
      (p : ℝ) * Real.exp (-Finset.minNonzeroCubeProb p S *
        (((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
          (1 / ((r + 1 : ℕ) : ℝ)) - 2)) := by
  set x : ℝ := ((J.card : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^ (1 / ((r + 1 : ℕ) : ℝ))
  by_cases hx : 2 ≤ x
  · refine (cubeDensity_mem_le_pow_of_ball hS hE hsupp hsep
      (le_trans (by omega : 1 ≤ 2) (Nat.le_floor hx))).trans ?_
    exact mul_le_mul_of_nonneg_left (pow_one_sub_le_exp_of_two_le
      (Finset.minNonzeroCubeProb_nonneg p S) (Finset.minNonzeroCubeProb_le_one p S) hx)
      (by positivity)
  · exact le_mul_exp_of_lt_two (Finset.cubeDensity_le_one S _)
      (Finset.minNonzeroCubeProb_nonneg p S) (lt_of_not_ge hx)

/-- `Fin k`-indexed integer-floor cube-density bound for pairwise-separated linear forms in a
support-distance ball of radius `r` (`1 ≤ k`, `2 ≤ t`). -/
theorem cubeDensity_le_pow_of_ball {p n k r : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {E : Fin k → Finset (ZMod p)} (hE : ∀ i, E i ≠ Finset.univ)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsupp : ∀ i,
      (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) ≤
        (φ i).zmodSupport.card ∧ (φ i).zmodSupport.card ≤ r)
    (hsep : ∀ i j, i ≠ j →
      2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
        (φ j - φ i).zmodSupport.card)
    (ht : 2 ≤ ⌊((k : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
      (1 / ((r + 1 : ℕ) : ℝ))⌋₊) :
    Finset.cubeDensity S (fun x ↦ ∀ i, (φ₀ + φ i) x ∈ E i) ≤
      (p : ℝ) * (1 - Finset.minNonzeroCubeProb p S) ^
        (⌊((k : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
          (1 / ((r + 1 : ℕ) : ℝ))⌋₊ - 1) := by
  have hJ : (Finset.univ : Finset (Fin k)).Nonempty := Finset.univ_nonempty_iff.mpr ⟨⟨0, hk⟩⟩
  have hbound := cubeDensity_mem_le_pow_of_ball_aux (φ₀ := φ₀) (φ := fun i ↦ φ₀ + φ i)
    hS hJ (fun i _ ↦ hE i)
    (fun i _ ↦ by simpa [add_sub_cancel_left] using (hsupp i).2)
    (fun i _ j _ hij ↦ by simpa [add_sub_add_left_eq_sub] using hsep i j hij)
    (by rw [Finset.card_univ, Fintype.card_fin]; exact le_trans (by omega : 1 ≤ 2) ht)
  simpa [Finset.card_univ, Fintype.card_fin] using hbound

/-- Unconditional `Fin k`-indexed stretched-exponential cube-density bound for pairwise-separated
linear forms contained in a support-distance ball of radius `r` (`1 ≤ k`). -/
theorem cubeDensity_le_of_ball {p n k r : ℕ} [Fact p.Prime] (hk : 1 ≤ k)
    {S : Finset (ZMod p)} (hS : 2 ≤ S.card)
    {E : Fin k → Finset (ZMod p)} (hE : ∀ i, E i ≠ Finset.univ)
    {φ₀ : (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    {φ : Fin k → (Fin n → ZMod p) →ₗ[ZMod p] ZMod p}
    (hsupp : ∀ i,
      (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) ≤
        (φ i).zmodSupport.card ∧ (φ i).zmodSupport.card ≤ r)
    (hsep : ∀ i j, i ≠ j →
      2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
        (φ j - φ i).zmodSupport.card) :
    Finset.cubeDensity S (fun x ↦ ∀ i, (φ₀ + φ i) x ∈ E i) ≤
      (p : ℝ) * Real.exp (-Finset.minNonzeroCubeProb p S *
        (((k : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^
          (1 / ((r + 1 : ℕ) : ℝ)) - 2)) := by
  set x : ℝ := ((k : ℝ) / ((p : ℝ) ^ r * (r.factorial : ℝ))) ^ (1 / ((r + 1 : ℕ) : ℝ))
  by_cases hx : 2 ≤ x
  · exact (cubeDensity_le_pow_of_ball hk hS hE hsupp hsep (Nat.le_floor hx)).trans <|
      mul_le_mul_of_nonneg_left (pow_one_sub_le_exp_of_two_le
        (Finset.minNonzeroCubeProb_nonneg p S) (Finset.minNonzeroCubeProb_le_one p S) hx)
        (by positivity)
  · exact le_mul_exp_of_lt_two (Finset.cubeDensity_le_one S _)
      (Finset.minNonzeroCubeProb_nonneg p S) (lt_of_not_ge hx)

end BallDensity

/-! ### Non-Vacuity Witness on `ZMod 3` -/

section Witnesses

local instance instFactPrimeThreeSunflower : Fact (Nat.Prime 3) := ⟨by decide⟩

/-- Non-degenerate witness on `ZMod 3` (`S = {0, 1}`, `k = 2`, `r = 1`, `n = 2`, `E _ = {0}`)
jointly inhabiting every hypothesis of `cubeDensity_le_of_ball`. -/
theorem cubeDensity_le_of_ball_witness_zmod_three :
    let S : Finset (ZMod 3) := {0, 1}
    let E : Fin 2 → Finset (ZMod 3) := fun _ ↦ {0}
    let φ₀ : (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 := 0
    let φ : Fin 2 → (Fin 2 → ZMod 3) →ₗ[ZMod 3] ZMod 3 :=
      fun i ↦ LinearMap.proj (R := ZMod 3) (φ := fun _ : Fin 2 ↦ ZMod 3) i
    (∀ i, (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) ≤
      (φ i).zmodSupport.card ∧ (φ i).zmodSupport.card ≤ 1) ∧
    (∀ i j, i ≠ j →
      2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
        (φ j - φ i).zmodSupport.card) ∧
    Finset.cubeDensity S (fun x ↦ ∀ i, (φ₀ + φ i) x ∈ E i) ≤
      (3 : ℝ) * Real.exp (-Finset.minNonzeroCubeProb 3 S *
        (((2 : ℝ) / ((3 : ℝ) ^ 1 * ((1 : ℕ).factorial : ℝ))) ^
          (1 / ((1 + 1 : ℕ) : ℝ)) - 2)) := by
  intro S E φ₀ φ
  have hL_le : Finset.transSumsetThreshold S {0} ≤ 1 := Finset.transSumsetThreshold_le_card S {0}
  have hsupp : ∀ i, (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) ≤
      (φ i).zmodSupport.card ∧ (φ i).zmodSupport.card ≤ 1 := fun i ↦ by
    rw [show (φ i).zmodSupport.card = 1 by simp [φ]]
    exact ⟨Finset.sup_le fun _ _ ↦ hL_le, le_rfl⟩
  have hsep : ∀ i j, i ≠ j →
      2 * (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) - 1 ≤
        (φ j - φ i).zmodSupport.card := fun i j hij ↦ by
    have hsup_le : (Finset.univ.sup fun u ↦ Finset.transSumsetThreshold S (E u)) ≤ 1 :=
      Finset.sup_le fun _ _ ↦ hL_le
    have h0 : Pi.single (M := fun _ : Fin 2 ↦ ZMod 3) j 1 i = 0 := Pi.single_eq_of_ne hij 1
    have hpos : 1 ≤ (φ j - φ i).zmodSupport.card :=
      Finset.card_pos.mpr ⟨j, (mem_zmodSupport_iff _ _).mpr (by simp [φ, h0])⟩
    omega
  exact ⟨hsupp, hsep, cubeDensity_le_of_ball (by omega) (by decide)
    (fun _ ↦ by decide) hsupp hsep⟩

end Witnesses

end Papers.arxiv_2405_04391
