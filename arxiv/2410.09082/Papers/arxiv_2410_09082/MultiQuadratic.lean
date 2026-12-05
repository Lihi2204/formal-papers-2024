module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abderrahman Baza, Mohamed Rossafi, Mohammed
   Mouniane, "Hyperstability of some functional equations in modular spaces", arXiv:2410.09082,
   https://arxiv.org/abs/2410.09082. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_09082.Preliminaries
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Hyperstability of the $m$-Dimensional Quadratic Functional Equation

Formalization of Sections 4 and 5 (`\label{th1}`, Corollary 3, and Corollary 4) of
Baza, Rossafi, and Mouniane (`arXiv:2410.09082`), establishing hyperstability of the
$m$-dimensional quadratic functional equation
$$f\!\left(\sum_{i=1}^{m} x_i\right) + \sum_{1 \le i < j \le m} f(x_i - x_j)
  = m \sum_{i=1}^{m} f(x_i)$$
in convex modular spaces satisfying the $\Delta_2$-condition and in Banach spaces.

## Main declarations

* `Papers.arxiv_2410_09082.IsMultiQuadraticOn`,
  `Papers.arxiv_2410_09082.multiQuadraticDefect`: predicate and defect operator for the
  $m$-dimensional quadratic functional equation `\eqref{eqnd}`.
* `Papers.arxiv_2410_09082.hyperstability_multi_quadratic`: Theorem 3 of
  `arXiv:2410.09082` for `2 ≤ m` (plus `hyperstability_multi_quadratic_one` for the tautological
  `m = 1` case).
* `Papers.arxiv_2410_09082.hyperstability_multi_quadratic_rpow`: Corollary 3 of
  `arXiv:2410.09082` for power-product controls `θ * ∏ i, ‖x i‖ ^ p` (`p < 0`) on `E` (see
  `MultiQuadraticRestricted.lean` for the restricted-domain `E \ {0}` version
  `hyperstability_multi_quadratic_rpow_ne_zero`).
* `Papers.arxiv_2410_09082.hyperstability_multi_quadratic_banach`,
  `hyperstability_multi_quadratic_banach_rpow`: Theorem 4 and Corollary 4 of `arXiv:2410.09082`
  in normed/Banach spaces, derived via the
  normed-space modular bridge (`NormedSpace.IsConvexModular.ofNormedSpace`,
  `NormedSpace.hasDeltaCondition_ofNormedSpace`).

## Source correspondence

* `Paper_HyperStability_of_some_Eq_Mod_Spa.tex`
  (`arXiv:2410.09082v1`):
  - Equation `\eqref{eqnd}` (line 94): `IsMultiQuadraticOn`, `multiQuadraticDefect`.
  - Theorem 3 (`\label{th1}`, lines 417–514): `hyperstability_multi_quadratic`,
    `hyperstability_multi_quadratic_one`.
  - Corollary 3 (lines 516–537): `hyperstability_multi_quadratic_rpow` (and
    `hyperstability_multi_quadratic_rpow_ne_zero` in `MultiQuadraticRestricted.lean`).
  - Theorem 4 (`\label{th1-5}`, lines 541–604): `hyperstability_multi_quadratic_banach`.
  - Corollary 4 (lines 605–626): `hyperstability_multi_quadratic_banach_rpow` (and
    `hyperstability_multi_quadratic_banach_rpow_ne_zero` in `MultiQuadraticRestricted.lean`).

## Formalization Notes

* In Corollary 3 (`\label{eq1cor1}`, line 521) and Corollary 4 (line 610), the source assumes the
  bound only for `x₁, ..., x_m ∈ E \ {0}` (written `X \ {0}` in line 610) while concluding that
  `\eqref{eqnd}` holds on all of `E`. When `E = {0}` (`E \ {0} = ∅`), the hypothesis is vacuous and
  `f(0) ≠ 0` violates `\eqref{eqnd}` at `(0, ..., 0)`; assuming `∃ w ∈ E, w ≠ 0` forces `f 0 = 0`
  and yields `\eqref{eqnd}` across all of `E` (proved in `MultiQuadraticRestricted.lean`). See
  `README.md#formalization-notes`.
-/

@[expose] public section

open Filter Finset Function Set
open NormedSpace
open scoped Topology

namespace Papers.arxiv_2410_09082

section MultiQuadraticDefs

variable {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]

/-- Index set of strictly ordered pairs `{(i, j) : Fin m × Fin m | i < j}`. -/
def strictPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2

/-- Definitional unfolding of `strictPairs`. -/
theorem strictPairs_def (m : ℕ) :
    strictPairs m = Finset.univ.filter fun p : Fin m × Fin m ↦ p.1 < p.2 :=
  rfl

@[simp] theorem mem_strictPairs {m : ℕ} {p : Fin m × Fin m} :
    p ∈ strictPairs m ↔ p.1 < p.2 := by
  simp [strictPairs]

/-- Defect of the $m$-dimensional quadratic functional equation `\eqref{eqnd}`:
`f (∑ i, x i) + ∑_{i < j} f (x i - x j) - m • ∑ i, f (x i)`. -/
def multiQuadraticDefect (m : ℕ) (f : X → Y) (x : Fin m → X) : Y :=
  f (∑ i : Fin m, x i) + ∑ p ∈ strictPairs m, f (x p.1 - x p.2) -
    m • ∑ i : Fin m, f (x i)

/-- Definitional unfolding of `multiQuadraticDefect`. -/
theorem multiQuadraticDefect_def (m : ℕ) (f : X → Y) (x : Fin m → X) :
    multiQuadraticDefect m f x =
      f (∑ i : Fin m, x i) + ∑ p ∈ strictPairs m, f (x p.1 - x p.2) -
        m • ∑ i : Fin m, f (x i) :=
  rfl

/-- Predicate asserting that `f : X → Y` satisfies the $m$-dimensional quadratic functional
equation `\eqref{eqnd}` on `E ⊆ X`. -/
def IsMultiQuadraticOn (m : ℕ) (E : Set X) (f : X → Y) : Prop :=
  ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E) →
    f (∑ i : Fin m, x i) + ∑ p ∈ strictPairs m, f (x p.1 - x p.2) =
      m • ∑ i : Fin m, f (x i)

/-- Definitional unfolding of `IsMultiQuadraticOn`. -/
theorem isMultiQuadraticOn_def (m : ℕ) (E : Set X) (f : X → Y) :
    IsMultiQuadraticOn m E f =
      (∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E) →
        f (∑ i : Fin m, x i) + ∑ p ∈ strictPairs m, f (x p.1 - x p.2) =
          m • ∑ i : Fin m, f (x i)) :=
  rfl

theorem isMultiQuadraticOn_iff_multiQuadraticDefect_eq_zero (m : ℕ) (E : Set X) (f : X → Y) :
    IsMultiQuadraticOn m E f ↔
      ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E) → multiQuadraticDefect m f x = 0 := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · rw [multiQuadraticDefect_def, h x hx, sub_self]
  · exact sub_eq_zero.mp (h x hx)

/-- For `m = 1`, equation `\eqref{eqnd}` reduces to `f (x 0) = f (x 0)` and holds for every `f`. -/
theorem hyperstability_multi_quadratic_one (E : Set X) (f : X → Y) :
    IsMultiQuadraticOn 1 E f := by
  intro x _
  have hemp : strictPairs 1 = ∅ := by
    ext ⟨i, j⟩
    simp [strictPairs, Fin.eq_zero i, Fin.eq_zero j]
  simp [hemp]

end MultiQuadraticDefs

section MultiQuadraticHelpers

private lemma card_strictPairs (m : ℕ) : (strictPairs m).card = m * (m - 1) / 2 := by
  classical
  have hbi :
      (strictPairs m).card = (Finset.univ.powersetCard 2 : Finset (Finset (Fin m))).card := by
    refine Finset.card_bij (fun p _ ↦ {p.1, p.2}) ?_ ?_ ?_
    · intro ⟨i, j⟩ hp
      simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp [Finset.mem_powersetCard, Finset.card_pair hp.ne]
    · intro ⟨i₁, j₁⟩ hp₁ ⟨i₂, j₂⟩ hp₂ heq
      simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      have h1 : i₁ ∈ ({i₂, j₂} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self i₁ {j₁}
      have h2 : j₁ ∈ ({i₂, j₂} : Finset (Fin m)) :=
        heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j₁)
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
      · exact absurd rfl hp₁.ne
      · rfl
      · exact absurd (lt_trans hp₁ hp₂) (lt_irrefl _)
      · exact absurd rfl hp₁.ne
    · intro s hs
      rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
      obtain ⟨_, a, b, hab, rfl⟩ := hs
      rcases lt_trichotomy a b with hlt | rfl | hgt
      · exact ⟨(a, b), by simp [strictPairs, hlt], rfl⟩
      · exact absurd rfl hab
      · exact ⟨(b, a), by simp [strictPairs, hgt], Finset.pair_comm b a⟩
  rw [hbi, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin, Nat.choose_two_right]

private lemma multiQuadraticDefect_zero_tuple {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (m : ℕ) (f : X → Y) :
    multiQuadraticDefect m f (fun _ : Fin m ↦ 0) =
      ((1 + (strictPairs m).card : ℤ) - (m * m : ℤ)) • f 0 := by
  dsimp only [multiQuadraticDefect]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_zero, sub_self]
  rw [sub_smul, add_smul, one_smul, natCast_zsmul, ← Nat.cast_mul, natCast_zsmul, mul_nsmul']

private lemma eq_zero_of_multiQuadraticDefect_zero {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] {m : ℕ} (hm : 2 ≤ m) {f : X → Y}
    (h0 : multiQuadraticDefect m f (fun _ : Fin m ↦ 0) = 0) : f 0 = 0 := by
  rw [multiQuadraticDefect_zero_tuple] at h0
  have hcard : (strictPairs m).card = m * (m - 1) / 2 := card_strictPairs m
  have h2card : 2 * (strictPairs m).card = m * (m - 1) := by
    rw [hcard]
    exact Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self m)
  have hcoeff_ne : (1 + ((strictPairs m).card : ℤ) - (m * m : ℤ)) ≠ 0 := by
    have h2 : (2 : ℤ) * ((strictPairs m).card : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
      have hcast : ((2 * (strictPairs m).card : ℕ) : ℤ) = ((m * (m - 1) : ℕ) : ℤ) :=
        congr_arg Nat.cast h2card
      push_cast [Nat.cast_sub (by omega : 1 ≤ m)] at hcast
      exact hcast
    have hm_int : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    nlinarith
  have hscalar : (((1 + ((strictPairs m).card : ℤ) - (m * m : ℤ)) : ℤ) : 𝕜') • f 0 = 0 := by
    rw [Int.cast_smul_eq_zsmul 𝕜']
    exact h0
  have hne_k : (((1 + ((strictPairs m).card : ℤ) - (m * m : ℤ)) : ℤ) : 𝕜') ≠ 0 :=
    Int.cast_ne_zero.mpr hcoeff_ne
  have hmul := congr_arg (fun z : Y ↦
    (((1 + ((strictPairs m).card : ℤ) - (m * m : ℤ)) : ℤ) : 𝕜')⁻¹ • z) hscalar
  rw [smul_smul, inv_mul_cancel₀ hne_k, one_smul, smul_zero] at hmul
  exact hmul

/-- Test tuple `(x, n • x, ..., n • x)` used to recover `f x` in Theorem 3. -/
def multiProbeTuple {X : Type*} [AddCommGroup X] (m n : ℕ) (z : X) (i : Fin m) : X :=
  if i.1 = 0 then z else n • z

/-- Definitional unfolding of `multiProbeTuple`. -/
theorem multiProbeTuple_def {X : Type*} [AddCommGroup X] (m n : ℕ) (z : X) :
    multiProbeTuple m n z = fun i : Fin m ↦ if i.1 = 0 then z else n • z :=
  rfl

@[simp] theorem multiProbeTuple_apply {X : Type*} [AddCommGroup X] (m n : ℕ) (z : X)
    (i : Fin m) :
    multiProbeTuple m n z i = if i.1 = 0 then z else n • z :=
  rfl

private lemma multiQuadraticDefect_probeTuple {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    {m : ℕ} (hm : 2 ≤ m) {f : X → Y} (hf0 : f 0 = 0) (n : ℕ) (z : X) :
    multiQuadraticDefect m f (multiProbeTuple m n z) =
      f ((1 + m * n - n) • z) + (m - 1) • f ((1 - (n : ℤ)) • z) -
        (m * (m - 1)) • f (n • z) - m • f z := by
  classical
  let i₀ : Fin m := ⟨0, by omega⟩
  have hsum1 : ∑ i : Fin m, multiProbeTuple m n z i = (1 + m * n - n) • z := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : multiProbeTuple m n z i₀ = z := by simp [multiProbeTuple, i₀]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, multiProbeTuple m n z i = (m - 1) • (n • z) := by
      have heq : ∀ i ∈ Finset.univ.erase i₀, multiProbeTuple m n z i = n • z := by
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hval : i.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        simp [multiProbeTuple, hval]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest, ← mul_nsmul']
    nth_rw 1 [← one_nsmul z]
    rw [← add_nsmul]
    congr 1
    have hmul : (m - 1) * n = m * n - n := by rw [Nat.sub_mul, one_mul]
    have hle : n ≤ m * n := Nat.le_mul_of_pos_left n (by omega)
    omega
  have hsum2 : ∑ p ∈ strictPairs m,
      f (multiProbeTuple m n z p.1 - multiProbeTuple m n z p.2) =
      (m - 1) • f ((1 - (n : ℤ)) • z) := by
    rw [← Finset.sum_filter_add_sum_filter_not (strictPairs m) (fun p ↦ p.1 = i₀)]
    have hpart1 : ∑ p ∈ (strictPairs m).filter (fun p ↦ p.1 = i₀),
        f (multiProbeTuple m n z p.1 - multiProbeTuple m n z p.2) =
        (m - 1) • f ((1 - (n : ℤ)) • z) := by
      have hbi : ∑ p ∈ (strictPairs m).filter (fun p ↦ p.1 = i₀),
          f (multiProbeTuple m n z p.1 - multiProbeTuple m n z p.2) =
          ∑ j ∈ Finset.univ.erase i₀, f ((1 - (n : ℤ)) • z) := by
        refine Finset.sum_bij (fun p _ ↦ p.2) ?_ ?_ ?_ ?_
        · intro ⟨a, b⟩ hp
          simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨hlt, rfl⟩
          exact Finset.mem_erase.mpr ⟨hlt.ne', Finset.mem_univ _⟩
        · intro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ hb
          simp only [Finset.mem_filter] at hp₁ hp₂
          exact Prod.ext (hp₁.2.trans hp₂.2.symm) hb
        · intro j hj
          have hne : j ≠ i₀ := Finset.ne_of_mem_erase hj
          have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun hv ↦ hne (Fin.ext hv)
          refine ⟨(i₀, j), ?_, rfl⟩
          simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨hpos, trivial⟩
        · intro ⟨a, b⟩ hp
          simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          rcases hp with ⟨hlt, rfl⟩
          have hb_ne : b.1 ≠ 0 := by
            have : 0 < b.1 := hlt
            omega
          have ha0 : multiProbeTuple m n z i₀ = z := by simp [multiProbeTuple, i₀]
          have hb0 : multiProbeTuple m n z b = n • z := by simp [multiProbeTuple, hb_ne]
          rw [ha0, hb0, sub_smul, one_zsmul, natCast_zsmul]
      rw [hbi, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    have hpart2 : ∑ p ∈ (strictPairs m).filter (fun p ↦ ¬ p.1 = i₀),
        f (multiProbeTuple m n z p.1 - multiProbeTuple m n z p.2) = 0 := by
      refine Finset.sum_eq_zero fun ⟨a, b⟩ hp ↦ ?_
      simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have ha_ne : a.1 ≠ 0 := fun hv ↦ hp.2 (Fin.ext hv)
      have hb_ne : b.1 ≠ 0 := by
        have hlt : a.1 < b.1 := hp.1
        omega
      simp [multiProbeTuple, ha_ne, hb_ne, hf0]
    rw [hpart1, hpart2, add_zero]
  have hsum3 : m • ∑ i : Fin m, f (multiProbeTuple m n z i) =
      m • f z + (m * (m - 1)) • f (n • z) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have h0 : multiProbeTuple m n z i₀ = z := by simp [multiProbeTuple, i₀]
    have hrest : ∑ i ∈ Finset.univ.erase i₀, f (multiProbeTuple m n z i) =
        (m - 1) • f (n • z) := by
      have heq : ∀ i ∈ Finset.univ.erase i₀, f (multiProbeTuple m n z i) = f (n • z) := by
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        have hval : i.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
        simp [multiProbeTuple, hval]
      rw [Finset.sum_congr rfl heq, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
    rw [h0, hrest, nsmul_add, ← mul_nsmul']
  dsimp only [multiQuadraticDefect]
  rw [hsum1, hsum2, hsum3]
  abel

private noncomputable def multiApprox (𝕜' : Type*) {X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] (m : ℕ) (f : X → Y) (n : ℕ) (z : X) : Y :=
  ((1 / (m : ℝ) : ℝ) : 𝕜') • f ((1 + m * n - n) • z) +
    (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • f ((1 - (n : ℤ)) • z) -
    (m - 1) • f (n • z)

private lemma multiApprox_sub_self {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] {m : ℕ} (hm : 2 ≤ m) {f : X → Y} (hf0 : f 0 = 0)
    (n : ℕ) (z : X) :
    multiApprox 𝕜' m f n z - f z =
      ((1 / (m : ℝ) : ℝ) : 𝕜') • multiQuadraticDefect m f (multiProbeTuple m n z) := by
  rw [multiQuadraticDefect_probeTuple hm hf0 n z]
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h1 : ((1 / (m : ℝ) : ℝ) : 𝕜') • ((m * (m - 1)) • f (n • z)) =
      (m - 1) • f (n • z) := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜' (m * (m - 1)), ← Nat.cast_smul_eq_nsmul 𝕜' (m - 1),
      smul_smul]
    congr 1
    push_cast
    field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
  have h2 : ((1 / (m : ℝ) : ℝ) : 𝕜') • (m • f z) = f z := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜' m, smul_smul]
    have hc : ((1 / (m : ℝ) : ℝ) : 𝕜') * (m : 𝕜') = 1 := by
      rw [RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_natCast]
      field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]
    rw [hc, one_smul]
  have h3 : ((1 / (m : ℝ) : ℝ) : 𝕜') • ((m - 1) • f ((1 - (n : ℤ)) • z)) =
      (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • f ((1 - (n : ℤ)) • z) := by
    rw [← Nat.cast_smul_eq_nsmul 𝕜' (m - 1), smul_smul]
    congr 1
    rw [RCLike.ofReal_div, RCLike.ofReal_div, RCLike.ofReal_one, RCLike.ofReal_natCast,
      RCLike.ofReal_natCast]
    ring
  dsimp only [multiApprox]
  rw [smul_sub, smul_sub, smul_add, h1, h2, h3]

private lemma multiQuadraticDefect_multiApprox {𝕜' X Y : Type*} [RCLike 𝕜'] [AddCommGroup X]
    [AddCommGroup Y] [Module 𝕜' Y] {m : ℕ} (hm : 0 < m) (f : X → Y) (n : ℕ) (x : Fin m → X) :
    multiQuadraticDefect m (multiApprox 𝕜' m f n) x =
      ((1 / (m : ℝ) : ℝ) : 𝕜') • multiQuadraticDefect m f (fun i ↦ (1 + m * n - n) • x i) +
      (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • multiQuadraticDefect m f (fun i ↦ (1 - (n : ℤ)) • x i) -
      (m - 1) • multiQuadraticDefect m f (fun i ↦ n • x i) := by
  dsimp only [multiQuadraticDefect, multiApprox]
  have hnsmul_sum : ∀ (k : ℕ), ∑ i : Fin m, k • x i = k • ∑ i : Fin m, x i :=
    fun k ↦ (Finset.smul_sum).symm
  have hzsmul_sum : ∀ (z : ℤ), ∑ i : Fin m, z • x i = z • ∑ i : Fin m, x i :=
    fun z ↦ (Finset.smul_sum).symm
  rw [hnsmul_sum (1 + m * n - n), hzsmul_sum (1 - (n : ℤ)), hnsmul_sum n]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
  simp only [← Nat.cast_smul_eq_nsmul 𝕜' m, ← Nat.cast_smul_eq_nsmul 𝕜' (m - 1),
    smul_add, smul_sub, smul_smul]
  have hm0 : (m : 𝕜') ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hmul : ((1 / (m : ℝ) : ℝ) : 𝕜') * (m : 𝕜') = 1 := by
    push_cast
    field_simp [hm0]
  have hmul2 : (m : 𝕜') * ((1 / (m : ℝ) : ℝ) : 𝕜') = 1 := by
    rw [mul_comm, hmul]
  have hmul3 : (m : 𝕜') * (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') = ((m - 1 : ℕ) : 𝕜') := by
    push_cast
    field_simp [hm0]
  have hmul4 : (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') * (m : 𝕜') = ((m - 1 : ℕ) : 𝕜') := by
    rw [mul_comm, hmul3]
  simp only [hmul, hmul2, hmul3, hmul4, one_smul, mul_comm (m : 𝕜') ((m - 1 : ℕ) : 𝕜')]
  abel_nf

private lemma four_part_convex_bound_mq {𝕜' Y : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) (D₁ D₂ D₃ D₄ : Y) :
    ρ (((1 / 4 : ℝ) : 𝕜') • (D₁ + D₂ + D₃ + D₄)) ≤
      (1 / 4) * ρ D₁ + (1 / 4) * ρ D₂ + (1 / 4) * ρ D₃ + (1 / 4) * ρ D₄ := by
  have hsplit : ((1 / 4 : ℝ) : 𝕜') • (D₁ + D₂ + D₃ + D₄) =
      ((1 / 2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂) +
      ((1 / 2 : ℝ) : 𝕜') • (((1 / 2 : ℝ) : 𝕜') • D₃ + ((1 / 2 : ℝ) : 𝕜') • D₄) := by
    have hc : ((1 / 2 : ℝ) : 𝕜') * ((1 / 2 : ℝ) : 𝕜') = ((1 / 4 : ℝ) : 𝕜') := by
      rw [← RCLike.ofReal_mul]
      norm_num
    simp only [smul_add, smul_smul, hc]
    abel
  rw [hsplit]
  have c1 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
    (((1 / 2 : ℝ) : 𝕜') • D₁ + ((1 / 2 : ℝ) : 𝕜') • D₂)
    (((1 / 2 : ℝ) : 𝕜') • D₃ + ((1 / 2 : ℝ) : 𝕜') • D₄)
  have c2 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) D₁ D₂
  have c3 := hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num) D₃ D₄
  linarith

private lemma finset_convex_bound {𝕜' Y ι : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) (S : Finset ι) (g : ι → Y) :
    ∀ N : ℕ, 0 < N → S.card ≤ N →
      ρ (((1 / (N : ℝ) : ℝ) : 𝕜') • ∑ i ∈ S, g i) ≤ ∑ i ∈ S, (1 / (N : ℝ)) * ρ (g i) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    intro N _ _
    simp [hρ.map_zero]
  | @insert a s ha ih =>
    intro N hN0 hSN
    rw [Finset.card_insert_of_notMem ha] at hSN
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    by_cases hN1 : N = 1
    · subst hN1
      have hs0 : s = ∅ := Finset.card_eq_zero.mp (by omega)
      subst hs0
      simp
    · have hN2 : 2 ≤ N := by omega
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN0
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hsplit : ((1 / (N : ℝ) : ℝ) : 𝕜') • (g a + ∑ i ∈ s, g i) =
          ((1 / (N : ℝ) : ℝ) : 𝕜') • g a +
          ((((N - 1 : ℕ) : ℝ) / (N : ℝ) : ℝ) : 𝕜') •
            (((1 / ((N - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • ∑ i ∈ s, g i) := by
        rw [smul_add, smul_smul, ← RCLike.ofReal_mul]
        congr 2
        have h1 : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * (1 / ((N - 1 : ℕ) : ℝ)) = 1 / (N : ℝ) := by
          field_simp [hN_pos.ne', hNm1_pos.ne']
        rw [h1]
      rw [hsplit]
      have hsum_one : (1 / (N : ℝ)) + ((N - 1 : ℕ) : ℝ) / (N : ℝ) = 1 := by
        have hc : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
        rw [hc]
        field_simp [hN_pos.ne']
        ring
      have hconv := hρ.convex_comb_le (by positivity) (by positivity) hsum_one
        (g a) (((1 / ((N - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • ∑ i ∈ s, g i)
      have hih := ih (N - 1) (by omega) (by omega)
      have hmul : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * ∑ i ∈ s, (1 / ((N - 1 : ℕ) : ℝ)) * ρ (g i) =
          ∑ i ∈ s, (1 / (N : ℝ)) * ρ (g i) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← mul_assoc]
        congr 1
        field_simp [hN_pos.ne', hNm1_pos.ne']
      have htail : (((N - 1 : ℕ) : ℝ) / (N : ℝ)) * ρ (((1 / ((N - 1 : ℕ) : ℝ) : ℝ) : 𝕜') •
          ∑ i ∈ s, g i) ≤ ∑ i ∈ s, (1 / (N : ℝ)) * ρ (g i) := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hih (by positivity)
      linarith

private lemma finset_delta_sum_bound {𝕜' Y ι : Type*} [RCLike 𝕜'] [AddCommGroup Y] [Module 𝕜' Y]
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ)
    (S : Finset ι) (g : ι → Y) :
    ρ (∑ i ∈ S, g i) ≤ τ ^ (S.card + 1) * ∑ i ∈ S, ρ (g i) := by
  set N : ℕ := S.card + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos _)
  have hrewrite : ∑ i ∈ S, g i = ((N : ℝ) : 𝕜') • (((1 / (N : ℝ) : ℝ) : 𝕜') • ∑ i ∈ S, g i) := by
    rw [smul_smul, ← RCLike.ofReal_mul]
    have h1 : (N : ℝ) * (1 / (N : ℝ)) = 1 := by field_simp [hN_pos.ne']
    rw [h1, RCLike.ofReal_one, one_smul]
  rw [hrewrite]
  have hN_le_pow : (N : ℝ) ≤ (2 : ℝ) ^ N := by
    have hnat : N ≤ 2 ^ N := Nat.le_of_lt Nat.lt_two_pow_self
    exact_mod_cast hnat
  have h1 := hρ.toIsModular.monotone_smul (by positivity) hN_le_pow
    (((1 / (N : ℝ) : ℝ) : 𝕜') • ∑ i ∈ S, g i)
  have h2 := hΔ.pow_smul_le hρ.toIsModular N
    (hρ.memModularSpace (((1 / (N : ℝ) : ℝ) : 𝕜') • ∑ i ∈ S, g i))
  have h3 := finset_convex_bound hρ S g N (Nat.succ_pos _) (Nat.le_succ _)
  have hτ_pow_nonneg : 0 ≤ τ ^ N := pow_nonneg hΔ.tau_pos.le N
  have h4 : τ ^ N * ∑ i ∈ S, (1 / (N : ℝ)) * ρ (g i) ≤ τ ^ N * ∑ i ∈ S, ρ (g i) := by
    refine mul_le_mul_of_nonneg_left ?_ hτ_pow_nonneg
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hdiv_le : 1 / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast Nat.succ_pos _)
    exact mul_le_of_le_one_left (hρ.nonneg _) hdiv_le
  have h23 := (mul_le_mul_of_nonneg_left h3 hτ_pow_nonneg).trans h4
  linarith

private lemma tendsto_finset_sum_zero {ι : Type*} (S : Finset ι) (g : ι → ℕ → ℝ)
    (hg : ∀ i ∈ S, Tendsto (g i) atTop (nhds 0)) :
    Tendsto (fun n : ℕ ↦ ∑ i ∈ S, g i n) atTop (nhds 0) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have ha' := hg a (Finset.mem_insert_self a s)
    have hs' := ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)
    simpa only [add_zero] using ha'.add hs'

end MultiQuadraticHelpers

section MultiQuadraticHyperstability

/-- **Theorem 3** (`\label{th1}` of `arXiv:2410.09082`): hyperstability of the $m$-dimensional
quadratic functional equation `\eqref{eqnd}` (`2 ≤ m`) in a convex modular space satisfying the
`Δ_2`-condition. -/
theorem hyperstability_multi_quadratic {𝕜 𝕜' X Y : Type*} [Field 𝕜] [RCLike 𝕜'] [AddCommGroup X]
    [Module 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E)
    {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ} (hΔ : HasDeltaCondition 𝕜' ρ 2 τ)
    {m : ℕ} (hm : 2 ≤ m) {φ : (Fin m → X) → ℝ}
    (hφ₁ : ∀ x ∈ E, Tendsto (fun n : ℕ ↦ φ (multiProbeTuple m n x)) atTop (nhds 0))
    (hφ₂ : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E) →
      Tendsto (fun n : ℕ ↦ φ (fun i : Fin m ↦ n • x i)) atTop (nhds 0))
    {f : X → Y}
    (hf : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E) →
      ρ (multiQuadraticDefect m f x) ≤ φ x) :
    IsMultiQuadraticOn m E f := by
  have hprobe_mem : ∀ (z : X) (hz : z ∈ E) (n : ℕ) (i : Fin m),
      multiProbeTuple m n z i ∈ E := by
    intro z hz n i
    dsimp only [multiProbeTuple]
    split_ifs
    · exact hz
    · exact hE.nsmul_mem n hz
  have hf0 : f 0 = 0 := by
    have hconst : Tendsto (fun _ : ℕ ↦ ρ (multiQuadraticDefect m f (fun _ : Fin m ↦ 0)))
        atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hφ₁ 0 hE.zero_mem)
        (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
      have hprobe0 : multiProbeTuple m n (0 : X) = fun _ : Fin m ↦ 0 := by
        ext i
        simp [multiProbeTuple]
      rw [← hprobe0]
      exact hf _ (hprobe_mem 0 hE.zero_mem n)
    have hρ0 : ρ (multiQuadraticDefect m f (fun _ : Fin m ↦ 0)) = 0 :=
      tendsto_nhds_unique
        (tendsto_const_nhds : Tendsto
          (fun _ : ℕ ↦ ρ (multiQuadraticDefect m f (fun _ : Fin m ↦ 0))) atTop (nhds _))
        hconst
    exact eq_zero_of_multiQuadraticDefect_zero (𝕜' := 𝕜') hm ((hρ.eq_zero_iff _).mp hρ0)
  rw [isMultiQuadraticOn_iff_multiQuadraticDefect_eq_zero]
  intro x hx
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hS_tendsto : ∀ (z : X) (hz : z ∈ E),
      Tendsto (fun n : ℕ ↦ ρ (multiApprox 𝕜' m f n z - f z)) atTop (nhds 0) := by
    intro z hz
    have h_rhs :
        Tendsto (fun n : ℕ ↦ (1 / (m : ℝ)) * φ (multiProbeTuple m n z)) atTop (nhds 0) := by
      simpa only [mul_zero] using (hφ₁ z hz).const_mul (1 / (m : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_rhs
      (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
    rw [multiApprox_sub_self hm hf0 n z]
    calc
      ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • multiQuadraticDefect m f (multiProbeTuple m n z))
        ≤ (1 / (m : ℝ)) * ρ (multiQuadraticDefect m f (multiProbeTuple m n z)) :=
          hρ.smul_le_of_le_one (by positivity)
            ((div_le_one hm_pos).mpr (by exact_mod_cast (by omega : 1 ≤ m))) _
      _ ≤ (1 / (m : ℝ)) * φ (multiProbeTuple m n z) :=
          mul_le_mul_of_nonneg_left (hf _ (hprobe_mem z hz n)) (by positivity)
  have h_rem_tendsto :
      Tendsto (fun n : ℕ ↦ ρ (multiQuadraticDefect m (multiApprox 𝕜' m f n) x)) atTop (nhds 0) := by
    have h_bound : ∀ n : ℕ, 1 ≤ n →
        ρ (multiQuadraticDefect m (multiApprox 𝕜' m f n) x) ≤
          (τ / (2 * (m : ℝ))) * φ (fun i ↦ (1 + m * n - n) • x i) +
          (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) * φ (fun i ↦ (n - 1) • (-x i)) +
          (τ ^ (m + 1) / 4) * φ (fun i ↦ n • x i) := by
      intro n hn
      rw [multiQuadraticDefect_multiApprox (by omega : 0 < m)]
      set D₁ : Y := multiQuadraticDefect m f (fun i ↦ (1 + m * n - n) • x i)
      set D₂ : Y := multiQuadraticDefect m f (fun i ↦ (1 - (n : ℤ)) • x i)
      set D₃ : Y := multiQuadraticDefect m f (fun i ↦ n • x i)
      set W₂ : Y := ((1 / (2 : ℝ) : ℝ) : 𝕜') • ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) +
        ((1 / (2 : ℝ) : ℝ) : 𝕜') • (((-((m - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • D₃)
      set W₁ : Y := ((1 / (2 : ℝ) : ℝ) : 𝕜') • (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) +
        ((1 / (2 : ℝ) : ℝ) : 𝕜') • ((2 : 𝕜') • W₂)
      have hsplit : ((1 / (m : ℝ) : ℝ) : 𝕜') • D₁ +
          (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂ - (m - 1) • D₃ = (2 : 𝕜') • W₁ := by
        dsimp only [W₁, W₂]
        rw [← Nat.cast_smul_eq_nsmul 𝕜' (m - 1), sub_eq_add_neg, add_assoc]
        simp only [smul_add, smul_smul]
        congr 1
        · congr 1
          push_cast
          ring
        · rw [← neg_smul]
          congr 1
          · congr 1
            push_cast
            ring
          · congr 1
            push_cast
            ring
      have hΔ_outer : ρ ((2 : 𝕜') • W₁) ≤ τ * ρ W₁ := by
        have h := hΔ.le (hρ.memModularSpace W₁)
        rwa [RCLike.ofReal_ofNat] at h
      have hconv1 : ρ W₁ ≤ (1 / (2 : ℝ)) * ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) +
          (1 / (2 : ℝ)) * ρ ((2 : 𝕜') • W₂) :=
        hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num) (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) ((2 : 𝕜') • W₂)
      have hΔ_inner : ρ ((2 : 𝕜') • W₂) ≤ τ * ρ W₂ := by
        have h := hΔ.le (hρ.memModularSpace W₂)
        rwa [RCLike.ofReal_ofNat] at h
      have hconv2 : ρ W₂ ≤ (1 / (2 : ℝ)) * ρ ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) +
          (1 / (2 : ℝ)) * ρ (((-((m - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • D₃) :=
        hρ.convex_comb_le (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
          (by norm_num) ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂)
          (((-((m - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • D₃)
      have hD₁_sc : ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) ≤ (1 / (m : ℝ)) * ρ D₁ :=
        hρ.smul_le_of_le_one (by positivity)
          ((div_le_one hm_pos).mpr (by exact_mod_cast (by omega : 1 ≤ m))) D₁
      have hD₂_sc : ρ ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) ≤
          (((m - 1 : ℕ) / (m : ℝ)) : ℝ) * ρ D₂ := by
        refine hρ.smul_le_of_le_one (by positivity) ?_ D₂
        rw [div_le_one hm_pos]
        exact_mod_cast Nat.sub_le m 1
      have hD₃_sc : ρ (((-((m - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • D₃) ≤ τ ^ (m - 1) * ρ D₃ := by
        have hneg : (((-((m - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • D₃) =
            (-1 : 𝕜') • ((((m - 1 : ℕ) : ℝ) : 𝕜') • D₃) := by
          rw [smul_smul]
          congr 1
          push_cast
          ring
        rw [hneg, hρ.toIsModular.smul_of_norm_eq_one (by simp)]
        have hle_pow : ((m - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (m - 1) := by
          exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
        calc
          ρ ((((m - 1 : ℕ) : ℝ) : 𝕜') • D₃)
            ≤ ρ ((((2 : ℝ) ^ (m - 1) : ℝ) : 𝕜') • D₃) :=
              hρ.toIsModular.monotone_smul (by positivity) hle_pow D₃
          _ ≤ τ ^ (m - 1) * ρ D₃ := hΔ.pow_smul_le hρ.toIsModular (m - 1) (hρ.memModularSpace _)
      have hD₂_eq : D₂ = multiQuadraticDefect m f (fun i ↦ (n - 1) • (-x i)) := by
        dsimp only [D₂]
        congr 1
        ext i
        rw [← Nat.cast_smul_eq_nsmul ℤ (n - 1) (-x i), smul_neg, ← neg_smul, Int.ofNat_sub hn]
        congr 1
        simp only [Nat.cast_one]
        ring
      have hD₁_le : ρ D₁ ≤ φ (fun i ↦ (1 + m * n - n) • x i) :=
        hf _ fun i ↦ hE.nsmul_mem _ (hx i)
      have hD₂_le : ρ D₂ ≤ φ (fun i ↦ (n - 1) • (-x i)) := by
        rw [hD₂_eq]
        exact hf _ fun i ↦ hE.nsmul_mem _ (hE.neg_mem (hx i))
      have hD₃_le : ρ D₃ ≤ φ (fun i ↦ n • x i) :=
        hf _ fun i ↦ hE.nsmul_mem _ (hx i)
      have hτ_pos := hΔ.tau_pos
      have hm1_nonneg : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
      have h_inner : ρ ((2 : 𝕜') • W₂) ≤
          τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
            (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)) := by
        calc
          ρ ((2 : 𝕜') • W₂) ≤ τ * ρ W₂ := hΔ_inner
          _ ≤ τ * ((1 / (2 : ℝ)) * ρ ((((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂) +
                (1 / (2 : ℝ)) * ρ (((-((m - 1 : ℕ) : ℝ) : ℝ) : 𝕜') • D₃)) :=
                mul_le_mul_of_nonneg_left hconv2 hτ_pos.le
          _ ≤ τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
                (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)) := by
                gcongr
      have h_alg : τ * ((1 / (2 : ℝ)) * ((1 / (m : ℝ)) * ρ D₁) +
          (1 / (2 : ℝ)) * (τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
            (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)))) ≤
          (τ / (2 * (m : ℝ))) * φ (fun i ↦ (1 + m * n - n) • x i) +
          (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) * φ (fun i ↦ (n - 1) • (-x i)) +
          (τ ^ (m + 1) / 4) * φ (fun i ↦ n • x i) := by
        have heq_all :
            τ * ((1 / (2 : ℝ)) * ((1 / (m : ℝ)) * ρ D₁) +
              (1 / (2 : ℝ)) * (τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
                (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)))) =
            (τ / (2 * (m : ℝ))) * ρ D₁ +
            (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) * ρ D₂ +
            (τ ^ (m + 1) / 4) * ρ D₃ := by
          have hp : τ ^ (m + 1) = τ * τ * τ ^ (m - 1) := by
            have hadd : (m - 1) + 2 = m + 1 := by omega
            rw [← hadd, pow_add, pow_two]
            ring
          rw [hp]
          field_simp [hm_pos.ne']
          ring
        rw [heq_all]
        gcongr
      calc
        ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁ +
            (((m - 1 : ℕ) / (m : ℝ) : ℝ) : 𝕜') • D₂ - (m - 1) • D₃)
          = ρ ((2 : 𝕜') • W₁) := by rw [hsplit]
        _ ≤ τ * ρ W₁ := hΔ_outer
        _ ≤ τ * ((1 / (2 : ℝ)) * ρ (((1 / (m : ℝ) : ℝ) : 𝕜') • D₁) +
              (1 / (2 : ℝ)) * ρ ((2 : 𝕜') • W₂)) :=
              mul_le_mul_of_nonneg_left hconv1 hτ_pos.le
        _ ≤ τ * ((1 / (2 : ℝ)) * ((1 / (m : ℝ)) * ρ D₁) +
              (1 / (2 : ℝ)) * (τ * ((1 / (2 : ℝ)) * ((((m - 1 : ℕ) : ℝ) / (m : ℝ)) * ρ D₂) +
                (1 / (2 : ℝ)) * (τ ^ (m - 1) * ρ D₃)))) := by
              gcongr
        _ ≤ (τ / (2 * (m : ℝ))) * φ (fun i ↦ (1 + m * n - n) • x i) +
              (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) * φ (fun i ↦ (n - 1) • (-x i)) +
              (τ ^ (m + 1) / 4) * φ (fun i ↦ n • x i) := h_alg
    have hg_top : Tendsto (fun n : ℕ ↦ 1 + m * n - n) atTop atTop := by
      refine tendsto_atTop_mono (fun n ↦ ?_) tendsto_id
      change n ≤ 1 + m * n - n
      have hle : 2 * n ≤ m * n := Nat.mul_le_mul_right n hm
      omega
    have ht1 : Tendsto (fun n : ℕ ↦ (τ / (2 * (m : ℝ))) * φ (fun i ↦ (1 + m * n - n) • x i))
        atTop (nhds 0) := by
      have hcomp : Tendsto (fun n : ℕ ↦ φ (fun i : Fin m ↦ (1 + m * n - n) • x i))
          atTop (nhds 0) := (hφ₂ x hx).comp hg_top
      simpa only [mul_zero] using hcomp.const_mul (τ / (2 * (m : ℝ)))
    have ht2 : Tendsto (fun n : ℕ ↦
        (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) * φ (fun i ↦ (n - 1) • (-x i)))
        atTop (nhds 0) := by
      have hbase : Tendsto (fun n : ℕ ↦ φ (fun i : Fin m ↦ n • (-x i))) atTop (nhds 0) :=
        hφ₂ (fun i ↦ -x i) (fun i ↦ hE.neg_mem (hx i))
      have hshift : Tendsto (fun n : ℕ ↦ φ (fun i ↦ (n - 1) • (-x i))) atTop (nhds 0) := by
        rw [Metric.tendsto_atTop] at hbase ⊢
        intro ε hε
        obtain ⟨N, hN⟩ := hbase ε hε
        exact ⟨N + 1, fun n hn ↦ hN (n - 1) (by omega)⟩
      simpa only [mul_zero] using
        hshift.const_mul (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ)))
    have ht3 : Tendsto (fun n : ℕ ↦ (τ ^ (m + 1) / 4) * φ (fun i ↦ n • x i)) atTop (nhds 0) := by
      simpa only [mul_zero] using (hφ₂ x hx).const_mul (τ ^ (m + 1) / 4)
    have h_rhs : Tendsto (fun n : ℕ ↦
        (τ / (2 * (m : ℝ))) * φ (fun i ↦ (1 + m * n - n) • x i) +
        (τ ^ 2 * ((m - 1 : ℕ) : ℝ) / (4 * (m : ℝ))) * φ (fun i ↦ (n - 1) • (-x i)) +
        (τ ^ (m + 1) / 4) * φ (fun i ↦ n • x i)) atTop (nhds 0) := by
      simpa only [add_zero] using (ht1.add ht2).add ht3
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs
      (Eventually.of_forall fun _ ↦ hρ.nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact h_bound n hn
  have hsum_mem : ∑ i : Fin m, x i ∈ E := by
    refine Finset.sum_induction x (fun z ↦ z ∈ E) (fun a b ha hb ↦ hE.add_mem ha hb)
      hE.zero_mem (fun i _ ↦ hx i)
  have hpair_mem : ∀ p ∈ strictPairs m, x p.1 - x p.2 ∈ E :=
    fun p _ ↦ hE.sub_mem (hx p.1) (hx p.2)
  set D : Y := multiQuadraticDefect m f x
  have h_four : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D)) atTop (nhds 0) := by
    have h_upper : Tendsto (fun n : ℕ ↦
        (1 / 4) * ρ (multiApprox 𝕜' m f n (∑ i : Fin m, x i) - f (∑ i : Fin m, x i)) +
        (1 / 4) * (τ ^ ((strictPairs m).card + 1) *
          ∑ p ∈ strictPairs m, ρ (multiApprox 𝕜' m f n (x p.1 - x p.2) - f (x p.1 - x p.2))) +
        (1 / 4) * (τ ^ (m + 1) *
          ∑ i : Fin m, τ ^ m * ρ (multiApprox 𝕜' m f n (x i) - f (x i))) +
        (1 / 4) * ρ (multiQuadraticDefect m (multiApprox 𝕜' m f n) x)) atTop (nhds 0) := by
      have u1 : Tendsto (fun n : ℕ ↦
          (1 / 4) * ρ (multiApprox 𝕜' m f n (∑ i : Fin m, x i) - f (∑ i : Fin m, x i)))
          atTop (nhds 0) := by
        simpa only [mul_zero] using (hS_tendsto _ hsum_mem).const_mul (1 / 4 : ℝ)
      have u2 : Tendsto (fun n : ℕ ↦
          (1 / 4) * (τ ^ ((strictPairs m).card + 1) *
            ∑ p ∈ strictPairs m, ρ (multiApprox 𝕜' m f n (x p.1 - x p.2) - f (x p.1 - x p.2))))
          atTop (nhds 0) := by
        have hsum : Tendsto (fun n : ℕ ↦
            ∑ p ∈ strictPairs m, ρ (multiApprox 𝕜' m f n (x p.1 - x p.2) - f (x p.1 - x p.2)))
            atTop (nhds 0) :=
          tendsto_finset_sum_zero (strictPairs m) _ fun p hp ↦ hS_tendsto _ (hpair_mem p hp)
        simpa only [mul_zero] using
          (hsum.const_mul (τ ^ ((strictPairs m).card + 1))).const_mul (1 / 4 : ℝ)
      have u3 : Tendsto (fun n : ℕ ↦
          (1 / 4) * (τ ^ (m + 1) *
            ∑ i : Fin m, τ ^ m * ρ (multiApprox 𝕜' m f n (x i) - f (x i))))
          atTop (nhds 0) := by
        have hsum : Tendsto (fun n : ℕ ↦
            ∑ i : Fin m, τ ^ m * ρ (multiApprox 𝕜' m f n (x i) - f (x i)))
            atTop (nhds 0) :=
          tendsto_finset_sum_zero Finset.univ _ fun i _ ↦
            by simpa only [mul_zero] using (hS_tendsto _ (hx i)).const_mul (τ ^ m)
        simpa only [mul_zero] using (hsum.const_mul (τ ^ (m + 1))).const_mul (1 / 4 : ℝ)
      have u4 : Tendsto (fun n : ℕ ↦
          (1 / 4) * ρ (multiQuadraticDefect m (multiApprox 𝕜' m f n) x)) atTop (nhds 0) := by
        simpa only [mul_zero] using h_rem_tendsto.const_mul (1 / 4 : ℝ)
      simpa only [add_zero] using ((u1.add u2).add u3).add u4
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
      (fun _ ↦ hρ.nonneg _) (fun n ↦ ?_)
    set S := multiApprox 𝕜' m f n
    set B₁ : Y := f (∑ i : Fin m, x i) - S (∑ i : Fin m, x i)
    set B₂ : Y := ∑ p ∈ strictPairs m, (f (x p.1 - x p.2) - S (x p.1 - x p.2))
    set B₃ : Y := ∑ i : Fin m, m • (S (x i) - f (x i))
    set B₄ : Y := multiQuadraticDefect m S x
    have hD_eq : D = B₁ + B₂ + B₃ + B₄ := by
      have hB₁ : B₁ = f (∑ i : Fin m, x i) - S (∑ i : Fin m, x i) := rfl
      have hB₂ : B₂ = ∑ p ∈ strictPairs m, (f (x p.1 - x p.2) - S (x p.1 - x p.2)) := rfl
      have hB₃ : B₃ = ∑ i : Fin m, m • (S (x i) - f (x i)) := rfl
      have hB₄ : B₄ = multiQuadraticDefect m S x := rfl
      rw [hB₁, hB₂, hB₃, hB₄]
      dsimp only [D, multiQuadraticDefect]
      clear_value S
      rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, nsmul_sub]
      abel
    have hconv : ρ (((1 / 4 : ℝ) : 𝕜') • D) ≤
        (1 / 4) * ρ B₁ + (1 / 4) * ρ B₂ + (1 / 4) * ρ B₃ + (1 / 4) * ρ B₄ := by
      rw [hD_eq]
      exact four_part_convex_bound_mq hρ B₁ B₂ B₃ B₄
    have hB₁_le : ρ B₁ = ρ (S (∑ i : Fin m, x i) - f (∑ i : Fin m, x i)) :=
      hρ.sub_rev (f (∑ i : Fin m, x i)) (S (∑ i : Fin m, x i))
    have hB₂_le : ρ B₂ ≤ τ ^ ((strictPairs m).card + 1) *
        ∑ p ∈ strictPairs m, ρ (S (x p.1 - x p.2) - f (x p.1 - x p.2)) := by
      have h1 := finset_delta_sum_bound hρ hΔ (strictPairs m)
        (fun p ↦ f (x p.1 - x p.2) - S (x p.1 - x p.2))
      have h2 : ∑ p ∈ strictPairs m, ρ (f (x p.1 - x p.2) - S (x p.1 - x p.2)) =
          ∑ p ∈ strictPairs m, ρ (S (x p.1 - x p.2) - f (x p.1 - x p.2)) :=
        Finset.sum_congr rfl fun p _ ↦ hρ.sub_rev _ _
      rwa [h2] at h1
    have hB₃_le : ρ B₃ ≤ τ ^ (m + 1) * ∑ i : Fin m, τ ^ m * ρ (S (x i) - f (x i)) := by
      have h1 := finset_delta_sum_bound hρ hΔ (Finset.univ : Finset (Fin m))
        (fun i ↦ m • (S (x i) - f (x i)))
      rw [Finset.card_univ, Fintype.card_fin] at h1
      have h2 : ∑ i : Fin m, ρ (m • (S (x i) - f (x i))) ≤
          ∑ i : Fin m, τ ^ m * ρ (S (x i) - f (x i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hm_le_pow : (m : ℝ) ≤ (2 : ℝ) ^ m := by
          exact_mod_cast (Nat.le_of_lt Nat.lt_two_pow_self)
        calc
          ρ (m • (S (x i) - f (x i)))
            = ρ (((m : ℝ) : 𝕜') • (S (x i) - f (x i))) := by
              rw [← Nat.cast_smul_eq_nsmul 𝕜' m, RCLike.ofReal_natCast]
          _ ≤ ρ ((((2 : ℝ) ^ m : ℝ) : 𝕜') • (S (x i) - f (x i))) :=
              hρ.toIsModular.monotone_smul (by positivity) hm_le_pow _
          _ ≤ τ ^ m * ρ (S (x i) - f (x i)) :=
              hΔ.pow_smul_le hρ.toIsModular m (hρ.memModularSpace _)
      have hτ_pow_nonneg : 0 ≤ τ ^ (m + 1) := pow_nonneg hΔ.tau_pos.le (m + 1)
      nlinarith
    linarith
  have h0 : ρ (((1 / 4 : ℝ) : 𝕜') • D) = 0 :=
    tendsto_nhds_unique
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ρ (((1 / 4 : ℝ) : 𝕜') • D)) atTop (nhds _))
      h_four
  have hscaled0 : ((1 / 4 : ℝ) : 𝕜') • D = 0 := (hρ.eq_zero_iff _).mp h0
  have h4 : ((4 : ℝ) : 𝕜') • (((1 / 4 : ℝ) : 𝕜') • D) = 0 := by rw [hscaled0, smul_zero]
  rw [smul_smul, ← RCLike.ofReal_mul] at h4
  norm_num at h4
  exact h4

/-- **Corollary 3** (`\label{eq1cor1}` of `arXiv:2410.09082`): hyperstability of the
$m$-dimensional quadratic functional equation (`2 ≤ m`) in a convex modular space under the
power-product control `θ * ∏ i, ‖x i‖ ^ p` (`p < 0`) on `E`. -/
theorem hyperstability_multi_quadratic_rpow {𝕜 𝕜' X Y : Type*} [RCLike 𝕜] [RCLike 𝕜']
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [AddCommGroup Y] [Module 𝕜' Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) {ρ : Y → ℝ} (hρ : IsConvexModular 𝕜' ρ) {τ : ℝ}
    (hΔ : HasDeltaCondition 𝕜' ρ 2 τ) {m : ℕ} (hm : 2 ≤ m) {θ p : ℝ} (hp : p < 0)
    {f : X → Y}
    (hf : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E) →
      ρ (multiQuadraticDefect m f x) ≤ θ * ∏ i : Fin m, ‖x i‖ ^ p) :
    IsMultiQuadraticOn m E f := by
  refine hyperstability_multi_quadratic hE hρ hΔ hm
    (φ := fun x : Fin m → X ↦ θ * ∏ i : Fin m, ‖x i‖ ^ p) ?_ ?_ hf
  · intro z _
    by_cases hz : z = 0
    · subst hz
      have h0 : ∀ n : ℕ, θ * ∏ i : Fin m, ‖multiProbeTuple m n (0 : X) i‖ ^ p = 0 := by
        intro n
        have hi0 : (⟨0, by omega⟩ : Fin m) ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
        rw [← Finset.mul_prod_erase Finset.univ _ hi0]
        simp [multiProbeTuple, Real.zero_rpow hp.ne]
      simp_rw [h0]
      exact tendsto_const_nhds
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let i₀ : Fin m := ⟨0, by omega⟩
      have h_eq : ∀ n : ℕ, 1 ≤ n →
          θ * ∏ i : Fin m, ‖multiProbeTuple m n z i‖ ^ p =
            (θ * ‖z‖ ^ ((m : ℝ) * p)) * (n : ℝ) ^ (((m - 1 : ℕ) : ℝ) * p) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        have hi₀ : ‖multiProbeTuple m n z i₀‖ ^ p = ‖z‖ ^ p := by simp [multiProbeTuple, i₀]
        have hrest : ∏ i ∈ Finset.univ.erase i₀, ‖multiProbeTuple m n z i‖ ^ p =
            (‖z‖ ^ p * (n : ℝ) ^ p) ^ (m - 1) := by
          have heq : ∀ i ∈ Finset.univ.erase i₀,
              ‖multiProbeTuple m n z i‖ ^ p = ‖z‖ ^ p * (n : ℝ) ^ p := by
            intro i hi
            have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
            have hval : i.1 ≠ 0 := fun hv ↦ hne (Fin.ext hv)
            simp only [multiProbeTuple, hval, ↓reduceIte]
            rw [← Nat.cast_smul_eq_nsmul 𝕜 n, norm_smul, RCLike.norm_natCast,
              Real.mul_rpow (Nat.cast_nonneg n) hz_pos.le, mul_comm]
          rw [Finset.prod_congr rfl heq, Finset.prod_const,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        rw [hi₀, hrest, mul_pow, ← Real.rpow_natCast (‖z‖ ^ p), ← Real.rpow_mul hz_pos.le,
          ← Real.rpow_natCast ((n : ℝ) ^ p), ← Real.rpow_mul hn_pos.le,
          ← mul_assoc (‖z‖ ^ p), ← mul_assoc θ, ← Real.rpow_add hz_pos]
        have hm_exp : p + p * ((m - 1 : ℕ) : ℝ) = (m : ℝ) * p := by
          have hc : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
          rw [hc]
          ring
        have hn_exp : p * ((m - 1 : ℕ) : ℝ) = ((m - 1 : ℕ) : ℝ) * p := mul_comm _ _
        rw [hm_exp, hn_exp]
      have hneg_exp : ((m - 1 : ℕ) : ℝ) * p < 0 :=
        mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (by omega)) hp
      have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hneg_exp)).comp tendsto_natCast_atTop_atTop
      simp only [Function.comp_def, neg_neg] at hcomp
      have hmul : Tendsto (fun n : ℕ ↦
          (θ * ‖z‖ ^ ((m : ℝ) * p)) * (n : ℝ) ^ (((m - 1 : ℕ) : ℝ) * p)) atTop (nhds 0) := by
        simpa only [mul_zero] using hcomp.const_mul (θ * ‖z‖ ^ ((m : ℝ) * p))
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (h_eq n hn).symm
  · intro x _
    by_cases hex0 : ∃ i : Fin m, x i = 0
    · obtain ⟨i₀, hi₀⟩ := hex0
      have h0 : ∀ n : ℕ, θ * ∏ i : Fin m, ‖n • x i‖ ^ p = 0 := by
        intro n
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
        simp [hi₀, Real.zero_rpow hp.ne]
      simp_rw [h0]
      exact tendsto_const_nhds
    · push Not at hex0
      have h_eq : ∀ n : ℕ, 1 ≤ n →
          θ * ∏ i : Fin m, ‖n • x i‖ ^ p =
            (θ * ∏ i : Fin m, ‖x i‖ ^ p) * (n : ℝ) ^ ((m : ℝ) * p) := by
        intro n hn
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
        have hprod : ∏ i : Fin m, ‖n • x i‖ ^ p =
            (∏ i : Fin m, ‖x i‖ ^ p) * ((n : ℝ) ^ p) ^ m := by
          have heq : ∀ i : Fin m, ‖n • x i‖ ^ p = ‖x i‖ ^ p * (n : ℝ) ^ p := by
            intro i
            rw [← Nat.cast_smul_eq_nsmul 𝕜 n, norm_smul, RCLike.norm_natCast,
              Real.mul_rpow (Nat.cast_nonneg n) (norm_nonneg _), mul_comm]
          simp_rw [heq, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
        rw [hprod, ← Real.rpow_natCast ((n : ℝ) ^ p), ← Real.rpow_mul hn_pos.le, mul_comm p,
          mul_assoc]
      have hneg_exp : (m : ℝ) * p < 0 :=
        mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (by omega)) hp
      have hcomp := (tendsto_rpow_neg_atTop (neg_pos.mpr hneg_exp)).comp tendsto_natCast_atTop_atTop
      simp only [Function.comp_def, neg_neg] at hcomp
      have hmul : Tendsto (fun n : ℕ ↦
          (θ * ∏ i : Fin m, ‖x i‖ ^ p) * (n : ℝ) ^ ((m : ℝ) * p)) atTop (nhds 0) := by
        simpa only [mul_zero] using hcomp.const_mul (θ * ∏ i : Fin m, ‖x i‖ ^ p)
      refine hmul.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      exact (h_eq n hn).symm

/-- **Theorem 4** (`\label{th1-5}` of `arXiv:2410.09082`): hyperstability of the $m$-dimensional
quadratic functional equation `\eqref{eqnd}` (`2 ≤ m`) in a normed/Banach space `Y`, derived from
Theorem 3 (`hyperstability_multi_quadratic`) via the canonical norm-modular bridge
(`NormedSpace.IsConvexModular.ofNormedSpace`, `NormedSpace.hasDeltaCondition_ofNormedSpace`). -/
theorem hyperstability_multi_quadratic_banach {𝕜 X Y : Type*} [Field 𝕜] [AddCommGroup X]
    [Module 𝕜 X] [NormedAddCommGroup Y] [NormedSpace ℝ Y] {E : Set X}
    (hE : IsSymmetricLinearClosed 𝕜 E) {m : ℕ} (hm : 2 ≤ m) {φ : (Fin m → X) → ℝ}
    (hφ₁ : ∀ x ∈ E, Tendsto (fun n : ℕ ↦ φ (multiProbeTuple m n x)) atTop (nhds 0))
    (hφ₂ : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E) →
      Tendsto (fun n : ℕ ↦ φ (fun i : Fin m ↦ n • x i)) atTop (nhds 0))
    {f : X → Y}
    (hf : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E) →
      ‖multiQuadraticDefect m f x‖ ≤ φ x) :
    IsMultiQuadraticOn m E f :=
  hyperstability_multi_quadratic (𝕜' := ℝ) hE (IsConvexModular.ofNormedSpace ℝ)
    (hasDeltaCondition_ofNormedSpace ℝ two_pos) hm hφ₁ hφ₂ hf

/-- **Corollary 4** (line 605 of `arXiv:2410.09082`): hyperstability of the $m$-dimensional
quadratic functional equation (`2 ≤ m`) in a normed/Banach space `Y` under the power-product
control `θ * ∏ i, ‖x i‖ ^ p` (`p < 0`). -/
theorem hyperstability_multi_quadratic_banach_rpow {𝕜 X Y : Type*} [RCLike 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {E : Set X} (hE : IsSymmetricLinearClosed 𝕜 E) {m : ℕ} (hm : 2 ≤ m) {θ p : ℝ} (hp : p < 0)
    {f : X → Y}
    (hf : ∀ x : Fin m → X, (∀ i : Fin m, x i ∈ E) →
      ‖multiQuadraticDefect m f x‖ ≤ θ * ∏ i : Fin m, ‖x i‖ ^ p) :
    IsMultiQuadraticOn m E f :=
  hyperstability_multi_quadratic_rpow (𝕜' := ℝ) hE (IsConvexModular.ofNormedSpace ℝ)
    (hasDeltaCondition_ofNormedSpace ℝ two_pos) hm hp hf

end MultiQuadraticHyperstability

end Papers.arxiv_2410_09082
