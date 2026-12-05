module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingyi Fu, Min Tang, "A fast offline/online
   forward solver for stationary transport equation with multiple inflow boundary conditions and
   varying coefficients", arXiv:2401.03147v1, https://arxiv.org/abs/2401.03147v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2401_03147.Quadrature1D

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# 2D Discrete-Ordinate $S_N$ Quadrature for Stationary Radiative Transport

Formalizes general and balanced 2D discrete-ordinate quadrature sets together with the canonical
`2 * N * (N + 1)`-point four-quadrant spherical product $S_N$ quadrature rule from Section 2.1 and
Appendix A.2 of `arXiv:2401.03147v1` (`main.tex`), including strict unit-disk and weight-positivity
bounds, inflow/outflow sign partitions (`c_m ≷ 0`, `s_m ≷ 0`) and nonvanishing directional cosines,
normalized first and second angular moments, explicit four-direction (`N = 1`) evaluations, and
compiling counterexamples for the omitted `1/2` normalization factor in Appendix A.2.

## Main declarations

- `Papers.arxiv_2401_03147.Quad2D`, `Papers.arxiv_2401_03147.BalancedQuad2D`: bundled 2D
  discrete-ordinate quadrature sets `(c_m, s_m, ω_m)` strictly inside the unit disk, plus balanced
  `2 * q`-point rules equipped with inflow/outflow index equivalences `cEquiv`, `sEquiv` and
  half-space projections `posCIdx`, `negCIdx`, `posSIdx`, `negSIdx`.
- `Papers.arxiv_2401_03147.triIndex`, `snTriEquiv`, `quad4Equiv`, `four_mul_half_mul_succ`,
  `snZeta`, `snTheta`, `snQuadWeight`, `sn2D`: construction of the `2 * N * (N + 1)`-point $S_N$
  quadrature rule from positive 1D Gauss–Legendre cosines `ζ_n ∈ (0, 1)` and four-quadrant
  azimuthal angles `θ_{n,i} + q π / 2`.
- `Papers.arxiv_2401_03147.sn2D_sum_weights`, `sn2D_moment_c`, `sn2D_moment_s`, `sn2D_moment_cs`,
  `sn2D_second_moment`, `sn2D_c_ne_zero`, `sn2D_s_ne_zero`.
- `Papers.arxiv_2401_03147.snBalanced2D`, `snBalanced2D_sum_weights`, `snBalanced2D_moment_c`,
  `snBalanced2D_moment_s`, `snBalanced2D_moment_cs`, `snBalanced2D_second_moment`: canonical
  `BalancedQuad2D (N * (N + 1))` refinement of `sn2D` partitioning quadrants `{0, 3}` vs `{1, 2}`
  for `c` and `{0, 1}` vs `{2, 3}` for `s`, together with inherited moment identities.
- `Papers.arxiv_2401_03147.sn2D_one_omega`, `sn2D_one_c`, `sn2D_one_s`: explicit `N = 1`
  four-direction weights `1 / 4` and cosines `(± 1 / √3, ± 1 / √3)`.
- `Papers.arxiv_2401_03147.errata_unnormalized_sn2D_sum_weights_ne_one`,
  `errata_unnormalized_sn2D_second_moment_ne`: compiling `N = 1` counterexamples for the omitted
  `1/2` normalization factor in Appendix A.2.

## Source correspondence

- Section 2.1: `Quad2D`,
  `BalancedQuad2D`, `sn2D_c_ne_zero`, `sn2D_s_ne_zero`, `snBalanced2D`.
- Appendix A.2 (2D $S_N$ quadrature): `sn2D`, `sn2D_sum_weights`, `sn2D_moment_c`, `sn2D_moment_s`,
  `sn2D_moment_cs`, `sn2D_second_moment`, `sn2D_one_omega`, `sn2D_one_c`, `sn2D_one_s`.

## Formalization Notes

- Appendix A.2 (`main.tex:1821`, `arXiv:2401.03147v1`): the displayed formula
  `\bar\omega_n = 1 / (n (1 - \zeta_n^2)[P_{2N}'(\zeta_n)]^2)` omits the factor `1/2`; at `N = 1`
  it produces weights summing to `2` and isotropic second moment `4/3` instead of `1` and `2/3`.
  Minor index typos `m+4M` (`main.tex:1829–1831`) and `\mu_i` (`main.tex:1821`) are also recorded
  in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2401_03147

open scoped Polynomial BigOperators
open Real Finset

/-! ### 1. General and Balanced 2D Discrete-Ordinate Quadrature Rules -/

/-- A 2D discrete-ordinate quadrature set on `Fin n` with directional cosines `(c_m, s_m)` strictly
inside the unit disk `c_m^2 + s_m^2 < 1` and strictly positive weights `ω_m > 0`. -/
@[ext]
structure Quad2D (n : ℕ) where
  /-- Horizontal direction cosine `c_m`. -/
  c : Fin n → ℝ
  /-- Vertical direction cosine `s_m`. -/
  s : Fin n → ℝ
  /-- Strictly positive quadrature weights `ω_m > 0`. -/
  omega : Fin n → ℝ
  /-- Strict unit-disk bound `c_m^2 + s_m^2 < 1`. -/
  unit_disk : ∀ m, c m ^ 2 + s m ^ 2 < 1
  /-- Strict positivity of every quadrature weight. -/
  omega_pos : ∀ m, 0 < omega m

/-- Reindex a `Quad2D` rule along an equality of ordinate counts `n₁ = n₂` via `Fin.cast`. -/
def Quad2D.cast {n₁ n₂ : ℕ} (h : n₁ = n₂) (Q : Quad2D n₁) : Quad2D n₂ where
  c m := Q.c (m.cast h.symm)
  s m := Q.s (m.cast h.symm)
  omega m := Q.omega (m.cast h.symm)
  unit_disk m := Q.unit_disk (m.cast h.symm)
  omega_pos m := Q.omega_pos (m.cast h.symm)

@[simp, grind =]
theorem Quad2D.cast_c {n₁ n₂ : ℕ} (h : n₁ = n₂) (Q : Quad2D n₁) (m : Fin n₂) :
    (Q.cast h).c m = Q.c (m.cast h.symm) := rfl

@[simp, grind =]
theorem Quad2D.cast_s {n₁ n₂ : ℕ} (h : n₁ = n₂) (Q : Quad2D n₁) (m : Fin n₂) :
    (Q.cast h).s m = Q.s (m.cast h.symm) := rfl

@[simp, grind =]
theorem Quad2D.cast_omega {n₁ n₂ : ℕ} (h : n₁ = n₂) (Q : Quad2D n₁) (m : Fin n₂) :
    (Q.cast h).omega m = Q.omega (m.cast h.symm) := rfl

/-- A balanced `2 * q`-point 2D discrete-ordinate quadrature rule equipped with inflow/outflow
index equivalences partitioning `Fin (2 * q)` into `q` strictly positive and `q` strictly negative
horizontal (`c_m`) and vertical (`s_m`) ordinate directions. -/
structure BalancedQuad2D (q : ℕ) extends Quad2D (2 * q) where
  /-- Index equivalence splitting `Fin (2 * q)` into `c_m > 0` (`Sum.inl`) and `c_m < 0`
  (`Sum.inr`) halves. -/
  cEquiv : Fin q ⊕ Fin q ≃ Fin (2 * q)
  /-- Strictly positive horizontal direction cosines on `Sum.inl`. -/
  c_pos : ∀ i : Fin q, 0 < c (cEquiv (Sum.inl i))
  /-- Strictly negative horizontal direction cosines on `Sum.inr`. -/
  c_neg : ∀ i : Fin q, c (cEquiv (Sum.inr i)) < 0
  /-- Index equivalence splitting `Fin (2 * q)` into `s_m > 0` (`Sum.inl`) and `s_m < 0`
  (`Sum.inr`) halves. -/
  sEquiv : Fin q ⊕ Fin q ≃ Fin (2 * q)
  /-- Strictly positive vertical direction cosines on `Sum.inl`. -/
  s_pos : ∀ i : Fin q, 0 < s (sEquiv (Sum.inl i))
  /-- Strictly negative vertical direction cosines on `Sum.inr`. -/
  s_neg : ∀ i : Fin q, s (sEquiv (Sum.inr i)) < 0

namespace BalancedQuad2D

/-- Embed `i : Fin q` into the `c_m > 0` ordinate half of `Q`. -/
def posCIdx {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) : Fin (2 * q) :=
  Q.cEquiv (Sum.inl i)

/-- Embed `i : Fin q` into the `c_m < 0` ordinate half of `Q`. -/
def negCIdx {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) : Fin (2 * q) :=
  Q.cEquiv (Sum.inr i)

/-- Embed `i : Fin q` into the `s_m > 0` ordinate half of `Q`. -/
def posSIdx {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) : Fin (2 * q) :=
  Q.sEquiv (Sum.inl i)

/-- Embed `i : Fin q` into the `s_m < 0` ordinate half of `Q`. -/
def negSIdx {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) : Fin (2 * q) :=
  Q.sEquiv (Sum.inr i)

/-- Unfolding formula for `posCIdx` in terms of `cEquiv`. -/
theorem posCIdx_def {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.posCIdx i = Q.cEquiv (Sum.inl i) := rfl

/-- Unfolding formula for `negCIdx` in terms of `cEquiv`. -/
theorem negCIdx_def {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.negCIdx i = Q.cEquiv (Sum.inr i) := rfl

/-- Unfolding formula for `posSIdx` in terms of `sEquiv`. -/
theorem posSIdx_def {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.posSIdx i = Q.sEquiv (Sum.inl i) := rfl

/-- Unfolding formula for `negSIdx` in terms of `sEquiv`. -/
theorem negSIdx_def {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.negSIdx i = Q.sEquiv (Sum.inr i) := rfl

@[simp, grind =]
theorem cEquiv_inl {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.cEquiv (Sum.inl i) = Q.posCIdx i := rfl

@[simp, grind =]
theorem cEquiv_inr {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.cEquiv (Sum.inr i) = Q.negCIdx i := rfl

@[simp, grind =]
theorem sEquiv_inl {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.sEquiv (Sum.inl i) = Q.posSIdx i := rfl

@[simp, grind =]
theorem sEquiv_inr {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.sEquiv (Sum.inr i) = Q.negSIdx i := rfl

@[simp]
theorem cEquiv_symm_posCIdx {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.cEquiv.symm (Q.posCIdx i) = Sum.inl i :=
  Q.cEquiv.symm_apply_apply (Sum.inl i)

@[simp]
theorem cEquiv_symm_negCIdx {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.cEquiv.symm (Q.negCIdx i) = Sum.inr i :=
  Q.cEquiv.symm_apply_apply (Sum.inr i)

@[simp]
theorem sEquiv_symm_posSIdx {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.sEquiv.symm (Q.posSIdx i) = Sum.inl i :=
  Q.sEquiv.symm_apply_apply (Sum.inl i)

@[simp]
theorem sEquiv_symm_negSIdx {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) :
    Q.sEquiv.symm (Q.negSIdx i) = Sum.inr i :=
  Q.sEquiv.symm_apply_apply (Sum.inr i)

@[simp]
theorem posCIdx_inj {q : ℕ} (Q : BalancedQuad2D q) {i j : Fin q} :
    Q.posCIdx i = Q.posCIdx j ↔ i = j := by
  rw [posCIdx_def, posCIdx_def, Q.cEquiv.apply_eq_iff_eq, Sum.inl.injEq]

@[simp]
theorem negCIdx_inj {q : ℕ} (Q : BalancedQuad2D q) {i j : Fin q} :
    Q.negCIdx i = Q.negCIdx j ↔ i = j := by
  rw [negCIdx_def, negCIdx_def, Q.cEquiv.apply_eq_iff_eq, Sum.inr.injEq]

@[simp]
theorem posSIdx_inj {q : ℕ} (Q : BalancedQuad2D q) {i j : Fin q} :
    Q.posSIdx i = Q.posSIdx j ↔ i = j := by
  rw [posSIdx_def, posSIdx_def, Q.sEquiv.apply_eq_iff_eq, Sum.inl.injEq]

@[simp]
theorem negSIdx_inj {q : ℕ} (Q : BalancedQuad2D q) {i j : Fin q} :
    Q.negSIdx i = Q.negSIdx j ↔ i = j := by
  rw [negSIdx_def, negSIdx_def, Q.sEquiv.apply_eq_iff_eq, Sum.inr.injEq]

@[simp]
theorem posCIdx_ne_negCIdx {q : ℕ} (Q : BalancedQuad2D q) (i j : Fin q) :
    Q.posCIdx i ≠ Q.negCIdx j := by
  rw [posCIdx_def, negCIdx_def, ne_eq, Q.cEquiv.apply_eq_iff_eq]
  exact Sum.inl_ne_inr

@[simp]
theorem negCIdx_ne_posCIdx {q : ℕ} (Q : BalancedQuad2D q) (i j : Fin q) :
    Q.negCIdx i ≠ Q.posCIdx j :=
  (Q.posCIdx_ne_negCIdx j i).symm

@[simp]
theorem posSIdx_ne_negSIdx {q : ℕ} (Q : BalancedQuad2D q) (i j : Fin q) :
    Q.posSIdx i ≠ Q.negSIdx j := by
  rw [posSIdx_def, negSIdx_def, ne_eq, Q.sEquiv.apply_eq_iff_eq]
  exact Sum.inl_ne_inr

@[simp]
theorem negSIdx_ne_posSIdx {q : ℕ} (Q : BalancedQuad2D q) (i j : Fin q) :
    Q.negSIdx i ≠ Q.posSIdx j :=
  (Q.posSIdx_ne_negSIdx j i).symm

/-- Horizontal cosine positivity on `posCIdx`. -/
theorem c_posCIdx_pos {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) : 0 < Q.c (Q.posCIdx i) :=
  Q.c_pos i

/-- Horizontal cosine negativity on `negCIdx`. -/
theorem c_negCIdx_neg {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) : Q.c (Q.negCIdx i) < 0 :=
  Q.c_neg i

/-- Vertical cosine positivity on `posSIdx`. -/
theorem s_posSIdx_pos {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) : 0 < Q.s (Q.posSIdx i) :=
  Q.s_pos i

/-- Vertical cosine negativity on `negSIdx`. -/
theorem s_negSIdx_neg {q : ℕ} (Q : BalancedQuad2D q) (i : Fin q) : Q.s (Q.negSIdx i) < 0 :=
  Q.s_neg i

/-- Every ordinate index in `Fin (2 * q)` belongs to either `posCIdx` or `negCIdx`. -/
theorem eq_posCIdx_or_negCIdx {q : ℕ} (Q : BalancedQuad2D q) (m : Fin (2 * q)) :
    (∃ i, m = Q.posCIdx i) ∨ (∃ i, m = Q.negCIdx i) := by
  rcases h : Q.cEquiv.symm m with i | i
  · left
    exact ⟨i, by rw [posCIdx_def, ← h, Q.cEquiv.apply_symm_apply]⟩
  · right
    exact ⟨i, by rw [negCIdx_def, ← h, Q.cEquiv.apply_symm_apply]⟩

/-- Every ordinate index in `Fin (2 * q)` belongs to either `posSIdx` or `negSIdx`. -/
theorem eq_posSIdx_or_negSIdx {q : ℕ} (Q : BalancedQuad2D q) (m : Fin (2 * q)) :
    (∃ i, m = Q.posSIdx i) ∨ (∃ i, m = Q.negSIdx i) := by
  rcases h : Q.sEquiv.symm m with i | i
  · left
    exact ⟨i, by rw [posSIdx_def, ← h, Q.sEquiv.apply_symm_apply]⟩
  · right
    exact ⟨i, by rw [negSIdx_def, ← h, Q.sEquiv.apply_symm_apply]⟩

/-- Every horizontal direction cosine in a `BalancedQuad2D` rule is nonzero. -/
theorem c_ne_zero {q : ℕ} (Q : BalancedQuad2D q) (m : Fin (2 * q)) : Q.c m ≠ 0 := by
  rcases Q.eq_posCIdx_or_negCIdx m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (Q.c_posCIdx_pos i).ne'
  · exact (Q.c_negCIdx_neg i).ne

/-- Every vertical direction cosine in a `BalancedQuad2D` rule is nonzero. -/
theorem s_ne_zero {q : ℕ} (Q : BalancedQuad2D q) (m : Fin (2 * q)) : Q.s m ≠ 0 := by
  rcases Q.eq_posSIdx_or_negSIdx m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact (Q.s_posSIdx_pos i).ne'
  · exact (Q.s_negSIdx_neg i).ne

@[simp]
theorem c_pos_iff {q : ℕ} (Q : BalancedQuad2D q) (m : Fin (2 * q)) :
    0 < Q.c m ↔ ∃ i, m = Q.posCIdx i := by
  constructor
  · intro hm
    rcases Q.eq_posCIdx_or_negCIdx m with h | ⟨i, rfl⟩
    · exact h
    · exact absurd hm (not_lt_of_gt (Q.c_negCIdx_neg i))
  · rintro ⟨i, rfl⟩
    exact Q.c_posCIdx_pos i

@[simp]
theorem c_neg_iff {q : ℕ} (Q : BalancedQuad2D q) (m : Fin (2 * q)) :
    Q.c m < 0 ↔ ∃ i, m = Q.negCIdx i := by
  constructor
  · intro hm
    rcases Q.eq_posCIdx_or_negCIdx m with ⟨i, rfl⟩ | h
    · exact absurd hm (not_lt_of_gt (Q.c_posCIdx_pos i))
    · exact h
  · rintro ⟨i, rfl⟩
    exact Q.c_negCIdx_neg i

@[simp]
theorem s_pos_iff {q : ℕ} (Q : BalancedQuad2D q) (m : Fin (2 * q)) :
    0 < Q.s m ↔ ∃ i, m = Q.posSIdx i := by
  constructor
  · intro hm
    rcases Q.eq_posSIdx_or_negSIdx m with h | ⟨i, rfl⟩
    · exact h
    · exact absurd hm (not_lt_of_gt (Q.s_negSIdx_neg i))
  · rintro ⟨i, rfl⟩
    exact Q.s_posSIdx_pos i

@[simp]
theorem s_neg_iff {q : ℕ} (Q : BalancedQuad2D q) (m : Fin (2 * q)) :
    Q.s m < 0 ↔ ∃ i, m = Q.negSIdx i := by
  constructor
  · intro hm
    rcases Q.eq_posSIdx_or_negSIdx m with ⟨i, rfl⟩ | h
    · exact absurd hm (not_lt_of_gt (Q.s_posSIdx_pos i))
    · exact h
  · rintro ⟨i, rfl⟩
    exact Q.s_negSIdx_neg i

/-- Partition a sum over `Fin (2 * q)` into horizontal positive and negative ordinate halves. -/
theorem sum_c_split {α : Type*} [AddCommMonoid α] {q : ℕ} (Q : BalancedQuad2D q)
    (f : Fin (2 * q) → α) :
    (∑ m : Fin (2 * q), f m) =
      (∑ i : Fin q, f (Q.posCIdx i)) + ∑ i : Fin q, f (Q.negCIdx i) := by
  rw [← Fintype.sum_equiv Q.cEquiv _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp only [cEquiv_inl, cEquiv_inr]

/-- Partition a sum over `Fin (2 * q)` into vertical positive and negative ordinate halves. -/
theorem sum_s_split {α : Type*} [AddCommMonoid α] {q : ℕ} (Q : BalancedQuad2D q)
    (f : Fin (2 * q) → α) :
    (∑ m : Fin (2 * q), f m) =
      (∑ i : Fin q, f (Q.posSIdx i)) + ∑ i : Fin q, f (Q.negSIdx i) := by
  rw [← Fintype.sum_equiv Q.sEquiv _ _ (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp only [sEquiv_inl, sEquiv_inr]

end BalancedQuad2D

/-! ### 2. Canonical 2D Four-Quadrant $S_N$ Quadrature Rule and Moments -/

private lemma even_mul_succ (a : ℕ) : 2 ∣ a * (a + 1) := by
  rcases Nat.even_or_odd a with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (a + 1), by rw [hk]; ring⟩
  · exact ⟨a * (k + 1), by rw [hk]; ring⟩

private lemma div_two_mul_succ_add (a : ℕ) :
    a * (a + 1) / 2 + (a + 1) = (a + 1) * (a + 2) / 2 := by
  obtain ⟨q, hq⟩ := even_mul_succ a
  have hq' : (a + 1) * (a + 2) = 2 * (q + (a + 1)) := by
    calc (a + 1) * (a + 2) = a * (a + 1) + 2 * (a + 1) := by ring
      _ = 2 * q + 2 * (a + 1) := by rw [hq]
      _ = 2 * (q + (a + 1)) := by ring
  rw [hq, hq', Nat.mul_div_cancel_left q (by decide), Nat.mul_div_cancel_left _ (by decide)]

private lemma snTriEquiv_card (N : ℕ) :
    Fintype.card ((n : Fin N) × Fin (n.val + 1)) = N * (N + 1) / 2 := by
  rw [Fintype.card_sigma]
  simp_rw [Fintype.card_fin]
  induction N with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, div_two_mul_succ_add m]

private lemma triIndex_lt_half_mul {a b : ℕ} (ja : ℕ) (hja : ja < a + 1) (hab : a < b) :
    a * (a + 1) / 2 + ja < b * (b + 1) / 2 := by
  have hmul : (a + 1) * (a + 2) ≤ b * (b + 1) :=
    Nat.mul_le_mul hab (Nat.succ_le_succ hab)
  have hdiv := div_two_mul_succ_add a
  have hdiv_le : (a + 1) * (a + 2) / 2 ≤ b * (b + 1) / 2 :=
    Nat.div_le_div_right hmul
  omega

/-- First-quadrant triangular index map `(n, i) ↦ n * (n + 1) / 2 + i` into
`Fin (N * (N + 1) / 2)`. -/
def triIndex {N : ℕ} (n : Fin N) (i : Fin (n.val + 1)) : Fin (N * (N + 1) / 2) :=
  ⟨n.val * (n.val + 1) / 2 + i.val, by
    have hmul : (n.val + 1) * (n.val + 2) ≤ N * (N + 1) :=
      Nat.mul_le_mul n.isLt (Nat.succ_le_succ n.isLt)
    have hdiv := div_two_mul_succ_add n.val
    have hdiv_le : (n.val + 1) * (n.val + 2) / 2 ≤ N * (N + 1) / 2 :=
      Nat.div_le_div_right hmul
    omega⟩

/-- Injectivity of the triangular first-quadrant index map `triIndex`. -/
theorem triIndex_injective (N : ℕ) :
    Function.Injective (fun p : (n : Fin N) × Fin (n.val + 1) ↦ triIndex p.1 p.2) := by
  rintro ⟨n₁, i₁⟩ ⟨n₂, i₂⟩ h
  have hv : n₁.val * (n₁.val + 1) / 2 + i₁.val = n₂.val * (n₂.val + 1) / 2 + i₂.val :=
    congrArg Fin.val h
  rcases lt_trichotomy n₁.val n₂.val with hlt | heq | hgt
  · have hlt' := triIndex_lt_half_mul i₁.val i₁.isLt hlt
    exact absurd hv (by omega)
  · obtain rfl : n₁ = n₂ := Fin.ext heq
    have hi : i₁ = i₂ := Fin.ext (by omega)
    subst hi; rfl
  · have hgt' := triIndex_lt_half_mul i₂.val i₂.isLt hgt
    exact absurd hv.symm (by omega)

/-- Bijection between the triangular $S_N$ first-quadrant indices `(n, i)` (`0 ≤ i ≤ n < N`) and
`Fin (N * (N + 1) / 2)`. -/
noncomputable def snTriEquiv (N : ℕ) :
    ((n : Fin N) × Fin (n.val + 1)) ≃ Fin (N * (N + 1) / 2) :=
  Equiv.ofBijective (fun p ↦ triIndex p.1 p.2)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨triIndex_injective N, by simpa using snTriEquiv_card N⟩)

/-- Four-quadrant product equivalence `Fin 4 × Fin M ≃ Fin (4 * M)`. -/
def quad4Equiv (M : ℕ) : Fin 4 × Fin M ≃ Fin (4 * M) where
  toFun p := ⟨p.1.val * M + p.2.val, by
    have h1 : p.1.val ≤ 3 := Nat.lt_succ_iff.mp p.1.isLt
    nlinarith [p.2.isLt]⟩
  invFun k :=
    have hm : 0 < M := Nat.pos_of_ne_zero fun h ↦ by
      rw [h, mul_zero] at k
      exact Fin.elim0 k
    ⟨⟨k.val / M, Nat.div_lt_of_lt_mul (by omega)⟩, ⟨k.val % M, Nat.mod_lt _ hm⟩⟩
  left_inv p := by
    have hm : 0 < M := Nat.pos_of_ne_zero fun h ↦ Fin.elim0 (h ▸ p.2)
    ext
    · dsimp only
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt p.2.isLt, zero_add]
    · dsimp only
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.isLt]
  right_inv k := by
    ext
    dsimp only
    rw [Nat.div_add_mod']

/-- Positive Gauss–Legendre polar cosines `ζ_n ∈ (0, 1)` for `1 ≤ N` (`n : Fin N`), extracted as
the strictly positive half of `gaussLegendre1D hN`. -/
noncomputable def snZeta {N : ℕ} (hN : 1 ≤ N) (n : Fin N) : ℝ :=
  (gaussLegendre1D hN).mu (Quad1D.posIdx n)

/-- Unfolding formula for `snZeta`. -/
theorem snZeta_def {N : ℕ} (hN : 1 ≤ N) (n : Fin N) :
    snZeta hN n = (gaussLegendre1D hN).mu (Quad1D.posIdx n) := rfl

/-- First-quadrant azimuthal angles `θ_{n,i} = (2i + 1) / (4(n + 1)) * π` (`i = 0, ..., n`). -/
noncomputable def snTheta {N : ℕ} (n : Fin N) (i : Fin (n.val + 1)) : ℝ :=
  (2 * (i.val : ℝ) + 1) / (4 * ((n.val : ℝ) + 1)) * π

/-- Unfolding formula for `snTheta`. -/
theorem snTheta_def {N : ℕ} (n : Fin N) (i : Fin (n.val + 1)) :
    snTheta n i = (2 * (i.val : ℝ) + 1) / (4 * ((n.val : ℝ) + 1)) * π := rfl

/-- First-quadrant normalized $S_N$ weights `w_n / (2 * (n + 1))`, where `w_n` is the normalized
1D Gauss–Legendre weight corresponding to `ζ_n`. -/
noncomputable def snQuadWeight {N : ℕ} (hN : 1 ≤ N) (n : Fin N) : ℝ :=
  (gaussLegendre1D hN).omega (Quad1D.posIdx n) / (2 * ((n.val : ℝ) + 1))

/-- Unfolding formula for `snQuadWeight`. -/
theorem snQuadWeight_def {N : ℕ} (hN : 1 ≤ N) (n : Fin N) :
    snQuadWeight hN n =
      (gaussLegendre1D hN).omega (Quad1D.posIdx n) / (2 * ((n.val : ℝ) + 1)) := rfl

/-- Strict positivity of the normalized 2D $S_N$ quadrature weights. -/
theorem snQuadWeight_pos {N : ℕ} (hN : 1 ≤ N) (n : Fin N) : 0 < snQuadWeight hN n :=
  div_pos ((gaussLegendre1D hN).omega_pos (Quad1D.posIdx n)) (by positivity)

private lemma snZeta_mem_Ioo {N : ℕ} (hN : 1 ≤ N) (n : Fin N) : snZeta hN n ∈ Set.Ioo 0 1 :=
  ⟨Quad1D.mu_posIdx_pos (gaussLegendre1D hN) n,
    ((gaussLegendre1D hN).mu_mem_Ioo (Quad1D.posIdx n)).2⟩

private lemma snZeta_sq_lt_one {N : ℕ} (hN : 1 ≤ N) (n : Fin N) : snZeta hN n ^ 2 < 1 := by
  have h := snZeta_mem_Ioo hN n
  nlinarith [h.1, h.2]

private lemma two_mul_half_mul_succ (N : ℕ) : N * (N + 1) = 2 * (N * (N + 1) / 2) := by
  obtain ⟨q, hq⟩ := even_mul_succ N
  rw [hq, Nat.mul_div_cancel_left q (by decide)]

/-- Cardinality identity relating the total $S_N$ ordinate count `2 * N * (N + 1)` to four copies
of the first-quadrant triangular count `N * (N + 1) / 2`. -/
theorem four_mul_half_mul_succ (N : ℕ) : 2 * N * (N + 1) = 4 * (N * (N + 1) / 2) := by
  calc 2 * N * (N + 1) = 2 * (N * (N + 1)) := mul_assoc _ _ _
    _ = 2 * (2 * (N * (N + 1) / 2)) := by rw [← two_mul_half_mul_succ]
    _ = 4 * (N * (N + 1) / 2) := by ring

/-- The canonical `2 * N * (N + 1)`-point 2D $S_N$ discrete-ordinate quadrature rule constructed
from positive Gauss–Legendre polar cosines `ζ_n ∈ (0, 1)`, `n + 1` azimuthal angles `θ_{n,i}` in
`(0, π / 2)`, and four-quadrant rotations by multiples of `π / 2`. -/
noncomputable def sn2D {N : ℕ} (hN : 1 ≤ N) : Quad2D (2 * N * (N + 1)) where
  c m :=
    let k := (quad4Equiv (N * (N + 1) / 2)).symm (m.cast (four_mul_half_mul_succ N))
    let p := (snTriEquiv N).symm k.2
    let θ := snTheta p.1 p.2 + (k.1.val : ℝ) * (π / 2)
    Real.sqrt (1 - snZeta hN p.1 ^ 2) * Real.cos θ
  s m :=
    let k := (quad4Equiv (N * (N + 1) / 2)).symm (m.cast (four_mul_half_mul_succ N))
    let p := (snTriEquiv N).symm k.2
    let θ := snTheta p.1 p.2 + (k.1.val : ℝ) * (π / 2)
    Real.sqrt (1 - snZeta hN p.1 ^ 2) * Real.sin θ
  omega m :=
    let k := (quad4Equiv (N * (N + 1) / 2)).symm (m.cast (four_mul_half_mul_succ N))
    let p := (snTriEquiv N).symm k.2
    snQuadWeight hN p.1
  unit_disk m := by
    dsimp only
    set p := (snTriEquiv N).symm _
    set θ := snTheta p.1 p.2 + _
    have hnonneg : 0 ≤ 1 - snZeta hN p.1 ^ 2 := sub_nonneg.mpr (snZeta_sq_lt_one hN p.1).le
    have hpos_zeta : 0 < snZeta hN p.1 ^ 2 := sq_pos_of_pos (snZeta_mem_Ioo hN p.1).1
    calc (Real.sqrt (1 - snZeta hN p.1 ^ 2) * Real.cos θ) ^ 2 +
          (Real.sqrt (1 - snZeta hN p.1 ^ 2) * Real.sin θ) ^ 2
        = Real.sqrt (1 - snZeta hN p.1 ^ 2) ^ 2 * (Real.cos θ ^ 2 + Real.sin θ ^ 2) := by ring
      _ = (1 - snZeta hN p.1 ^ 2) * 1 := by
          rw [Real.sq_sqrt hnonneg, Real.cos_sq_add_sin_sq]
      _ < 1 := by linarith
  omega_pos m := snQuadWeight_pos hN _

@[simp, grind =]
theorem sn2D_c {N : ℕ} (hN : 1 ≤ N) (m : Fin (2 * N * (N + 1))) :
    (sn2D hN).c m =
      let k := (quad4Equiv (N * (N + 1) / 2)).symm (m.cast (four_mul_half_mul_succ N))
      let p := (snTriEquiv N).symm k.2
      let θ := snTheta p.1 p.2 + (k.1.val : ℝ) * (π / 2)
      Real.sqrt (1 - snZeta hN p.1 ^ 2) * Real.cos θ := rfl

@[simp, grind =]
theorem sn2D_s {N : ℕ} (hN : 1 ≤ N) (m : Fin (2 * N * (N + 1))) :
    (sn2D hN).s m =
      let k := (quad4Equiv (N * (N + 1) / 2)).symm (m.cast (four_mul_half_mul_succ N))
      let p := (snTriEquiv N).symm k.2
      let θ := snTheta p.1 p.2 + (k.1.val : ℝ) * (π / 2)
      Real.sqrt (1 - snZeta hN p.1 ^ 2) * Real.sin θ := rfl

@[simp, grind =]
theorem sn2D_omega {N : ℕ} (hN : 1 ≤ N) (m : Fin (2 * N * (N + 1))) :
    (sn2D hN).omega m =
      let k := (quad4Equiv (N * (N + 1) / 2)).symm (m.cast (four_mul_half_mul_succ N))
      let p := (snTriEquiv N).symm k.2
      snQuadWeight hN p.1 := rfl

private lemma sn2D_sum_quadrant_helper {N : ℕ}
    (f : Fin 4 → (p : (n : Fin N) × Fin (n.val + 1)) → ℝ) :
    ∑ m : Fin (2 * N * (N + 1)),
      f ((quad4Equiv (N * (N + 1) / 2)).symm (m.cast (four_mul_half_mul_succ N))).1
        ((snTriEquiv N).symm ((quad4Equiv (N * (N + 1) / 2)).symm
          (m.cast (four_mul_half_mul_succ N))).2) =
      ∑ q : Fin 4, ∑ n : Fin N, ∑ i : Fin (n.val + 1), f q ⟨n, i⟩ := by
  let e1 : Fin (2 * N * (N + 1)) ≃ Fin 4 × Fin (N * (N + 1) / 2) :=
    (Fin.castOrderIso (four_mul_half_mul_succ N)).toEquiv.trans
      (quad4Equiv (N * (N + 1) / 2)).symm
  let e2 : Fin 4 × Fin (N * (N + 1) / 2) ≃ Fin 4 × ((n : Fin N) × Fin (n.val + 1)) :=
    Equiv.prodCongr (Equiv.refl _) (snTriEquiv N).symm
  have h1 :
      ∑ m : Fin (2 * N * (N + 1)),
        f ((quad4Equiv (N * (N + 1) / 2)).symm (m.cast (four_mul_half_mul_succ N))).1
          ((snTriEquiv N).symm ((quad4Equiv (N * (N + 1) / 2)).symm
            (m.cast (four_mul_half_mul_succ N))).2) =
        ∑ qp : Fin 4 × ((n : Fin N) × Fin (n.val + 1)), f qp.1 qp.2 :=
    Fintype.sum_equiv (e1.trans e2) _ _ fun _ ↦ rfl
  rw [h1, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Fintype.sum_sigma]

/-- Total weight normalization `∑ k, ω_k = 1` for the 2D $S_N$ quadrature rule. -/
theorem sn2D_sum_weights {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k = 1 := by
  simp_rw [sn2D_omega]
  rw [sn2D_sum_quadrant_helper (fun _ p ↦ snQuadWeight hN p.1)]
  simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, snQuadWeight, Nat.cast_add,
    Nat.cast_one]
  have hinner : ∀ n : Fin N,
      ((n : ℝ) + 1) * ((gaussLegendre1D hN).omega (Quad1D.posIdx n) /
        (2 * ((n : ℝ) + 1))) =
      (gaussLegendre1D hN).omega (Quad1D.posIdx n) / 2 := fun n ↦ by
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
  simp_rw [hinner]
  rw [← Finset.sum_div, gaussLegendre1D_sum_pos_weights hN]
  norm_num

private lemma four_quadrant_cos_zero (θ : ℝ) :
    ∑ q : Fin 4, Real.cos (θ + (q.val : ℝ) * (π / 2)) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
    Real.cos_add_pi_div_two]
  have h2 : θ + ((2 : Fin 4).val : ℝ) * (π / 2) = θ + π := by norm_num; ring
  have h3 : θ + ((3 : Fin 4).val : ℝ) * (π / 2) = (θ + π) + π / 2 := by norm_num; ring
  rw [h2, h3, Real.cos_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi]
  ring

private lemma four_quadrant_sin_zero (θ : ℝ) :
    ∑ q : Fin 4, Real.sin (θ + (q.val : ℝ) * (π / 2)) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
    Real.sin_add_pi_div_two]
  have h2 : θ + ((2 : Fin 4).val : ℝ) * (π / 2) = θ + π := by norm_num; ring
  have h3 : θ + ((3 : Fin 4).val : ℝ) * (π / 2) = (θ + π) + π / 2 := by norm_num; ring
  rw [h2, h3, Real.sin_add_pi, Real.sin_add_pi_div_two, Real.cos_add_pi]
  ring

private lemma four_quadrant_cos_mul_sin (θ : ℝ) :
    ∑ q : Fin 4,
      Real.cos (θ + (q.val : ℝ) * (π / 2)) * Real.sin (θ + (q.val : ℝ) * (π / 2)) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, zero_mul, add_zero, Nat.cast_one, one_mul,
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  have h2 : θ + ((2 : Fin 4).val : ℝ) * (π / 2) = θ + π := by norm_num; ring
  have h3 : θ + ((3 : Fin 4).val : ℝ) * (π / 2) = (θ + π) + π / 2 := by norm_num; ring
  rw [h2, h3, Real.cos_add_pi, Real.sin_add_pi, Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_add_pi, Real.sin_add_pi]
  ring

/-- Vanishing horizontal first moment `∑ k, ω_k c_k = 0` for the 2D $S_N$ quadrature rule. -/
theorem sn2D_moment_c {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k * (sn2D hN).c k = 0 := by
  simp_rw [sn2D_omega, sn2D_c]
  rw [sn2D_sum_quadrant_helper fun q p ↦
    snQuadWeight hN p.1 * (Real.sqrt (1 - snZeta hN p.1 ^ 2) *
      Real.cos (snTheta p.1 p.2 + (q.val : ℝ) * (π / 2)))]
  rw [Finset.sum_comm]
  have hzero : ∀ n : Fin N, ∑ q : Fin 4, ∑ i : Fin (n.val + 1),
      snQuadWeight hN n * (Real.sqrt (1 - snZeta hN n ^ 2) *
        Real.cos (snTheta n i + (q.val : ℝ) * (π / 2))) = 0 := fun n ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp_rw [← mul_assoc, ← Finset.mul_sum, four_quadrant_cos_zero, mul_zero]
  exact Finset.sum_eq_zero fun n _ ↦ hzero n

/-- Vanishing vertical first moment `∑ k, ω_k s_k = 0` for the 2D $S_N$ quadrature rule. -/
theorem sn2D_moment_s {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k * (sn2D hN).s k = 0 := by
  simp_rw [sn2D_omega, sn2D_s]
  rw [sn2D_sum_quadrant_helper fun q p ↦
    snQuadWeight hN p.1 * (Real.sqrt (1 - snZeta hN p.1 ^ 2) *
      Real.sin (snTheta p.1 p.2 + (q.val : ℝ) * (π / 2)))]
  rw [Finset.sum_comm]
  have hzero : ∀ n : Fin N, ∑ q : Fin 4, ∑ i : Fin (n.val + 1),
      snQuadWeight hN n * (Real.sqrt (1 - snZeta hN n ^ 2) *
        Real.sin (snTheta n i + (q.val : ℝ) * (π / 2))) = 0 := fun n ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      simp_rw [← mul_assoc, ← Finset.mul_sum, four_quadrant_sin_zero, mul_zero]
  exact Finset.sum_eq_zero fun n _ ↦ hzero n

/-- Vanishing mixed second moment `∑ k, ω_k c_k s_k = 0` for the 2D $S_N$ quadrature rule. -/
theorem sn2D_moment_cs {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * N * (N + 1)), (sn2D hN).omega k * (sn2D hN).c k * (sn2D hN).s k = 0 := by
  simp_rw [sn2D_omega, sn2D_c, sn2D_s]
  rw [sn2D_sum_quadrant_helper fun q p ↦
    snQuadWeight hN p.1 *
      (Real.sqrt (1 - snZeta hN p.1 ^ 2) * Real.cos (snTheta p.1 p.2 + (q.val : ℝ) * (π / 2))) *
      (Real.sqrt (1 - snZeta hN p.1 ^ 2) * Real.sin (snTheta p.1 p.2 + (q.val : ℝ) * (π / 2)))]
  rw [Finset.sum_comm]
  have hzero : ∀ n : Fin N, ∑ q : Fin 4, ∑ i : Fin (n.val + 1),
      snQuadWeight hN n *
        (Real.sqrt (1 - snZeta hN n ^ 2) * Real.cos (snTheta n i + (q.val : ℝ) * (π / 2))) *
        (Real.sqrt (1 - snZeta hN n ^ 2) * Real.sin (snTheta n i + (q.val : ℝ) * (π / 2))) =
      0 := fun n ↦ by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hfactor : ∀ q : Fin 4,
          snQuadWeight hN n *
            (Real.sqrt (1 - snZeta hN n ^ 2) * Real.cos (snTheta n i + (q.val : ℝ) * (π / 2))) *
            (Real.sqrt (1 - snZeta hN n ^ 2) * Real.sin (snTheta n i + (q.val : ℝ) * (π / 2))) =
          (snQuadWeight hN n * Real.sqrt (1 - snZeta hN n ^ 2) ^ 2) *
            (Real.cos (snTheta n i + (q.val : ℝ) * (π / 2)) *
              Real.sin (snTheta n i + (q.val : ℝ) * (π / 2))) := fun q ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum, four_quadrant_cos_mul_sin, mul_zero]
  exact Finset.sum_eq_zero fun n _ ↦ hzero n

/-- Isotropic second moment `∑ k, ω_k (c_k^2 + s_k^2) = 2 / 3` for the 2D $S_N$ quadrature rule. -/
theorem sn2D_second_moment {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * N * (N + 1)),
      (sn2D hN).omega k * ((sn2D hN).c k ^ 2 + (sn2D hN).s k ^ 2) = 2 / 3 := by
  simp_rw [sn2D_omega, sn2D_c, sn2D_s]
  rw [sn2D_sum_quadrant_helper fun q p ↦
    snQuadWeight hN p.1 *
      ((Real.sqrt (1 - snZeta hN p.1 ^ 2) *
          Real.cos (snTheta p.1 p.2 + (q.val : ℝ) * (π / 2))) ^ 2 +
       (Real.sqrt (1 - snZeta hN p.1 ^ 2) *
          Real.sin (snTheta p.1 p.2 + (q.val : ℝ) * (π / 2))) ^ 2)]
  have htrig : ∀ (n : Fin N) (i : Fin (n.val + 1)) (q : Fin 4),
      snQuadWeight hN n *
        ((Real.sqrt (1 - snZeta hN n ^ 2) * Real.cos (snTheta n i + (q.val : ℝ) * (π / 2))) ^ 2 +
         (Real.sqrt (1 - snZeta hN n ^ 2) * Real.sin (snTheta n i + (q.val : ℝ) * (π / 2))) ^ 2) =
      snQuadWeight hN n * (1 - snZeta hN n ^ 2) := fun n i q ↦ by
    have hnonneg : 0 ≤ 1 - snZeta hN n ^ 2 := sub_nonneg.mpr (snZeta_sq_lt_one hN n).le
    calc snQuadWeight hN n *
          ((Real.sqrt (1 - snZeta hN n ^ 2) *
              Real.cos (snTheta n i + (q.val : ℝ) * (π / 2))) ^ 2 +
           (Real.sqrt (1 - snZeta hN n ^ 2) *
              Real.sin (snTheta n i + (q.val : ℝ) * (π / 2))) ^ 2)
        = snQuadWeight hN n * (Real.sqrt (1 - snZeta hN n ^ 2) ^ 2 *
            (Real.cos (snTheta n i + (q.val : ℝ) * (π / 2)) ^ 2 +
              Real.sin (snTheta n i + (q.val : ℝ) * (π / 2)) ^ 2)) := by ring
      _ = snQuadWeight hN n * (1 - snZeta hN n ^ 2) := by
          rw [Real.sq_sqrt hnonneg, Real.cos_sq_add_sin_sq, mul_one]
  simp_rw [htrig, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have hfour : ∀ n : Fin N,
      ((n.val : ℝ) + 1) * (snQuadWeight hN n * (1 - snZeta hN n ^ 2)) =
        ((gaussLegendre1D hN).omega (Quad1D.posIdx n) -
          (gaussLegendre1D hN).omega (Quad1D.posIdx n) *
            (gaussLegendre1D hN).mu (Quad1D.posIdx n) ^ 2) / 2 := fun n ↦ by
    dsimp only [snQuadWeight, snZeta]
    have hn : (n.val : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
  simp_rw [hfour]
  rw [← Finset.sum_div, Finset.sum_sub_distrib,
    gaussLegendre1D_sum_pos_weights hN, gaussLegendre1D_sum_pos_second_moment hN]
  norm_num

end Papers.arxiv_2401_03147
end

public section

namespace Papers.arxiv_2401_03147

open scoped Polynomial BigOperators
open Real Finset

/-! ### 3. Quadrant Sign Partition (`snBalanced2D`) and Nonvanishing Direction Cosines -/

private lemma snTheta_mem_Ioo {N : ℕ} (n : Fin N) (i : Fin (n.val + 1)) :
    snTheta n i ∈ Set.Ioo 0 (π / 2) := by
  rw [snTheta_def]
  have hpos : 0 < (2 * (i.val : ℝ) + 1) / (4 * ((n.val : ℝ) + 1)) * π := by positivity
  have hi : (i.val : ℝ) ≤ (n.val : ℝ) := by exact_mod_cast Nat.lt_succ_iff.mp i.isLt
  have hdiv : (2 * (i.val : ℝ) + 1) / (4 * ((n.val : ℝ) + 1)) < 1 / 2 := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  exact ⟨hpos, by nlinarith [Real.pi_pos]⟩

private lemma snTheta_cos_pos {N : ℕ} (n : Fin N) (i : Fin (n.val + 1)) :
    0 < Real.cos (snTheta n i) := by
  have h := snTheta_mem_Ioo n i
  exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, h.1], h.2⟩

private lemma snTheta_sin_pos {N : ℕ} (n : Fin N) (i : Fin (n.val + 1)) :
    0 < Real.sin (snTheta n i) := by
  have h := snTheta_mem_Ioo n i
  exact Real.sin_pos_of_pos_of_lt_pi h.1 (by linarith [Real.pi_pos, h.2])

private lemma sqrt_one_sub_snZeta_sq_pos {N : ℕ} (hN : 1 ≤ N) (n : Fin N) :
    0 < Real.sqrt (1 - snZeta hN n ^ 2) :=
  Real.sqrt_pos.mpr (sub_pos.mpr (snZeta_sq_lt_one hN n))

private def sum4EquivFin4Prod (α : Type*) : (α ⊕ α) ⊕ (α ⊕ α) ≃ Fin 4 × α where
  toFun
    | Sum.inl (Sum.inl x) => (0, x)
    | Sum.inl (Sum.inr x) => (1, x)
    | Sum.inr (Sum.inl x) => (2, x)
    | Sum.inr (Sum.inr x) => (3, x)
  invFun p :=
    match p.1 with
    | ⟨0, _⟩ => Sum.inl (Sum.inl p.2)
    | ⟨1, _⟩ => Sum.inl (Sum.inr p.2)
    | ⟨2, _⟩ => Sum.inr (Sum.inl p.2)
    | ⟨3, _⟩ => Sum.inr (Sum.inr p.2)
  left_inv x := by rcases x with (x | x) | (x | x) <;> rfl
  right_inv p := by
    rcases p with ⟨q, x⟩
    fin_cases q <;> rfl

private lemma two_mul_succ_eq_four_mul_half (N : ℕ) :
    2 * (N * (N + 1)) = 4 * (N * (N + 1) / 2) := by
  rw [← mul_assoc, four_mul_half_mul_succ]

private def snHalfSplitEquiv (N : ℕ) :
    Fin (N * (N + 1)) ≃ Fin (N * (N + 1) / 2) ⊕ Fin (N * (N + 1) / 2) :=
  (Fin.castOrderIso (two_mul_half_mul_succ N)).toEquiv.trans
    (Quad1D.halfEquiv (N * (N + 1) / 2)).symm

private def snQuadrantSplitEquiv (N : ℕ) (σ : Equiv.Perm (Fin 4)) :
    Fin (N * (N + 1)) ⊕ Fin (N * (N + 1)) ≃ Fin (2 * (N * (N + 1))) :=
  (Equiv.sumCongr (snHalfSplitEquiv N) (snHalfSplitEquiv N)).trans <|
    (sum4EquivFin4Prod (Fin (N * (N + 1) / 2))).trans <|
      (Equiv.prodCongr σ (Equiv.refl _)).trans <|
        (quad4Equiv (N * (N + 1) / 2)).trans <|
          (Fin.castOrderIso (two_mul_succ_eq_four_mul_half N).symm).toEquiv

private lemma quad4Equiv_symm_snQuadrantSplitEquiv (N : ℕ) (σ : Equiv.Perm (Fin 4))
    (x : Fin (N * (N + 1)) ⊕ Fin (N * (N + 1))) :
    (quad4Equiv (N * (N + 1) / 2)).symm
        (((snQuadrantSplitEquiv N σ x).cast (mul_assoc 2 N (N + 1)).symm).cast
          (four_mul_half_mul_succ N)) =
      let qk := sum4EquivFin4Prod (Fin (N * (N + 1) / 2))
        (Equiv.sumCongr (snHalfSplitEquiv N) (snHalfSplitEquiv N) x)
      (σ qk.1, qk.2) := by
  let qk := sum4EquivFin4Prod (Fin (N * (N + 1) / 2))
    (Equiv.sumCongr (snHalfSplitEquiv N) (snHalfSplitEquiv N) x)
  have hcast :
      (((snQuadrantSplitEquiv N σ x).cast (mul_assoc 2 N (N + 1)).symm).cast
        (four_mul_half_mul_succ N)) =
      quad4Equiv (N * (N + 1) / 2) (σ qk.1, qk.2) := by
    ext
    rfl
  rw [hcast, (quad4Equiv (N * (N + 1) / 2)).symm_apply_apply]

private lemma quad4_inl_cases {N : ℕ} (σ : Equiv.Perm (Fin 4)) (i : Fin (N * (N + 1))) :
    ∃ j : Fin (N * (N + 1) / 2),
      (quad4Equiv (N * (N + 1) / 2)).symm
        (((snQuadrantSplitEquiv N σ (Sum.inl i)).cast (mul_assoc 2 N (N + 1)).symm).cast
          (four_mul_half_mul_succ N)) = (σ 0, j) ∨
      (quad4Equiv (N * (N + 1) / 2)).symm
        (((snQuadrantSplitEquiv N σ (Sum.inl i)).cast (mul_assoc 2 N (N + 1)).symm).cast
          (four_mul_half_mul_succ N)) = (σ 1, j) := by
  rw [quad4Equiv_symm_snQuadrantSplitEquiv]
  dsimp only
  rw [Equiv.sumCongr_apply, Sum.map_inl]
  rcases snHalfSplitEquiv N i with j | j
  · exact ⟨j, Or.inl rfl⟩
  · exact ⟨j, Or.inr rfl⟩

private lemma quad4_inr_cases {N : ℕ} (σ : Equiv.Perm (Fin 4)) (i : Fin (N * (N + 1))) :
    ∃ j : Fin (N * (N + 1) / 2),
      (quad4Equiv (N * (N + 1) / 2)).symm
        (((snQuadrantSplitEquiv N σ (Sum.inr i)).cast (mul_assoc 2 N (N + 1)).symm).cast
          (four_mul_half_mul_succ N)) = (σ 2, j) ∨
      (quad4Equiv (N * (N + 1) / 2)).symm
        (((snQuadrantSplitEquiv N σ (Sum.inr i)).cast (mul_assoc 2 N (N + 1)).symm).cast
          (four_mul_half_mul_succ N)) = (σ 3, j) := by
  rw [quad4Equiv_symm_snQuadrantSplitEquiv]
  dsimp only
  rw [Equiv.sumCongr_apply, Sum.map_inr]
  rcases snHalfSplitEquiv N i with j | j
  · exact ⟨j, Or.inl rfl⟩
  · exact ⟨j, Or.inr rfl⟩

/-- Canonical balanced `2 * (N * (N + 1))`-point 2D $S_N$ quadrature rule extending `sn2D hN`
with explicit inflow/outflow index equivalences: `c_m > 0` on quadrants `{0, 3}`, `c_m < 0` on
quadrants `{1, 2}`, `s_m > 0` on quadrants `{0, 1}`, and `s_m < 0` on quadrants `{2, 3}`. -/
noncomputable def snBalanced2D {N : ℕ} (hN : 1 ≤ N) : BalancedQuad2D (N * (N + 1)) where
  toQuad2D := (sn2D hN).cast (mul_assoc 2 N (N + 1))
  cEquiv := snQuadrantSplitEquiv N (Equiv.swap 1 3)
  c_pos i := by
    rw [Quad2D.cast_c, sn2D_c]
    dsimp only
    obtain ⟨j, hj | hj⟩ := quad4_inl_cases (Equiv.swap 1 3) i <;> rw [hj]
    · have hswap : Equiv.swap (1 : Fin 4) 3 0 = 0 := by decide
      rw [hswap]
      set p := (snTriEquiv N).symm j
      simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
      exact mul_pos (sqrt_one_sub_snZeta_sq_pos hN p.1) (snTheta_cos_pos p.1 p.2)
    · have hswap : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
      rw [hswap]
      set p := (snTriEquiv N).symm j
      have h3 : snTheta p.1 p.2 + ((3 : Fin 4).val : ℝ) * (π / 2) =
          (snTheta p.1 p.2 + π) + π / 2 := by norm_num; ring
      rw [h3, Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg]
      exact mul_pos (sqrt_one_sub_snZeta_sq_pos hN p.1) (snTheta_sin_pos p.1 p.2)
  c_neg i := by
    rw [Quad2D.cast_c, sn2D_c]
    dsimp only
    obtain ⟨j, hj | hj⟩ := quad4_inr_cases (Equiv.swap 1 3) i <;> rw [hj]
    · have hswap : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
      rw [hswap]
      set p := (snTriEquiv N).symm j
      have h2 : snTheta p.1 p.2 + ((2 : Fin 4).val : ℝ) * (π / 2) =
          snTheta p.1 p.2 + π := by norm_num; ring
      rw [h2, Real.cos_add_pi, mul_neg]
      exact neg_lt_zero.mpr (mul_pos (sqrt_one_sub_snZeta_sq_pos hN p.1) (snTheta_cos_pos p.1 p.2))
    · have hswap : Equiv.swap (1 : Fin 4) 3 3 = 1 := by decide
      rw [hswap]
      set p := (snTriEquiv N).symm j
      simp only [Fin.val_one, Nat.cast_one, one_mul, Real.cos_add_pi_div_two, mul_neg]
      exact neg_lt_zero.mpr (mul_pos (sqrt_one_sub_snZeta_sq_pos hN p.1) (snTheta_sin_pos p.1 p.2))
  sEquiv := snQuadrantSplitEquiv N (Equiv.refl _)
  s_pos i := by
    rw [Quad2D.cast_s, sn2D_s]
    dsimp only
    obtain ⟨j, hj | hj⟩ := quad4_inl_cases (Equiv.refl _) i <;> rw [hj]
    · set p := (snTriEquiv N).symm j
      simp only [Equiv.refl_apply, Fin.val_zero, Nat.cast_zero, zero_mul, add_zero]
      exact mul_pos (sqrt_one_sub_snZeta_sq_pos hN p.1) (snTheta_sin_pos p.1 p.2)
    · set p := (snTriEquiv N).symm j
      simp only [Equiv.refl_apply, Fin.val_one, Nat.cast_one, one_mul, Real.sin_add_pi_div_two]
      exact mul_pos (sqrt_one_sub_snZeta_sq_pos hN p.1) (snTheta_cos_pos p.1 p.2)
  s_neg i := by
    rw [Quad2D.cast_s, sn2D_s]
    dsimp only
    obtain ⟨j, hj | hj⟩ := quad4_inr_cases (Equiv.refl _) i <;> rw [hj]
    · set p := (snTriEquiv N).symm j
      have h2 : snTheta p.1 p.2 + (((Equiv.refl (Fin 4)) 2).val : ℝ) * (π / 2) =
          snTheta p.1 p.2 + π := by simp only [Equiv.refl_apply]; norm_num; ring
      rw [h2, Real.sin_add_pi, mul_neg]
      exact neg_lt_zero.mpr (mul_pos (sqrt_one_sub_snZeta_sq_pos hN p.1) (snTheta_sin_pos p.1 p.2))
    · set p := (snTriEquiv N).symm j
      have h3 : snTheta p.1 p.2 + (((Equiv.refl (Fin 4)) 3).val : ℝ) * (π / 2) =
          (snTheta p.1 p.2 + π) + π / 2 := by simp only [Equiv.refl_apply]; norm_num; ring
      rw [h3, Real.sin_add_pi_div_two, Real.cos_add_pi, mul_neg]
      exact neg_lt_zero.mpr (mul_pos (sqrt_one_sub_snZeta_sq_pos hN p.1) (snTheta_cos_pos p.1 p.2))

@[simp]
theorem snBalanced2D_toQuad2D {N : ℕ} (hN : 1 ≤ N) :
    (snBalanced2D hN).toQuad2D = (sn2D hN).cast (mul_assoc 2 N (N + 1)) := by rfl

private lemma sum_snBalanced2D_eq {N : ℕ} (f : Fin (2 * N * (N + 1)) → ℝ) :
    (∑ k : Fin (2 * (N * (N + 1))), f (k.cast (mul_assoc 2 N (N + 1)).symm)) =
      ∑ k : Fin (2 * N * (N + 1)), f k :=
  Fintype.sum_equiv (Fin.castOrderIso (mul_assoc 2 N (N + 1)).symm).toEquiv _ _ fun _ ↦ rfl

/-- Total weight normalization `∑ k, ω_k = 1` for `snBalanced2D`. -/
theorem snBalanced2D_sum_weights {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * (N * (N + 1))), (snBalanced2D hN).omega k = 1 := by
  simp only [snBalanced2D_toQuad2D, Quad2D.cast_omega]
  exact (sum_snBalanced2D_eq fun k ↦ (sn2D hN).omega k).trans (sn2D_sum_weights hN)

/-- Vanishing horizontal first moment `∑ k, ω_k c_k = 0` for `snBalanced2D`. -/
theorem snBalanced2D_moment_c {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * (N * (N + 1))), (snBalanced2D hN).omega k * (snBalanced2D hN).c k = 0 := by
  simp only [snBalanced2D_toQuad2D, Quad2D.cast_omega, Quad2D.cast_c]
  exact (sum_snBalanced2D_eq fun k ↦ (sn2D hN).omega k * (sn2D hN).c k).trans (sn2D_moment_c hN)

/-- Vanishing vertical first moment `∑ k, ω_k s_k = 0` for `snBalanced2D`. -/
theorem snBalanced2D_moment_s {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * (N * (N + 1))), (snBalanced2D hN).omega k * (snBalanced2D hN).s k = 0 := by
  simp only [snBalanced2D_toQuad2D, Quad2D.cast_omega, Quad2D.cast_s]
  exact (sum_snBalanced2D_eq fun k ↦ (sn2D hN).omega k * (sn2D hN).s k).trans (sn2D_moment_s hN)

/-- Vanishing mixed second moment `∑ k, ω_k c_k s_k = 0` for `snBalanced2D`. -/
theorem snBalanced2D_moment_cs {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * (N * (N + 1))),
      (snBalanced2D hN).omega k * (snBalanced2D hN).c k * (snBalanced2D hN).s k = 0 := by
  simp only [snBalanced2D_toQuad2D, Quad2D.cast_omega, Quad2D.cast_c, Quad2D.cast_s]
  exact (sum_snBalanced2D_eq fun k ↦ (sn2D hN).omega k * (sn2D hN).c k * (sn2D hN).s k).trans
    (sn2D_moment_cs hN)

/-- Isotropic second moment `∑ k, ω_k (c_k^2 + s_k^2) = 2 / 3` for `snBalanced2D`. -/
theorem snBalanced2D_second_moment {N : ℕ} (hN : 1 ≤ N) :
    ∑ k : Fin (2 * (N * (N + 1))),
      (snBalanced2D hN).omega k * ((snBalanced2D hN).c k ^ 2 + (snBalanced2D hN).s k ^ 2) =
      2 / 3 := by
  simp only [snBalanced2D_toQuad2D, Quad2D.cast_omega, Quad2D.cast_c, Quad2D.cast_s]
  exact (sum_snBalanced2D_eq fun k ↦
    (sn2D hN).omega k * ((sn2D hN).c k ^ 2 + (sn2D hN).s k ^ 2)).trans (sn2D_second_moment hN)

/-- Canonical 2D $S_N$ horizontal direction cosines satisfy `c_m ≠ 0`. -/
theorem sn2D_c_ne_zero {N : ℕ} (hN : 1 ≤ N) (m : Fin (2 * N * (N + 1))) :
    (sn2D hN).c m ≠ 0 := by
  have hm := (snBalanced2D hN).c_ne_zero (m.cast (mul_assoc 2 N (N + 1)))
  simpa [snBalanced2D_toQuad2D] using hm

/-- Canonical 2D $S_N$ vertical direction cosines satisfy `s_m ≠ 0`. -/
theorem sn2D_s_ne_zero {N : ℕ} (hN : 1 ≤ N) (m : Fin (2 * N * (N + 1))) :
    (sn2D hN).s m ≠ 0 := by
  have hm := (snBalanced2D hN).s_ne_zero (m.cast (mul_assoc 2 N (N + 1)))
  simpa [snBalanced2D_toQuad2D] using hm

/-! ### 4. Explicit Four-Direction (`N = 1`) $S_N$ Evaluations and Normalization Witnesses -/

private lemma sigma_fin_one_eq (p : (n : Fin 1) × Fin (n.val + 1)) : p = ⟨0, 0⟩ := by
  rcases p with ⟨n, i⟩
  obtain rfl : n = 0 := Fin.ext (by omega)
  obtain rfl : i = 0 := Fin.ext (by omega)
  rfl

private lemma fin4_cases (m : Fin 4) : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by
  rcases m with ⟨_ | _ | _ | _ | k, hk⟩
  · left; rfl
  · right; left; rfl
  · right; right; left; rfl
  · right; right; right; rfl
  · omega

private lemma quad4Equiv_one_symm_fst (m : Fin 4) :
    ((quad4Equiv 1).symm (m.cast (four_mul_half_mul_succ 1))).1 = m := by
  have hcast : m.cast (four_mul_half_mul_succ 1) = quad4Equiv 1 (m, 0) := by
    ext
    simp [quad4Equiv]
  rw [hcast, (quad4Equiv 1).symm_apply_apply]

private lemma snZeta_one_zero : snZeta (N := 1) le_rfl 0 = 1 / Real.sqrt 3 := by
  rw [snZeta_def]
  have hp : Quad1D.posIdx (0 : Fin 1) = (1 : Fin 2) := by ext; simp
  rw [hp, gaussLegendre1D_one_mu_one]

private lemma sqrt_one_sub_snZeta_one_sq_mul_sqrt_two_div_two :
    Real.sqrt (1 - snZeta (N := 1) le_rfl 0 ^ 2) * (Real.sqrt 2 / 2) = 1 / Real.sqrt 3 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hzeta : 1 - snZeta (N := 1) le_rfl 0 ^ 2 = 2 / 3 := by
    rw [snZeta_one_zero, div_pow, one_pow, hsq3]
    norm_num
  rw [hzeta, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2) 3]
  have hs3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hs3]
  linarith [hsq2]

/-- Explicit weight evaluation `ω_m = 1 / 4` for the four-direction (`N = 1`) 2D $S_N$ rule. -/
theorem sn2D_one_omega (m : Fin 4) :
    (sn2D (N := 1) le_rfl).omega m = 1 / 4 := by
  rw [sn2D_omega]
  dsimp only
  set p := (snTriEquiv 1).symm _
  rw [sigma_fin_one_eq p, snQuadWeight_def, gaussLegendre1D_one_omega]
  norm_num

/-- Explicit horizontal direction cosines
`c = ![1 / √3, -1 / √3, -1 / √3, 1 / √3]` for the four-direction (`N = 1`) 2D $S_N$ rule. -/
theorem sn2D_one_c :
    (sn2D (N := 1) le_rfl).c =
      ![1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3), 1 / Real.sqrt 3] := by
  funext (m : Fin 4)
  rw [sn2D_c]
  dsimp only
  have hq : ((quad4Equiv 1).symm (m.cast (four_mul_half_mul_succ 1))).1 = m :=
    quad4Equiv_one_symm_fst m
  set p := (snTriEquiv 1).symm _
  have hp : p = ⟨0, 0⟩ := sigma_fin_one_eq p
  have hθ0 : snTheta (N := 1) 0 0 = π / 4 := by
    rw [snTheta_def]; norm_num; ring
  rw [hq, hp, hθ0]
  have hval := sqrt_one_sub_snZeta_one_sq_mul_sqrt_two_div_two
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Real.cos_pi_div_four,
      Matrix.cons_val_zero]
    exact hval
  · simp only [Fin.val_one, Nat.cast_one, one_mul, Real.cos_add_pi_div_two, Real.sin_pi_div_four,
      mul_neg, Matrix.cons_val_one, Matrix.cons_val_zero]
    rw [hval]
  · have h2 : π / 4 + ((2 : Fin 4).val : ℝ) * (π / 2) = π / 4 + π := by norm_num; ring
    rw [h2, Real.cos_add_pi, Real.cos_pi_div_four, mul_neg, hval]
    rfl
  · have h3 : π / 4 + ((3 : Fin 4).val : ℝ) * (π / 2) = (π / 4 + π) + π / 2 := by norm_num; ring
    rw [h3, Real.cos_add_pi_div_two, Real.sin_add_pi, neg_neg, Real.sin_pi_div_four, hval]
    rfl

/-- Explicit vertical direction cosines
`s = ![1 / √3, 1 / √3, -1 / √3, -1 / √3]` for the four-direction (`N = 1`) 2D $S_N$ rule. -/
theorem sn2D_one_s :
    (sn2D (N := 1) le_rfl).s =
      ![1 / Real.sqrt 3, 1 / Real.sqrt 3, -(1 / Real.sqrt 3), -(1 / Real.sqrt 3)] := by
  funext (m : Fin 4)
  rw [sn2D_s]
  dsimp only
  have hq : ((quad4Equiv 1).symm (m.cast (four_mul_half_mul_succ 1))).1 = m :=
    quad4Equiv_one_symm_fst m
  set p := (snTriEquiv 1).symm _
  have hp : p = ⟨0, 0⟩ := sigma_fin_one_eq p
  have hθ0 : snTheta (N := 1) 0 0 = π / 4 := by
    rw [snTheta_def]; norm_num; ring
  rw [hq, hp, hθ0]
  have hval := sqrt_one_sub_snZeta_one_sq_mul_sqrt_two_div_two
  rcases fin4_cases m with rfl | rfl | rfl | rfl
  · simp only [Fin.val_zero, Nat.cast_zero, zero_mul, add_zero, Real.sin_pi_div_four,
      Matrix.cons_val_zero]
    exact hval
  · simp only [Fin.val_one, Nat.cast_one, one_mul, Real.sin_add_pi_div_two, Real.cos_pi_div_four,
      Matrix.cons_val_one, Matrix.cons_val_zero]
    exact hval
  · have h2 : π / 4 + ((2 : Fin 4).val : ℝ) * (π / 2) = π / 4 + π := by norm_num; ring
    rw [h2, Real.sin_add_pi, Real.sin_pi_div_four, mul_neg, hval]
    rfl
  · have h3 : π / 4 + ((3 : Fin 4).val : ℝ) * (π / 2) = (π / 4 + π) + π / 2 := by norm_num; ring
    rw [h3, Real.sin_add_pi_div_two, Real.cos_add_pi, Real.cos_pi_div_four, mul_neg, hval]
    rfl

/-- At `N = 1`, there are `4` ordinate directions with `ζ₁ = 1 / √3` and `θ_q = π / 4 + q π / 2`,
and the unnormalized weight formula `1 / (1 · (1 - ζ₁²)[P₂'(ζ₁)]²)` evaluates to `1 / 2` on each
direction, summing to `2 ≠ 1`. -/
theorem errata_unnormalized_sn2D_sum_weights_ne_one :
    let P2 : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 3 * Polynomial.X ^ 2 - 1)
    let ζ₁ : ℝ := 1 / Real.sqrt 3
    let ω_unnorm : Fin 4 → ℝ := fun _ ↦ 1 / (1 * (1 - ζ₁ ^ 2) * P2.derivative.eval ζ₁ ^ 2)
    P2.eval ζ₁ = 0 ∧ (∀ q : Fin 4, ω_unnorm q = 1 / 2) ∧ (∑ q : Fin 4, ω_unnorm q) ≠ 1 := by
  intro P2 ζ₁ ω_unnorm
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3 : (3 * (Real.sqrt 3)⁻¹) ^ 2 = 3 := by rw [mul_pow, inv_pow, hsq]; norm_num
  have hderiv : P2.derivative = Polynomial.C 3 * Polynomial.X := by
    simp only [P2, Polynomial.derivative_sub, Polynomial.derivative_mul, Polynomial.derivative_C,
      Polynomial.derivative_X_pow, Polynomial.derivative_one, zero_mul, zero_add, sub_zero]
    ext k; rcases k with _ | _ | k <;> simp; norm_num
  have hroot : P2.eval ζ₁ = 0 := by
    simp only [P2, ζ₁, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one]
    norm_num [hsq]
  have hw : ∀ q : Fin 4, ω_unnorm q = 1 / 2 := fun _ ↦ by
    simp only [ω_unnorm, ζ₁, hderiv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      one_mul]
    norm_num [hsq, h3]
  refine ⟨hroot, hw, ?_⟩
  simp_rw [hw, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  norm_num

/-- At `N = 1`, the unnormalized four-direction $S_N$ weights yield isotropic second moment
`∑ ω_k (c_k² + s_k²) = 4 / 3 ≠ 2 / 3`. -/
theorem errata_unnormalized_sn2D_second_moment_ne :
    let P2 : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * (Polynomial.C 3 * Polynomial.X ^ 2 - 1)
    let ζ₁ : ℝ := 1 / Real.sqrt 3
    let θ : Fin 4 → ℝ := fun q ↦ π / 4 + (q.val : ℝ) * (π / 2)
    let c : Fin 4 → ℝ := fun q ↦ Real.sqrt (1 - ζ₁ ^ 2) * Real.cos (θ q)
    let s : Fin 4 → ℝ := fun q ↦ Real.sqrt (1 - ζ₁ ^ 2) * Real.sin (θ q)
    let ω_unnorm : Fin 4 → ℝ := fun _ ↦ 1 / (1 * (1 - ζ₁ ^ 2) * P2.derivative.eval ζ₁ ^ 2)
    (∑ q : Fin 4, ω_unnorm q * (c q ^ 2 + s q ^ 2)) ≠ 2 / 3 := by
  intro P2 ζ₁ θ c s ω_unnorm
  obtain ⟨_, hw, _⟩ := errata_unnormalized_sn2D_sum_weights_ne_one
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnonneg : 0 ≤ 1 - ζ₁ ^ 2 := by
    have h13 : ζ₁ ^ 2 = 1 / 3 := by simp [ζ₁, hsq]
    linarith
  have hterm : ∀ q : Fin 4, ω_unnorm q * (c q ^ 2 + s q ^ 2) = 1 / 3 := fun q ↦ by
    have hq : ω_unnorm q = 1 / 2 := hw q
    rw [hq]
    have hcs : c q ^ 2 + s q ^ 2 = 1 - ζ₁ ^ 2 := by
      dsimp only [c, s]
      calc (Real.sqrt (1 - ζ₁ ^ 2) * Real.cos (θ q)) ^ 2 +
            (Real.sqrt (1 - ζ₁ ^ 2) * Real.sin (θ q)) ^ 2
          = Real.sqrt (1 - ζ₁ ^ 2) ^ 2 * (Real.cos (θ q) ^ 2 + Real.sin (θ q) ^ 2) := by ring
        _ = 1 - ζ₁ ^ 2 := by rw [Real.sq_sqrt hnonneg, Real.cos_sq_add_sin_sq, mul_one]
    have h13 : ζ₁ ^ 2 = 1 / 3 := by simp [ζ₁, hsq]
    rw [hcs, h13]; norm_num
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  norm_num

end Papers.arxiv_2401_03147
