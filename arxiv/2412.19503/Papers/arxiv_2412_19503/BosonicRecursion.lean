module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taichiro Takagi, "A polynomial bosonic form
   of statistical configuration sums and the odd/even minimal excludant in integer partitions",
   arXiv:2412.19503 (v2), https://arxiv.org/abs/2412.19503, DOI:
   https://doi.org/10.1007/s00026-025-00792-9. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Basic.Real.Basic

/-!
# Linear Recursion for Bosonic Configuration Polynomials

This module formalizes the linear recursion relation, boundary conditions, existence, uniqueness,
nonnegativity of coefficients, and Gaussian polynomial identifications for the bosonic polynomials
$X_{L,s}(q)$ and $X^+_{L,s}(q)$ arising from statistical configuration sums.

## Main declarations

- `Papers.arxiv_2412_19503.qBinom_eq_qBinom_sub`,
  `Papers.arxiv_2412_19503.qBinom_pascal_right`,
  `Papers.arxiv_2412_19503.qBinom_pascal_left`,
  `Papers.arxiv_2412_19503.qBinom_bosonic_rec`: symmetry, $q$-Pascal recurrences, and the
  multi-step linear recursion for Gaussian $q$-binomial coefficients over any semiring.
- `Papers.arxiv_2412_19503.bosonicRecRhs`, `Papers.arxiv_2412_19503.HasFullBoundary`,
  `Papers.arxiv_2412_19503.HasHalfBoundary`: the linear recursion operator and the two boundary
  predicates for polynomial families.
- `Papers.arxiv_2412_19503.bosonicXNat`, `Papers.arxiv_2412_19503.bosonicX`,
  `Papers.arxiv_2412_19503.hasFullBoundary_bosonicX`, `Papers.arxiv_2412_19503.bosonicX_rec`,
  `Papers.arxiv_2412_19503.bosonicX_coeff_nonneg`,
  `Papers.arxiv_2412_19503.eq_bosonicX_of_rec`: explicit construction, nonnegativity, and
  uniqueness of the polynomial family $X_{L,s}(q)$ for $0 \le s \le L$.
- `Papers.arxiv_2412_19503.bosonicXPlusNat`, `Papers.arxiv_2412_19503.bosonicXPlus`,
  `Papers.arxiv_2412_19503.hasHalfBoundary_bosonicXPlus`,
  `Papers.arxiv_2412_19503.bosonicXPlus_rec`,
  `Papers.arxiv_2412_19503.bosonicXPlus_coeff_nonneg`,
  `Papers.arxiv_2412_19503.eq_bosonicXPlus_of_rec`: explicit construction, nonnegativity, and
  uniqueness of the polynomial family $X^+_{L,s}(q)$ for $0 \le s \le \lceil L / 2 \rceil$.
- `Papers.arxiv_2412_19503.qBinom_bosonicRecRhs`,
  `Papers.arxiv_2412_19503.bosonicX_eq_qBinom`,
  `Papers.arxiv_2412_19503.bosonicXPlus_eq_sub_qBinom`: identification of $X_{L,s}(q)$ with
  $\binom{L}{s}_q$ and $X^+_{L,s}(q)$ with $\binom{L}{s}_q - \binom{L}{s - 1}_q$, together with
  concrete polynomial witnesses at $(L, s) = (5, 2)$ and $(5, 3)$.

## Source correspondence

- `takagi2024_2_revised_eps.tex` (`arXiv:2412.19503v2`,
  Section 4.1):
  - Equation `\eqref{eq:may13_2}`: `Papers.arxiv_2412_19503.bosonicRecRhs`,
    `Papers.arxiv_2412_19503.qBinom_bosonic_rec`,
    `Papers.arxiv_2412_19503.qBinom_bosonicRecRhs`.
  - Boundary conditions `\eqref{eq:may13_2x}` and first Proposition of Section 4.1:
    `Papers.arxiv_2412_19503.HasFullBoundary`, `Papers.arxiv_2412_19503.bosonicXNat`,
    `Papers.arxiv_2412_19503.bosonicX`, `Papers.arxiv_2412_19503.hasFullBoundary_bosonicX`,
    `Papers.arxiv_2412_19503.bosonicX_rec`, `Papers.arxiv_2412_19503.bosonicX_coeff_nonneg`,
    `Papers.arxiv_2412_19503.bosonicX_coeff_nonneg_int`,
    `Papers.arxiv_2412_19503.bosonicX_coeff_nonneg_real`,
    `Papers.arxiv_2412_19503.eq_bosonicX_of_rec`.
  - Boundary conditions `\eqref{eq:may13_2xx}` and second Proposition of Section 4.1:
    `Papers.arxiv_2412_19503.HasHalfBoundary`, `Papers.arxiv_2412_19503.bosonicXPlusNat`,
    `Papers.arxiv_2412_19503.bosonicXPlus`,
    `Papers.arxiv_2412_19503.hasHalfBoundary_bosonicXPlus`,
    `Papers.arxiv_2412_19503.bosonicXPlus_rec`,
    `Papers.arxiv_2412_19503.bosonicXPlus_coeff_nonneg`,
    `Papers.arxiv_2412_19503.bosonicXPlus_coeff_nonneg_int`,
    `Papers.arxiv_2412_19503.bosonicXPlus_coeff_nonneg_real`,
    `Papers.arxiv_2412_19503.eq_bosonicXPlus_of_rec`.
  - Gaussian polynomial identities `\eqref{eq:2024july3_1}`, `\eqref{eq:2024july3_2}`,
    `\eqref{eq:2024july3_3}`: `Papers.arxiv_2412_19503.qBinom_eq_qBinom_sub`,
    `Papers.arxiv_2412_19503.qBinom_pascal_right`,
    `Papers.arxiv_2412_19503.qBinom_pascal_left`.
  - Proposition `\ref{prop:6}` (`\eqref{eq:may14_8}` and `\eqref{eq:may17_1}`):
    `Papers.arxiv_2412_19503.bosonicX_eq_qBinom`,
    `Papers.arxiv_2412_19503.bosonicX_eq_polyQBinom`,
    `Papers.arxiv_2412_19503.bosonicXPlus_eq_sub_qBinom`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_19503

open QAnalogue
open scoped Polynomial

section GaussianIdentities

variable {R : Type*} [Semiring R]

/-- Symmetry of Gaussian $q$-binomial coefficients: $\binom{L}{s}_q = \binom{L}{L - s}_q$ for
$s \le L$ in any semiring `R`. -/
theorem qBinom_eq_qBinom_sub (q : R) {L s : ℕ} (hs : s ≤ L) :
    qBinom q L s = qBinom q L (L - s) :=
  (qBinom_sub_self q hs).symm

/-- Right-weighted $q$-Pascal recurrence
$\binom{L}{s}_q = \binom{L - 1}{s}_q + q^{L - s} \binom{L - 1}{s - 1}_q$ for $1 \le L$ and
$1 \le s$ in any semiring `R`. -/
theorem qBinom_pascal_right (q : R) {L s : ℕ} (hL : 1 ≤ L) (hs : 1 ≤ s) :
    qBinom q L s = qBinom q (L - 1) s + q ^ (L - s) * qBinom q (L - 1) (s - 1) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  simpa [Nat.succ_sub_succ_eq_sub] using qBinom_succ_succ' q L' s'

/-- Left-weighted $q$-Pascal recurrence
$\binom{L}{s}_q = q^s \binom{L - 1}{s}_q + \binom{L - 1}{s - 1}_q$ for $1 \le L$ and
$1 \le s$ in any semiring `R`. -/
theorem qBinom_pascal_left (q : R) {L s : ℕ} (hL : 1 ≤ L) (hs : 1 ≤ s) :
    qBinom q L s = q ^ s * qBinom q (L - 1) s + qBinom q (L - 1) (s - 1) := by
  obtain ⟨L', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : L ≠ 0)
  obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
  exact qBinom_succ_succ q L' s'

private lemma qpow_mul_qBinom_eq_sum (q : R) :
    ∀ {m n : ℕ}, m < n →
      q ^ (n - m) * qBinom q n m =
        ∑ j ∈ Finset.range (m + 1), q ^ (n - j) * qBinom q (n - j - 1) (m - j)
  | 0, _, _ => by simp
  | m + 1, n, hmn => by
    have hL : 1 ≤ n := by omega
    have hs : 1 ≤ m + 1 := Nat.succ_pos m
    have hmn' : m < n - 1 := by omega
    have hexp : n - (m + 1) + (m + 1) = n := by omega
    have hsub : n - (m + 1) = n - 1 - m := by omega
    rw [qBinom_pascal_left q hL hs, mul_add, ← mul_assoc, ← pow_add, hexp, hsub,
      Nat.add_sub_cancel, qpow_mul_qBinom_eq_sum q hmn']
    symm
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : n - (j + 1) = n - 1 - j := by omega
    rw [h1]

/-- Multi-step linear recursion for Gaussian $q$-binomial coefficients: for $s < L$ in any
semiring `R`,
$\binom{L}{s}_q = \binom{L - 1}{s}_q + \sum_{k = 1}^s q^{L - k} \binom{L - k - 1}{s - k}_q$. -/
theorem qBinom_bosonic_rec (q : R) {L s : ℕ} (hs : s < L) :
    qBinom q L s =
      qBinom q (L - 1) s + ∑ k ∈ Finset.Icc 1 s, q ^ (L - k) * qBinom q (L - k - 1) (s - k) := by
  cases s with
  | zero => simp
  | succ s =>
    have hL : 1 ≤ L := by omega
    have hs1 : 1 ≤ s + 1 := Nat.succ_pos s
    have hsub : L - (s + 1) = (L - 1) - s := by omega
    rw [qBinom_pascal_right q hL hs1, hsub, Nat.add_sub_cancel,
      qpow_mul_qBinom_eq_sum q (by omega : s < L - 1)]
    congr 1
    rw [show Finset.Icc 1 (s + 1) = Finset.Ico 1 (s + 2) from rfl, Finset.sum_Ico_eq_sum_range,
      show s + 2 - 1 = s + 1 from rfl]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h1 : L - (1 + j) = L - 1 - j := by omega
    have h3 : s + 1 - (1 + j) = s - j := by omega
    rw [h1, h3]

end GaussianIdentities

section RecursionAndBoundaries

variable {R S : Type*} [Semiring R] [Semiring S]

/-- Right-hand side of the bosonic linear recursion for a bivariate polynomial family `G`:
`G (L - 1) s + ∑ k ∈ Finset.Icc 1 s, X ^ (L - k) * G (L - k - 1) (s - k)`. -/
noncomputable def bosonicRecRhs (G : ℕ → ℕ → R[X]) (L s : ℕ) : R[X] :=
  G (L - 1) s + ∑ k ∈ Finset.Icc 1 s, Polynomial.X ^ (L - k) * G (L - k - 1) (s - k)

/-- Explicit unfolding of `bosonicRecRhs`. -/
lemma bosonicRecRhs_def (G : ℕ → ℕ → R[X]) (L s : ℕ) :
    bosonicRecRhs G L s =
      G (L - 1) s + ∑ k ∈ Finset.Icc 1 s, Polynomial.X ^ (L - k) * G (L - k - 1) (s - k) := by rfl

@[simp, grind =] lemma bosonicRecRhs_zero_right (G : ℕ → ℕ → R[X]) (L : ℕ) :
    bosonicRecRhs G L 0 = G (L - 1) 0 := by
  simp [bosonicRecRhs_def]

/-- Congruence lemma for `bosonicRecRhs` on all indices appearing in the recursion step at
`(L, s)`. -/
lemma bosonicRecRhs_congr {G H : ℕ → ℕ → R[X]} {L s : ℕ}
    (hfirst : G (L - 1) s = H (L - 1) s)
    (hsum : ∀ k ∈ Finset.Icc 1 s, G (L - k - 1) (s - k) = H (L - k - 1) (s - k)) :
    bosonicRecRhs G L s = bosonicRecRhs H L s := by
  rw [bosonicRecRhs_def, bosonicRecRhs_def, hfirst]
  congr 1
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [hsum k hk]

/-- Any ring homomorphism between semirings commutes with `bosonicRecRhs`. -/
lemma map_bosonicRecRhs (f : R →+* S) (G : ℕ → ℕ → R[X]) (L s : ℕ) :
    (bosonicRecRhs G L s).map f = bosonicRecRhs (fun a b ↦ (G a b).map f) L s := by
  simp [bosonicRecRhs_def, Polynomial.map_sum]

/-- Full boundary conditions for the bosonic linear recursion: $G_{L,0} = 1$ and $G_{L,L} = 1$
for all $L \in \mathbb{N}$. -/
def HasFullBoundary (G : ℕ → ℕ → R[X]) : Prop :=
  ∀ L : ℕ, G L 0 = 1 ∧ G L L = 1

@[simp, grind =] lemma hasFullBoundary_iff (G : ℕ → ℕ → R[X]) :
    HasFullBoundary G ↔ ∀ L : ℕ, G L 0 = 1 ∧ G L L = 1 := Iff.rfl

/-- Half-domain boundary conditions for the restricted bosonic linear recursion: $G_{L,0} = 1$
for all $L \in \mathbb{N}$ and $G_{2s - 1, s} = 0$ for all $s \ge 1$. -/
def HasHalfBoundary (G : ℕ → ℕ → R[X]) : Prop :=
  (∀ L : ℕ, G L 0 = 1) ∧ (∀ s : ℕ, 1 ≤ s → G (2 * s - 1) s = 0)

@[simp, grind =] lemma hasHalfBoundary_iff (G : ℕ → ℕ → R[X]) :
    HasHalfBoundary G ↔ (∀ L : ℕ, G L 0 = 1) ∧ (∀ s : ℕ, 1 ≤ s → G (2 * s - 1) s = 0) :=
  Iff.rfl

end RecursionAndBoundaries

section BosonicX

/-- Explicit nonnegative-coefficient polynomial family $X_{L,s} \in \mathbb{N}[X]$ determined by
the linear recursion with full boundary conditions (`1` at `s = 0` or `s = L`, `0` when
`L < s`). -/
noncomputable def bosonicXNat (L s : ℕ) : ℕ[X] :=
  if s = 0 then 1
  else if L < s then 0
  else if L = s then 1
  else
    bosonicXNat (L - 1) s +
      ∑ k ∈ (Finset.Icc 1 s).attach,
        Polynomial.X ^ (L - k.1) * bosonicXNat (L - k.1 - 1) (s - k.1)
termination_by L
decreasing_by
  · omega
  · have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
    omega

@[simp, grind =] lemma bosonicXNat_zero_right (L : ℕ) : bosonicXNat L 0 = 1 := by
  rw [bosonicXNat]
  simp

@[simp, grind =] lemma bosonicXNat_self (L : ℕ) : bosonicXNat L L = 1 := by
  rw [bosonicXNat]
  rcases eq_or_ne L 0 with rfl | hL
  · simp
  · simp [hL]

/-- Vanishing of `bosonicXNat` above the diagonal (`L < s`). -/
lemma bosonicXNat_eq_zero_of_lt {L s : ℕ} (h : L < s) : bosonicXNat L s = 0 := by
  rw [bosonicXNat]
  have hs : s ≠ 0 := by omega
  simp [hs, h]

/-- Linear recursion for `bosonicXNat` when $s < L$. -/
lemma bosonicXNat_rec {L s : ℕ} (h : s < L) :
    bosonicXNat L s = bosonicRecRhs bosonicXNat L s := by
  by_cases hs : s = 0
  · subst hs
    simp
  · rw [bosonicXNat]
    have hnotlt : ¬ L < s := by omega
    have hne : L ≠ s := by omega
    simp only [hs, ↓reduceIte, hnotlt, hne, bosonicRecRhs_def]
    congr 1
    exact Finset.sum_attach (Finset.Icc 1 s)
      (fun k ↦ Polynomial.X ^ (L - k) * bosonicXNat (L - k - 1) (s - k))

/-- The canonical polynomial solution $X_{L,s}(q) \in R[X]$ to the linear recursion with full
boundary conditions over an arbitrary semiring `R`. -/
noncomputable def bosonicX {R : Type*} [Semiring R] (L s : ℕ) : R[X] :=
  (bosonicXNat L s).map (Nat.castRingHom R)

/-- Explicit unfolding of `bosonicX` as the `Nat.castRingHom` image of `bosonicXNat`. -/
lemma bosonicX_def {R : Type*} [Semiring R] (L s : ℕ) :
    bosonicX (R := R) L s = (bosonicXNat L s).map (Nat.castRingHom R) := by rfl

@[simp, grind =] lemma bosonicX_natCast (L s : ℕ) :
    (bosonicX L s : ℕ[X]) = bosonicXNat L s := by
  simp [bosonicX_def]

@[simp, grind =] lemma map_bosonicX {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (L s : ℕ) : (bosonicX L s).map f = bosonicX L s := by
  rw [bosonicX_def, bosonicX_def, Polynomial.map_map]
  congr 1
  ext n
  simp

@[simp, grind =] lemma bosonicX_zero_right {R : Type*} [Semiring R] (L : ℕ) :
    bosonicX (R := R) L 0 = 1 := by
  simp [bosonicX_def]

@[simp, grind =] lemma bosonicX_self {R : Type*} [Semiring R] (L : ℕ) :
    bosonicX (R := R) L L = 1 := by
  simp [bosonicX_def]

/-- Vanishing of `bosonicX` above the diagonal (`L < s`) over any semiring `R`. -/
lemma bosonicX_eq_zero_of_lt {R : Type*} [Semiring R] {L s : ℕ} (h : L < s) :
    bosonicX (R := R) L s = 0 := by
  simp [bosonicX_def, bosonicXNat_eq_zero_of_lt h]

/-- `bosonicX` satisfies the full boundary conditions $X_{L,0} = X_{L,L} = 1$ over any
semiring `R`. -/
theorem hasFullBoundary_bosonicX (R : Type*) [Semiring R] :
    HasFullBoundary (bosonicX (R := R)) := by
  intro L
  exact ⟨bosonicX_zero_right L, bosonicX_self L⟩

/-- `bosonicX` satisfies the bosonic linear recursion for all $s < L$ over any semiring `R`. -/
theorem bosonicX_rec {R : Type*} [Semiring R] {L s : ℕ} (h : s < L) :
    bosonicX (R := R) L s = bosonicRecRhs (bosonicX (R := R)) L s := by
  rw [bosonicX_def, bosonicXNat_rec h, map_bosonicRecRhs]
  rfl

/-- Every coefficient of `bosonicX` is the natural-number cast of the corresponding coefficient of
`bosonicXNat`. -/
lemma coeff_bosonicX {R : Type*} [Semiring R] (L s j : ℕ) :
    (bosonicX (R := R) L s).coeff j = ((bosonicXNat L s).coeff j : R) := by
  simp [bosonicX_def]

/-- Nonnegativity of all coefficients of `bosonicX` in any ordered semiring `R`. -/
theorem bosonicX_coeff_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (L s j : ℕ) : (0 : R) ≤ (bosonicX L s).coeff j := by
  rw [coeff_bosonicX]
  exact Nat.cast_nonneg _

/-- Nonnegativity of all coefficients of `bosonicX` over `ℤ`. -/
theorem bosonicX_coeff_nonneg_int (L s j : ℕ) :
    (0 : ℤ) ≤ (bosonicX L s : ℤ[X]).coeff j :=
  bosonicX_coeff_nonneg L s j

/-- Nonnegativity of all coefficients of `bosonicX` over `ℝ`. -/
theorem bosonicX_coeff_nonneg_real (L s j : ℕ) :
    (0 : ℝ) ≤ (bosonicX L s : ℝ[X]).coeff j :=
  bosonicX_coeff_nonneg L s j

/-- Uniqueness for the full-boundary linear recursion: any polynomial family `G` satisfying
`HasFullBoundary G` and `G L s = bosonicRecRhs G L s` for all `s < L` agrees with `bosonicX` for
all `s ≤ L`. -/
theorem eq_bosonicX_of_rec {R : Type*} [Semiring R] {G : ℕ → ℕ → R[X]}
    (hb : HasFullBoundary G) (hrec : ∀ L s, s < L → G L s = bosonicRecRhs G L s) :
    ∀ {L s : ℕ}, s ≤ L → G L s = bosonicX L s := by
  suffices hdiff : ∀ d L s : ℕ, s ≤ L → L - s = d → G L s = bosonicX L s from
    fun {L s} hs ↦ hdiff (L - s) L s hs rfl
  intro d
  induction d with
  | zero =>
    intro L s hs hsub
    have heq : L = s := by omega
    subst heq
    rw [(hb L).2, bosonicX_self]
  | succ d ih =>
    intro L s hs hsub
    have hslt : s < L := by omega
    rw [hrec L s hslt, bosonicX_rec hslt]
    refine bosonicRecRhs_congr ?_ ?_
    · exact ih (L - 1) s (by omega) (by omega)
    · intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
      have hk2 : k ≤ s := (Finset.mem_Icc.mp hk).2
      exact ih (L - k - 1) (s - k) (by omega) (by omega)

end BosonicX

section BosonicXPlus

/-- Explicit nonnegative-coefficient polynomial family $X^+_{L,s} \in \mathbb{N}[X]$ determined by
the linear recursion with half-domain boundary conditions (`1` at `s = 0`, `0` when `L < 2 * s` and
in particular at `L = 2 * s - 1` for `s ≥ 1`). -/
noncomputable def bosonicXPlusNat (L s : ℕ) : ℕ[X] :=
  if s = 0 then 1
  else if L < 2 * s then 0
  else
    bosonicXPlusNat (L - 1) s +
      ∑ k ∈ (Finset.Icc 1 s).attach,
        Polynomial.X ^ (L - k.1) * bosonicXPlusNat (L - k.1 - 1) (s - k.1)
termination_by L
decreasing_by
  · omega
  · have hk : 1 ≤ k.1 := (Finset.mem_Icc.mp k.2).1
    omega

@[simp, grind =] lemma bosonicXPlusNat_zero_right (L : ℕ) : bosonicXPlusNat L 0 = 1 := by
  rw [bosonicXPlusNat]
  simp

/-- Vanishing of `bosonicXPlusNat` when `1 ≤ s` and `L < 2 * s`. -/
lemma bosonicXPlusNat_of_lt {L s : ℕ} (hs : 1 ≤ s) (hL : L < 2 * s) :
    bosonicXPlusNat L s = 0 := by
  rw [bosonicXPlusNat]
  have hs0 : s ≠ 0 := by omega
  simp [hs0, hL]

@[simp, grind =] lemma bosonicXPlusNat_boundary {s : ℕ} (hs : 1 ≤ s) :
    bosonicXPlusNat (2 * s - 1) s = 0 :=
  bosonicXPlusNat_of_lt hs (by omega)

/-- Linear recursion for `bosonicXPlusNat` when $1 \le s$ and $2 s \le L$. -/
lemma bosonicXPlusNat_rec {L s : ℕ} (hs : 1 ≤ s) (hL : 2 * s ≤ L) :
    bosonicXPlusNat L s = bosonicRecRhs bosonicXPlusNat L s := by
  rw [bosonicXPlusNat]
  have hs0 : s ≠ 0 := by omega
  have hnotlt : ¬ L < 2 * s := by omega
  simp only [hs0, ↓reduceIte, hnotlt, bosonicRecRhs_def]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 s)
    (fun k ↦ Polynomial.X ^ (L - k) * bosonicXPlusNat (L - k - 1) (s - k))

/-- The canonical polynomial solution $X^+_{L,s}(q) \in R[X]$ to the linear recursion with
half-domain boundary conditions over an arbitrary semiring `R`. -/
noncomputable def bosonicXPlus {R : Type*} [Semiring R] (L s : ℕ) : R[X] :=
  (bosonicXPlusNat L s).map (Nat.castRingHom R)

/-- Explicit unfolding of `bosonicXPlus` as the `Nat.castRingHom` image of `bosonicXPlusNat`. -/
lemma bosonicXPlus_def {R : Type*} [Semiring R] (L s : ℕ) :
    bosonicXPlus (R := R) L s = (bosonicXPlusNat L s).map (Nat.castRingHom R) := by rfl

@[simp, grind =] lemma bosonicXPlus_natCast (L s : ℕ) :
    (bosonicXPlus L s : ℕ[X]) = bosonicXPlusNat L s := by
  simp [bosonicXPlus_def]

@[simp, grind =] lemma map_bosonicXPlus {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (L s : ℕ) : (bosonicXPlus L s).map f = bosonicXPlus L s := by
  rw [bosonicXPlus_def, bosonicXPlus_def, Polynomial.map_map]
  congr 1
  ext n
  simp

@[simp, grind =] lemma bosonicXPlus_zero_right {R : Type*} [Semiring R] (L : ℕ) :
    bosonicXPlus (R := R) L 0 = 1 := by
  simp [bosonicXPlus_def]

/-- Vanishing of `bosonicXPlus` when `1 ≤ s` and `L < 2 * s` over any semiring `R`. -/
lemma bosonicXPlus_of_lt {R : Type*} [Semiring R] {L s : ℕ} (hs : 1 ≤ s) (hL : L < 2 * s) :
    bosonicXPlus (R := R) L s = 0 := by
  simp [bosonicXPlus_def, bosonicXPlusNat_of_lt hs hL]

@[simp, grind =] lemma bosonicXPlus_boundary {R : Type*} [Semiring R] {s : ℕ} (hs : 1 ≤ s) :
    bosonicXPlus (R := R) (2 * s - 1) s = 0 :=
  bosonicXPlus_of_lt hs (by omega)

/-- `bosonicXPlus` satisfies the half-domain boundary conditions over any semiring `R`. -/
theorem hasHalfBoundary_bosonicXPlus (R : Type*) [Semiring R] :
    HasHalfBoundary (bosonicXPlus (R := R)) := by
  exact ⟨bosonicXPlus_zero_right, fun _ hs ↦ bosonicXPlus_boundary hs⟩

/-- `bosonicXPlus` satisfies the bosonic linear recursion for all $1 \le s$ and $2 s \le L$ over
any semiring `R`. -/
theorem bosonicXPlus_rec {R : Type*} [Semiring R] {L s : ℕ} (hs : 1 ≤ s) (hL : 2 * s ≤ L) :
    bosonicXPlus (R := R) L s = bosonicRecRhs (bosonicXPlus (R := R)) L s := by
  rw [bosonicXPlus_def, bosonicXPlusNat_rec hs hL, map_bosonicRecRhs]
  rfl

/-- Every coefficient of `bosonicXPlus` is the natural-number cast of the corresponding
coefficient of `bosonicXPlusNat`. -/
lemma coeff_bosonicXPlus {R : Type*} [Semiring R] (L s j : ℕ) :
    (bosonicXPlus (R := R) L s).coeff j = ((bosonicXPlusNat L s).coeff j : R) := by
  simp [bosonicXPlus_def]

/-- Nonnegativity of all coefficients of `bosonicXPlus` in any ordered semiring `R`. -/
theorem bosonicXPlus_coeff_nonneg {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    (L s j : ℕ) : (0 : R) ≤ (bosonicXPlus L s).coeff j := by
  rw [coeff_bosonicXPlus]
  exact Nat.cast_nonneg _

/-- Nonnegativity of all coefficients of `bosonicXPlus` over `ℤ`. -/
theorem bosonicXPlus_coeff_nonneg_int (L s j : ℕ) :
    (0 : ℤ) ≤ (bosonicXPlus L s : ℤ[X]).coeff j :=
  bosonicXPlus_coeff_nonneg L s j

/-- Nonnegativity of all coefficients of `bosonicXPlus` over `ℝ`. -/
theorem bosonicXPlus_coeff_nonneg_real (L s j : ℕ) :
    (0 : ℝ) ≤ (bosonicXPlus L s : ℝ[X]).coeff j :=
  bosonicXPlus_coeff_nonneg L s j

/-- Uniqueness for the half-domain linear recursion: any polynomial family `G` satisfying
`HasHalfBoundary G` and `G L s = bosonicRecRhs G L s` for all $1 \le s$ and $2 s \le L$ agrees with
`bosonicXPlus` for all $s \le (L + 1) / 2$. -/
theorem eq_bosonicXPlus_of_rec {R : Type*} [Semiring R] {G : ℕ → ℕ → R[X]}
    (hb : HasHalfBoundary G)
    (hrec : ∀ L s, 1 ≤ s → 2 * s ≤ L → G L s = bosonicRecRhs G L s) :
    ∀ {L s : ℕ}, s ≤ (L + 1) / 2 → G L s = bosonicXPlus L s := by
  intro L
  induction L using Nat.strong_induction_on with
  | ind L ih =>
    intro s hs_le
    rcases Nat.eq_zero_or_pos s with rfl | hs_pos
    · rw [hb.1 L, bosonicXPlus_zero_right]
    · have hbound : 2 * s - 1 ≤ L := by omega
      rcases eq_or_lt_of_le hbound with hL_eq | hL_gt
      · rw [← hL_eq, hb.2 s hs_pos, bosonicXPlus_boundary hs_pos]
      · have h2s : 2 * s ≤ L := by omega
        rw [hrec L s hs_pos h2s, bosonicXPlus_rec hs_pos h2s]
        refine bosonicRecRhs_congr ?_ ?_
        · exact ih (L - 1) (by omega) (s := s) (by omega)
        · intro k hk
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hk2 : k ≤ s := (Finset.mem_Icc.mp hk).2
          exact ih (L - k - 1) (by omega) (s := s - k) (by omega)

end BosonicXPlus

section GaussianIdentification

/-- The polynomial Gaussian $q$-binomials $L, s \mapsto \binom{L}{s}_X \in R[X]$ satisfy the
bosonic linear recursion for all $s < L$ over any semiring `R`. -/
theorem qBinom_bosonicRecRhs {R : Type*} [Semiring R] {L s : ℕ} (hs : s < L) :
    qBinom (Polynomial.X : R[X]) L s =
      bosonicRecRhs (fun a b ↦ qBinom (Polynomial.X : R[X]) a b) L s :=
  qBinom_bosonic_rec (Polynomial.X : R[X]) hs

/-- Explicit Gaussian $q$-binomial formula for `bosonicX`:
$X_{L,s}(X) = \binom{L}{s}_X$ for all $s \le L$ in any semiring `R`. -/
theorem bosonicX_eq_qBinom {R : Type*} [Semiring R] {L s : ℕ} (hs : s ≤ L) :
    bosonicX (R := R) L s = qBinom (Polynomial.X : R[X]) L s := by
  let G : ℕ → ℕ → R[X] := fun a b ↦ qBinom (Polynomial.X : R[X]) a b
  have hb : HasFullBoundary G := fun a ↦ ⟨qBinom_zero_right _ a, qBinom_self _ a⟩
  have hrec : ∀ a b, b < a → G a b = bosonicRecRhs G a b := fun _ _ hab ↦
    qBinom_bosonicRecRhs hab
  exact (eq_bosonicX_of_rec hb hrec hs).symm

/-- Identification of `bosonicX` with `QAnalogue.polyQBinom` for $s \le L$ over any semiring
`R`. -/
theorem bosonicX_eq_polyQBinom {R : Type*} [Semiring R] {L s : ℕ} (hs : s ≤ L) :
    bosonicX (R := R) L s = polyQBinom R L s := by
  rw [polyQBinom_def, bosonicX_eq_qBinom hs]

private lemma sum_Icc_one_split {M : Type*} [AddCommMonoid M] {b : ℕ} (hb : 1 ≤ b)
    (f : ℕ → M) :
    ∑ k ∈ Finset.Icc 1 b, f k = (∑ k ∈ Finset.Icc 1 (b - 1), f k) + f b := by
  cases b with
  | zero => omega
  | succ b' =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ b' + 1)]
    simp

/-- Explicit difference-of-Gaussian-$q$-binomials formula for `bosonicXPlus`:
$X^+_{L,s}(X) = \binom{L}{s}_X - \binom{L}{s - 1}_X$ (taking the subtracted term to be `0` when
$s = 0$) for all $s \le (L + 1) / 2$ over any ring `R`. -/
theorem bosonicXPlus_eq_sub_qBinom {R : Type*} [Ring R] {L s : ℕ} (hs : s ≤ (L + 1) / 2) :
    bosonicXPlus (R := R) L s =
      qBinom (Polynomial.X : R[X]) L s -
        (if s = 0 then 0 else qBinom (Polynomial.X : R[X]) L (s - 1)) := by
  let F : ℕ → ℕ → R[X] := fun a b ↦ qBinom (Polynomial.X : R[X]) a b
  let H : ℕ → ℕ → R[X] := fun a b ↦ F a b - if b = 0 then 0 else F a (b - 1)
  have hb : HasHalfBoundary H := by
    refine ⟨fun a ↦ ?_, fun b hb1 ↦ ?_⟩
    · simp [H, F]
    · have hb0 : b ≠ 0 := by omega
      have hsymm : F (2 * b - 1) (b - 1) = F (2 * b - 1) b := by
        simpa [F, show 2 * b - 1 - b = b - 1 by omega] using
          qBinom_sub_self (Polynomial.X : R[X]) (by omega : b ≤ 2 * b - 1)
      simp [H, hb0, hsymm]
  have hrec : ∀ a b, 1 ≤ b → 2 * b ≤ a → H a b = bosonicRecRhs H a b := by
    intro a b hb1 h2b
    have hb0 : b ≠ 0 := by omega
    have hrec1 : F a b = bosonicRecRhs F a b := qBinom_bosonicRecRhs (by omega : b < a)
    have hrec2 : F a (b - 1) = bosonicRecRhs F a (b - 1) :=
      qBinom_bosonicRecRhs (by omega : b - 1 < a)
    have hsum_split :
        (∑ k ∈ Finset.Icc 1 b, Polynomial.X ^ (a - k) * H (a - k - 1) (b - k)) =
          (∑ k ∈ Finset.Icc 1 (b - 1),
              Polynomial.X ^ (a - k) * (F (a - k - 1) (b - k) - F (a - k - 1) (b - 1 - k))) +
            Polynomial.X ^ (a - b) * F (a - b - 1) 0 := by
      rw [sum_Icc_one_split hb1]
      congr 1
      · refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkb : k ≤ b - 1 := (Finset.mem_Icc.mp hk).2
        have hne : b - k ≠ 0 := by omega
        have hsubk : b - k - 1 = b - 1 - k := by omega
        simp [H, hne, hsubk]
      · simp [H]
    simp only [H, hb0, ↓reduceIte, bosonicRecRhs_def]
    rw [hsum_split, hrec1, hrec2, bosonicRecRhs_def, bosonicRecRhs_def,
      sum_Icc_one_split hb1 (fun k ↦ Polynomial.X ^ (a - k) * F (a - k - 1) (b - k))]
    simp only [mul_sub, Finset.sum_sub_distrib, Nat.sub_self]
    abel
  exact (eq_bosonicXPlus_of_rec hb hrec hs).symm

end GaussianIdentification

section Witnesses

private lemma bosonicXNat_five_two :
    bosonicXNat 5 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [← bosonicX_natCast, bosonicX_eq_qBinom (R := ℕ) (by omega : 2 ≤ 5)]
  have h21 : qBinom (Polynomial.X : ℕ[X]) 2 1 = 1 + Polynomial.X := by
    rw [qBinom_one_right, qInt_succ, qInt_one_right, pow_one]
  have h31 : qBinom (Polynomial.X : ℕ[X]) 3 1 =
      1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [qBinom_one_right, qInt_succ, qInt_succ, qInt_one_right, pow_one]
  have h32 : qBinom (Polynomial.X : ℕ[X]) 3 2 =
      1 + Polynomial.X + Polynomial.X ^ 2 := by
    rw [qBinom_succ_succ, qBinom_self, h21, mul_one]
    ring
  have h41 : qBinom (Polynomial.X : ℕ[X]) 4 1 =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 := by
    rw [qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_one_right, pow_one]
  have h42 : qBinom (Polynomial.X : ℕ[X]) 4 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [qBinom_succ_succ, h32, h31]
    ring
  have h52 : qBinom (Polynomial.X : ℕ[X]) 5 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
    rw [qBinom_succ_succ, h42, h41]
    ring
  exact h52

/-- Concrete witness for $X_{5,2}(X) = \binom{5}{2}_X$ over any semiring `R`. -/
theorem bosonicX_five_two {R : Type*} [Semiring R] :
    bosonicX (R := R) 5 2 =
      1 + Polynomial.X + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3 + 2 * Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [bosonicX_def, bosonicXNat_five_two]
  simp

private lemma bosonicXPlusNat_five_two :
    bosonicXPlusNat 5 2 =
      Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  apply Polynomial.map_injective (Nat.castRingHom ℤ) Nat.cast_injective
  rw [← bosonicXPlus_def (R := ℤ), bosonicXPlus_eq_sub_qBinom (R := ℤ) (by omega : 2 ≤ (5 + 1) / 2)]
  simp only [OfNat.ofNat_ne_zero, ↓reduceIte, Nat.add_one_sub_one, Polynomial.map_add,
    Polynomial.map_pow, Polynomial.map_X]
  have h51 : qBinom (Polynomial.X : ℤ[X]) 5 1 =
      1 + Polynomial.X + Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 := by
    rw [qBinom_one_right, qInt_succ, qInt_succ, qInt_succ, qInt_succ, qInt_one_right, pow_one]
  have h52 : qBinom (Polynomial.X : ℤ[X]) 5 2 = bosonicX (R := ℤ) 5 2 :=
    (bosonicX_eq_qBinom (by omega : 2 ≤ 5)).symm
  rw [h52, bosonicX_five_two, h51]
  ring

/-- Concrete witness for $X^+_{5,2}(X) = X^2 + X^3 + X^4 + X^5 + X^6$ over any semiring `R`. -/
theorem bosonicXPlus_five_two {R : Type*} [Semiring R] :
    bosonicXPlus (R := R) 5 2 =
      Polynomial.X ^ 2 + Polynomial.X ^ 3 + Polynomial.X ^ 4 +
        Polynomial.X ^ 5 + Polynomial.X ^ 6 := by
  rw [bosonicXPlus_def, bosonicXPlusNat_five_two]
  simp

/-- Concrete boundary witness $X^+_{5,3}(X) = 0$ over any semiring `R`. -/
theorem bosonicXPlus_five_three {R : Type*} [Semiring R] :
    bosonicXPlus (R := R) 5 3 = 0 :=
  bosonicXPlus_boundary (s := 3) (by omega)

end Witnesses

end Papers.arxiv_2412_19503
