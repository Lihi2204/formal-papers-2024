module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrián Fidalgo-Díaz, Umberto
   Martínez-Peñas, "Distributed matrix multiplication with straggler tolerance over very small
   field", arXiv:2411.19065 (v1), https://arxiv.org/abs/2411.19065. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_19065/README.md.
-/

public import Papers.arxiv_2411_19065.PolynomialCodes

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Log

/-!
# Multivariate Polynomial Codes: Explicit Constructions and Cardinality Formulas

This module formalizes Sections 3.2 and 3.3 (and the classical 1D Remark of Section 3) of Adrián
Fidalgo-Díaz and Umberto Martínez-Peñas, *Distributed matrix multiplication with straggler tolerance
over very small fields* (`arXiv:2411.19065v1`), covering:

* Classical 1D polynomial codes ($\ell = 1$, Section 3 unnumbered Remark, lines 192–194) and their
  optimality for $m n \le q$.
* Construction 1 (`boxPolyDA`, `boxPolyDB`, `boxPoly_isPolyCodeSolution`, `boxPoly_setFootprint`,
  `boxPoly_recoveryThreshold`).
* Proposition 2 (`coordSpan`, `isPolyCodeSolution_of_expand_DB`).
* Construction 2, Proposition 3, and Corollaries 1–2 (`betterBoxDB`, `betterBox_isPolyCodeSolution`,
  `betterBox_setFootprint_ge`, `boxPolyDB_subset_betterBoxDB`, `card_betterBoxDB_one`,
  `card_betterBoxDB_succ`, `card_hyperbolicSet_one`, `card_hyperbolicSet_succ`,
  `card_betterBoxDB_two`, `card_hyperbolicSet_two`), together with counterexamples for
  unconstrained $\mathbb{Z}$-factors (`not_isPolyCodeSolution_betterBoxDBUnconstrainedZ`) and the
  $F = 0$ boundary failure in Proposition 3 (`betterBoxDBUnconstrainedZ_card_zero_ne`).
* Construction 3 (`varSepDA`, `varSepDB`, `varSep_isPolyCodeSolution`, `varSep_setFootprint_eq_mul`,
  `varSep_setFootprint_ge`), Remark 7 (`mul_le_pow_of_isPolyCodeSolution`,
  `boxPolyDA_two_eq_singleton`), Proposition 4 (`card_hyperbolicSet_two_field`,
  `polyBoundXi_two_eq_pow_of_bounds`), the Reed–Muller bridge over any finite field of cardinality
  $2$ (`reedMullerCode_eq_hyperbolicSet_span`), and Corollary 3 (`card_varSepDA_two_pow`,
  `card_varSepDB_two_pow`).

## Source correspondence

* Section 3 Remark (`main.tex` lines 192–194), Section 3.2 (`\label{subsection:few_variables}`,
  lines 234–364), and Section 3.3
  (`\label{subsection:many_variables}`, lines 367–428).

## Formalization Notes

* Section 3, unnumbered Remark (`main.tex` lines 192–194): states $m n < q$ for 1D polynomial
  codes; $m n \le q$ suffices for Problem 1 (`classicalPoly_isOptimalPolyCodeSolution`), while
  $m n < q$ is required specifically for straggler tolerance ($k + 1 < q$).
* Construction 2 & Proposition 3 (`main.tex` lines 273–324): defining $D_B$ in Construction 2 over
  $\mathbb{Z}$ without the orthant guard $m_i b_i < q_i$ admits vectors with an even number of
  negative factors $q_i - m_i b_i < 0$ whose product exceeds $F$ while wrapping modulo $x_i^q - x_i$
  and violating Problem 1 (`not_isPolyCodeSolution_betterBoxDBUnconstrainedZ`). Moreover,
  Proposition 3 states $F \in \mathbb{N}$ instead of $F \ge 1$: at $F = 0$, both the literal
  unconstrained set (`betterBoxDBUnconstrainedZ_card_zero_ne`) and the orthant-guarded set
  (`betterBoxDB_card_zero_ne`) give $|D_B(0, 1)| = 5 \neq 6$ for $q = 5, m = (1)$.
* Construction 3 (`main.tex` line 372): prints $0 \le F_A \le m'$ and $0 \le F_B \le n'$ instead of
  $0 \le F_A \le q^{m'}$ and $0 \le F_B \le q^{n'}$ (compare Tables 3–6, where $F > m'$).
-/

public section

noncomputable section

open Finset
open scoped BigOperators

namespace Papers.arxiv_2411_19065

/-! ### Part 1. Schur (star) product, Box Construction (Construction 1), and 1D Optimality -/

/-- The coordinatewise (star or Schur) product $k * s = (k_1 s_1, \ldots, k_\ell s_\ell)$ of two
exponent tuples $k, s \in \mathbb{N}^\ell$. -/
def starProd {ℓ : ℕ} (k s : Fin ℓ → ℕ) : Fin ℓ → ℕ := fun i ↦ k i * s i

/-- Definitional formula for `starProd`. -/
theorem starProd_def {ℓ : ℕ} (k s : Fin ℓ → ℕ) : starProd k s = fun i ↦ k i * s i := (rfl)

/-- Coordinate evaluation of `starProd`. -/
@[simp, grind =]
theorem starProd_apply {ℓ : ℕ} (k s : Fin ℓ → ℕ) (i : Fin ℓ) : starProd k s i = k i * s i := (rfl)

/-- When $1 \le k_i$ for every coordinate $i$, `starProd k` is injective. -/
theorem starProd_injective {ℓ : ℕ} {k : Fin ℓ → ℕ} (hk : ∀ i, 1 ≤ k i) :
    Function.Injective (starProd k) :=
  fun _ _ h ↦ funext fun i ↦ Nat.eq_of_mul_eq_mul_left (hk i) (congrFun h i)

/-- The coordinatewise star product $k * S = \{k * s \mid s \in S\}$ of an exponent tuple
$k \in \mathbb{N}^\ell$ with a finset $S \subseteq \mathbb{N}^\ell$. -/
def starProdSet {ℓ : ℕ} (k : Fin ℓ → ℕ) (S : Finset (Fin ℓ → ℕ)) : Finset (Fin ℓ → ℕ) :=
  S.image (starProd k)

/-- Definitional formula for `starProdSet`. -/
theorem starProdSet_def {ℓ : ℕ} (k : Fin ℓ → ℕ) (S : Finset (Fin ℓ → ℕ)) :
    starProdSet k S = S.image (starProd k) := (rfl)

/-- Membership in `starProdSet k S`. -/
@[simp, grind =]
theorem mem_starProdSet_iff {ℓ : ℕ} {k : Fin ℓ → ℕ} {S : Finset (Fin ℓ → ℕ)} {v : Fin ℓ → ℕ} :
    v ∈ starProdSet k S ↔ ∃ s ∈ S, starProd k s = v := by simp [starProdSet]

/-- When $1 \le k_i$ for every coordinate $i$, `#(starProdSet k S) = #S`. -/
@[simp]
theorem card_starProdSet_of_pos {ℓ : ℕ} {k : Fin ℓ → ℕ} (hk : ∀ i, 1 ≤ k i)
    (S : Finset (Fin ℓ → ℕ)) : #(starProdSet k S) = #S :=
  Finset.card_image_of_injective S (starProd_injective hk)

/-- The box finset $\{a \in \mathbb{N}^\ell \mid \forall i,\, a_i < m_i\}$ associated to a bound
tuple $m \in \mathbb{N}^\ell$. -/
def boxSet {ℓ : ℕ} (m : Fin ℓ → ℕ) : Finset (Fin ℓ → ℕ) :=
  Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (m i))

/-- Definitional formula for `boxSet`. -/
theorem boxSet_def {ℓ : ℕ} (m : Fin ℓ → ℕ) :
    boxSet m = Fintype.piFinset (fun i : Fin ℓ ↦ Finset.range (m i)) := (rfl)

/-- Membership in `boxSet m`. -/
@[simp, grind =]
theorem mem_boxSet_iff {ℓ : ℕ} {m : Fin ℓ → ℕ} {a : Fin ℓ → ℕ} :
    a ∈ boxSet m ↔ ∀ i, a i < m i := by simp [boxSet]

/-- The cardinality of `boxSet m` is $\prod_{i=1}^\ell m_i$. -/
@[simp]
theorem card_boxSet {ℓ : ℕ} (m : Fin ℓ → ℕ) : #(boxSet m) = ∏ i : Fin ℓ, m i := by simp [boxSet]

/-- `boxSet m` is nonempty if and only if $1 \le m_i$ for every coordinate $i$. -/
theorem boxSet_nonempty_iff {ℓ : ℕ} {m : Fin ℓ → ℕ} : (boxSet m).Nonempty ↔ ∀ i, 1 ≤ m i :=
  ⟨fun ⟨a, ha⟩ i ↦ by have := mem_boxSet_iff.mp ha i; omega,
    fun hm ↦ ⟨0, mem_boxSet_iff.mpr hm⟩⟩

/-- For any bound tuple $K \in \mathbb{N}^\ell$ with $1 \le K_i \le q$ for all $i$, the set
footprint of `boxSet K` is $\prod_{i=1}^\ell (q - K_i + 1)$. -/
theorem setFootprint_boxSet {q ℓ : ℕ} {K : Fin ℓ → ℕ} (hK1 : ∀ i, 1 ≤ K i) (hKq : ∀ i, K i ≤ q) :
    setFootprint q (boxSet K) = ∏ i : Fin ℓ, (q - K i + 1) := by
  have hne : (boxSet K).Nonempty := boxSet_nonempty_iff.mpr hK1
  let c₀ : Fin ℓ → ℕ := fun i ↦ K i - 1
  have hc₀_mem : c₀ ∈ boxSet K := by
    rw [mem_boxSet_iff]; intro i; have := hK1 i; dsimp [c₀]; omega
  have hc₀_fp : pointFootprint q c₀ = ∏ i : Fin ℓ, (q - K i + 1) := by
    rw [pointFootprint_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have := hK1 i; have := hKq i; dsimp [c₀]; omega
  refine le_antisymm (by rw [← hc₀_fp]; exact setFootprint_le_pointFootprint hc₀_mem) ?_
  rw [le_setFootprint_iff hne]; intro c hc; rw [← hc₀_fp, pointFootprint_def, pointFootprint_def]
  refine Finset.prod_le_prod fun i _ ↦ ?_
  have hci := mem_boxSet_iff.mp hc i; dsimp [c₀]; omega

/-- The left exponent set $D_A = \{a \in \mathbb{N}^\ell \mid \forall i,\, a_i < m_i\}$ of the box
construction (Construction 1). -/
def boxPolyDA {ℓ : ℕ} (m : Fin ℓ → ℕ) : Finset (Fin ℓ → ℕ) := boxSet m

/-- Definitional formula for `boxPolyDA`. -/
theorem boxPolyDA_def {ℓ : ℕ} (m : Fin ℓ → ℕ) : boxPolyDA m = boxSet m := (rfl)

/-- Membership in `boxPolyDA m`. -/
@[simp, grind =]
theorem mem_boxPolyDA_iff {ℓ : ℕ} {m : Fin ℓ → ℕ} {a : Fin ℓ → ℕ} :
    a ∈ boxPolyDA m ↔ ∀ i, a i < m i := mem_boxSet_iff

/-- The cardinality of `boxPolyDA m` is $\prod_{i=1}^\ell m_i$. -/
@[simp]
theorem card_boxPolyDA {ℓ : ℕ} (m : Fin ℓ → ℕ) : #(boxPolyDA m) = ∏ i : Fin ℓ, m i := card_boxSet m

/-- The right exponent set $D_B = m * \{k \in \mathbb{N}^\ell \mid \forall i,\, k_i < n_i\}$ of the
box construction (Construction 1). -/
def boxPolyDB {ℓ : ℕ} (m n : Fin ℓ → ℕ) : Finset (Fin ℓ → ℕ) := starProdSet m (boxSet n)

/-- Definitional formula for `boxPolyDB`. -/
theorem boxPolyDB_def {ℓ : ℕ} (m n : Fin ℓ → ℕ) : boxPolyDB m n = starProdSet m (boxSet n) := (rfl)

/-- Membership in `boxPolyDB m n`. -/
@[simp, grind =]
theorem mem_boxPolyDB_iff {ℓ : ℕ} {m n : Fin ℓ → ℕ} {b : Fin ℓ → ℕ} :
    b ∈ boxPolyDB m n ↔ ∃ k, (∀ i, k i < n i) ∧ starProd m k = b := by simp [boxPolyDB]

/-- When $1 \le m_i$ for all $i$, the cardinality of `boxPolyDB m n` is $\prod_{i=1}^\ell n_i$. -/
@[simp]
theorem card_boxPolyDB {ℓ : ℕ} {m : Fin ℓ → ℕ} (hm : ∀ i, 1 ≤ m i) (n : Fin ℓ → ℕ) :
    #(boxPolyDB m n) = ∏ i : Fin ℓ, n i := by
  rw [boxPolyDB_def, card_starProdSet_of_pos hm, card_boxSet]

/-- The classical Minkowski sum of `boxPolyDA m` and `boxPolyDB m n` is the box
`boxSet (starProd m n)`. -/
theorem boxPoly_minkowskiSum_eq_boxSet {ℓ : ℕ} (m n : Fin ℓ → ℕ) :
    minkowskiSum (boxPolyDA m) (boxPolyDB m n) = boxSet (starProd m n) := by
  ext c; simp only [mem_minkowskiSum_iff, mem_boxPolyDA_iff, mem_boxPolyDB_iff, mem_boxSet_iff,
    starProd_apply]
  constructor
  · rintro ⟨a, ha, b, ⟨k, hk, rfl⟩, rfl⟩ i
    have hai := ha i; have hki : k i + 1 ≤ n i := hk i
    calc
      a i + m i * k i < m i + m i * k i := Nat.add_lt_add_right hai _
      _ = m i * (k i + 1) := by ring
      _ ≤ m i * n i := Nat.mul_le_mul_left (m i) hki
  · intro hc
    have hm_pos : ∀ i, 0 < m i := fun i ↦ by
      by_contra h0; have hmi : m i = 0 := by omega
      have hci := hc i; rw [hmi, zero_mul] at hci; omega
    refine ⟨fun i ↦ c i % m i, fun i ↦ Nat.mod_lt _ (hm_pos i),
      starProd m (fun i ↦ c i / m i), ⟨fun i ↦ c i / m i, fun i ↦ ?_, rfl⟩, ?_⟩
    · rw [Nat.div_lt_iff_lt_mul (hm_pos i), mul_comm]; exact hc i
    · ext i; simp only [Pi.add_apply, starProd_apply]; exact Nat.mod_add_div (c i) (m i)

/-- When $m_i n_i \le q$ for every coordinate $i$, the $q$-reduced Minkowski sum of `boxPolyDA m`
and `boxPolyDB m n` coincides with their classical Minkowski sum. -/
theorem boxPoly_minkowskiSumMod_eq {q ℓ : ℕ} {m n : Fin ℓ → ℕ} (hmn : ∀ i, m i * n i ≤ q) :
    minkowskiSumMod q (boxPolyDA m) (boxPolyDB m n) =
      minkowskiSum (boxPolyDA m) (boxPolyDB m n) := by
  refine minkowskiSumMod_eq_minkowskiSum fun a ha b hb i ↦ ?_
  have hab : a + b ∈ boxSet (starProd m n) := by
    rw [← boxPoly_minkowskiSum_eq_boxSet]; exact mem_minkowskiSum_iff.mpr ⟨a, ha, b, hb, rfl⟩
  exact (mem_boxSet_iff.mp hab i).trans_le (hmn i)

/-- **Construction 1**: for $1 \le m_i$, $1 \le n_i$, and
$m_i n_i \le q$, the sets `boxPolyDA m` and `boxPolyDB m n` form a solution to Problem 1 of sizes
$\prod_i m_i$ and $\prod_i n_i$. -/
theorem boxPoly_isPolyCodeSolution {q ℓ : ℕ} {m n : Fin ℓ → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hn : ∀ i, 1 ≤ n i) (hmn : ∀ i, m i * n i ≤ q) :
    IsPolyCodeSolution q ℓ (∏ i, m i) (∏ i, n i) (boxPolyDA m) (boxPolyDB m n) := by
  rw [isPolyCodeSolution_def]
  refine ⟨?_, ?_, card_boxPolyDA m, card_boxPolyDB hm n, ?_⟩
  · intro a ha; rw [TauCeti.mem_reducedExponents_iff]; intro i
    have hai := mem_boxPolyDA_iff.mp ha i
    have h1 : m i * 1 ≤ m i * n i := Nat.mul_le_mul_left (m i) (hn i); have h2 := hmn i; omega
  · intro b hb; rcases mem_boxPolyDB_iff.mp hb with ⟨k, hk, rfl⟩
    rw [TauCeti.mem_reducedExponents_iff]; intro i; have hki : k i + 1 ≤ n i := hk i
    have h1 : m i * k i + m i ≤ m i * n i := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left (m i) hki
    have h2 := hm i; have h3 := hmn i; simp only [starProd_apply]; omega
  · rw [boxPoly_minkowskiSumMod_eq hmn, boxPoly_minkowskiSum_eq_boxSet, card_boxSet,
      card_boxPolyDA, card_boxPolyDB hm, ← Finset.prod_mul_distrib]; rfl

/-- For $1 \le m_i$, $1 \le n_i$, and $m_i n_i \le q$, the footprint of Construction 1 is
$\mathrm{FB}(D_A + D_B) = \prod_{i=1}^\ell (q - m_i n_i + 1) =
\prod_{i=1}^\ell (q - m_i + 1 - m_i (n_i - 1))$. -/
theorem boxPoly_setFootprint {q ℓ : ℕ} {m n : Fin ℓ → ℕ} (hm : ∀ i, 1 ≤ m i) (hn : ∀ i, 1 ≤ n i)
    (hmn : ∀ i, m i * n i ≤ q) :
    setFootprint q (minkowskiSum (boxPolyDA m) (boxPolyDB m n)) = ∏ i : Fin ℓ, (q - m i * n i + 1) ∧
      (∏ i : Fin ℓ, (q - m i + 1 - m i * (n i - 1))) = ∏ i : Fin ℓ, (q - m i * n i + 1) := by
  refine ⟨by rw [boxPoly_minkowskiSum_eq_boxSet,
      setFootprint_boxSet (K := starProd m n) (fun i ↦ Nat.mul_pos (hm i) (hn i)) hmn]; rfl, ?_⟩
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hmi := hm i; have hni := hn i; have hmni := hmn i
  have hmul : m i * (n i - 1) + m i = m i * n i := by
    rw [← Nat.mul_add_one, Nat.sub_add_cancel hni]
  omega

/-- For $1 \le m_i$, $1 \le n_i$, and $m_i n_i \le q$, the recovery threshold of Construction 1 is
$q^\ell - \prod_{i=1}^\ell (q - m_i n_i + 1) + 1$. -/
theorem boxPoly_recoveryThreshold {q ℓ : ℕ} {m n : Fin ℓ → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hn : ∀ i, 1 ≤ n i) (hmn : ∀ i, m i * n i ≤ q) :
    recoveryThreshold q ℓ (minkowskiSum (boxPolyDA m) (boxPolyDB m n)) =
      q ^ ℓ - (∏ i : Fin ℓ, (q - m i * n i + 1)) + 1 := by
  rw [recoveryThreshold_def, (boxPoly_setFootprint hm hn hmn).1]

/-- **Section 3 Classical 1D Polynomial Codes Remark (`main.tex` lines 192–194)**: for $\ell = 1$,
$1 \le m$, $1 \le n$, and $m n \le q$, the classical sets $D_A = \{0, \ldots, m - 1\}$ and
$D_B = \{0, m, \ldots, (n - 1) m\}$ form an optimal solution to Problem 1 with footprint
$\mathrm{FB}(D_A +_q D_B) = q - m n + 1$ and recovery threshold $m n$. -/
theorem classicalPoly_isOptimalPolyCodeSolution {q m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n)
    (hmn : m * n ≤ q) :
    let DA : Finset (Fin 1 → ℕ) := boxPolyDA ![m]
    let DB : Finset (Fin 1 → ℕ) := boxPolyDB ![m] ![n]
    IsOptimalPolyCodeSolution q 1 m n DA DB ∧
      setFootprint q (minkowskiSumMod q DA DB) = q - m * n + 1 ∧
      recoveryThreshold q 1 (minkowskiSumMod q DA DB) = m * n := by
  intro DA DB
  have hm1 : ∀ i : Fin 1, 1 ≤ (![m] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; exact hm
  have hn1 : ∀ i : Fin 1, 1 ≤ (![n] : Fin 1 → ℕ) i := fun i ↦ by fin_cases i; exact hn
  have hmn1 : ∀ i : Fin 1, (![m] : Fin 1 → ℕ) i * (![n] : Fin 1 → ℕ) i ≤ q := fun i ↦ by
    fin_cases i; exact hmn
  have hsol_prod := boxPoly_isPolyCodeSolution hm1 hn1 hmn1
  rw [Fin.prod_univ_one, Fin.prod_univ_one] at hsol_prod
  have hsol : IsPolyCodeSolution q 1 m n DA DB := hsol_prod
  have hfp : setFootprint q (minkowskiSumMod q DA DB) = q - m * n + 1 := by
    rw [boxPoly_minkowskiSumMod_eq hmn1, (boxPoly_setFootprint hm1 hn1 hmn1).1, Fin.prod_univ_one]
    rfl
  have hrt : recoveryThreshold q 1 (minkowskiSumMod q DA DB) = m * n := by
    rw [recoveryThreshold_def, hfp, pow_one]; have h1 : 1 ≤ m * n := Nat.mul_pos hm hn; omega
  have hcard_hyp : #(hyperbolicSet q (q - m * n + 2) 1) < m * n := by
    have hbij : #(hyperbolicSet q (q - m * n + 2) 1) = m * n - 1 := by
      refine (Finset.card_bij (fun a _ ↦ a 0) ?_
        (fun a₁ _ a₂ _ heq ↦ by ext i; rw [Fin.eq_zero i]; exact heq) ?_).trans
        (Finset.card_range (m * n - 1))
      · intro a ha; rcases mem_hyperbolicSet_iff.mp ha with ⟨ha1, ha2⟩
        have := TauCeti.mem_reducedExponents_iff.mp ha1 0
        rw [pointFootprint_def, Fin.prod_univ_one] at ha2
        exact Finset.mem_range.mpr (by omega)
      · intro x hx; have hx' := Finset.mem_range.mp hx
        refine ⟨fun _ ↦ x, mem_hyperbolicSet_iff.mpr ⟨TauCeti.mem_reducedExponents_iff.mpr
          fun _ ↦ by omega, ?_⟩, rfl⟩
        rw [pointFootprint_def, Fin.prod_univ_one]; omega
    have h1 : 1 ≤ m * n := Nat.mul_pos hm hn; omega
  refine ⟨?_, hfp, hrt⟩
  rw [isOptimalPolyCodeSolution_def]
  refine ⟨hsol, fun DA' DB' hsol' ↦ ?_⟩
  by_cases hq2 : 2 ≤ q
  · have hfp_le_pow : q - m * n + 1 ≤ q ^ 1 := by
      have h1 : 1 ≤ m * n := Nat.mul_pos hm hn; rw [pow_one]; omega
    have hcard_ge : m * n ≤ #(hyperbolicSet q (q - m * n + 1) 1) := by
      have h := mul_le_card_hyperbolicSet_setFootprint hq2 hsol
      rwa [hfp] at h
    have hxi : polyBoundXi q 1 m n = q - m * n + 1 :=
      polyBoundXi_eq_of_card hfp_le_pow hcard_ge hcard_hyp
    have hbound := setFootprint_le_polyBoundXi hq2 hsol'
    omega
  · have hq1 : q = 1 := by
      have h1 : 1 ≤ m * n := Nat.mul_pos hm hn
      omega
    subst hq1
    have h1 : 1 ≤ m * n := Nat.mul_pos hm hn
    have hle := setFootprint_le_pow (q := 1) (minkowskiSumMod 1 DA' DB')
    rw [pow_one] at hle
    omega

/-! ### Part 2. General $D_B$-Expansion (Proposition 2), Construction 2, and Proposition 3 -/

/-- The $i$-th coordinate span $m_i = 1 + \max_{a, a' \in D_A} |a_i - a'_i|$ of a finite exponent
set $D_A \subseteq \mathbb{N}^\ell$ (equal to $1$ when $D_A = \emptyset$). -/
def coordSpan {ℓ : ℕ} (DA : Finset (Fin ℓ → ℕ)) (i : Fin ℓ) : ℕ :=
  1 + (DA ×ˢ DA).sup (fun p ↦ p.1 i - p.2 i)

/-- Definitional formula for `coordSpan`. -/
theorem coordSpan_def {ℓ : ℕ} (DA : Finset (Fin ℓ → ℕ)) (i : Fin ℓ) :
    coordSpan DA i = 1 + (DA ×ˢ DA).sup (fun p ↦ p.1 i - p.2 i) := (rfl)

/-- Every coordinate of `coordSpan DA` is at least $1$. -/
theorem one_le_coordSpan {ℓ : ℕ} (DA : Finset (Fin ℓ → ℕ)) (i : Fin ℓ) : 1 ≤ coordSpan DA i := by
  rw [coordSpan_def]; omega

/-- For any $a, a' \in D_A$ and coordinate $i$, $a_i - a'_i < \mathrm{coordSpan}\, D_A\, i$ and
$|(a_i : \mathbb{Z}) - (a'_i : \mathbb{Z})| < (\mathrm{coordSpan}\, D_A\, i : \mathbb{Z})$. -/
theorem sub_lt_coordSpan {ℓ : ℕ} {DA : Finset (Fin ℓ → ℕ)} {a a' : Fin ℓ → ℕ} (ha : a ∈ DA)
    (ha' : a' ∈ DA) (i : Fin ℓ) :
    a i - a' i < coordSpan DA i ∧ |(a i : ℤ) - (a' i : ℤ)| < (coordSpan DA i : ℤ) := by
  let f : (Fin ℓ → ℕ) × (Fin ℓ → ℕ) → ℕ := fun p ↦ p.1 i - p.2 i
  have h1 : f (a, a') ≤ (DA ×ˢ DA).sup f :=
    Finset.le_sup (f := f) (Finset.mem_product.mpr ⟨ha, ha'⟩)
  have h2 : f (a', a) ≤ (DA ×ˢ DA).sup f :=
    Finset.le_sup (f := f) (Finset.mem_product.mpr ⟨ha', ha⟩)
  change a i - a' i ≤ (DA ×ˢ DA).sup f at h1; change a' i - a i ≤ (DA ×ˢ DA).sup f at h2
  change a i - a' i < 1 + (DA ×ˢ DA).sup f ∧
    |(a i : ℤ) - (a' i : ℤ)| < ((1 + (DA ×ˢ DA).sup f : ℕ) : ℤ)
  refine ⟨by omega, by rw [abs_lt]; omega⟩

/-- **Proposition 2**: if $D_A, D_B' \subseteq
\mathbb{N}_{<q}^\ell$ and $D_B = \mathrm{coordSpan}(D_A) * D_B'$ satisfy $a_i + b_i < q$ for all
$a \in D_A$, $b \in D_B$, and $i$, then $|D_A +_q D_B| = |D_A| \cdot |D_B|$ and $(D_A, D_B)$ is a
solution to Problem 1 of sizes $|D_A|$ and $|D_B'|$. -/
theorem isPolyCodeSolution_of_expand_DB {q ℓ : ℕ} {DA DB' : Finset (Fin ℓ → ℕ)}
    (hDA : DA ⊆ TauCeti.reducedExponents q ℓ) (hDB' : DB' ⊆ TauCeti.reducedExponents q ℓ)
    (hbound : ∀ a ∈ DA, ∀ b ∈ starProdSet (coordSpan DA) DB', ∀ i, a i + b i < q) :
    #(minkowskiSumMod q DA (starProdSet (coordSpan DA) DB')) =
        #DA * #(starProdSet (coordSpan DA) DB') ∧
      IsPolyCodeSolution q ℓ #DA #DB' DA (starProdSet (coordSpan DA) DB') := by
  let m := coordSpan DA
  let DB := starProdSet m DB'; have hm_pos : ∀ i, 1 ≤ m i := one_le_coordSpan DA
  have hnc : IsNonColliding q DA DB := by
    rw [isNonColliding_def]
    intro a ha a' ha' b hb b' hb' heq; rw [reduceExpVec_add_eq_add (hbound a ha b hb),
      reduceExpVec_add_eq_add (hbound a' ha' b' hb')] at heq
    rcases mem_starProdSet_iff.mp hb with ⟨k, _, rfl⟩
    rcases mem_starProdSet_iff.mp hb' with ⟨k', _, rfl⟩
    have hk_eq : k = k' := by
      ext i; have hi : a i + m i * k i = a' i + m i * k' i := congrFun heq i
      have hlt1 := (sub_lt_coordSpan ha ha' i).1; have hlt2 := (sub_lt_coordSpan ha' ha i).1
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hmul : m i * 1 ≤ m i * (k' i - k i) := Nat.mul_le_mul_left (m i) (by omega)
        rw [Nat.mul_sub_left_distrib] at hmul; change a i - a' i < m i at hlt1; omega
      · have hmul : m i * 1 ≤ m i * (k i - k' i) := Nat.mul_le_mul_left (m i) (by omega)
        rw [Nat.mul_sub_left_distrib] at hmul; change a' i - a i < m i at hlt2; omega
    subst hk_eq
    refine ⟨funext fun i ↦ ?_, rfl⟩
    have hi : a i + m i * k i = a' i + m i * k i := congrFun heq i; omega
  have hcardSum : #(minkowskiSumMod q DA DB) = #DA * #DB :=
    (card_minkowskiSumMod_eq_mul_iff_isNonColliding DA DB).mpr hnc
  refine ⟨hcardSum, ?_⟩
  rw [isPolyCodeSolution_def]
  refine ⟨hDA, ?_, rfl, card_starProdSet_of_pos hm_pos DB', hcardSum⟩
  by_cases hDA_ne : DA.Nonempty
  · rcases hDA_ne with ⟨a₀, ha₀⟩; intro b hb; rw [TauCeti.mem_reducedExponents_iff]; intro i
    have := hbound a₀ ha₀ b hb i; omega
  · have hDA_emp : DA = ∅ := Finset.not_nonempty_iff_eq_empty.mp hDA_ne
    intro b hb; rcases mem_starProdSet_iff.mp hb with ⟨k, hk, rfl⟩
    have hm1 : ∀ i, m i = 1 := fun i ↦ by simp [m, coordSpan, hDA_emp]
    have hmk : starProd m k = k := by ext i; simp [hm1 i]
    rw [hmk]; exact hDB' hk

/-- The shifted field size $q_i = q - m_i + 1$ used in Construction 2 (Better box). -/
def shiftedFieldSize (q : ℕ) {ℓ : ℕ} (m : Fin ℓ → ℕ) (i : Fin ℓ) : ℕ := q - m i + 1

/-- Definitional formula for `shiftedFieldSize`. -/
@[simp, grind =]
theorem shiftedFieldSize_def (q : ℕ) {ℓ : ℕ} (m : Fin ℓ → ℕ) (i : Fin ℓ) :
    shiftedFieldSize q m i = q - m i + 1 := (rfl)

/-- For `Fin.init m`, `shiftedFieldSize q (Fin.init m) i` equals `shiftedFieldSize q m i.castSucc`.
-/
theorem shiftedFieldSize_init (q : ℕ) {ℓ : ℕ} (m : Fin (ℓ + 1) → ℕ) (i : Fin ℓ) :
    shiftedFieldSize q (Fin.init m) i = shiftedFieldSize q m i.castSucc := (rfl)

/-- The right exponent set $D_B(F, \ell) = \{m * b \in \mathbb{N}_{<q}^\ell \mid \forall i,\,
m_i b_i < q_i \text{ and } \prod_{i=1}^\ell (q_i - m_i b_i) \ge F\}$ of Construction 2 (Better box)
and Definition 2. -/
def betterBoxDB (q : ℕ) {ℓ : ℕ} (m : Fin ℓ → ℕ) (F : ℕ) : Finset (Fin ℓ → ℕ) :=
  starProdSet m ((TauCeti.reducedExponents q ℓ).filter (fun b ↦
    (∀ i : Fin ℓ, m i * b i < shiftedFieldSize q m i) ∧
      F ≤ ∏ i : Fin ℓ, (shiftedFieldSize q m i - m i * b i)))

/-- Definitional formula for `betterBoxDB`. -/
theorem betterBoxDB_def (q : ℕ) {ℓ : ℕ} (m : Fin ℓ → ℕ) (F : ℕ) :
    betterBoxDB q m F = starProdSet m ((TauCeti.reducedExponents q ℓ).filter (fun b ↦
      (∀ i : Fin ℓ, m i * b i < shiftedFieldSize q m i) ∧
        F ≤ ∏ i : Fin ℓ, (shiftedFieldSize q m i - m i * b i))) := (rfl)

/-- Unconstrained $\mathbb{Z}$-product version of $D_B(F, \ell)$ from `main.tex` line 278:
$\{m * b \in \mathbb{N}_{<q}^\ell \mid \prod_{i=1}^\ell (q_i - m_i b_i) \ge F\}$ evaluated in
$\mathbb{Z}$ without the orthant guard $m_i b_i < q_i$. -/
def betterBoxDBUnconstrainedZ (q : ℕ) {ℓ : ℕ} (m : Fin ℓ → ℕ) (F : ℕ) : Finset (Fin ℓ → ℕ) :=
  ((TauCeti.reducedExponents q ℓ).filter (fun b ↦
    (∀ i : Fin ℓ, m i * b i < q) ∧
      (F : ℤ) ≤ ∏ i : Fin ℓ, ((q : ℤ) - (m i : ℤ) + 1 - (m i : ℤ) * (b i : ℤ)))).image
    (starProd m)

/-- **Counterexample to unguarded Construction 2 (`main.tex` lines 278–281)**: for $q = 7, \ell = 2,
m = (3, 3), F = 1$, interpreting Construction 2 over $\mathbb{Z}$ without $m_i b_i < q_i$ admits
$m * (2, 2) = (6, 6) \in \mathbb{N}_{<7}^2$ because $(5 - 6)^2 = 1 \ge 1$. Yet $(1, 1) + (6, 6)$
wraps modulo $x_i^7 - x_i$ to $(1, 1) = (1, 1) + (0, 0)$, so the unconstrained set fails
`IsPolyCodeSolution` and differs from `betterBoxDB`. -/
theorem not_isPolyCodeSolution_betterBoxDBUnconstrainedZ :
    let DA := boxPolyDA (![3, 3] : Fin 2 → ℕ)
    let DB := betterBoxDBUnconstrainedZ 7 (![3, 3] : Fin 2 → ℕ) 1
    (![6, 6] : Fin 2 → ℕ) ∈ DB ∧
      (![6, 6] : Fin 2 → ℕ) ∉ betterBoxDB 7 (![3, 3] : Fin 2 → ℕ) 1 ∧
      ¬ IsPolyCodeSolution 7 2 #DA #DB DA DB := by
  intro DA DB
  have hmem_un : (![6, 6] : Fin 2 → ℕ) ∈ DB := by
    refine Finset.mem_image.mpr ⟨![2, 2], Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [TauCeti.mem_reducedExponents_iff]; intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
    · rw [Fin.prod_univ_two]; norm_num
    · ext i; fin_cases i <;> decide
  have hnot_mem : (![6, 6] : Fin 2 → ℕ) ∉ betterBoxDB 7 (![3, 3] : Fin 2 → ℕ) 1 := by
    intro h; rcases mem_starProdSet_iff.mp h with ⟨b, hb, hst⟩
    have hlt0 := (Finset.mem_filter.mp hb).2.1 0
    have hst0 := congrFun hst 0
    rw [shiftedFieldSize_def] at hlt0; simp only [starProd_apply] at hst0
    have hm0 : (![3, 3] : Fin 2 → ℕ) 0 = 3 := rfl
    have hs0 : (![6, 6] : Fin 2 → ℕ) 0 = 6 := rfl
    rw [hm0] at hlt0 hst0; rw [hs0] at hst0; omega
  have h11_A : (![1, 1] : Fin 2 → ℕ) ∈ DA := by
    rw [mem_boxPolyDA_iff]; intro i; fin_cases i <;> decide
  have h00_B : (![0, 0] : Fin 2 → ℕ) ∈ DB := by
    refine Finset.mem_image.mpr ⟨![0, 0], Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [TauCeti.mem_reducedExponents_iff]; intro i; fin_cases i <;> decide
    · intro i; fin_cases i <;> decide
    · rw [Fin.prod_univ_two]; norm_num
    · ext i; fin_cases i <;> decide
  refine ⟨hmem_un, hnot_mem, fun hsol ↦ ?_⟩
  rw [isPolyCodeSolution_def] at hsol
  have hnc := (card_minkowskiSumMod_eq_mul_iff_isNonColliding DA DB).mp hsol.2.2.2.2
  rw [isNonColliding_def] at hnc
  have heq : reduceExpVec 7 (![1, 1] + ![0, 0]) = reduceExpVec 7 (![1, 1] + ![6, 6]) := by
    ext i; fin_cases i <;> (simp only [reduceExpVec_apply, reduceExp_def, Pi.add_apply]; decide)
  have hcol := hnc ![1, 1] h11_A ![1, 1] h11_A ![0, 0] h00_B ![6, 6] hmem_un heq
  exact absurd (congrFun hcol.2 0) (by decide)

/-- **Counterexample to unguarded $F = 0$ in Proposition 3 (`main.tex` lines 295–304)**: for
$q = 5, \ell = 1, m = (1), F = 0$, the unconstrained set $D_B(0, 1)$ has cardinality $5$, whereas
Proposition 3's formula $\max(0, \lfloor (q_0 - F) / m_0 \rfloor + 1)$ evaluates to $6 \neq 5$. -/
theorem betterBoxDBUnconstrainedZ_card_zero_ne :
    let m : Fin 1 → ℕ := ![1]
    #(betterBoxDBUnconstrainedZ 5 m 0) ≠
      Int.toNat (max 0 (((shiftedFieldSize 5 m 0 : ℤ) - (0 : ℤ)) / (m 0 : ℤ) + 1)) := by
  intro m
  have hm0 : m 0 = 1 := rfl
  have hcard : #(betterBoxDBUnconstrainedZ 5 m 0) = 5 := by
    have heq : betterBoxDBUnconstrainedZ 5 m 0 = TauCeti.reducedExponents 5 1 := by
      ext v; simp only [betterBoxDBUnconstrainedZ, Finset.mem_image, Finset.mem_filter,
        TauCeti.mem_reducedExponents_iff]
      constructor
      · rintro ⟨b, ⟨hb, _, _⟩, rfl⟩ i
        have hbi := hb i; fin_cases i
        change starProd m b 0 < 5; rw [starProd_apply, hm0, one_mul]; exact hbi
      · intro hv; refine ⟨v, ⟨hv, fun i ↦ ?_, ?_⟩, ?_⟩
        · have hvi := hv i; fin_cases i; change m 0 * v 0 < 5; rw [hm0, one_mul]; exact hvi
        · rw [Fin.prod_univ_one]; have hv0 := hv 0
          change (0 : ℤ) ≤ 5 - (m 0 : ℤ) + 1 - (m 0 : ℤ) * (v 0 : ℤ)
          rw [hm0]; omega
        · ext i; fin_cases i
          change starProd m v 0 = v 0; rw [starProd_apply, hm0, one_mul]
    rw [heq, TauCeti.card_reducedExponents]; decide
  rw [hcard, shiftedFieldSize_def, hm0]; decide

/-- Even with the orthant constraint $m_i b_i < q_i$, setting $F = 0$ in Proposition 3 yields
$|D_B(0, 1)| = 5 \neq 6$ for $q = 5, \ell = 1, m = (1)$. -/
theorem betterBoxDB_card_zero_ne :
    let m : Fin 1 → ℕ := ![1]
    #(betterBoxDB 5 m 0) ≠
      Int.toNat (max 0 (((shiftedFieldSize 5 m 0 : ℤ) - (0 : ℤ)) / (m 0 : ℤ) + 1)) := by
  intro m
  have hm0 : m 0 = 1 := rfl
  have hcard : #(betterBoxDB 5 m 0) = 5 := by
    have heq : betterBoxDB 5 m 0 = TauCeti.reducedExponents 5 1 := by
      ext v
      simp only [betterBoxDB_def, starProdSet_def, Finset.mem_image, Finset.mem_filter,
        TauCeti.mem_reducedExponents_iff, shiftedFieldSize_def]
      constructor
      · rintro ⟨b, ⟨hb, _, _⟩, rfl⟩ i
        have hbi := hb i; fin_cases i
        change starProd m b 0 < 5; rw [starProd_apply, hm0, one_mul]; exact hbi
      · intro hv; refine ⟨v, ⟨hv, fun i ↦ ?_, ?_⟩, ?_⟩
        · have hvi := hv i; fin_cases i
          change m 0 * v 0 < 5 - m 0 + 1; rw [hm0, one_mul]; exact hvi
        · exact Nat.zero_le _
        · ext i; fin_cases i
          change starProd m v 0 = v 0; rw [starProd_apply, hm0, one_mul]
    rw [heq, TauCeti.card_reducedExponents]; decide
  rw [hcard, shiftedFieldSize_def, hm0]; decide

/-- When $1 \le F$ and $1 \le m_i \le q$ for all $i$, a tuple $v$ belongs to `betterBoxDB q m F` if
and only if $v = m * b$ for some $b \in \mathbb{N}^\ell$ satisfying
$F \le \prod_{i=1}^\ell (q_i - m_i b_i)$. -/
theorem mem_betterBoxDB_iff_of_pos {q ℓ F : ℕ} {m : Fin ℓ → ℕ} (hF : 1 ≤ F) (hm : ∀ i, 1 ≤ m i)
    (hmq : ∀ i, m i ≤ q) {v : Fin ℓ → ℕ} :
    v ∈ betterBoxDB q m F ↔
      ∃ b : Fin ℓ → ℕ, v = starProd m b ∧
        F ≤ ∏ i : Fin ℓ, (shiftedFieldSize q m i - m i * b i) := by
  rw [betterBoxDB_def, mem_starProdSet_iff]; constructor
  · rintro ⟨b, hb, rfl⟩; exact ⟨b, rfl, (Finset.mem_filter.mp hb).2.2⟩
  · rintro ⟨b, rfl, hprod⟩
    have hlt_q_shift : ∀ i : Fin ℓ, m i * b i < shiftedFieldSize q m i := by
      intro i; by_contra hge; push Not at hge
      have hzero : shiftedFieldSize q m i - m i * b i = 0 := Nat.sub_eq_zero_of_le hge
      have hprod_zero : ∏ j : Fin ℓ, (shiftedFieldSize q m j - m j * b j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) hzero
      omega
    refine ⟨b, Finset.mem_filter.mpr ⟨?_, hlt_q_shift, hprod⟩, rfl⟩
    rw [TauCeti.mem_reducedExponents_iff]; intro i
    have h1 := hlt_q_shift i; have h2 : b i ≤ m i * b i := Nat.le_mul_of_pos_left (b i) (hm i)
    have h3 := hm i; have h4 := hmq i; rw [shiftedFieldSize_def] at h1; omega

/-- For $1 \le m_i \le q$, every $a \in \mathrm{boxPolyDA}(m)$ and $b \in \mathrm{betterBoxDB}(q,
m, F)$ satisfies $a_i + b_i < q$ for all coordinates $i$. -/
theorem betterBox_add_lt {q ℓ F : ℕ} {m : Fin ℓ → ℕ} (hmq : ∀ i, m i ≤ q) {a b : Fin ℓ → ℕ}
    (ha : a ∈ boxPolyDA m) (hb : b ∈ betterBoxDB q m F) (i : Fin ℓ) : a i + b i < q := by
  rcases mem_starProdSet_iff.mp hb with ⟨k, hk, rfl⟩
  have hlt1 := mem_boxPolyDA_iff.mp ha i; have hlt2 := (Finset.mem_filter.mp hk).2.1 i
  have hmi := hmq i; rw [shiftedFieldSize_def] at hlt2; simp only [starProd_apply]; omega

/-- For $m_i \le q$, the $q$-reduced Minkowski sum of `boxPolyDA m` and `betterBoxDB q m F`
coincides with their classical Minkowski sum. -/
theorem betterBox_minkowskiSumMod_eq {q ℓ F : ℕ} {m : Fin ℓ → ℕ} (hmq : ∀ i, m i ≤ q) :
    minkowskiSumMod q (boxPolyDA m) (betterBoxDB q m F) =
      minkowskiSum (boxPolyDA m) (betterBoxDB q m F) :=
  minkowskiSumMod_eq_minkowskiSum fun _ ha _ hb i ↦ betterBox_add_lt hmq ha hb i

/-- **Construction 2**: for $1 \le m_i \le q$ and any target
footprint $F \in \mathbb{N}$, the sets `boxPolyDA m` and `betterBoxDB q m F` form a solution to
Problem 1 of sizes $\prod_{i=1}^\ell m_i$ and $|D_B(F, \ell)|$. -/
theorem betterBox_isPolyCodeSolution {q ℓ F : ℕ} {m : Fin ℓ → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hmq : ∀ i, m i ≤ q) :
    IsPolyCodeSolution q ℓ (∏ i, m i) #(betterBoxDB q m F) (boxPolyDA m) (betterBoxDB q m F) := by
  rw [isPolyCodeSolution_def]
  refine ⟨?_, ?_, card_boxPolyDA m, rfl, ?_⟩
  · intro a ha; rw [TauCeti.mem_reducedExponents_iff]; intro i
    exact (mem_boxPolyDA_iff.mp ha i).trans_le (hmq i)
  · intro b hb; rcases mem_starProdSet_iff.mp hb with ⟨k, hk, rfl⟩
    rw [TauCeti.mem_reducedExponents_iff]; intro i
    have hlt := (Finset.mem_filter.mp hk).2.1 i; have hmi := hm i; have hmqi := hmq i
    rw [shiftedFieldSize_def] at hlt; simp only [starProd_apply]; omega
  · rw [card_minkowskiSumMod_eq_mul_iff_isNonColliding, isNonColliding_def]
    intro a ha a' ha' b hb b' hb' heq; rw [reduceExpVec_add_eq_add (betterBox_add_lt hmq ha hb),
      reduceExpVec_add_eq_add (betterBox_add_lt hmq ha' hb')] at heq
    rcases mem_starProdSet_iff.mp hb with ⟨k, _, rfl⟩
    rcases mem_starProdSet_iff.mp hb' with ⟨k', _, rfl⟩
    have ha_eq : a = a' := funext fun i ↦ by
      have hi : a i + m i * k i = a' i + m i * k' i := congrFun heq i
      have hmod1 : (a i + m i * k i) % m i = a i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_boxPolyDA_iff.mp ha i)]
      have hmod2 : (a' i + m i * k' i) % m i = a' i := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_boxPolyDA_iff.mp ha' i)]
      rw [← hmod1, hi, hmod2]
    subst ha_eq
    refine ⟨rfl, funext fun i ↦ ?_⟩
    have hi : a i + (starProd m k) i = a i + (starProd m k') i := congrFun heq i; omega

/-- When `betterBoxDB q m F` is nonempty and $1 \le m_i \le q$, the footprint of Construction 2
satisfies $\mathrm{FB}(D_A +_q D_B) = \mathrm{FB}(D_A + D_B) \ge F$, and its recovery threshold is
at most $q^\ell - F + 1$. -/
theorem betterBox_setFootprint_ge {q ℓ F : ℕ} {m : Fin ℓ → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hmq : ∀ i, m i ≤ q) (hne : (betterBoxDB q m F).Nonempty) :
    F ≤ setFootprint q (minkowskiSum (boxPolyDA m) (betterBoxDB q m F)) ∧
      recoveryThreshold q ℓ (minkowskiSum (boxPolyDA m) (betterBoxDB q m F)) ≤
        q ^ ℓ - F + 1 := by
  have hsum_ne : (minkowskiSum (boxPolyDA m) (betterBoxDB q m F)).Nonempty :=
    minkowskiSum_nonempty (boxSet_nonempty_iff.mpr hm) hne
  have hF_le : F ≤ setFootprint q (minkowskiSum (boxPolyDA m) (betterBoxDB q m F)) := by
    rw [le_setFootprint_iff hsum_ne]; intro c hc
    rcases mem_minkowskiSum_iff.mp hc with ⟨a, ha, b, hb, rfl⟩
    rcases mem_starProdSet_iff.mp hb with ⟨k, hk, rfl⟩
    refine (Finset.mem_filter.mp hk).2.2.trans ?_
    rw [pointFootprint_def]
    refine Finset.prod_le_prod fun i _ ↦ ?_
    have hai := mem_boxPolyDA_iff.mp ha i; have hmqi := hmq i
    rw [shiftedFieldSize_def, Pi.add_apply, starProd_apply]; omega
  exact ⟨hF_le, by rw [recoveryThreshold_def]; omega⟩

/-- Construction 2 (Better box) contains Construction 1 (Box) at the box footprint
$F = \prod_{i=1}^\ell (q - m_i n_i + 1)$: `boxPolyDB m n ⊆ betterBoxDB q m F` and
`#(boxPolyDB m n) ≤ #(betterBoxDB q m F)`. -/
theorem boxPolyDB_subset_betterBoxDB {q ℓ : ℕ} {m n : Fin ℓ → ℕ} (hm : ∀ i, 1 ≤ m i)
    (hn : ∀ i, 1 ≤ n i) (hmn : ∀ i, m i * n i ≤ q) :
    boxPolyDB m n ⊆ betterBoxDB q m (∏ i : Fin ℓ, (q - m i * n i + 1)) ∧
      #(boxPolyDB m n) ≤ #(betterBoxDB q m (∏ i : Fin ℓ, (q - m i * n i + 1))) := by
  have hsub : boxPolyDB m n ⊆ betterBoxDB q m (∏ i : Fin ℓ, (q - m i * n i + 1)) := by
    intro b hb; rcases mem_boxPolyDB_iff.mp hb with ⟨k, hk, rfl⟩
    have h1 (i : Fin ℓ) : m i * k i + m i ≤ m i * n i := by
      rw [← Nat.mul_add_one]; exact Nat.mul_le_mul_left (m i) (hk i)
    rw [betterBoxDB_def, mem_starProdSet_iff]; refine ⟨k, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
    · rw [TauCeti.mem_reducedExponents_iff]; intro i
      have := Nat.le_mul_of_pos_left (k i) (hm i); have := h1 i; have := hm i
      have := Nat.mul_pos (hm i) (hn i); have := hmn i; omega
    · intro i; have := h1 i; have := hm i; have := hmn i; rw [shiftedFieldSize_def]; omega
    · refine Finset.prod_le_prod fun i _ ↦ ?_
      have := h1 i; have := hm i; have := hmn i; rw [shiftedFieldSize_def]; omega
  exact ⟨hsub, Finset.card_le_card hsub⟩

private lemma ceilDiv_le_iff_le_mul {F P D : ℕ} (hD : 1 ≤ D) : (F + D - 1) / D ≤ P ↔ F ≤ P * D := by
  rw [Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul (by omega), Nat.add_one_mul]; omega

private lemma one_le_ceilDiv {F D : ℕ} (hF : 1 ≤ F) (hD : 1 ≤ D) : 1 ≤ (F + D - 1) / D := by
  rw [Nat.le_div_iff_mul_le (by omega)]; omega

/-- Pure-$\mathbb{N}$ base-case formula ($\ell = 1$) for `#(betterBoxDB q m F)` when $1 \le F$ and
$1 \le m_0 \le q$. -/
theorem card_betterBoxDB_one_nat {q F : ℕ} {m : Fin 1 → ℕ} (hF : 1 ≤ F) (hm : 1 ≤ m 0)
    (hmq : m 0 ≤ q) :
    #(betterBoxDB q m F) =
      if F ≤ shiftedFieldSize q m 0 then (shiftedFieldSize q m 0 - F) / m 0 + 1 else 0 := by
  have hm_all : ∀ i : Fin 1, 1 ≤ m i := fun i ↦ by fin_cases i; exact hm
  rw [betterBoxDB_def, card_starProdSet_of_pos hm_all]; split_ifs with hFle
  · refine (Finset.card_bij (fun (b : Fin 1 → ℕ) _ ↦ b 0) ?_ ?_ ?_).trans
      (Finset.card_range ((shiftedFieldSize q m 0 - F) / m 0 + 1))
    · intro b hb; have hprod := (Finset.mem_filter.mp hb).2.2; rw [Fin.prod_univ_one] at hprod
      have hmul : m 0 * b 0 ≤ shiftedFieldSize q m 0 - F := by omega
      have hdiv : b 0 ≤ (shiftedFieldSize q m 0 - F) / m 0 := by
        rw [Nat.le_div_iff_mul_le (by omega), mul_comm]; exact hmul
      exact Finset.mem_range.mpr (by omega)
    · intro b₁ _ b₂ _ heq; ext i; fin_cases i; exact heq
    · intro k hk; have hk_le : k ≤ (shiftedFieldSize q m 0 - F) / m 0 :=
        Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hmul_le : m 0 * k ≤ shiftedFieldSize q m 0 - F := by
        rw [mul_comm]; exact (Nat.le_div_iff_mul_le (by omega)).mp hk_le
      refine ⟨fun _ ↦ k, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, rfl⟩
      · rw [TauCeti.mem_reducedExponents_iff]; intro i; fin_cases i
        have h1 : k ≤ m 0 * k := Nat.le_mul_of_pos_left k hm
        rw [shiftedFieldSize_def] at hmul_le; omega
      · intro i; fin_cases i; change m 0 * k < shiftedFieldSize q m 0; omega
      · rw [Fin.prod_univ_one]; change F ≤ shiftedFieldSize q m 0 - m 0 * k; omega
  · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro b hb; have hprod := (Finset.mem_filter.mp hb).2.2; rw [Fin.prod_univ_one] at hprod; omega

/-- **Proposition 3, base case ($\ell = 1$)**: for
$1 \le F$ and $1 \le m_0 \le q$, $|D_B(F, 1)| = \max \{0, \lfloor (q_0 - F) / m_0 \rfloor + 1\}$. -/
theorem card_betterBoxDB_one {q F : ℕ} {m : Fin 1 → ℕ} (hF : 1 ≤ F) (hm : 1 ≤ m 0) (hmq : m 0 ≤ q) :
    #(betterBoxDB q m F) =
      Int.toNat (max 0 (((shiftedFieldSize q m 0 : ℤ) - (F : ℤ)) / (m 0 : ℤ) + 1)) := by
  rw [card_betterBoxDB_one_nat hF hm hmq]; split_ifs with hFle
  · obtain ⟨d, hd1, hd2⟩ : ∃ d : ℕ,
        ((shiftedFieldSize q m 0 - F : ℕ) : ℤ) / (m 0 : ℤ) = (d : ℤ) ∧
          (shiftedFieldSize q m 0 - F) / m 0 = d :=
      ⟨(shiftedFieldSize q m 0 - F) / m 0, rfl, rfl⟩
    have hsub : (shiftedFieldSize q m 0 : ℤ) - (F : ℤ) =
        ((shiftedFieldSize q m 0 - F : ℕ) : ℤ) := by omega
    rw [hsub, hd1, hd2]; omega
  · have hdiv_neg : ((shiftedFieldSize q m 0 : ℤ) - (F : ℤ)) / (m 0 : ℤ) < 0 := by
      rw [Int.ediv_lt_iff_lt_mul (by omega)]; omega
    omega

/-- **Proposition 3, recursive step ($\ell + 1$ variables)**: for $1 \le F$ and $1 \le m_i \le q$,
$|D_B(F, \ell + 1)| = \sum_{b=0}^{\lfloor (q_{\ell+1} - 1) / m_{\ell+1} \rfloor}
|D_B(\lceil F / (q_{\ell+1} - m_{\ell+1} b) \rceil, \ell)|$. -/
theorem card_betterBoxDB_succ {q ℓ F : ℕ} {m : Fin (ℓ + 1) → ℕ} (hF : 1 ≤ F) (hm : ∀ i, 1 ≤ m i)
    (hmq : ∀ i, m i ≤ q) :
    #(betterBoxDB q m F) =
      ∑ b ∈ Finset.range ((shiftedFieldSize q m (Fin.last ℓ) - 1) / m (Fin.last ℓ) + 1),
        #(betterBoxDB q (Fin.init m)
          ((F + (shiftedFieldSize q m (Fin.last ℓ) - m (Fin.last ℓ) * b) - 1) /
            (shiftedFieldSize q m (Fin.last ℓ) - m (Fin.last ℓ) * b))) := by
  classical
  let qL := shiftedFieldSize q m (Fin.last ℓ); let mL := m (Fin.last ℓ)
  let B := Finset.range ((qL - 1) / mL + 1)
  let F' (b : ℕ) : ℕ := (F + (qL - mL * b) - 1) / (qL - mL * b)
  let fiber (b : ℕ) : Finset (Fin (ℓ + 1) → ℕ) :=
    (betterBoxDB q (Fin.init m) (F' b)).image (fun u ↦ Fin.snoc u (mL * b))
  have hm_init : ∀ i : Fin ℓ, 1 ≤ Fin.init m i := fun i ↦ hm i.castSucc
  have hmq_init : ∀ i : Fin ℓ, Fin.init m i ≤ q := fun i ↦ hmq i.castSucc
  have hD_pos : ∀ b ∈ B, 1 ≤ qL - mL * b := by
    intro b hb; have hb_le : b ≤ (qL - 1) / mL := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hmul : mL * b ≤ qL - 1 := by
      rw [mul_comm]; exact (Nat.le_div_iff_mul_le (hm (Fin.last ℓ))).mp hb_le
    have hqL : 1 ≤ qL := by have := hmq (Fin.last ℓ); dsimp [qL, shiftedFieldSize]; omega
    omega
  have hbiUnion : betterBoxDB q m F = B.biUnion fiber := by
    ext v; rw [Finset.mem_biUnion, mem_betterBoxDB_iff_of_pos hF hm hmq]; constructor
    · rintro ⟨k, rfl, hprod⟩
      let b := k (Fin.last ℓ); rw [Fin.prod_univ_castSucc] at hprod
      have hD : 1 ≤ qL - mL * b := by
        by_contra h0; have hzero : qL - mL * b = 0 := by omega
        change F ≤ (∏ i : Fin ℓ, _) * (qL - mL * b) at hprod; rw [hzero, mul_zero] at hprod; omega
      have hb_mem : b ∈ B := by
        rw [Finset.mem_range, Nat.lt_succ_iff, Nat.le_div_iff_mul_le (hm (Fin.last ℓ)), mul_comm]
        change mL * b ≤ qL - 1; omega
      have hF'_pos : 1 ≤ F' b := one_le_ceilDiv hF hD
      refine ⟨b, hb_mem, Finset.mem_image.mpr ⟨starProd (Fin.init m) (Fin.init k), ?_, ?_⟩⟩
      · rw [mem_betterBoxDB_iff_of_pos hF'_pos hm_init hmq_init]
        exact ⟨Fin.init k, rfl, (ceilDiv_le_iff_le_mul hD).mpr hprod⟩
      · ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init, starProd, mL, b]
    · rintro ⟨b, hb_mem, hv⟩
      rcases Finset.mem_image.mp hv with ⟨u, hu, rfl⟩; have hD : 1 ≤ qL - mL * b := hD_pos b hb_mem
      have hF'_pos : 1 ≤ F' b := one_le_ceilDiv hF hD
      rcases (mem_betterBoxDB_iff_of_pos hF'_pos hm_init hmq_init).mp hu with ⟨k₀, rfl, hk₀⟩
      refine ⟨Fin.snoc (α := fun _ ↦ ℕ) k₀ b, ?_, ?_⟩
      · ext i; refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp [Fin.init, starProd, mL]
      · rw [Fin.prod_univ_castSucc]
        have hinit_eq : (∏ i : Fin ℓ, (shiftedFieldSize q m i.castSucc -
              m i.castSucc * Fin.snoc (α := fun _ ↦ ℕ) k₀ b i.castSucc)) =
            ∏ i : Fin ℓ, (shiftedFieldSize q (Fin.init m) i - Fin.init m i * k₀ i) :=
          Finset.prod_congr rfl fun i _ ↦ by simp [Fin.init]
        rw [hinit_eq, Fin.snoc_last]; exact (ceilDiv_le_iff_le_mul hD).mp hk₀
  rw [hbiUnion, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun b _ ↦ Finset.card_image_of_injective _ ?_
    intro u₁ u₂ heq; ext j; simpa using congrFun heq j.castSucc
  · intro b₁ _ b₂ _ hne s hs₁ hs₂ v hv; rcases Finset.mem_image.mp (hs₁ hv) with ⟨u₁, _, hu₁⟩
    rcases Finset.mem_image.mp (hs₂ hv) with ⟨u₂, _, hu₂⟩
    have hlast : mL * b₁ = mL * b₂ := by
      have h1 := congrFun hu₁ (Fin.last ℓ); have h2 := congrFun hu₂ (Fin.last ℓ)
      simp only [Fin.snoc_last] at h1 h2; exact h1.trans h2.symm
    exact absurd (Nat.eq_of_mul_eq_mul_left (hm (Fin.last ℓ)) hlast) hne

/-- When $m = (1, \ldots, 1)$ and $1 \le q$, the better-box set `betterBoxDB q (fun _ ↦ 1) F`
coincides with `hyperbolicSet q F ℓ`. -/
theorem betterBoxDB_ones_eq_hyperbolicSet {q ℓ F : ℕ} (hq : 1 ≤ q) :
    betterBoxDB q (fun _ : Fin ℓ ↦ 1) F = hyperbolicSet q F ℓ := by
  have hstar : starProd (fun _ : Fin ℓ ↦ 1) = id := by ext b i; simp [starProd]
  have hshift : ∀ i : Fin ℓ, shiftedFieldSize q (fun _ : Fin ℓ ↦ 1) i = q :=
    fun _ ↦ by simp [shiftedFieldSize, hq]
  rw [betterBoxDB_def, starProdSet_def, hstar, Finset.image_id, hyperbolicSet_def]
  ext b; simp only [Finset.mem_filter, TauCeti.mem_reducedExponents_iff, hshift, one_mul,
    pointFootprint_def]
  exact ⟨fun ⟨h1, _, h2⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h1, h2⟩⟩

/-- Pure-$\mathbb{N}$ base-case formula ($\ell = 1$) for `#(hyperbolicSet q F 1)` when $1 \le F$:
$|\mathrm{Hyp}_q(F, 1)| = q + 1 - F$. -/
theorem card_hyperbolicSet_one_nat {q F : ℕ} (hF : 1 ≤ F) : #(hyperbolicSet q F 1) = q + 1 - F := by
  by_cases hq : 1 ≤ q
  · rw [← betterBoxDB_ones_eq_hyperbolicSet hq, card_betterBoxDB_one_nat hF le_rfl hq]
    simp only [shiftedFieldSize_def]; have : q - 1 + 1 = q := by omega
    rw [this, Nat.div_one]; split_ifs <;> omega
  · have hq0 : q = 0 := by omega
    subst hq0; have hemp : hyperbolicSet 0 F 1 = ∅ := hyperbolicSet_eq_empty_of_gt (by simp; omega)
    rw [hemp, Finset.card_empty]; omega

/-- **Corollary 1, base case ($\ell = 1$)**: for
$1 \le F$, $|\mathrm{Hyp}_q(F, 1)| = \max \{0, q - F + 1\}$. -/
theorem card_hyperbolicSet_one {q F : ℕ} (hF : 1 ≤ F) :
    #(hyperbolicSet q F 1) = Int.toNat (max 0 ((q : ℤ) - (F : ℤ) + 1)) := by
  rw [card_hyperbolicSet_one_nat hF]; omega

/-- **Corollary 1, recursive step**: for $1 \le q$ and
$1 \le F$, $|\mathrm{Hyp}_q(F, \ell + 1)| = \sum_{i=1}^q |\mathrm{Hyp}_q(\lceil F / i \rceil,
\ell)|$. -/
theorem card_hyperbolicSet_succ {q ℓ F : ℕ} (hq : 1 ≤ q) (hF : 1 ≤ F) :
    #(hyperbolicSet q F (ℓ + 1)) =
      ∑ i ∈ Finset.Icc 1 q, #(hyperbolicSet q ((F + i - 1) / i) ℓ) := by
  rw [← betterBoxDB_ones_eq_hyperbolicSet hq,
    card_betterBoxDB_succ hF (fun _ ↦ le_rfl) (fun _ ↦ hq)]
  have hshift : shiftedFieldSize q (fun _ : Fin (ℓ + 1) ↦ 1) (Fin.last ℓ) = q := by
    simp [shiftedFieldSize, hq]
  have hrange : (shiftedFieldSize q (fun _ : Fin (ℓ + 1) ↦ 1) (Fin.last ℓ) - 1) / 1 + 1 = q := by
    rw [hshift]; omega
  have hinit : Fin.init (fun _ : Fin (ℓ + 1) ↦ (1 : ℕ)) = (fun _ : Fin ℓ ↦ 1) := rfl
  rw [hrange]
  refine Finset.sum_bij (fun b _ ↦ q - b) ?_ ?_ ?_ ?_
  · intro b hb; have := Finset.mem_range.mp hb; rw [Finset.mem_Icc]; omega
  · intro b₁ hb₁ b₂ hb₂ heq
    have := Finset.mem_range.mp hb₁; have := Finset.mem_range.mp hb₂; omega
  · intro i hi; rcases Finset.mem_Icc.mp hi with ⟨hi1, hiq⟩
    exact ⟨q - i, Finset.mem_range.mpr (by omega), by omega⟩
  · intro b _; rw [hinit, betterBoxDB_ones_eq_hyperbolicSet hq, hshift, one_mul]

/-- **Corollary 2, better box ($\ell = 2$)**: for $1 \le F$ and $1 \le m_i \le q$,
$|D_B(F, 2)| = \sum_{b=0}^{\lfloor (q_1 - 1)/m_1 \rfloor} \max(0, \lfloor (q_0 -
\lceil F / (q_1 - m_1 b) \rceil) / m_0 \rfloor + 1)$. -/
theorem card_betterBoxDB_two {q F : ℕ} {m : Fin 2 → ℕ} (hF : 1 ≤ F) (hm : ∀ i, 1 ≤ m i)
    (hmq : ∀ i, m i ≤ q) :
    #(betterBoxDB q m F) = ∑ b ∈ Finset.range ((shiftedFieldSize q m 1 - 1) / m 1 + 1),
      Int.toNat (max 0 (((shiftedFieldSize q m 0 : ℤ) -
        (((F + (shiftedFieldSize q m 1 - m 1 * b) - 1) /
          (shiftedFieldSize q m 1 - m 1 * b) : ℕ) : ℤ)) / (m 0 : ℤ) + 1)) := by
  rw [card_betterBoxDB_succ hF hm hmq]; have hlast : (Fin.last 1 : Fin 2) = 1 := rfl; rw [hlast]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb_le : b ≤ (shiftedFieldSize q m 1 - 1) / m 1 :=
    Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
  have hmul : m 1 * b ≤ shiftedFieldSize q m 1 - 1 := by
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le (hm 1)).mp hb_le
  have hq1 : 1 ≤ shiftedFieldSize q m 1 := by have := hmq 1; rw [shiftedFieldSize_def]; omega
  have hD : 1 ≤ shiftedFieldSize q m 1 - m 1 * b := by omega
  have hF'_pos : 1 ≤ (F + (shiftedFieldSize q m 1 - m 1 * b) - 1) /
      (shiftedFieldSize q m 1 - m 1 * b) := one_le_ceilDiv hF hD
  rw [card_betterBoxDB_one hF'_pos (hm 0) (hmq 0)]; rfl

/-- Pure-$\mathbb{N}$ two-variable ($\ell = 2$) cardinality formula for `hyperbolicSet q F 2` when
$1 \le q$ and $1 \le F$: $|\mathrm{Hyp}_q(F, 2)| = \sum_{k=1}^q (q + 1 - \lceil F / k \rceil)$. -/
theorem card_hyperbolicSet_two_nat {q F : ℕ} (hq : 1 ≤ q) (hF : 1 ≤ F) :
    #(hyperbolicSet q F 2) = ∑ k ∈ Finset.Icc 1 q, (q + 1 - (F + k - 1) / k) := by
  rw [card_hyperbolicSet_succ hq hF]
  exact Finset.sum_congr rfl fun k hk ↦
    card_hyperbolicSet_one_nat (one_le_ceilDiv hF (Finset.mem_Icc.mp hk).1)

/-- **Corollary 2, hyperbolic set ($\ell = 2$)**: for $1 \le q$ and $1 \le F$,
$|\mathrm{Hyp}_q(F, 2)| = \sum_{k=1}^q \max \{0, q - \lceil F / k \rceil + 1\}$. -/
theorem card_hyperbolicSet_two {q F : ℕ} (hq : 1 ≤ q) (hF : 1 ≤ F) :
    #(hyperbolicSet q F 2) =
      ∑ k ∈ Finset.Icc 1 q, Int.toNat (max 0 ((q : ℤ) - (((F + k - 1) / k : ℕ) : ℤ) + 1)) := by
  rw [card_hyperbolicSet_succ hq hF]
  exact Finset.sum_congr rfl fun k hk ↦
    card_hyperbolicSet_one (one_le_ceilDiv hF (Finset.mem_Icc.mp hk).1)

/-! ### Part 3. Separation of Variables (Construction 3), Remark 7, Prop 4, and Reed–Muller -/

/-- The left exponent set $D_A = \{(a_1, \ldots, a_{m'}, 0, \ldots, 0) \mid a \in
\mathrm{Hyp}_q(F_A, m')\}$ of Construction 3 (Separation of variables). -/
def varSepDA (q m' n' FA : ℕ) : Finset (Fin (m' + n') → ℕ) :=
  (hyperbolicSet q FA m').image (fun a ↦ Fin.append a (0 : Fin n' → ℕ))

/-- Definitional formula for `varSepDA`. -/
theorem varSepDA_def (q m' n' FA : ℕ) :
    varSepDA q m' n' FA =
      (hyperbolicSet q FA m').image (fun a ↦ Fin.append a (0 : Fin n' → ℕ)) := (rfl)

/-- Membership in `varSepDA q m' n' FA`. -/
@[simp, grind =]
theorem mem_varSepDA_iff {q m' n' FA : ℕ} {v : Fin (m' + n') → ℕ} :
    v ∈ varSepDA q m' n' FA ↔ ∃ a ∈ hyperbolicSet q FA m', Fin.append a (0 : Fin n' → ℕ) = v := by
  simp [varSepDA]

/-- The right exponent set $D_B = \{(0, \ldots, 0, b_1, \ldots, b_{n'}) \mid b \in
\mathrm{Hyp}_q(F_B, n')\}$ of Construction 3 (Separation of variables). -/
def varSepDB (q m' n' FB : ℕ) : Finset (Fin (m' + n') → ℕ) :=
  (hyperbolicSet q FB n').image (fun b ↦ Fin.append (0 : Fin m' → ℕ) b)

/-- Definitional formula for `varSepDB`. -/
theorem varSepDB_def (q m' n' FB : ℕ) :
    varSepDB q m' n' FB =
      (hyperbolicSet q FB n').image (fun b ↦ Fin.append (0 : Fin m' → ℕ) b) := (rfl)

/-- Membership in `varSepDB q m' n' FB`. -/
@[simp, grind =]
theorem mem_varSepDB_iff {q m' n' FB : ℕ} {v : Fin (m' + n') → ℕ} :
    v ∈ varSepDB q m' n' FB ↔
      ∃ b ∈ hyperbolicSet q FB n', Fin.append (0 : Fin m' → ℕ) b = v := by
  simp [varSepDB]

private lemma append_eq_iff {m' n' : ℕ} {a₁ a₂ : Fin m' → ℕ} {b₁ b₂ : Fin n' → ℕ}
    (heq : Fin.append a₁ b₁ = Fin.append a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ :=
  ⟨funext fun i ↦ by simpa [Fin.append_left] using congrFun heq (Fin.castAdd n' i),
    funext fun j ↦ by simpa [Fin.append_right] using congrFun heq (Fin.natAdd m' j)⟩

private lemma append_zero_add_zero_append {m' n' : ℕ} (a : Fin m' → ℕ) (b : Fin n' → ℕ) :
    Fin.append a (0 : Fin n' → ℕ) + Fin.append (0 : Fin m' → ℕ) b = Fin.append a b := by
  ext i
  refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i <;>
    simp [Fin.append_left, Fin.append_right]

/-- The point footprint of a concatenated tuple `Fin.append a b` is the product of the point
footprints of $a$ and $b$. -/
@[simp]
theorem pointFootprint_append (q : ℕ) {m' n' : ℕ} (a : Fin m' → ℕ) (b : Fin n' → ℕ) :
    pointFootprint q (Fin.append a b) = pointFootprint q a * pointFootprint q b := by
  rw [pointFootprint_def, Fin.prod_univ_add, pointFootprint_def, pointFootprint_def]
  congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ by simp [Fin.append_left]
  · exact Finset.prod_congr rfl fun j _ ↦ by simp [Fin.append_right]

/-- The cardinality of `varSepDA q m' n' FA` equals `#(hyperbolicSet q FA m')`. -/
@[simp]
theorem card_varSepDA (q m' n' FA : ℕ) : #(varSepDA q m' n' FA) = #(hyperbolicSet q FA m') := by
  rw [varSepDA_def]
  exact Finset.card_image_of_injective _ fun _ _ heq ↦ (append_eq_iff heq).1

/-- The cardinality of `varSepDB q m' n' FB` equals `#(hyperbolicSet q FB n')`. -/
@[simp]
theorem card_varSepDB (q m' n' FB : ℕ) : #(varSepDB q m' n' FB) = #(hyperbolicSet q FB n') := by
  rw [varSepDB_def]
  exact Finset.card_image_of_injective _ fun _ _ heq ↦ (append_eq_iff heq).2

private lemma varSep_add_lt {q m' n' FA FB : ℕ} {u v : Fin (m' + n') → ℕ}
    (hu : u ∈ varSepDA q m' n' FA) (hv : v ∈ varSepDB q m' n' FB) (i : Fin (m' + n')) :
    (u + v) i < q := by
  rcases mem_varSepDA_iff.mp hu with ⟨a, ha, rfl⟩; rcases mem_varSepDB_iff.mp hv with ⟨b, hb, rfl⟩
  rw [append_zero_add_zero_append]
  exact Fin.addCases
    (fun j ↦ by
      rw [Fin.append_left]
      exact TauCeti.mem_reducedExponents_iff.mp (mem_hyperbolicSet_iff.mp ha).1 j)
    (fun k ↦ by
      rw [Fin.append_right]
      exact TauCeti.mem_reducedExponents_iff.mp (mem_hyperbolicSet_iff.mp hb).1 k) i

/-- The $q$-reduced Minkowski sum of `varSepDA q m' n' FA` and `varSepDB q m' n' FB` coincides with
their classical Minkowski sum. -/
theorem varSep_minkowskiSumMod_eq {q m' n' FA FB : ℕ} :
    minkowskiSumMod q (varSepDA q m' n' FA) (varSepDB q m' n' FB) =
      minkowskiSum (varSepDA q m' n' FA) (varSepDB q m' n' FB) :=
  minkowskiSumMod_eq_minkowskiSum fun _ hu _ hv i ↦ varSep_add_lt hu hv i

/-- **Construction 3**: for $1 \le q$ and any
$F_A, F_B \in \mathbb{N}$, `varSepDA q m' n' FA` and `varSepDB q m' n' FB` form a solution to
Problem 1 in $m' + n'$ variables of sizes $|\mathrm{Hyp}_q(F_A, m')|$ and
$|\mathrm{Hyp}_q(F_B, n')|$. -/
theorem varSep_isPolyCodeSolution {q m' n' FA FB : ℕ} (hq : 1 ≤ q) :
    IsPolyCodeSolution q (m' + n') #(hyperbolicSet q FA m') #(hyperbolicSet q FB n')
      (varSepDA q m' n' FA) (varSepDB q m' n' FB) := by
  rw [isPolyCodeSolution_def]
  refine ⟨?_, ?_, card_varSepDA q m' n' FA, card_varSepDB q m' n' FB, ?_⟩
  · intro u hu; rcases mem_varSepDA_iff.mp hu with ⟨a, ha, rfl⟩
    rw [TauCeti.mem_reducedExponents_iff]; intro i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
    · rw [Fin.append_left]
      exact TauCeti.mem_reducedExponents_iff.mp (mem_hyperbolicSet_iff.mp ha).1 j
    · rw [Fin.append_right]; exact hq
  · intro v hv; rcases mem_varSepDB_iff.mp hv with ⟨b, hb, rfl⟩
    rw [TauCeti.mem_reducedExponents_iff]; intro i; refine Fin.addCases (fun j ↦ ?_) (fun k ↦ ?_) i
    · rw [Fin.append_left]; exact hq
    · rw [Fin.append_right]
      exact TauCeti.mem_reducedExponents_iff.mp (mem_hyperbolicSet_iff.mp hb).1 k
  · rw [card_minkowskiSumMod_eq_mul_iff_isNonColliding, isNonColliding_def]
    intro u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ heq
    rw [reduceExpVec_add_eq_add (varSep_add_lt hu₁ hv₁),
      reduceExpVec_add_eq_add (varSep_add_lt hu₂ hv₂)] at heq
    rcases mem_varSepDA_iff.mp hu₁ with ⟨a₁, _, rfl⟩
    rcases mem_varSepDA_iff.mp hu₂ with ⟨a₂, _, rfl⟩
    rcases mem_varSepDB_iff.mp hv₁ with ⟨b₁, _, rfl⟩
    rcases mem_varSepDB_iff.mp hv₂ with ⟨b₂, _, rfl⟩
    rw [append_zero_add_zero_append, append_zero_add_zero_append] at heq
    rcases append_eq_iff heq with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩

/-- When `hyperbolicSet q FA m'` and `hyperbolicSet q FB n'` are nonempty, the footprint of the
separation-of-variables Minkowski sum factors as the product of the footprints of the two
hyperbolic sets. -/
theorem varSep_setFootprint_eq_mul {q m' n' FA FB : ℕ} (hA : (hyperbolicSet q FA m').Nonempty)
    (hB : (hyperbolicSet q FB n').Nonempty) :
    setFootprint q (minkowskiSum (varSepDA q m' n' FA) (varSepDB q m' n' FB)) =
      setFootprint q (hyperbolicSet q FA m') * setFootprint q (hyperbolicSet q FB n') := by
  have hsum_ne : (minkowskiSum (varSepDA q m' n' FA) (varSepDB q m' n' FB)).Nonempty :=
    minkowskiSum_nonempty (hA.image _) (hB.image _)
  refine le_antisymm ?_ ?_
  · obtain ⟨a₀, ha₀, hminA⟩ := Finset.exists_mem_eq_inf' hA (pointFootprint q)
    obtain ⟨b₀, hb₀, hminB⟩ := Finset.exists_mem_eq_inf' hB (pointFootprint q)
    have hmem : Fin.append a₀ b₀ ∈ minkowskiSum (varSepDA q m' n' FA) (varSepDB q m' n' FB) :=
      mem_minkowskiSum_iff.mpr ⟨Fin.append a₀ 0, mem_varSepDA_iff.mpr ⟨a₀, ha₀, rfl⟩,
        Fin.append 0 b₀, mem_varSepDB_iff.mpr ⟨b₀, hb₀, rfl⟩,
        append_zero_add_zero_append a₀ b₀⟩
    have hle := setFootprint_le_pointFootprint (q := q) hmem
    rw [pointFootprint_append, ← hminA, ← hminB,
      ← setFootprint_of_nonempty hA, ← setFootprint_of_nonempty hB] at hle
    exact hle
  · rw [le_setFootprint_iff hsum_ne]; intro c hc
    rcases mem_minkowskiSum_iff.mp hc with ⟨u, hu, v, hv, rfl⟩
    rcases mem_varSepDA_iff.mp hu with ⟨a, ha, rfl⟩; rcases mem_varSepDB_iff.mp hv with ⟨b, hb, rfl⟩
    rw [append_zero_add_zero_append, pointFootprint_append]
    exact Nat.mul_le_mul (setFootprint_le_pointFootprint ha) (setFootprint_le_pointFootprint hb)

/-- When `hyperbolicSet q FA m'` and `hyperbolicSet q FB n'` are nonempty, the footprint of the
separation-of-variables construction is at least $F_A F_B$, and its recovery threshold is at most
$q^{m' + n'} - F_A F_B + 1$. -/
theorem varSep_setFootprint_ge {q m' n' FA FB : ℕ} (hA : (hyperbolicSet q FA m').Nonempty)
    (hB : (hyperbolicSet q FB n').Nonempty) :
    FA * FB ≤ setFootprint q (minkowskiSum (varSepDA q m' n' FA) (varSepDB q m' n' FB)) ∧
      recoveryThreshold q (m' + n') (minkowskiSum (varSepDA q m' n' FA) (varSepDB q m' n' FB)) ≤
        q ^ (m' + n') - FA * FB + 1 := by
  rw [recoveryThreshold_def, varSep_setFootprint_eq_mul hA hB]
  have h1 := (le_setFootprint_iff hA).mpr fun _ ha ↦ (mem_hyperbolicSet_iff.mp ha).2
  have h2 := (le_setFootprint_iff hB).mpr fun _ hb ↦ (mem_hyperbolicSet_iff.mp hb).2
  have := Nat.mul_le_mul h1 h2; exact ⟨this, by omega⟩

/-- **Remark 7, part 1**: over any $q \ge 2$ and $\ell$ variables, every
solution $(D_A, D_B)$ to Problem 1 satisfies $m n \le q^\ell$; in particular, for $q = 2$ and
$\ell = 2$, $m n \le 4$. -/
theorem mul_le_pow_of_isPolyCodeSolution {q ℓ m n : ℕ} {DA DB : Finset (Fin ℓ → ℕ)} (hq : 2 ≤ q)
    (hsol : IsPolyCodeSolution q ℓ m n DA DB) : m * n ≤ q ^ ℓ := by
  rw [isPolyCodeSolution_def] at hsol
  rcases hsol with ⟨hA, hB, rfl, rfl, hsum⟩
  rw [← hsum]
  exact (Finset.card_le_card (minkowskiSumMod_subset_reducedExponents hq hA hB)).trans_eq
    (TauCeti.card_reducedExponents q ℓ)

/-- **Remark 7, part 2**: over $q = 2$, any nonempty box `boxPolyDA m`
with $m \in \mathbb{N}_{<2}^\ell$ forces $m = (1, \ldots, 1)$, `boxPolyDA m = {0}`, and
`#(boxPolyDA m) = 1`. -/
theorem boxPolyDA_two_eq_singleton {ℓ : ℕ} {m : Fin ℓ → ℕ} (hm : m ∈ TauCeti.reducedExponents 2 ℓ)
    (hne : (boxPolyDA m).Nonempty) :
    m = (fun _ ↦ 1) ∧ boxPolyDA m = {0} ∧ #(boxPolyDA m) = 1 := by
  have hm_pos : ∀ i, 1 ≤ m i := boxSet_nonempty_iff.mp hne
  have hm_eq : m = fun _ ↦ 1 := funext fun i ↦ by
    have := TauCeti.mem_reducedExponents_iff.mp hm i; have := hm_pos i; omega
  have hbox_eq : boxPolyDA m = {0} := by
    ext a; rw [mem_boxPolyDA_iff, hm_eq, Finset.mem_singleton]
    refine ⟨fun h ↦ funext fun i ↦ by have := h i; dsimp at this; simp only [Pi.zero_apply]; omega,
      fun h ↦ by subst h; intro _; exact Nat.zero_lt_one⟩
  exact ⟨hm_eq, hbox_eq, by rw [hbox_eq, Finset.card_singleton]⟩

/-- The Hamming weight $\mathrm{wt}(a) = |\{i \in \mathrm{Fin}\, \ell \mid a_i \neq 0\}|$ of an
exponent tuple $a \in \mathbb{N}^\ell$. -/
def expWeight {ℓ : ℕ} (a : Fin ℓ → ℕ) : ℕ := #(Finset.univ.filter (fun i : Fin ℓ ↦ a i ≠ 0))

/-- Definitional formula for `expWeight`. -/
theorem expWeight_def {ℓ : ℕ} (a : Fin ℓ → ℕ) :
    expWeight a = #(Finset.univ.filter (fun i : Fin ℓ ↦ a i ≠ 0)) := (rfl)

/-- Every exponent tuple $a \in \mathbb{N}^\ell$ has Hamming weight at most $\ell$. -/
theorem expWeight_le {ℓ : ℕ} (a : Fin ℓ → ℕ) : expWeight a ≤ ℓ :=
  (Finset.card_filter_le _ _).trans_eq (by simp)

/-- For any binary exponent tuple $a \in \{0, 1\}^\ell$, the coordinate sum $\sum_{i=1}^\ell a_i$
coincides with the Hamming weight `expWeight a`. -/
theorem sum_eq_expWeight_of_mem_reducedExponents_two {ℓ : ℕ} {a : Fin ℓ → ℕ}
    (ha : a ∈ TauCeti.reducedExponents 2 ℓ) : ∑ i : Fin ℓ, a i = expWeight a := by
  rw [expWeight_def, Finset.card_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have := TauCeti.mem_reducedExponents_iff.mp ha i; split_ifs <;> omega

/-- For any binary exponent tuple $a \in \{0, 1\}^\ell$, the point footprint at $q = 2$ equals
$2^{\ell - \mathrm{wt}(a)}$. -/
theorem pointFootprint_two_eq {ℓ : ℕ} {a : Fin ℓ → ℕ} (ha : a ∈ TauCeti.reducedExponents 2 ℓ) :
    pointFootprint 2 a = 2 ^ (ℓ - expWeight a) := by
  rw [pointFootprint_def,
    ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin ℓ ↦ a i ≠ 0)]
  have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ a i ≠ 0), (2 - a i) = 1 :=
    Finset.prod_eq_one fun i hi ↦ by
      have := (Finset.mem_filter.mp hi).2; have := TauCeti.mem_reducedExponents_iff.mp ha i; omega
  have hcongr : ∏ i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ ¬ a i ≠ 0), (2 - a i) =
      ∏ _i ∈ Finset.univ.filter (fun i : Fin ℓ ↦ ¬ a i ≠ 0), 2 :=
    Finset.prod_congr rfl fun i hi ↦ by
      have : a i = 0 := Classical.not_not.mp (Finset.mem_filter.mp hi).2; omega
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin ℓ)))
    (p := fun i : Fin ℓ ↦ a i ≠ 0)
  rw [Finset.card_univ, Fintype.card_fin, ← expWeight_def] at hcard
  have hcard_not : #(Finset.univ.filter (fun i : Fin ℓ ↦ ¬ a i ≠ 0)) = ℓ - expWeight a := by omega
  rw [h1, hcongr, Finset.prod_const, hcard_not, one_mul]

/-- For $F \le 2^\ell$, the binary hyperbolic set $\mathrm{Hyp}_2(F, \ell)$ coincides with the
degree-bounded binary exponent set
`TauCeti.reducedExponentsLE 2 ((ℓ - Nat.clog 2 F : ℕ) : ℤ) ℓ`. -/
theorem hyperbolicSet_two_eq_reducedExponentsLE {ℓ F : ℕ} (hF : F ≤ 2 ^ ℓ) :
    hyperbolicSet 2 F ℓ = TauCeti.reducedExponentsLE 2 ((ℓ - Nat.clog 2 F : ℕ) : ℤ) ℓ := by
  have hclog_le : Nat.clog 2 F ≤ ℓ := (Nat.clog_le_iff_le_pow one_lt_two).mpr hF; ext a
  rw [mem_hyperbolicSet_iff, TauCeti.mem_reducedExponentsLE_iff, ← TauCeti.mem_reducedExponents_iff]
  refine and_congr_right fun ha ↦ ?_
  rw [pointFootprint_two_eq ha, ← Nat.clog_le_iff_le_pow one_lt_two,
    ← Nat.cast_sum, Nat.cast_le, sum_eq_expWeight_of_mem_reducedExponents_two ha]
  have hwt_le : expWeight a ≤ ℓ := expWeight_le a; omega

/-- For any degree bound $r \in \mathbb{N}$, the cardinality of
`TauCeti.reducedExponentsLE 2 (r : ℤ) ℓ` is $\sum_{i=0}^r \binom{\ell}{i}$. -/
theorem card_reducedExponentsLE_two (ℓ r : ℕ) :
    #(TauCeti.reducedExponentsLE 2 (r : ℤ) ℓ) = ∑ i ∈ Finset.range (r + 1), ℓ.choose i := by
  have hpart : TauCeti.reducedExponentsLE 2 (r : ℤ) ℓ =
      (Finset.range (r + 1)).biUnion (fun i ↦ TauCeti.reducedExponentsOfSum 2 ℓ i) := by
    ext a; simp only [TauCeti.mem_reducedExponentsLE_iff, Finset.mem_biUnion, Finset.mem_range,
      TauCeti.mem_reducedExponentsOfSum_iff, ← Nat.cast_sum, Nat.cast_le, Nat.lt_succ_iff]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨∑ j, a j, h2, h1, rfl⟩, fun ⟨i, hi, h1, h2⟩ ↦ ⟨h1, h2.symm ▸ hi⟩⟩
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [TauCeti.reducedExponentsOfSum_eq_boundedWeakCompositions (by decide),
      Combinatorics.card_boundedWeakCompositions_const_one, Fintype.card_fin]
  · intro i₁ _ i₂ _ hne s hs₁ hs₂ a ha
    exact absurd ((TauCeti.mem_reducedExponentsOfSum_iff.mp (hs₁ ha)).2.symm.trans
      (TauCeti.mem_reducedExponentsOfSum_iff.mp (hs₂ ha)).2) hne

/-- **Proposition 4**: for $F \le 2^\ell$,
$|\mathrm{Hyp}_2(F, \ell)| = \sum_{i=0}^{\ell - \lceil \log_2 F \rceil} \binom{\ell}{i}$. -/
theorem card_hyperbolicSet_two_field {ℓ F : ℕ} (hF : F ≤ 2 ^ ℓ) :
    #(hyperbolicSet 2 F ℓ) = ∑ i ∈ Finset.range (ℓ - Nat.clog 2 F + 1), ℓ.choose i := by
  rw [hyperbolicSet_two_eq_reducedExponentsLE hF, card_reducedExponentsLE_two]

/-- **Proposition 4 (all thresholds $F \in \mathbb{N}$)**: if $F \le 2^\ell$,
$|\mathrm{Hyp}_2(F, \ell)| = \sum_{i=0}^{\ell - \lceil \log_2 F \rceil} \binom{\ell}{i}$, and if
$2^\ell < F$, then $|\mathrm{Hyp}_2(F, \ell)| = 0$. -/
theorem card_hyperbolicSet_two_all (ℓ F : ℕ) :
    #(hyperbolicSet 2 F ℓ) =
      if F ≤ 2 ^ ℓ then ∑ i ∈ Finset.range (ℓ - Nat.clog 2 F + 1), ℓ.choose i else 0 := by
  split_ifs with hF
  · exact card_hyperbolicSet_two_field hF
  · rw [hyperbolicSet_eq_empty_of_gt (lt_of_not_ge hF), Finset.card_empty]

/-- Over $q = 2$, any threshold $F$ satisfies a fast evaluation for `polyBoundXi 2 ℓ m n` via
binomial sums: if $r \le \ell$, $1 \le m n \le \sum_{i=0}^r \binom{\ell}{i}$, and either $r = 0$
or $\sum_{i=0}^{r - 1} \binom{\ell}{i} < m n$, then $\xi(2, \ell, m, n) = 2^{\ell - r}$. -/
theorem polyBoundXi_two_eq_pow_of_bounds {ℓ m n r : ℕ} (hr : r ≤ ℓ) (hpos : 1 ≤ m * n)
    (hle : m * n ≤ ∑ i ∈ Finset.range (r + 1), ℓ.choose i)
    (hgt : r = 0 ∨ ∑ i ∈ Finset.range r, ℓ.choose i < m * n) :
    polyBoundXi 2 ℓ m n = 2 ^ (ℓ - r) := by
  have hpow_le : 2 ^ (ℓ - r) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) (Nat.sub_le ℓ r)
  have hcard_le : m * n ≤ #(hyperbolicSet 2 (2 ^ (ℓ - r)) ℓ) := by
    rw [card_hyperbolicSet_two_field hpow_le, Nat.clog_pow _ _ one_lt_two,
      Nat.sub_sub_self hr]; exact hle
  refine polyBoundXi_eq_of_card hpow_le hcard_le ?_
  by_cases hr0 : r = 0
  · subst hr0; simp only [Nat.sub_zero]
    rw [hyperbolicSet_eq_empty_of_gt (by omega), Finset.card_empty]; exact hpos
  · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
    have hgt' : ∑ i ∈ Finset.range r, ℓ.choose i < m * n := hgt.resolve_left hr0
    have hF1_le : 2 ^ (ℓ - r) + 1 ≤ 2 ^ (ℓ - r + 1) := by
      have h1 : 1 ≤ 2 ^ (ℓ - r) := Nat.one_le_pow _ _ (by decide)
      rw [Nat.pow_succ]; omega
    have hsub_anti : hyperbolicSet 2 (2 ^ (ℓ - r) + 1) ℓ ⊆
        hyperbolicSet 2 (2 ^ (ℓ - r + 1)) ℓ := by
      intro a ha; rcases mem_hyperbolicSet_iff.mp ha with ⟨ha_red, ha_fp⟩
      rw [mem_hyperbolicSet_iff]; refine ⟨ha_red, ?_⟩
      rw [pointFootprint_two_eq ha_red] at ha_fp ⊢
      by_contra hlt; push Not at hlt
      have hpow_le' : 2 ^ (ℓ - expWeight a) ≤ 2 ^ (ℓ - r) := by
        have hexp_le : ℓ - expWeight a ≤ ℓ - r := by
          have : ℓ - expWeight a < ℓ - r + 1 :=
            (Nat.pow_lt_pow_iff_right one_lt_two).mp hlt
          omega
        exact Nat.pow_le_pow_right (by decide) hexp_le
      omega
    refine lt_of_le_of_lt (Finset.card_le_card hsub_anti) ?_
    have hexp_le : ℓ - r + 1 ≤ ℓ := by omega
    have hpow1_le : 2 ^ (ℓ - r + 1) ≤ 2 ^ ℓ := Nat.pow_le_pow_right (by decide) hexp_le
    rw [card_hyperbolicSet_two_field hpow1_le, Nat.clog_pow _ _ one_lt_two]
    have hidx : ℓ - (ℓ - r + 1) + 1 = r := by omega
    rw [hidx]; exact hgt'

/-- **Section 3.3 Remark (`main.tex` lines 411–413) over any field $F$ with $|F| = 2$**: for
$F \le 2^\ell$, the evaluation code spanned by monomials with exponents in $\mathrm{Hyp}_2(F, \ell)$
coincides with the binary Reed–Muller code $\mathcal{R}_F(\ell - \lceil \log_2 F \rceil, \ell)$. -/
theorem reedMullerCode_eq_hyperbolicSet_span (F : Type*) [Field F] [Fintype F]
    (hF2 : Fintype.card F = 2) {ℓ t : ℕ} (ht : t ≤ 2 ^ ℓ) :
    TauCeti.reedMullerCode F ((ℓ - Nat.clog 2 t : ℕ) : ℤ) ℓ =
      Submodule.span F (TauCeti.monomialFun F '' (hyperbolicSet 2 t ℓ : Set (Fin ℓ → ℕ))) := by
  rw [TauCeti.reedMullerCode_def, hF2, hyperbolicSet_two_eq_reducedExponentsLE ht]

/-- Specialization of `reedMullerCode_eq_hyperbolicSet_span` to `ZMod 2`. -/
theorem reedMullerCode_zmod_two_eq_hyperbolicSet_span {ℓ F : ℕ} (hF : F ≤ 2 ^ ℓ) :
    TauCeti.reedMullerCode (ZMod 2) ((ℓ - Nat.clog 2 F : ℕ) : ℤ) ℓ =
      Submodule.span (ZMod 2)
        (TauCeti.monomialFun (ZMod 2) '' (hyperbolicSet 2 F ℓ : Set (Fin ℓ → ℕ))) :=
  reedMullerCode_eq_hyperbolicSet_span (ZMod 2) (ZMod.card 2) hF

/-- **Corollary 3, part 1**: for $q = 2$ and $F_A = 2^\alpha$ with $\alpha \le m'$, the left
separation-of-variables exponent set `varSepDA 2 m' n' (2 ^ α)` has cardinality
$\sum_{i=0}^{m' - \alpha} \binom{m'}{i}$. -/
theorem card_varSepDA_two_pow {m' n' α : ℕ} (hα : α ≤ m') :
    #(varSepDA 2 m' n' (2 ^ α)) = ∑ i ∈ Finset.range (m' - α + 1), m'.choose i := by
  rw [card_varSepDA, card_hyperbolicSet_two_field (Nat.pow_le_pow_right (by decide) hα),
    Nat.clog_pow _ _ one_lt_two]

/-- **Corollary 3, part 2**: for $q = 2$ and $F_B = 2^\beta$ with $\beta \le n'$, the right
separation-of-variables exponent set `varSepDB 2 m' n' (2 ^ β)` has cardinality
$\sum_{i=0}^{n' - \beta} \binom{n'}{i}$. -/
theorem card_varSepDB_two_pow {m' n' β : ℕ} (hβ : β ≤ n') :
    #(varSepDB 2 m' n' (2 ^ β)) = ∑ i ∈ Finset.range (n' - β + 1), n'.choose i := by
  rw [card_varSepDB, card_hyperbolicSet_two_field (Nat.pow_le_pow_right (by decide) hβ),
    Nat.clog_pow _ _ one_lt_two]

end Papers.arxiv_2411_19065
