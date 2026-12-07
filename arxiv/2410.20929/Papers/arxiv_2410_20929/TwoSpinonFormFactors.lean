module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Felipe Taha Sant'Ana, Hui Liu, "Two-spinon
   effects on the thermal Tonks-Girardeau gas", arXiv:2410.20929 (v4),
   https://arxiv.org/abs/2410.20929, DOI: https://doi.org/10.1088/1402-4896/ae24c1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_20929.StrongCouplingFormFactors
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Two-Spinon Dressed Form Factors and Decreasing Monotonicity Theorem

Formalization of Section 4 (`The two-spinon program`) and Subsection 4.1
(`Decreasing form factors`, `main.tex:311–430`) of Sant'Ana and Liu (`arXiv:2410.20929v4`):

- Two-spinon dressed form factor $F_m$ (`twoSpinonDressedFormFactor`), prefactor $\Omega(N, L)$
  (`twoSpinonPrefactor` and unadjusted `main.tex:325` `twoSpinonPrefactorPaper`), and the `m = 0`
  equivalence with `tonksGirardeauFormFactorSq`.
- Exact form-factor recurrence $F_{m+1}$ and ratio $F_{m+1} / F_m$ (`main.tex:346–354`).
- Repaired symmetric discretization hole-product bound (`holeMidpointRatio` $\le 1/2$, and
  $\le 1/4$ at interior holes) for strictly increasing $\boldsymbol{\bar{\mu}}$, plus its uniform
  grid closed form.
- Repaired monotonicity theorems $F_{m+1} < F_m$ (`twoSpinonDressedFormFactor_one_lt_zero`,
  `twoSpinonDressedFormFactor_succ_lt`) and the $p_{m+3} \to \pm\infty$ asymptotic limit
  (`twoSpinonDressedFormFactor_succ_lt_eventually`).

All declarations are proved using standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2410_20929

open Filter Topology
open scoped BigOperators

/-! ### 1. Dot-Product Denominators, Prefactor, and Two-Spinon Dressed Form Factors -/

/-- Squared dot product $\Dprod_j (a_j - h)^2$, omitting indices where $a_j = h$
(`main.tex:321`). -/
def dotProdDiff {n : ℕ} (a : Fin n → ℝ) (h : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j ↦ a j ≠ h), (a j - h) ^ 2

/-- Unapplied defining equation for `dotProdDiff`. -/
theorem dotProdDiff_def :
    @dotProdDiff = fun {n : ℕ} (a : Fin n → ℝ) (h : ℝ) ↦
      ∏ j ∈ Finset.univ.filter (fun j ↦ a j ≠ h), (a j - h) ^ 2 := by
  ext n a h; simp [dotProdDiff]

/-- Evaluation of `dotProdDiff`. -/
@[simp]
theorem dotProdDiff_apply {n : ℕ} (a : Fin n → ℝ) (h : ℝ) :
    dotProdDiff a h = ∏ j ∈ Finset.univ.filter (fun j ↦ a j ≠ h), (a j - h) ^ 2 := by
  simp [dotProdDiff]

/-- `dotProdDiff` is strictly positive for all `a` and `h` since potential zeros are omitted. -/
theorem dotProdDiff_pos {n : ℕ} (a : Fin n → ℝ) (h : ℝ) : 0 < dotProdDiff a h := by
  rw [dotProdDiff_apply]
  exact Finset.prod_pos fun j hj ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr (Finset.mem_filter.mp hj).2)

/-- `dotProdDiff` is nonzero for all `a` and `h`. -/
theorem dotProdDiff_ne_zero {n : ℕ} (a : Fin n → ℝ) (h : ℝ) : dotProdDiff a h ≠ 0 :=
  (dotProdDiff_pos a h).ne'

/-- When `a` is injective and `h = a idx`, `dotProdDiff` omits exactly index `idx`. -/
theorem dotProdDiff_at_idx {n : ℕ} {a : Fin n → ℝ} (ha : Function.Injective a) (idx : Fin n) :
    dotProdDiff a (a idx) = ∏ j ∈ Finset.univ.erase idx, (a j - a idx) ^ 2 := by
  rw [dotProdDiff_apply]; congr 1; ext j; simp [ha.ne_iff]

/-- Signed dot product $\Dprod_{j \ne \mathrm{idx}} (a_j - a_{\mathrm{idx}})$ omitting `idx`. -/
def dotProdSigned {n : ℕ} (a : Fin n → ℝ) (idx : Fin n) : ℝ :=
  ∏ j ∈ Finset.univ.erase idx, (a j - a idx)

/-- Unapplied defining equation for `dotProdSigned`. -/
theorem dotProdSigned_def :
    @dotProdSigned = fun {n : ℕ} (a : Fin n → ℝ) (idx : Fin n) ↦
      ∏ j ∈ Finset.univ.erase idx, (a j - a idx) := by
  ext n a idx; simp [dotProdSigned]

/-- Evaluation of `dotProdSigned`. -/
@[simp]
theorem dotProdSigned_apply {n : ℕ} (a : Fin n → ℝ) (idx : Fin n) :
    dotProdSigned a idx = ∏ j ∈ Finset.univ.erase idx, (a j - a idx) := by
  simp [dotProdSigned]

/-- For injective `a`, `(dotProdSigned a idx) ^ 2 = dotProdDiff a (a idx)`. -/
theorem dotProdSigned_sq {n : ℕ} {a : Fin n → ℝ} (ha : Function.Injective a) (idx : Fin n) :
    dotProdSigned a idx ^ 2 = dotProdDiff a (a idx) := by
  rw [dotProdSigned_apply, dotProdDiff_at_idx ha idx, Finset.prod_pow]

/-- For injective `a`, `dotProdSigned a idx` is nonzero. -/
theorem dotProdSigned_ne_zero {n : ℕ} {a : Fin n → ℝ} (ha : Function.Injective a) (idx : Fin n) :
    dotProdSigned a idx ≠ 0 := by
  rw [dotProdSigned_apply]
  exact Finset.prod_ne_zero_iff.mpr fun j hj ↦ sub_ne_zero.mpr (ha.ne (Finset.mem_erase.mp hj).1)

/-- Corrected two-spinon prefactor $\Omega(N, L)$ consistent with `tonksGirardeauFormFactorSq`. -/
def twoSpinonPrefactor {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (L : ℝ) : ℝ :=
  (2 : ℝ) ^ (2 * (N - 1)) / L ^ (2 * N - 1) *
    ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
      (∏ j : Fin (N + 1), ∏ k ∈ Finset.Iio j, (barmu j - barmu k) ^ 2) /
      (∏ j : Fin N, ∏ k : Fin (N + 1), (lam j - barmu k) ^ 2))

/-- Unapplied defining equation for `twoSpinonPrefactor`. -/
theorem twoSpinonPrefactor_def :
    @twoSpinonPrefactor = fun {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (L : ℝ) ↦
      (2 : ℝ) ^ (2 * (N - 1)) / L ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
          (∏ j : Fin (N + 1), ∏ k ∈ Finset.Iio j, (barmu j - barmu k) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N + 1), (lam j - barmu k) ^ 2)) := by
  ext N barmu lam L; simp [twoSpinonPrefactor]

/-- Evaluation of `twoSpinonPrefactor`. -/
@[simp]
theorem twoSpinonPrefactor_apply {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (L : ℝ) :
    twoSpinonPrefactor barmu lam L =
      (2 : ℝ) ^ (2 * (N - 1)) / L ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
          (∏ j : Fin (N + 1), ∏ k ∈ Finset.Iio j, (barmu j - barmu k) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N + 1), (lam j - barmu k) ^ 2)) := by
  simp [twoSpinonPrefactor]

/-- Unadjusted prefactor written in `main.tex:325` of `arXiv:2410.20929v4` with
$(2/L)^{2N-1}$. -/
def twoSpinonPrefactorPaper {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (L : ℝ) : ℝ :=
  (2 / L) ^ (2 * N - 1) *
    ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
      (∏ j : Fin (N + 1), ∏ k ∈ Finset.Iio j, (barmu j - barmu k) ^ 2) /
      (∏ j : Fin N, ∏ k : Fin (N + 1), (lam j - barmu k) ^ 2))

/-- Unapplied defining equation for `twoSpinonPrefactorPaper`. -/
theorem twoSpinonPrefactorPaper_def :
    @twoSpinonPrefactorPaper = fun {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (L : ℝ) ↦
      (2 / L) ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
          (∏ j : Fin (N + 1), ∏ k ∈ Finset.Iio j, (barmu j - barmu k) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N + 1), (lam j - barmu k) ^ 2)) := by
  ext N barmu lam L; simp [twoSpinonPrefactorPaper]

/-- Evaluation of `twoSpinonPrefactorPaper`. -/
@[simp]
theorem twoSpinonPrefactorPaper_apply {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (L : ℝ) :
    twoSpinonPrefactorPaper barmu lam L =
      (2 / L) ^ (2 * N - 1) *
        ((∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2) *
          (∏ j : Fin (N + 1), ∏ k ∈ Finset.Iio j, (barmu j - barmu k) ^ 2) /
          (∏ j : Fin N, ∏ k : Fin (N + 1), (lam j - barmu k) ^ 2)) := by
  simp [twoSpinonPrefactorPaper]

/-- For `1 ≤ N`, the unadjusted `main.tex:325` expression equals `2 * twoSpinonPrefactor`. -/
theorem twoSpinonPrefactorPaper_eq_two_mul {N : ℕ} (hN : 1 ≤ N)
    (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (L : ℝ) :
    twoSpinonPrefactorPaper barmu lam L = 2 * twoSpinonPrefactor barmu lam L := by
  have hpow : 2 * N - 1 = 2 * (N - 1) + 1 := by omega
  simp only [twoSpinonPrefactorPaper_apply, twoSpinonPrefactor_apply, div_pow, hpow, pow_succ]
  ring

/-- `twoSpinonPrefactor` is strictly positive for `0 < L` and pairwise distinct rapidities. -/
theorem twoSpinonPrefactor_pos {N : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    {L : ℝ} (hL : 0 < L) (hbarmu : Function.Injective barmu) (hlam : Function.Injective lam)
    (hdisj : ∀ j k, lam j ≠ barmu k) : 0 < twoSpinonPrefactor barmu lam L := by
  rw [twoSpinonPrefactor_apply]
  refine mul_pos (div_pos (by positivity) (by positivity)) (div_pos (mul_pos ?_ ?_) ?_)
  · exact Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦
      sq_pos_of_ne_zero (sub_ne_zero.mpr (hlam.ne (Finset.mem_Iio.mp hk).ne'))
  · exact Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k hk ↦
      sq_pos_of_ne_zero (sub_ne_zero.mpr (hbarmu.ne (Finset.mem_Iio.mp hk).ne'))
  · exact Finset.prod_pos fun j _ ↦ Finset.prod_pos fun k _ ↦
      sq_pos_of_ne_zero (sub_ne_zero.mpr (hdisj j k))

/-- Two-spinon form factor $F_m$ dressed with `m` particle-hole excitations (`main.tex:316, 336`),
parametrized by $m + 2$ holes `h` and $m$ particles `p` on top of `barmu`. -/
def twoSpinonDressedFormFactor {N m : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (L : ℝ) : ℝ :=
  twoSpinonPrefactor barmu lam L *
    (∏ l : Fin (m + 2), (∏ j : Fin N, (lam j - h l) ^ 2) / dotProdDiff barmu (h l)) *
    (∏ l : Fin m, (∏ j : Fin (N + 1), (barmu j - p l) ^ 2) / (∏ j : Fin N, (lam j - p l) ^ 2)) *
    ((∏ j : Fin (m + 2), ∏ l ∈ Finset.Iio j, (h j - h l) ^ 2) *
      (∏ j : Fin m, ∏ l ∈ Finset.Iio j, (p j - p l) ^ 2) /
      (∏ j : Fin (m + 2), ∏ l : Fin m, (h j - p l) ^ 2))

/-- Unapplied defining equation for `twoSpinonDressedFormFactor`. -/
theorem twoSpinonDressedFormFactor_def :
    @twoSpinonDressedFormFactor = fun {N m : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
        (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (L : ℝ) ↦
      twoSpinonPrefactor barmu lam L *
        (∏ l : Fin (m + 2), (∏ j : Fin N, (lam j - h l) ^ 2) / dotProdDiff barmu (h l)) *
        (∏ l : Fin m, (∏ j : Fin (N + 1), (barmu j - p l) ^ 2) /
          (∏ j : Fin N, (lam j - p l) ^ 2)) *
        ((∏ j : Fin (m + 2), ∏ l ∈ Finset.Iio j, (h j - h l) ^ 2) *
          (∏ j : Fin m, ∏ l ∈ Finset.Iio j, (p j - p l) ^ 2) /
          (∏ j : Fin (m + 2), ∏ l : Fin m, (h j - p l) ^ 2)) := by
  ext N m barmu lam h p L; simp [twoSpinonDressedFormFactor]

/-- Evaluation of `twoSpinonDressedFormFactor`. -/
@[simp]
theorem twoSpinonDressedFormFactor_apply {N m : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (L : ℝ) :
    twoSpinonDressedFormFactor barmu lam h p L =
      twoSpinonPrefactor barmu lam L *
        (∏ l : Fin (m + 2), (∏ j : Fin N, (lam j - h l) ^ 2) / dotProdDiff barmu (h l)) *
        (∏ l : Fin m, (∏ j : Fin (N + 1), (barmu j - p l) ^ 2) /
          (∏ j : Fin N, (lam j - p l) ^ 2)) *
        ((∏ j : Fin (m + 2), ∏ l ∈ Finset.Iio j, (h j - h l) ^ 2) *
          (∏ j : Fin m, ∏ l ∈ Finset.Iio j, (p j - p l) ^ 2) /
          (∏ j : Fin (m + 2), ∏ l : Fin m, (h j - p l) ^ 2)) := by
  simp [twoSpinonDressedFormFactor]

/-- `twoSpinonDressedFormFactor` is nonnegative when `0 ≤ L`. -/
theorem twoSpinonDressedFormFactor_nonneg {N m : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) {L : ℝ} (hL : 0 ≤ L) :
    0 ≤ twoSpinonDressedFormFactor barmu lam h p L := by
  rw [twoSpinonDressedFormFactor_apply, twoSpinonPrefactor_apply]
  refine mul_nonneg (mul_nonneg (mul_nonneg ?_ ?_) ?_) ?_
  · exact mul_nonneg (div_nonneg (by positivity) (pow_nonneg hL _))
      (div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
        sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
        (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
  · exact Finset.prod_nonneg fun l _ ↦
      div_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _) (dotProdDiff_pos barmu (h l)).le
  · exact Finset.prod_nonneg fun _ _ ↦ div_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  · exact div_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦
      sq_nonneg _) (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _))
      (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)

/-- Strict positivity of `twoSpinonDressedFormFactor` when `0 < L` and all rapidity families are
injective and pairwise disjoint. -/
theorem twoSpinonDressedFormFactor_pos {N m : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) {L : ℝ} (hL : 0 < L)
    (hbarmu : Function.Injective barmu) (hlam : Function.Injective lam)
    (hh : Function.Injective h) (hp : Function.Injective p)
    (hlb : ∀ j k, lam j ≠ barmu k) (hlh : ∀ j l, lam j ≠ h l)
    (hlp : ∀ j l, lam j ≠ p l) (hbp : ∀ j l, barmu j ≠ p l) (hhp : ∀ j l, h j ≠ p l) :
    0 < twoSpinonDressedFormFactor barmu lam h p L := by
  rw [twoSpinonDressedFormFactor_apply]
  refine mul_pos (mul_pos (mul_pos (twoSpinonPrefactor_pos barmu lam hL hbarmu hlam hlb) ?_) ?_) ?_
  · exact Finset.prod_pos fun l _ ↦ div_pos
      (Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr (hlh j l)))
      (dotProdDiff_pos barmu (h l))
  · exact Finset.prod_pos fun l _ ↦ div_pos
      (Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr (hbp j l)))
      (Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero (sub_ne_zero.mpr (hlp j l)))
  · refine div_pos (mul_pos ?_ ?_) ?_
    · exact Finset.prod_pos fun j _ ↦ Finset.prod_pos fun l hl ↦
        sq_pos_of_ne_zero (sub_ne_zero.mpr (hh.ne (Finset.mem_Iio.mp hl).ne'))
    · exact Finset.prod_pos fun j _ ↦ Finset.prod_pos fun l hl ↦
        sq_pos_of_ne_zero (sub_ne_zero.mpr (hp.ne (Finset.mem_Iio.mp hl).ne'))
    · exact Finset.prod_pos fun j _ ↦ Finset.prod_pos fun l _ ↦
        sq_pos_of_ne_zero (sub_ne_zero.mpr (hhp j l))

private lemma prod_Iio_sq_eq {M : ℕ} (v : Fin M → ℝ) :
    (∏ j : Fin M, ∏ k ∈ Finset.Iio j, (v j - v k) ^ 2) ^ 2 =
      ∏ j : Fin M, ∏ k ∈ Finset.univ.erase j, (v j - v k) ^ 2 := by
  have hsplit : (∏ j : Fin M, ∏ k ∈ Finset.univ.erase j, (v j - v k) ^ 2) =
      (∏ j : Fin M, ∏ k ∈ Finset.Iio j, (v j - v k) ^ 2) *
        (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (v j - v k) ^ 2) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    have huniv : Finset.univ.erase j = Finset.Iio j ∪ Finset.Ioi j := by
      ext k; simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union,
        Finset.mem_Iio, Finset.mem_Ioi]; exact ne_iff_lt_or_gt
    rw [huniv, Finset.prod_union (Finset.disjoint_left.mpr fun k h1 h2 ↦
      ((Finset.mem_Iio.mp h1).trans (Finset.mem_Ioi.mp h2)).false)]
  have hsymm : (∏ j : Fin M, ∏ k ∈ Finset.Ioi j, (v j - v k) ^ 2) =
      ∏ k : Fin M, ∏ j ∈ Finset.Iio k, (v k - v j) ^ 2 := by
    have h1 : ∀ j : Fin M, (∏ k ∈ Finset.Ioi j, (v j - v k) ^ 2) =
        ∏ k : Fin M, if j < k then (v k - v j) ^ 2 else 1 := fun j ↦ by
      rw [← Finset.prod_filter, show Finset.univ.filter (fun k : Fin M ↦ j < k) = Finset.Ioi j by
        ext k; simp]; exact Finset.prod_congr rfl fun k _ ↦ by ring
    have h2 : ∀ k : Fin M, (∏ j ∈ Finset.Iio k, (v k - v j) ^ 2) =
        ∏ j : Fin M, if j < k then (v k - v j) ^ 2 else 1 := fun k ↦ by
      rw [← Finset.prod_filter, show Finset.univ.filter (fun j : Fin M ↦ j < k) = Finset.Iio k by
        ext j; simp]
    simp_rw [h1, h2]; exact Finset.prod_comm
  rw [hsplit, hsymm, sq]

private lemma prod_erase_two {ι : Type*} [DecidableEq ι] (t : Finset ι) {a b : ι}
    (ha : a ∈ t) (hb : b ∈ t) (hab : a ≠ b) (g : ι → ℝ) :
    ∏ k ∈ t, g k = g a * g b * ∏ k ∈ (t.erase a).erase b, g k := by
  rw [← Finset.mul_prod_erase t g ha,
    ← Finset.mul_prod_erase (t.erase a) g (Finset.mem_erase.mpr ⟨hab.symm, hb⟩), mul_assoc]

/-- Exact `m = 0` algebraic bridge between `tonksGirardeauFormFactorSq` and
`twoSpinonDressedFormFactor`: deleting two distinct hole rapidities `barmu i₀, barmu i₁` from
`barmu` yields `tonksGirardeauFormFactorSq mu lam L`. -/
theorem tonksGirardeauFormFactorSq_eq_twoSpinonDressedFormFactor {N : ℕ}
    (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (mu : Fin (N - 1) → ℝ)
    {i₀ i₁ : Fin (N + 1)} (hi : i₀ ≠ i₁)
    (e : Fin (N - 1) ≃ {k : Fin (N + 1) // k ≠ i₀ ∧ k ≠ i₁})
    (hmu : ∀ j, mu j = barmu (e j).1) (hbarmu : Function.Injective barmu)
    (hdisj : ∀ j : Fin N, lam j ≠ barmu i₀ ∧ lam j ≠ barmu i₁) (L : ℝ) :
    tonksGirardeauFormFactorSq mu lam L =
      twoSpinonDressedFormFactor barmu lam ![barmu i₀, barmu i₁] Fin.elim0 L := by
  let s : Finset (Fin (N + 1)) := (Finset.univ.erase i₀).erase i₁
  have hs_mem : ∀ k, k ∈ s ↔ k ≠ i₀ ∧ k ≠ i₁ := fun k ↦ by simp [s, Finset.mem_erase, and_comm]
  have hprod_s : ∀ g : Fin (N + 1) → ℝ, ∏ k ∈ s, g k = ∏ k : Fin (N - 1), g (e k).1 := fun g ↦ by
    refine (Finset.prod_bij (fun k _ ↦ (e k).1) (fun k _ ↦ (hs_mem _).mpr (e k).2)
      (fun _ _ _ _ hk ↦ e.injective (Subtype.ext hk)) ?_ (fun _ _ ↦ rfl)).symm
    intro a ha; obtain ⟨k, hk⟩ := e.surjective ⟨a, (hs_mem a).mp ha⟩
    exact ⟨k, Finset.mem_univ _, congrArg Subtype.val hk⟩
  have hden_lam : (∏ j : Fin N, ∏ k : Fin (N + 1), (lam j - barmu k) ^ 2) =
      (∏ j : Fin N, (lam j - barmu i₀) ^ 2) * (∏ j : Fin N, (lam j - barmu i₁) ^ 2) *
        (∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2) := by
    simp only [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [prod_erase_two Finset.univ (Finset.mem_univ i₀) (Finset.mem_univ i₁) hi, hprod_s]
    exact congrArg _ (Finset.prod_congr rfl fun k _ ↦ by rw [hmu k])
  let Vbm := ∏ j : Fin (N + 1), ∏ k ∈ Finset.Iio j, (barmu j - barmu k) ^ 2
  let Vmu := ∏ j : Fin (N - 1), ∏ k ∈ Finset.Iio j, (mu j - mu k) ^ 2
  have hdot0 : dotProdDiff barmu (barmu i₀) =
      (barmu i₁ - barmu i₀) ^ 2 * ∏ a ∈ s, (barmu a - barmu i₀) ^ 2 := by
    rw [dotProdDiff_at_idx hbarmu i₀]
    exact (Finset.mul_prod_erase (Finset.univ.erase i₀) (fun a ↦ (barmu a - barmu i₀) ^ 2)
      (Finset.mem_erase.mpr ⟨hi.symm, Finset.mem_univ i₁⟩)).symm
  have hdot1 : dotProdDiff barmu (barmu i₁) =
      (barmu i₀ - barmu i₁) ^ 2 * ∏ a ∈ s, (barmu a - barmu i₁) ^ 2 := by
    rw [dotProdDiff_at_idx hbarmu i₁,
      ← Finset.mul_prod_erase (Finset.univ.erase i₁) (fun a ↦ (barmu a - barmu i₁) ^ 2)
        (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i₀⟩),
      show (Finset.univ.erase i₁).erase i₀ = s by ext k; simp [s, Finset.mem_erase, and_comm]]
  have hbm_sq : Vbm ^ 2 = dotProdDiff barmu (barmu i₀) * dotProdDiff barmu (barmu i₁) *
      (∏ a ∈ s, (barmu a - barmu i₀) ^ 2) * (∏ a ∈ s, (barmu a - barmu i₁) ^ 2) *
      (∏ a ∈ s, ∏ b ∈ s.erase a, (barmu a - barmu b) ^ 2) := by
    dsimp only [Vbm]; rw [prod_Iio_sq_eq barmu, prod_erase_two Finset.univ (Finset.mem_univ i₀)
      (Finset.mem_univ i₁) hi]
    have ha : ∀ idx, (∏ k ∈ Finset.univ.erase idx, (barmu idx - barmu k) ^ 2) =
        dotProdDiff barmu (barmu idx) := fun idx ↦ by
      rw [dotProdDiff_at_idx hbarmu idx]; exact Finset.prod_congr rfl fun _ _ ↦ by ring
    have has : (∏ a ∈ s, ∏ b ∈ Finset.univ.erase a, (barmu a - barmu b) ^ 2) =
        (∏ a ∈ s, (barmu a - barmu i₀) ^ 2) * (∏ a ∈ s, (barmu a - barmu i₁) ^ 2) *
          (∏ a ∈ s, ∏ b ∈ s.erase a, (barmu a - barmu b) ^ 2) := by
      simp only [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun a ha' ↦ ?_
      have hne := (hs_mem a).mp ha'
      rw [prod_erase_two (Finset.univ.erase a)
        (Finset.mem_erase.mpr ⟨hne.1.symm, Finset.mem_univ i₀⟩)
        (Finset.mem_erase.mpr ⟨hne.2.symm, Finset.mem_univ i₁⟩) hi,
        show ((Finset.univ.erase a).erase i₀).erase i₁ = s.erase a by
          ext b; simp only [s, Finset.mem_erase]; tauto]
    rw [ha i₀, ha i₁, has]; ring
  have hmu_sq : Vmu ^ 2 = ∏ a ∈ s, ∏ b ∈ s.erase a, (barmu a - barmu b) ^ 2 := by
    dsimp only [Vmu]; rw [prod_Iio_sq_eq mu, hprod_s]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    refine Finset.prod_bij (fun k _ ↦ (e k).1) (fun k hk ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ (Finset.mem_erase.mp hk).1 (e.injective (Subtype.ext h)), (hs_mem _).mpr (e k).2⟩)
      (fun _ _ _ _ hk ↦ e.injective (Subtype.ext hk)) ?_ (fun k _ ↦ by simp [hmu])
    intro a ha; have ha' := Finset.mem_erase.mp ha
    obtain ⟨k, hk⟩ := e.surjective ⟨a, (hs_mem a).mp ha'.2⟩
    have hk' : (e k).1 = a := congrArg Subtype.val hk
    exact ⟨k, Finset.mem_erase.mpr ⟨fun h ↦ ha'.1 (by rw [← hk', h]), Finset.mem_univ _⟩, hk'⟩
  have hV : Vbm * (barmu i₁ - barmu i₀) ^ 2 =
      Vmu * (dotProdDiff barmu (barmu i₀) * dotProdDiff barmu (barmu i₁)) := by
    refine (sq_eq_sq₀
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (sq_nonneg _))
      (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
        (mul_nonneg (dotProdDiff_pos _ _).le (dotProdDiff_pos _ _).le))).mp ?_
    calc
      (Vbm * (barmu i₁ - barmu i₀) ^ 2) ^ 2 = Vbm ^ 2 * ((barmu i₁ - barmu i₀) ^ 2) ^ 2 := by ring
      _ = Vmu ^ 2 * (((barmu i₁ - barmu i₀) ^ 2 * ∏ a ∈ s, (barmu a - barmu i₀) ^ 2) *
            ((barmu i₀ - barmu i₁) ^ 2 * ∏ a ∈ s, (barmu a - barmu i₁) ^ 2) *
            dotProdDiff barmu (barmu i₀) * dotProdDiff barmu (barmu i₁)) := by
          rw [hbm_sq, hmu_sq]; ring
      _ = (Vmu * (dotProdDiff barmu (barmu i₀) * dotProdDiff barmu (barmu i₁))) ^ 2 := by
          rw [← hdot0, ← hdot1]; ring
  have hV_h : (∏ j : Fin 2, ∏ l ∈ Finset.Iio j,
      (![barmu i₀, barmu i₁] j - ![barmu i₀, barmu i₁] l) ^ 2) = (barmu i₁ - barmu i₀) ^ 2 := by
    rw [Fin.prod_univ_two, show Finset.Iio (0 : Fin 2) = ∅ by ext x; simp,
      show Finset.Iio (1 : Fin 2) = {0} by ext x; fin_cases x <;> simp]; simp
  have hp0 : (∏ j : Fin N, (lam j - barmu i₀) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hdisj j).1)
  have hp1 : (∏ j : Fin N, (lam j - barmu i₁) ^ 2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero 2 (sub_ne_zero.mpr (hdisj j).2)
  have hd0 := dotProdDiff_ne_zero barmu (barmu i₀); have hd1 := dotProdDiff_ne_zero barmu (barmu i₁)
  rw [tonksGirardeauFormFactorSq_def, twoSpinonDressedFormFactor_apply, twoSpinonPrefactor_apply,
    Fin.prod_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, Fin.prod_univ_zero,
    Finset.prod_const_one, div_one]
  rw [hV_h, hden_lam]
  set P₀ := ∏ j : Fin N, (lam j - barmu i₀) ^ 2; set P₁ := ∏ j : Fin N, (lam j - barmu i₁) ^ 2
  set D := ∏ j : Fin N, ∏ k : Fin (N - 1), (lam j - mu k) ^ 2
  set Plam := ∏ j : Fin N, ∏ k ∈ Finset.Iio j, (lam j - lam k) ^ 2
  set c := (2 : ℝ) ^ (2 * (N - 1)) / L ^ (2 * N - 1)
  have hstep1 : c * (Plam * Vmu / D) =
      c * (Plam * (Vmu * (dotProdDiff barmu (barmu i₀) * dotProdDiff barmu (barmu i₁))) *
        (P₀ * P₁)) /
        (P₀ * P₁ * D * (dotProdDiff barmu (barmu i₀) * dotProdDiff barmu (barmu i₁))) := by
    field_simp [hp0, hp1, hd0, hd1]
  rw [hstep1, ← hV]; dsimp only [Vbm]; field_simp [hp0, hp1, hd0, hd1]

/-! ### 2. Symmetric Discretization Midpoints and Exact Form-Factor Ratio -/

/-- Symmetric discretization midpoint rapidities $\lambda_j = (\bar{\mu}_j + \bar{\mu}_{j+1})/2$. -/
def twoSpinonMidpoints {N : ℕ} (barmu : Fin (N + 1) → ℝ) (j : Fin N) : ℝ :=
  (barmu j.castSucc + barmu j.succ) / 2

/-- Unapplied defining equation for `twoSpinonMidpoints`. -/
theorem twoSpinonMidpoints_def :
    @twoSpinonMidpoints = fun {N : ℕ} (barmu : Fin (N + 1) → ℝ) (j : Fin N) ↦
      (barmu j.castSucc + barmu j.succ) / 2 := by
  ext N barmu j; simp [twoSpinonMidpoints]

/-- Evaluation of `twoSpinonMidpoints`. -/
@[simp]
theorem twoSpinonMidpoints_apply {N : ℕ} (barmu : Fin (N + 1) → ℝ) (j : Fin N) :
    twoSpinonMidpoints barmu j = (barmu j.castSucc + barmu j.succ) / 2 := by
  simp [twoSpinonMidpoints]

/-- Strict monotonicity of `barmu` implies strict monotonicity of `twoSpinonMidpoints barmu`. -/
theorem twoSpinonMidpoints_strictMono {N : ℕ} {barmu : Fin (N + 1) → ℝ}
    (hb : StrictMono barmu) : StrictMono (twoSpinonMidpoints barmu) := fun j k hjk ↦ by
  simp only [twoSpinonMidpoints_apply]
  linarith [hb (Fin.castSucc_lt_succ (i := j)),
    hb.monotone (Fin.succ_le_castSucc_iff.mpr hjk), hb (Fin.castSucc_lt_succ (i := k))]

/-- Symmetric midpoints avoid all nodes `barmu k` whenever `barmu` is strictly increasing. -/
theorem twoSpinonMidpoints_ne_barmu {N : ℕ} {barmu : Fin (N + 1) → ℝ}
    (hb : StrictMono barmu) (j : Fin N) (k : Fin (N + 1)) :
    twoSpinonMidpoints barmu j ≠ barmu k := by
  simp only [twoSpinonMidpoints_apply]
  have hstep : barmu j.castSucc < barmu j.succ := hb Fin.castSucc_lt_succ
  rcases le_or_gt k.1 j.1 with hk | hk
  · linarith [hb.monotone (Fin.le_def.mpr hk : k ≤ j.castSucc)]
  · linarith [hb.monotone (show j.succ ≤ k by simp only [Fin.le_def, Fin.val_succ]; omega)]

/-- Appending an element to the end of a finite tuple `Fin k → ℝ`. -/
def appendVal {k : ℕ} (v : Fin k → ℝ) (x : ℝ) : Fin (k + 1) → ℝ := Fin.snoc v x

/-- Unapplied defining equation for `appendVal`. -/
theorem appendVal_def : @appendVal = fun {k : ℕ} (v : Fin k → ℝ) (x : ℝ) ↦ Fin.snoc v x := by
  ext k v x i; simp [appendVal]

/-- Evaluation of `appendVal`. -/
@[simp]
theorem appendVal_apply {k : ℕ} (v : Fin k → ℝ) (x : ℝ) : appendVal v x = Fin.snoc v x := by
  simp [appendVal]

private lemma prod_Iio_snoc {k : ℕ} (v : Fin k → ℝ) (x : ℝ) :
    (∏ j : Fin (k + 1), ∏ l ∈ Finset.Iio j,
        ((Fin.snoc v x : Fin (k + 1) → ℝ) j - (Fin.snoc v x : Fin (k + 1) → ℝ) l) ^ 2) =
      (∏ j : Fin k, ∏ l ∈ Finset.Iio j, (v j - v l) ^ 2) * (∏ l : Fin k, (v l - x) ^ 2) := by
  rw [Fin.prod_univ_castSucc]; congr 1
  · refine Finset.prod_congr rfl fun j _ ↦ ?_
    have hmap : Finset.Iio j.castSucc = (Finset.Iio j).map Fin.castSuccEmb := by
      ext l; simp only [Finset.mem_Iio, Finset.mem_map, Fin.castSuccEmb_apply, Fin.lt_def,
        Fin.val_castSucc]
      exact ⟨fun hl ↦ ⟨⟨l.1, hl.trans j.isLt⟩, hl, Fin.ext rfl⟩, fun ⟨_, ha, h⟩ ↦ h ▸ ha⟩
    rw [hmap, Finset.prod_map]; exact Finset.prod_congr rfl fun l _ ↦ by simp [Fin.snoc_castSucc]
  · have hlast : Finset.Iio (Fin.last k) = (Finset.univ : Finset (Fin k)).map Fin.castSuccEmb := by
      ext l; simp only [Finset.mem_Iio, Finset.mem_map, Finset.mem_univ, true_and,
        Fin.castSuccEmb_apply, Fin.lt_def, Fin.val_last]
      exact ⟨fun hl ↦ ⟨⟨l.1, hl⟩, Fin.ext rfl⟩, fun ⟨a, h⟩ ↦ h ▸ a.isLt⟩
    rw [hlast, Finset.prod_map]; exact Finset.prod_congr rfl fun l _ ↦ by
      simp only [Fin.castSuccEmb_apply, Fin.snoc_last, Fin.snoc_castSucc]; ring

/-- Unconditional recurrence expressing $F_{m+1}$ in terms of $F_m$ (`main.tex:352–353`). -/
theorem twoSpinonDressedFormFactor_succ {N m : ℕ} (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (hNew pNew L : ℝ) :
    twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) (Fin.snoc p pNew) L =
      twoSpinonDressedFormFactor barmu lam h p L *
        (((∏ j : Fin N, (lam j - hNew) ^ 2) * (∏ j : Fin (N + 1), (barmu j - pNew) ^ 2)) /
          (dotProdDiff barmu hNew * ∏ j : Fin N, (lam j - pNew) ^ 2)) *
        (((∏ j : Fin (m + 2), (h j - hNew) ^ 2) * (∏ j : Fin m, (p j - pNew) ^ 2)) /
          ((∏ j : Fin (m + 2), (h j - pNew) ^ 2) *
            ∏ l : Fin (m + 1), (hNew - (Fin.snoc p pNew : Fin (m + 1) → ℝ) l) ^ 2)) := by
  let h' : Fin (m + 3) → ℝ := Fin.snoc h hNew; let p' : Fin (m + 1) → ℝ := Fin.snoc p pNew
  change twoSpinonDressedFormFactor barmu lam h' p' L = _
  rw [twoSpinonDressedFormFactor_apply, twoSpinonDressedFormFactor_apply]
  have hh_prod :
      (∏ l : Fin (m + 3), (∏ j : Fin N, (lam j - h' l) ^ 2) / dotProdDiff barmu (h' l)) =
        (∏ l : Fin (m + 2), (∏ j : Fin N, (lam j - h l) ^ 2) / dotProdDiff barmu (h l)) *
          ((∏ j : Fin N, (lam j - hNew) ^ 2) / dotProdDiff barmu hNew) := by
    rw [Fin.prod_univ_castSucc]; simp [h', Fin.snoc_castSucc, Fin.snoc_last]
  have hp_prod :
      (∏ l : Fin (m + 1),
        (∏ j : Fin (N + 1), (barmu j - p' l) ^ 2) / (∏ j : Fin N, (lam j - p' l) ^ 2)) =
        (∏ l : Fin m,
          (∏ j : Fin (N + 1), (barmu j - p l) ^ 2) / (∏ j : Fin N, (lam j - p l) ^ 2)) *
          ((∏ j : Fin (N + 1), (barmu j - pNew) ^ 2) / (∏ j : Fin N, (lam j - pNew) ^ 2)) := by
    rw [Fin.prod_univ_castSucc]; simp [p', Fin.snoc_castSucc, Fin.snoc_last]
  have hmix_den : (∏ j : Fin (m + 3), ∏ l : Fin (m + 1), (h' j - p' l) ^ 2) =
      (∏ j : Fin (m + 2), ∏ l : Fin m, (h j - p l) ^ 2) *
        ((∏ j : Fin (m + 2), (h j - pNew) ^ 2) * ∏ l : Fin (m + 1), (hNew - p' l) ^ 2) := by
    rw [Fin.prod_univ_castSucc]
    have hinner : ∀ j : Fin (m + 2),
        (∏ l : Fin (m + 1), (h' j.castSucc - p' l) ^ 2) =
          (∏ l : Fin m, (h j - p l) ^ 2) * (h j - pNew) ^ 2 := fun j ↦ by
      rw [Fin.prod_univ_castSucc]; simp [h', p', Fin.snoc_castSucc, Fin.snoc_last]
    simp_rw [hinner, Finset.prod_mul_distrib]; simp only [h', Fin.snoc_last, mul_assoc]
  rw [hh_prod, hp_prod, prod_Iio_snoc h hNew, prod_Iio_snoc p pNew, hmix_den]
  dsimp only [p']; simp only [div_eq_mul_inv, mul_inv]; ring

/-- Exact form-factor ratio $F_{m+1} / F_m$ (`main.tex:352–353`) whenever $F_m \ne 0$. -/
theorem twoSpinonDressedFormFactor_succ_div_of_ne_zero {N m : ℕ} (barmu : Fin (N + 1) → ℝ)
    (lam : Fin N → ℝ) (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (hNew pNew L : ℝ)
    (hFm : twoSpinonDressedFormFactor barmu lam h p L ≠ 0) :
    twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) (Fin.snoc p pNew) L /
        twoSpinonDressedFormFactor barmu lam h p L =
      (((∏ j : Fin N, (lam j - hNew) ^ 2) * (∏ j : Fin (N + 1), (barmu j - pNew) ^ 2)) /
        (dotProdDiff barmu hNew * ∏ j : Fin N, (lam j - pNew) ^ 2)) *
      (((∏ j : Fin (m + 2), (h j - hNew) ^ 2) * (∏ j : Fin m, (p j - pNew) ^ 2)) /
        ((∏ j : Fin (m + 2), (h j - pNew) ^ 2) *
          ∏ l : Fin (m + 1), (hNew - (Fin.snoc p pNew : Fin (m + 1) → ℝ) l) ^ 2)) := by
  rw [twoSpinonDressedFormFactor_succ, mul_assoc, mul_div_cancel_left₀ _ hFm]

/-- Exact form-factor ratio $F_{m+1} / F_m$ (`main.tex:352–353`) under distinctness and
positivity hypotheses on the length and rapidities. -/
theorem twoSpinonDressedFormFactor_succ_div {N m : ℕ} (barmu : Fin (N + 1) → ℝ)
    (lam : Fin N → ℝ) (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (hNew pNew : ℝ)
    {L : ℝ} (hL : 0 < L) (hbarmu : Function.Injective barmu) (hlam : Function.Injective lam)
    (hh : Function.Injective h) (hp : Function.Injective p)
    (hlb : ∀ j k, lam j ≠ barmu k) (hlh : ∀ j l, lam j ≠ h l)
    (hlp : ∀ j l, lam j ≠ p l) (hbp : ∀ j l, barmu j ≠ p l) (hhp : ∀ j l, h j ≠ p l) :
    twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) (Fin.snoc p pNew) L /
        twoSpinonDressedFormFactor barmu lam h p L =
      (((∏ j : Fin N, (lam j - hNew) ^ 2) * (∏ j : Fin (N + 1), (barmu j - pNew) ^ 2)) /
        (dotProdDiff barmu hNew * ∏ j : Fin N, (lam j - pNew) ^ 2)) *
      (((∏ j : Fin (m + 2), (h j - hNew) ^ 2) * (∏ j : Fin m, (p j - pNew) ^ 2)) /
        ((∏ j : Fin (m + 2), (h j - pNew) ^ 2) *
          ∏ l : Fin (m + 1), (hNew - (Fin.snoc p pNew : Fin (m + 1) → ℝ) l) ^ 2)) :=
  twoSpinonDressedFormFactor_succ_div_of_ne_zero barmu lam h p hNew pNew L
    (twoSpinonDressedFormFactor_pos barmu lam h p hL hbarmu hlam hh hp hlb hlh hlp hbp hhp).ne'

/-! ### 3. General Symmetric Discretization Hole-Product Bound (`main.tex:373, 404`, Repaired) -/

/-- Signed hole-product ratio
$\frac{\prod_{j=1}^N (\lambda_j - \bar{\mu}_{\mathrm{idx}})}{\Dprod_{j \ne \mathrm{idx}}
(\bar{\mu}_j - \bar{\mu}_{\mathrm{idx}})}$ for $\lambda_j = (\bar{\mu}_j + \bar{\mu}_{j+1})/2$.
-/
def holeMidpointRatio {N : ℕ} (barmu : Fin (N + 1) → ℝ) (idx : Fin (N + 1)) : ℝ :=
  (∏ j : Fin N, (twoSpinonMidpoints barmu j - barmu idx)) / dotProdSigned barmu idx

/-- Unapplied defining equation for `holeMidpointRatio`. -/
theorem holeMidpointRatio_def :
    @holeMidpointRatio = fun {N : ℕ} (barmu : Fin (N + 1) → ℝ) (idx : Fin (N + 1)) ↦
      (∏ j : Fin N, (twoSpinonMidpoints barmu j - barmu idx)) / dotProdSigned barmu idx := by
  ext N barmu idx; simp [holeMidpointRatio]

/-- Evaluation of `holeMidpointRatio`. -/
@[simp]
theorem holeMidpointRatio_apply {N : ℕ} (barmu : Fin (N + 1) → ℝ) (idx : Fin (N + 1)) :
    holeMidpointRatio barmu idx =
      (∏ j : Fin N, (twoSpinonMidpoints barmu j - barmu idx)) / dotProdSigned barmu idx := by
  simp [holeMidpointRatio]

/-- For injective `barmu`, `(holeMidpointRatio barmu idx) ^ 2` equals the squared hole ratio in
`main.tex:363`. -/
theorem holeMidpointRatio_sq_eq {N : ℕ} {barmu : Fin (N + 1) → ℝ}
    (hb : Function.Injective barmu) (idx : Fin (N + 1)) :
    holeMidpointRatio barmu idx ^ 2 =
      (∏ j : Fin N, (twoSpinonMidpoints barmu j - barmu idx) ^ 2) /
        dotProdDiff barmu (barmu idx) := by
  rw [holeMidpointRatio_apply, div_pow, Finset.prod_pow, dotProdSigned_sq hb idx]

private def holeFactor {N : ℕ} (barmu : Fin (N + 1) → ℝ) (idx : Fin (N + 1)) (j : Fin N) : ℝ :=
  if j.1 < idx.1 then
    ((barmu j.castSucc - barmu idx) + (barmu j.succ - barmu idx)) /
      (2 * (barmu j.castSucc - barmu idx))
  else
    ((barmu j.castSucc - barmu idx) + (barmu j.succ - barmu idx)) /
      (2 * (barmu j.succ - barmu idx))

/-- Exact bijective pairing identity rewriting `holeMidpointRatio` as a product of $N$ factors
indexed by `j : Fin N` paired against `idx.succAbove j`. -/
theorem holeMidpointRatio_eq_prod {N : ℕ} (barmu : Fin (N + 1) → ℝ) (idx : Fin (N + 1)) :
    holeMidpointRatio barmu idx =
      ∏ j : Fin N,
        if j.1 < idx.1 then
          ((barmu j.castSucc - barmu idx) + (barmu j.succ - barmu idx)) /
            (2 * (barmu j.castSucc - barmu idx))
        else
          ((barmu j.castSucc - barmu idx) + (barmu j.succ - barmu idx)) /
            (2 * (barmu j.succ - barmu idx)) := by
  have hden : dotProdSigned barmu idx = ∏ j : Fin N, (barmu (idx.succAbove j) - barmu idx) := by
    rw [dotProdSigned_apply]
    refine (Finset.prod_bij (fun j _ ↦ idx.succAbove j)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨Fin.succAbove_ne idx j, Finset.mem_univ _⟩)
      (fun _ _ _ _ hj ↦ Fin.succAbove_right_injective hj) ?_ (fun _ _ ↦ rfl)).symm
    intro k hk; rcases Fin.exists_succAbove_eq (Finset.mem_erase.mp hk).1 with ⟨j, rfl⟩
    exact ⟨j, Finset.mem_univ j, rfl⟩
  have hnum : (∏ j : Fin N, (twoSpinonMidpoints barmu j - barmu idx)) =
      ∏ j : Fin N, ((barmu j.castSucc - barmu idx) + (barmu j.succ - barmu idx)) / 2 :=
    Finset.prod_congr rfl fun j _ ↦ by simp only [twoSpinonMidpoints_apply]; ring
  rw [holeMidpointRatio_apply, hnum, hden, ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  by_cases hj : j.1 < idx.1
  · simp only [hj, ↓reduceIte, Fin.succAbove_of_castSucc_lt idx j (by simpa [Fin.lt_def] using hj),
      div_div]
  · simp only [hj, ↓reduceIte, Fin.succAbove_of_le_castSucc idx j
      (by simp only [Fin.le_def, Fin.val_castSucc]; omega), div_div]

private lemma holeFactor_bounds {N : ℕ} {barmu : Fin (N + 1) → ℝ} (hb : StrictMono barmu)
    (idx : Fin (N + 1)) (j : Fin N) :
    1 / 2 ≤ holeFactor barmu idx j ∧ holeFactor barmu idx j < 1 := by
  have hstep : barmu j.castSucc < barmu j.succ := hb Fin.castSucc_lt_succ
  dsimp only [holeFactor]; by_cases hj : j.1 < idx.1
  · have hd0 : barmu j.castSucc - barmu idx < 0 := sub_neg.mpr (hb (by simp [Fin.lt_def, hj]))
    have hd1 : barmu j.succ - barmu idx ≤ 0 :=
      sub_nonpos.mpr (hb.monotone (by simp [Fin.le_def]; omega))
    simp only [hj, ↓reduceIte]
    exact ⟨(le_div_iff_of_neg (by linarith)).mpr (by linarith),
      (div_lt_one_of_neg (by linarith)).mpr (by linarith)⟩
  · have hd0 : 0 ≤ barmu j.castSucc - barmu idx :=
      sub_nonneg.mpr (hb.monotone (by simp [Fin.le_def]; omega))
    have hd1 : 0 < barmu j.succ - barmu idx := sub_pos.mpr (hb (by simp [Fin.lt_def]; omega))
    simp only [hj, ↓reduceIte]
    exact ⟨(le_div_iff₀ (by linarith)).mpr (by linarith),
      (div_lt_one (by linarith)).mpr (by linarith)⟩

private lemma prod_le_one_of_bounds {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 := h0 a (Finset.mem_insert_self a s); have ha1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i := Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 := ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
      (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma prod_lt_one_of_bounds {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℝ)
    (h0 : ∀ i, 0 ≤ f i) (h1 : ∀ i, f i < 1) : ∏ i : ι, f i < 1 := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ i₀)]
  have hrest := prod_le_one_of_bounds (Finset.univ.erase i₀) f
    (fun i _ ↦ h0 i) (fun i _ ↦ (h1 i).le)
  have h0i := h0 i₀; nlinarith [h1 i₀]

/-- Positivity of `holeMidpointRatio` for every strictly increasing `barmu`. -/
theorem holeMidpointRatio_pos {N : ℕ} {barmu : Fin (N + 1) → ℝ} (hb : StrictMono barmu)
    (idx : Fin (N + 1)) : 0 < holeMidpointRatio barmu idx := by
  rw [holeMidpointRatio_eq_prod]; change 0 < ∏ j : Fin N, holeFactor barmu idx j
  exact Finset.prod_pos fun j _ ↦ by linarith [(holeFactor_bounds hb idx j).1]

private lemma holeFactor_half_of_pred {N : ℕ} {barmu : Fin (N + 1) → ℝ} (hb : StrictMono barmu)
    {idx : Fin (N + 1)} (h0 : 0 < idx.1) : holeFactor barmu idx ⟨idx.1 - 1, by omega⟩ = 1 / 2 := by
  let j₀ : Fin N := ⟨idx.1 - 1, by omega⟩
  have hlt : j₀.1 < idx.1 := by dsimp [j₀]; omega
  have hd0 : barmu j₀.castSucc - barmu idx ≠ 0 := sub_ne_zero.mpr (hb.injective.ne fun h ↦ by
    have hv := congrArg Fin.val h; simp [j₀] at hv; omega)
  dsimp only [holeFactor]
  rw [ite_eq_left_iff.mpr (fun hn ↦ (hn hlt).elim),
    show j₀.succ = idx from Fin.ext (by dsimp [j₀]; omega), sub_self, add_zero]
  field_simp [hd0]; exact div_self hd0

private lemma holeFactor_half_of_self {N : ℕ} {barmu : Fin (N + 1) → ℝ} (hb : StrictMono barmu)
    {idx : Fin (N + 1)} (hN : idx.1 < N) : holeFactor barmu idx ⟨idx.1, hN⟩ = 1 / 2 := by
  let j₀ : Fin N := ⟨idx.1, hN⟩
  have hge : ¬ j₀.1 < idx.1 := by dsimp [j₀]; omega
  have hd1 : barmu j₀.succ - barmu idx ≠ 0 := sub_ne_zero.mpr (hb.injective.ne fun h ↦ by
    have hv := congrArg Fin.val h; simp [j₀] at hv)
  dsimp only [holeFactor]
  rw [ite_eq_right_iff.mpr (fun hp ↦ (hge hp).elim), show j₀.castSucc = idx from Fin.ext rfl,
    sub_self, zero_add]
  field_simp [hd1]; exact div_self hd1

/-- Sharp repaired `main.tex:373, 404` bound: for every `1 ≤ N` and `StrictMono barmu`,
`holeMidpointRatio barmu idx ≤ 1 / 2`. -/
theorem holeMidpointRatio_le_half {N : ℕ} (hN : 1 ≤ N) {barmu : Fin (N + 1) → ℝ}
    (hb : StrictMono barmu) (idx : Fin (N + 1)) : holeMidpointRatio barmu idx ≤ 1 / 2 := by
  rw [holeMidpointRatio_eq_prod]; change ∏ j : Fin N, holeFactor barmu idx j ≤ 1 / 2
  by_cases h0 : 0 < idx.1
  · let j₀ : Fin N := ⟨idx.1 - 1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀), holeFactor_half_of_pred hb h0]
    have hrest := prod_le_one_of_bounds (Finset.univ.erase j₀) _
      (fun j _ ↦ by linarith [(holeFactor_bounds hb idx j).1])
      (fun j _ ↦ (holeFactor_bounds hb idx j).2.le)
    nlinarith
  · let j₀ : Fin N := ⟨idx.1, by omega⟩
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀),
      holeFactor_half_of_self hb (by omega)]
    have hrest := prod_le_one_of_bounds (Finset.univ.erase j₀) _
      (fun j _ ↦ by linarith [(holeFactor_bounds hb idx j).1])
      (fun j _ ↦ (holeFactor_bounds hb idx j).2.le)
    nlinarith

/-- Squared hole-product bound `(holeMidpointRatio barmu idx) ^ 2 ≤ 1 / 4` (sharpening
`main.tex:373, 404`). -/
theorem holeMidpointRatio_sq_le_quarter {N : ℕ} (hN : 1 ≤ N) {barmu : Fin (N + 1) → ℝ}
    (hb : StrictMono barmu) (idx : Fin (N + 1)) : holeMidpointRatio barmu idx ^ 2 ≤ 1 / 4 := by
  have hpos := (holeMidpointRatio_pos hb idx).le
  have hhalf := holeMidpointRatio_le_half hN hb idx
  nlinarith

/-- For interior holes `0 < idx.1 < N`, two distinct factors equal `1/2`, giving `≤ 1 / 4`. -/
theorem holeMidpointRatio_interior_le_quarter {N : ℕ} {barmu : Fin (N + 1) → ℝ}
    (hb : StrictMono barmu) {idx : Fin (N + 1)} (h0 : 0 < idx.1) (hN : idx.1 < N) :
    holeMidpointRatio barmu idx ≤ 1 / 4 := by
  rw [holeMidpointRatio_eq_prod]; change ∏ j : Fin N, holeFactor barmu idx j ≤ 1 / 4
  let j₁ : Fin N := ⟨idx.1 - 1, by omega⟩; let j₂ : Fin N := ⟨idx.1, hN⟩
  have hne : j₁ ≠ j₂ := fun h ↦ by have := congrArg Fin.val h; dsimp [j₁, j₂] at this; omega
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₁),
    ← Finset.mul_prod_erase (Finset.univ.erase j₁) _
      (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
    holeFactor_half_of_pred hb h0, holeFactor_half_of_self hb hN]
  have hrest := prod_le_one_of_bounds ((Finset.univ.erase j₁).erase j₂) _
    (fun j _ ↦ by linarith [(holeFactor_bounds hb idx j).1])
    (fun j _ ↦ (holeFactor_bounds hb idx j).2.le)
  nlinarith

/-- Explicit closed form of `holeMidpointRatio` on a uniform grid
$\bar{\mu}_j = c + \delta j$ ($\delta > 0$). -/
theorem holeMidpointRatio_uniform_eq {N : ℕ} (c : ℝ) {δ : ℝ} (hδ : 0 < δ) (idx : Fin (N + 1)) :
    holeMidpointRatio (fun j : Fin (N + 1) ↦ c + δ * (j.1 : ℝ)) idx =
      (∏ r ∈ Finset.Icc 1 idx.1, ((r : ℝ) - 1 / 2) / (r : ℝ)) *
        (∏ r ∈ Finset.Icc 1 (N - idx.1), ((r : ℝ) - 1 / 2) / (r : ℝ)) := by
  let barmu : Fin (N + 1) → ℝ := fun j ↦ c + δ * (j.1 : ℝ)
  change holeMidpointRatio barmu idx = _
  rw [holeMidpointRatio_eq_prod]; change ∏ j : Fin N, holeFactor barmu idx j = _
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin N ↦ j.1 < idx.1)
    (holeFactor barmu idx)]
  have hδ0 : δ ≠ 0 := hδ.ne'; congr 1
  · refine Finset.prod_bij (fun j _ ↦ idx.1 - j.1)
      (fun j hj ↦ by rw [Finset.mem_filter] at hj; rw [Finset.mem_Icc]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by omega))
      (fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        exact ⟨⟨idx.1 - r, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩)
      (fun j hj ↦ ?_)
    have hjlt : j.1 < idx.1 := (Finset.mem_filter.mp hj).2
    have hsub : ((idx.1 - j.1 : ℕ) : ℝ) = (idx.1 : ℝ) - (j.1 : ℝ) := Nat.cast_sub hjlt.le
    have hr0 : (idx.1 : ℝ) - (j.1 : ℝ) ≠ 0 := hsub ▸ Nat.cast_ne_zero.mpr (by omega)
    dsimp only [holeFactor, barmu]
    simp only [hjlt, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, hsub]
    have hnum : c + δ * (j.1 : ℝ) - (c + δ * (idx.1 : ℝ)) +
        (c + δ * ((j.1 : ℝ) + 1) - (c + δ * (idx.1 : ℝ))) =
        -(δ * (2 * ((idx.1 : ℝ) - (j.1 : ℝ)) - 1)) := by ring
    have hden : c + δ * (j.1 : ℝ) - (c + δ * (idx.1 : ℝ)) =
        -(δ * ((idx.1 : ℝ) - (j.1 : ℝ))) := by ring
    rw [hnum, hden]; field_simp [hδ0, hr0]
  · refine Finset.prod_bij (fun j _ ↦ j.1 + 1 - idx.1)
      (fun j hj ↦ by rw [Finset.mem_filter] at hj; rw [Finset.mem_Icc]; omega)
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by omega))
      (fun r hr ↦ by
        rw [Finset.mem_Icc] at hr
        exact ⟨⟨idx.1 + r - 1, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)
      (fun j hj ↦ ?_)
    have hjge : ¬ j.1 < idx.1 := (Finset.mem_filter.mp hj).2
    have hsub : ((j.1 + 1 - idx.1 : ℕ) : ℝ) = ((j.1 : ℝ) + 1) - (idx.1 : ℝ) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
    have hr0 : ((j.1 : ℝ) + 1) - (idx.1 : ℝ) ≠ 0 := hsub ▸ Nat.cast_ne_zero.mpr (by omega)
    dsimp only [holeFactor, barmu]
    simp only [hjge, ↓reduceIte, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one, hsub]
    have hnum : c + δ * (j.1 : ℝ) - (c + δ * (idx.1 : ℝ)) +
        (c + δ * ((j.1 : ℝ) + 1) - (c + δ * (idx.1 : ℝ))) =
        δ * (2 * (((j.1 : ℝ) + 1) - (idx.1 : ℝ)) - 1) := by ring
    have hden : c + δ * ((j.1 : ℝ) + 1) - (c + δ * (idx.1 : ℝ)) =
        δ * (((j.1 : ℝ) + 1) - (idx.1 : ℝ)) := by ring
    rw [hnum, hden]; field_simp [hδ0, hr0]

/-! ### 4. Repaired Monotonicity Theorem $F_{m+1} < F_m$ (Sec. 4.1, `main.tex:429`) -/

private lemma twoSpinonMidpoints_mem_Ioo {N : ℕ} {barmu : Fin (N + 1) → ℝ} (hb : StrictMono barmu)
    (j : Fin N) :
    barmu 0 < twoSpinonMidpoints barmu j ∧ twoSpinonMidpoints barmu j < barmu (Fin.last N) := by
  simp only [twoSpinonMidpoints_apply]
  exact ⟨by linarith [hb.monotone (Fin.zero_le j.castSucc), hb (Fin.castSucc_lt_succ (i := j))],
    by linarith [hb (Fin.castSucc_lt_succ (i := j)), hb.monotone (Fin.le_last j.succ)]⟩

private lemma prod_div_lt_one_of_sq {k : ℕ} [Nonempty (Fin k)] (a b : Fin k → ℝ)
    (h : ∀ j : Fin k, a j ^ 2 < b j ^ 2) :
    (∏ j : Fin k, a j ^ 2) / (∏ j : Fin k, b j ^ 2) < 1 := by
  rw [← Finset.prod_div_distrib]
  refine prod_lt_one_of_bounds _ (fun _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun j ↦ ?_
  exact (div_lt_one (lt_of_le_of_lt (sq_nonneg _) (h j))).mpr (h j)

private lemma particleWithHNew_lt_four {N : ℕ} (hN : 1 ≤ N) {barmu : Fin (N + 1) → ℝ}
    (hb : StrictMono barmu) {hNew pNew : ℝ} (hhNew : hNew ∈ Set.range barmu)
    (hpNew : pNew > 2 * barmu (Fin.last N) - barmu 0 ∨
      pNew < 2 * barmu 0 - barmu (Fin.last N)) :
    (∏ j : Fin (N + 1), (barmu j - pNew) ^ 2) /
        ((∏ j : Fin N, (twoSpinonMidpoints barmu j - pNew) ^ 2) * (hNew - pNew) ^ 2) < 4 := by
  rcases hhNew with ⟨idx, rfl⟩; have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hbm_range : barmu 0 < barmu (Fin.last N) := hb (by simp [Fin.lt_def]; omega)
  have hbm0_le := hb.monotone (Fin.zero_le idx); have hbm_le_last := hb.monotone (Fin.le_last idx)
  rcases hpNew with hhi | hlo
  · have hpair := prod_div_lt_one_of_sq (fun j : Fin N ↦ barmu j.succ - pNew)
      (fun j : Fin N ↦ twoSpinonMidpoints barmu j - pNew) fun j ↦ by
        have hmid_lt : twoSpinonMidpoints barmu j < barmu j.succ := by
          simp only [twoSpinonMidpoints_apply]; linarith [hb (Fin.castSucc_lt_succ (i := j))]
        have hsucc_le := hb.monotone (Fin.le_last j.succ); nlinarith
    have hleft : (barmu 0 - pNew) ^ 2 / (barmu idx - pNew) ^ 2 < 4 := by
      rw [div_lt_iff₀ (sq_pos_of_ne_zero (by linarith))]; nlinarith
    have hpos1 : 0 < (barmu 0 - pNew) ^ 2 / (barmu idx - pNew) ^ 2 :=
      div_pos (sq_pos_of_ne_zero (by linarith)) (sq_pos_of_ne_zero (by linarith))
    have hsplit : ((barmu 0 - pNew) ^ 2 * ∏ j : Fin N, (barmu j.succ - pNew) ^ 2) /
        ((∏ j : Fin N, (twoSpinonMidpoints barmu j - pNew) ^ 2) * (barmu idx - pNew) ^ 2) =
        ((barmu 0 - pNew) ^ 2 / (barmu idx - pNew) ^ 2) *
          ((∏ j : Fin N, (barmu j.succ - pNew) ^ 2) /
            (∏ j : Fin N, (twoSpinonMidpoints barmu j - pNew) ^ 2)) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [Fin.prod_univ_succ, hsplit]; nlinarith
  · have hpair := prod_div_lt_one_of_sq (fun j : Fin N ↦ barmu j.castSucc - pNew)
      (fun j : Fin N ↦ twoSpinonMidpoints barmu j - pNew) fun j ↦ by
        have hlt_mid : barmu j.castSucc < twoSpinonMidpoints barmu j := by
          simp only [twoSpinonMidpoints_apply]; linarith [hb (Fin.castSucc_lt_succ (i := j))]
        have h0_le := hb.monotone (Fin.zero_le j.castSucc); nlinarith
    have hleft : (barmu (Fin.last N) - pNew) ^ 2 / (barmu idx - pNew) ^ 2 < 4 := by
      rw [div_lt_iff₀ (sq_pos_of_ne_zero (by linarith))]; nlinarith
    have hpos1 : 0 < (barmu (Fin.last N) - pNew) ^ 2 / (barmu idx - pNew) ^ 2 :=
      div_pos (sq_pos_of_ne_zero (by linarith)) (sq_pos_of_ne_zero (by linarith))
    have hsplit : ((∏ j : Fin N, (barmu j.castSucc - pNew) ^ 2) * (barmu (Fin.last N) - pNew) ^ 2) /
        ((∏ j : Fin N, (twoSpinonMidpoints barmu j - pNew) ^ 2) * (barmu idx - pNew) ^ 2) =
        ((barmu (Fin.last N) - pNew) ^ 2 / (barmu idx - pNew) ^ 2) *
          ((∏ j : Fin N, (barmu j.castSucc - pNew) ^ 2) /
            (∏ j : Fin N, (twoSpinonMidpoints barmu j - pNew) ^ 2)) := by
      simp only [div_eq_mul_inv, mul_inv]; ring
    rw [Fin.prod_univ_castSucc, hsplit]; nlinarith

/-- Sharp sufficient condition for $F_{m+1} < F_m$ (repaired `main.tex:429`) given `0 < F_m`:
when `1 ≤ N`, `barmu` is strictly increasing, `lam = twoSpinonMidpoints barmu`, all holes lie in
`range barmu`, and `pNew` lies in the sharp one-sided excitation regime (either
$2\bar{\mu}_N - \bar{\mu}_0 < p_{\mathrm{new}}$ with $p_{\mathrm{new}} \le p_j$ for all `j`, or
$p_{\mathrm{new}} < 2\bar{\mu}_0 - \bar{\mu}_N$ with $p_j \le p_{\mathrm{new}}$ for all `j`),
we have $F_{m+1} < F_m$. -/
theorem twoSpinonDressedFormFactor_succ_lt_of_pos {N m : ℕ} (hN : 1 ≤ N)
    {barmu : Fin (N + 1) → ℝ} (hb : StrictMono barmu)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (hNew pNew L : ℝ)
    (hFm : 0 < twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h p L)
    (hh_range : ∀ l, h l ∈ Set.range barmu) (hhNew_range : hNew ∈ Set.range barmu)
    (hp_new :
      (2 * barmu (Fin.last N) - barmu 0 < pNew ∧ ∀ j : Fin m, pNew ≤ p j) ∨
      (pNew < 2 * barmu 0 - barmu (Fin.last N) ∧ ∀ j : Fin m, p j ≤ pNew)) :
    twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu)
        (Fin.snoc h hNew) (Fin.snoc p pNew) L <
      twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h p L := by
  let lam := twoSpinonMidpoints barmu; rw [twoSpinonDressedFormFactor_succ]
  rcases hhNew_range with ⟨idx, rfl⟩
  have hbm_range : barmu 0 < barmu (Fin.last N) := hb (by simp [Fin.lt_def]; omega)
  have hidx0 := hb.monotone (Fin.zero_le idx)
  have hidxN := hb.monotone (Fin.le_last idx)
  set R₁ := (∏ j : Fin N, (lam j - barmu idx) ^ 2) / dotProdDiff barmu (barmu idx)
  set R₂ := (∏ j : Fin (N + 1), (barmu j - pNew) ^ 2) /
    ((∏ j : Fin N, (lam j - pNew) ^ 2) * (barmu idx - pNew) ^ 2)
  set R₃ := (∏ j : Fin (m + 2), (h j - barmu idx) ^ 2) / (∏ j : Fin (m + 2), (h j - pNew) ^ 2)
  set R₄ := (∏ j : Fin m, (p j - pNew) ^ 2) / (∏ l : Fin m, (barmu idx - p l) ^ 2)
  have h1 : R₁ ≤ 1 / 4 := by
    dsimp only [R₁]; rw [← holeMidpointRatio_sq_eq hb.injective idx]
    exact holeMidpointRatio_sq_le_quarter hN hb idx
  have h2 : R₂ < 4 := particleWithHNew_lt_four hN hb ⟨idx, rfl⟩
    (hp_new.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1))
  have h3 : R₃ < 1 := prod_div_lt_one_of_sq _ _ fun j ↦ by
    rcases hh_range j with ⟨k, hk⟩
    have h0_le : barmu 0 ≤ h j := hk ▸ hb.monotone (Fin.zero_le k)
    have h_le : h j ≤ barmu (Fin.last N) := hk ▸ hb.monotone (Fin.le_last k)
    rcases hp_new with ⟨hhi, _⟩ | ⟨hlo, _⟩ <;> nlinarith
  have h4 : R₄ ≤ 1 := by
    dsimp only [R₄]; rw [← Finset.prod_div_distrib]
    refine prod_le_one_of_bounds Finset.univ _
      (fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)) fun j _ ↦ ?_
    rcases hp_new with ⟨hhi, hp_le⟩ | ⟨hlo, hp_le⟩
    · have hpj := hp_le j
      have hne : barmu idx - p j ≠ 0 := by linarith
      rw [div_le_one (sq_pos_of_ne_zero hne)]; nlinarith
    · have hpj := hp_le j
      have hne : barmu idx - p j ≠ 0 := by linarith
      rw [div_le_one (sq_pos_of_ne_zero hne)]; nlinarith
  have h1_pos : 0 < R₁ := div_pos (Finset.prod_pos fun j _ ↦
    sq_pos_of_ne_zero (sub_ne_zero.mpr (twoSpinonMidpoints_ne_barmu hb j idx)))
    (dotProdDiff_pos barmu (barmu idx))
  have h2_pos : 0 < R₂ := by
    refine div_pos (Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero ?_) (mul_pos ?_ ?_)
    · rcases hp_new with ⟨hhi, _⟩ | ⟨hlo, _⟩
      · linarith [hb.monotone (Fin.le_last j)]
      · linarith [hb.monotone (Fin.zero_le j)]
    · refine Finset.prod_pos fun j _ ↦ sq_pos_of_ne_zero ?_
      rcases hp_new with ⟨hhi, _⟩ | ⟨hlo, _⟩
      · linarith [(twoSpinonMidpoints_mem_Ioo hb j).2]
      · linarith [(twoSpinonMidpoints_mem_Ioo hb j).1]
    · rcases hp_new with ⟨hhi, _⟩ | ⟨hlo, _⟩
      · exact sq_pos_of_ne_zero (by linarith)
      · exact sq_pos_of_ne_zero (by linarith)
  have h3_nonneg : 0 ≤ R₃ := div_nonneg (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
    (Finset.prod_nonneg fun _ _ ↦ sq_nonneg _)
  have h12 : R₁ * R₂ < 1 := by nlinarith
  have h123 : R₁ * R₂ * R₃ < 1 := by nlinarith
  have h1234 : R₁ * R₂ * R₃ * R₄ ≤ R₁ * R₂ * R₃ * 1 :=
    mul_le_mul_of_nonneg_left h4 (mul_nonneg (mul_nonneg h1_pos.le h2_pos.le) h3_nonneg)
  have hratio_eq :
      (((∏ j : Fin N, (lam j - barmu idx) ^ 2) * (∏ j : Fin (N + 1), (barmu j - pNew) ^ 2)) /
          (dotProdDiff barmu (barmu idx) * ∏ j : Fin N, (lam j - pNew) ^ 2)) *
        (((∏ j : Fin (m + 2), (h j - barmu idx) ^ 2) * (∏ j : Fin m, (p j - pNew) ^ 2)) /
          ((∏ j : Fin (m + 2), (h j - pNew) ^ 2) *
            ∏ l : Fin (m + 1), (barmu idx - (Fin.snoc p pNew : Fin (m + 1) → ℝ) l) ^ 2)) =
        R₁ * R₂ * R₃ * R₄ := by
    have hp_last : (∏ l : Fin (m + 1), (barmu idx - (Fin.snoc p pNew : Fin (m + 1) → ℝ) l) ^ 2) =
        (∏ l : Fin m, (barmu idx - p l) ^ 2) * (barmu idx - pNew) ^ 2 := by
      rw [Fin.prod_univ_castSucc]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun l _ ↦ by rw [Fin.snoc_castSucc])
        (by rw [Fin.snoc_last])
    rw [hp_last]; dsimp only [R₁, R₂, R₃, R₄]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [mul_assoc, hratio_eq]; exact mul_lt_of_lt_one_right hFm (by linarith)

/-- Sharp sufficient condition for $F_{m+1} < F_m$ (repaired `main.tex:429`) under explicit
distinctness hypotheses on the holes and particles, with `pNew` in the sharp one-sided excitation
regime. -/
theorem twoSpinonDressedFormFactor_succ_lt {N m : ℕ} (hN : 1 ≤ N)
    {barmu : Fin (N + 1) → ℝ} (hb : StrictMono barmu)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (hNew pNew : ℝ) {L : ℝ} (hL : 0 < L)
    (hh : Function.Injective h) (hp : Function.Injective p)
    (hh_range : ∀ l, h l ∈ Set.range barmu) (hhNew_range : hNew ∈ Set.range barmu)
    (hbp : ∀ j l, barmu j ≠ p l) (hlp : ∀ j l, twoSpinonMidpoints barmu j ≠ p l)
    (hhp : ∀ j l, h j ≠ p l)
    (hp_new :
      (2 * barmu (Fin.last N) - barmu 0 < pNew ∧ ∀ j : Fin m, pNew ≤ p j) ∨
      (pNew < 2 * barmu 0 - barmu (Fin.last N) ∧ ∀ j : Fin m, p j ≤ pNew)) :
    twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu)
        (Fin.snoc h hNew) (Fin.snoc p pNew) L <
      twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h p L := by
  have hlh : ∀ j l, twoSpinonMidpoints barmu j ≠ h l := fun j l ↦ by
    rcases hh_range l with ⟨k, hk⟩; exact hk ▸ twoSpinonMidpoints_ne_barmu hb j k
  exact twoSpinonDressedFormFactor_succ_lt_of_pos hN hb h p hNew pNew L
    (twoSpinonDressedFormFactor_pos barmu (twoSpinonMidpoints barmu) h p hL
      hb.injective (twoSpinonMidpoints_strictMono hb).injective hh hp
      (twoSpinonMidpoints_ne_barmu hb) hlh hlp hbp hhp)
    hh_range hhNew_range hp_new

/-- Sharp base-case decreasing theorem $F_1 < F_0$ (for `m = 0`), requiring only that `pNew` lies
outside the doubled Fermi-sea interval $(2\bar{\mu}_0 - \bar{\mu}_N, 2\bar{\mu}_N - \bar{\mu}_0)$.
-/
theorem twoSpinonDressedFormFactor_one_lt_zero {N : ℕ} (hN : 1 ≤ N)
    {barmu : Fin (N + 1) → ℝ} (hb : StrictMono barmu)
    (h : Fin 2 → ℝ) (hNew pNew : ℝ) {L : ℝ} (hL : 0 < L)
    (hh : Function.Injective h) (hh_range : ∀ l, h l ∈ Set.range barmu)
    (hhNew_range : hNew ∈ Set.range barmu)
    (hp_new : pNew > 2 * barmu (Fin.last N) - barmu 0 ∨
      pNew < 2 * barmu 0 - barmu (Fin.last N)) :
    twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu)
        (Fin.snoc h hNew) ![pNew] L <
      twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h Fin.elim0 L := by
  have hsnoc : (Fin.snoc (Fin.elim0 : Fin 0 → ℝ) pNew : Fin 1 → ℝ) = ![pNew] := by
    ext i; rw [Fin.eq_zero i, show (0 : Fin 1) = Fin.last 0 from rfl, Fin.snoc_last]; rfl
  rw [← hsnoc]
  exact twoSpinonDressedFormFactor_succ_lt hN hb h Fin.elim0 hNew pNew hL hh
    (fun i ↦ Fin.elim0 i) hh_range hhNew_range (fun _ l ↦ Fin.elim0 l)
    (fun _ l ↦ Fin.elim0 l) (fun _ l ↦ Fin.elim0 l)
    (hp_new.elim (fun h ↦ Or.inl ⟨h, fun j ↦ Fin.elim0 j⟩)
      (fun h ↦ Or.inr ⟨h, fun j ↦ Fin.elim0 j⟩))

/-- Non-vacuity witness for `twoSpinonDressedFormFactor_succ_lt` at `N = 3, m = 1`: all hypotheses
(including injectivity of `Fin.snoc h hNew` and `Fin.snoc p pNew`) hold simultaneously on
`barmu = ![-2, -1, 1, 2]`, `h = ![-2, -1, 1]`, `p = ![8]`, `hNew = 2`, `pNew = 7`, `L = 1`, and
$0 < F_2 < F_1$. -/
theorem twoSpinonDressedFormFactor_succ_lt_nonvacuous :
    let barmu : Fin 4 → ℝ := ![-2, -1, 1, 2]
    let h : Fin 3 → ℝ := ![-2, -1, 1]
    let p : Fin 1 → ℝ := ![8]
    let hNew : ℝ := 2
    let pNew : ℝ := 7
    let L : ℝ := 1
    (1 : ℕ) ≤ 3 ∧
      StrictMono barmu ∧
      0 < L ∧
      Function.Injective h ∧
      Function.Injective p ∧
      (∀ l, h l ∈ Set.range barmu) ∧
      hNew ∈ Set.range barmu ∧
      (∀ j l, barmu j ≠ p l) ∧
      (∀ j l, twoSpinonMidpoints barmu j ≠ p l) ∧
      (∀ j l, h j ≠ p l) ∧
      ((2 * barmu (Fin.last 3) - barmu 0 < pNew ∧ ∀ j : Fin 1, pNew ≤ p j) ∨
        (pNew < 2 * barmu 0 - barmu (Fin.last 3) ∧ ∀ j : Fin 1, p j ≤ pNew)) ∧
      Function.Injective (Fin.snoc h hNew) ∧
      Function.Injective (Fin.snoc p pNew) ∧
      0 < twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu)
        (Fin.snoc h hNew) (Fin.snoc p pNew) L ∧
      twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu)
        (Fin.snoc h hNew) (Fin.snoc p pNew) L <
        twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h p L := by
  intro barmu h p hNew pNew L
  have hb0 : barmu 0 = -2 := rfl
  have hb1 : barmu 1 = -1 := rfl
  have hb2 : barmu 2 = 1 := rfl
  have hb3 : barmu 3 = 2 := rfl
  have hb : StrictMono barmu := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [barmu] <;> norm_num at *
  have hL : 0 < L := zero_lt_one
  have hh_range : ∀ l, h l ∈ Set.range barmu := fun l ↦ by
    fin_cases l
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  have hhNew_range : hNew ∈ Set.range barmu := ⟨3, rfl⟩
  have hsnoc_h : (Fin.snoc h hNew : Fin 4 → ℝ) = barmu := by
    ext i; fin_cases i
    · change (Fin.snoc h hNew : Fin 4 → ℝ) (0 : Fin 3).castSucc = barmu 0
      rw [Fin.snoc_castSucc]; rfl
    · change (Fin.snoc h hNew : Fin 4 → ℝ) (1 : Fin 3).castSucc = barmu 1
      rw [Fin.snoc_castSucc]; rfl
    · change (Fin.snoc h hNew : Fin 4 → ℝ) (2 : Fin 3).castSucc = barmu 2
      rw [Fin.snoc_castSucc]; rfl
    · change (Fin.snoc h hNew : Fin 4 → ℝ) (Fin.last 3) = barmu 3
      rw [Fin.snoc_last]; rfl
  have hh_inj : Function.Injective h := fun a b hab ↦ by
    have h1 : (Fin.snoc h hNew : Fin 4 → ℝ) a.castSucc =
        (Fin.snoc h hNew : Fin 4 → ℝ) b.castSucc := by
      simpa [Fin.snoc_castSucc] using hab
    rw [hsnoc_h] at h1
    exact Fin.castSucc_injective _ (hb.injective h1)
  have hp_inj : Function.Injective p := fun a b _ ↦ Subsingleton.elim a b
  have hp_ge : ∀ j : Fin 1, pNew ≤ p j := fun j ↦ by
    rw [Fin.eq_zero j]; norm_num [p, pNew]
  have hsnoc_p_ge : ∀ j : Fin 2, (7 : ℝ) ≤ (Fin.snoc p pNew : Fin 2 → ℝ) j := fun j ↦ by
    fin_cases j
    · change (7 : ℝ) ≤ (Fin.snoc p pNew : Fin 2 → ℝ) (0 : Fin 1).castSucc
      rw [Fin.snoc_castSucc]; norm_num [p]
    · change (7 : ℝ) ≤ (Fin.snoc p pNew : Fin 2 → ℝ) (Fin.last 1)
      rw [Fin.snoc_last]
  have hsnoc_p_inj : Function.Injective (Fin.snoc p pNew) := fun a b hab ↦ by
    have h01 : (Fin.snoc p pNew : Fin 2 → ℝ) 0 ≠ (Fin.snoc p pNew : Fin 2 → ℝ) 1 := by
      change (Fin.snoc p pNew : Fin 2 → ℝ) (0 : Fin 1).castSucc ≠
        (Fin.snoc p pNew : Fin 2 → ℝ) (Fin.last 1)
      rw [Fin.snoc_castSucc, Fin.snoc_last]
      norm_num [p, pNew]
    fin_cases a <;> fin_cases b
    · rfl
    · exact (h01 hab).elim
    · exact (h01 hab.symm).elim
    · rfl
  have hb_le : ∀ j : Fin 4, barmu j ≤ 2 := fun j ↦
    (hb.monotone (Fin.le_last j)).trans_eq hb3
  have hbp : ∀ j l, barmu j ≠ p l := fun j l ↦ by
    have h1 := hb_le j; have h2 := hp_ge l; dsimp [pNew] at h2; linarith
  have hlp : ∀ j l, twoSpinonMidpoints barmu j ≠ p l := fun j l ↦ by
    have h1 := ((twoSpinonMidpoints_mem_Ioo hb j).2).trans_eq hb3
    have h2 := hp_ge l; dsimp [pNew] at h2; linarith
  have hhp : ∀ j l, h j ≠ p l := fun j l ↦ by
    rcases hh_range j with ⟨k, hk⟩; exact hk ▸ hbp k l
  have hp_new :
      (2 * barmu (Fin.last 3) - barmu 0 < pNew ∧ ∀ j : Fin 1, pNew ≤ p j) ∨
      (pNew < 2 * barmu 0 - barmu (Fin.last 3) ∧ ∀ j : Fin 1, p j ≤ pNew) :=
    Or.inl ⟨by rw [show Fin.last 3 = (3 : Fin 4) from rfl, hb3, hb0]; norm_num [pNew], hp_ge⟩
  have hsnoc_h_inj : Function.Injective (Fin.snoc h hNew) := hsnoc_h ▸ hb.injective
  have hF2_pos :
      0 < twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu)
        (Fin.snoc h hNew) (Fin.snoc p pNew) L :=
    twoSpinonDressedFormFactor_pos barmu (twoSpinonMidpoints barmu)
      (Fin.snoc h hNew) (Fin.snoc p pNew) hL hb.injective
      (twoSpinonMidpoints_strictMono hb).injective hsnoc_h_inj hsnoc_p_inj
      (twoSpinonMidpoints_ne_barmu hb)
      (fun j l ↦ hsnoc_h ▸ twoSpinonMidpoints_ne_barmu hb j l)
      (fun j l ↦ by
        have h1 := ((twoSpinonMidpoints_mem_Ioo hb j).2).trans_eq hb3
        have h2 := hsnoc_p_ge l; linarith)
      (fun j l ↦ by have h1 := hb_le j; have h2 := hsnoc_p_ge l; linarith)
      (fun j l ↦ by
        rw [hsnoc_h]; have h1 := hb_le j; have h2 := hsnoc_p_ge l; linarith)
  have hF2_lt :
      twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu)
        (Fin.snoc h hNew) (Fin.snoc p pNew) L <
        twoSpinonDressedFormFactor barmu (twoSpinonMidpoints barmu) h p L :=
    twoSpinonDressedFormFactor_succ_lt (by omega) hb h p hNew pNew hL hh_inj hp_inj
      hh_range hhNew_range hbp hlp hhp hp_new
  exact ⟨by omega, hb, hL, hh_inj, hp_inj, hh_range, hhNew_range, hbp, hlp, hhp,
    hp_new, hsnoc_h_inj, hsnoc_p_inj, hF2_pos, hF2_lt⟩

private lemma prod_tendsto_univ {k : ℕ} (f : Fin k → ℝ → ℝ) (a : Fin k → ℝ) {l : Filter ℝ}
    (hf : ∀ j : Fin k, Tendsto (f j) l (𝓝 (a j))) :
    Tendsto (fun x : ℝ ↦ ∏ j : Fin k, f j x) l (𝓝 (∏ j : Fin k, a j)) := by
  have hgen : ∀ s : Finset (Fin k),
      Tendsto (fun x : ℝ ↦ ∏ j ∈ s, f j x) l (𝓝 (∏ j ∈ s, a j)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simpa using tendsto_const_nhds
    | @insert j s hj ih => simp only [Finset.prod_insert hj]; exact (hf j).mul ih
  exact hgen Finset.univ

private lemma tendsto_twoSpinonDressedFormFactor_succ_of_inv {N m : ℕ}
    (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ) (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ)
    (hNew L : ℝ) {l : Filter ℝ} (hl0 : ∀ᶠ x in l, x ≠ 0)
    (hlinv : Tendsto (fun x : ℝ ↦ x⁻¹) l (𝓝 0)) :
    Tendsto (fun pNew : ℝ ↦
        twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) (Fin.snoc p pNew) L) l (𝓝 0) := by
  let C : ℝ := twoSpinonDressedFormFactor barmu lam h p L *
    ((∏ j : Fin N, (lam j - hNew) ^ 2) / dotProdDiff barmu hNew) *
    ((∏ j : Fin (m + 2), (h j - hNew) ^ 2) / (∏ j : Fin m, (hNew - p j) ^ 2))
  let numS (x : ℝ) : ℝ :=
    (∏ j : Fin (N + 1), (barmu j * x⁻¹ - 1) ^ 2) * (∏ j : Fin m, (p j * x⁻¹ - 1) ^ 2)
  let denS (x : ℝ) : ℝ :=
    (∏ j : Fin N, (lam j * x⁻¹ - 1) ^ 2) * (∏ j : Fin (m + 2), (h j * x⁻¹ - 1) ^ 2) *
      (hNew * x⁻¹ - 1) ^ 2
  have hlinv_one : ∀ y : ℝ, Tendsto (fun x : ℝ ↦ (y * x⁻¹ - 1) ^ 2) l (𝓝 1) := fun y ↦ by
    simpa using (((tendsto_const_nhds (x := y)).mul hlinv).sub
      (tendsto_const_nhds (x := (1 : ℝ)))).pow 2
  have hlinv_prod : ∀ {k : ℕ} (v : Fin k → ℝ),
      Tendsto (fun x : ℝ ↦ ∏ j : Fin k, (v j * x⁻¹ - 1) ^ 2) l (𝓝 1) := fun v ↦ by
    simpa using prod_tendsto_univ (fun j x ↦ (v j * x⁻¹ - 1) ^ 2) (fun _ ↦ 1)
      (fun j ↦ hlinv_one (v j))
  have hq_lim : Tendsto (fun x : ℝ ↦ C * (x⁻¹ ^ 4 * (numS x / denS x))) l (𝓝 0) := by
    have hnum : Tendsto numS l (𝓝 1) := by
      simpa only [mul_one] using (hlinv_prod barmu).mul (hlinv_prod p)
    have hden : Tendsto denS l (𝓝 1) := by
      simpa only [mul_one] using ((hlinv_prod lam).mul (hlinv_prod h)).mul (hlinv_one hNew)
    simpa using (tendsto_const_nhds (x := C)).mul ((hlinv.pow 4).mul (hnum.div hden one_ne_zero))
  refine hq_lim.congr' ?_
  filter_upwards [hl0] with x hx
  have hprod_factor : ∀ {k : ℕ} (v : Fin k → ℝ),
      (∏ j : Fin k, (v j - x) ^ 2) = x ^ (2 * k) * ∏ j : Fin k, (v j * x⁻¹ - 1) ^ 2 := fun v ↦ by
    calc
      (∏ j : Fin _, (v j - x) ^ 2) = ∏ j : Fin _, (x ^ 2 * (v j * x⁻¹ - 1) ^ 2) :=
        Finset.prod_congr rfl fun j _ ↦ by field_simp [hx]
      _ = x ^ (2 * _) * ∏ j : Fin _, (v j * x⁻¹ - 1) ^ 2 := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          ← pow_mul]
  have hhnew_factor : (hNew - x) ^ 2 = x ^ 2 * (hNew * x⁻¹ - 1) ^ 2 := by field_simp [hx]
  have hp_den : (∏ l : Fin (m + 1), (hNew - (Fin.snoc p x : Fin (m + 1) → ℝ) l) ^ 2) =
      (∏ j : Fin m, (hNew - p j) ^ 2) * (hNew - x) ^ 2 := by
    rw [Fin.prod_univ_castSucc]
    exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun l _ ↦ by rw [Fin.snoc_castSucc])
      (by rw [Fin.snoc_last])
  rw [twoSpinonDressedFormFactor_succ, hp_den]
  have hrw :
      twoSpinonDressedFormFactor barmu lam h p L *
          (((∏ j : Fin N, (lam j - hNew) ^ 2) * (∏ j : Fin (N + 1), (barmu j - x) ^ 2)) /
            (dotProdDiff barmu hNew * ∏ j : Fin N, (lam j - x) ^ 2)) *
          (((∏ j : Fin (m + 2), (h j - hNew) ^ 2) * (∏ j : Fin m, (p j - x) ^ 2)) /
            ((∏ j : Fin (m + 2), (h j - x) ^ 2) *
              ((∏ j : Fin m, (hNew - p j) ^ 2) * (hNew - x) ^ 2))) =
        C * (((∏ j : Fin (N + 1), (barmu j - x) ^ 2) * (∏ j : Fin m, (p j - x) ^ 2)) /
          ((∏ j : Fin N, (lam j - x) ^ 2) * (∏ j : Fin (m + 2), (h j - x) ^ 2) *
            (hNew - x) ^ 2)) := by
    dsimp only [C]; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [hrw, hprod_factor barmu, hprod_factor p, hprod_factor lam, hprod_factor h, hhnew_factor]
  have hpow_num : x ^ (2 * (N + 1)) * x ^ (2 * m) = x ^ (2 * N + 2 * m + 2) := by
    rw [← pow_add]; congr 1; ring
  have hpow_den : x ^ (2 * N) * x ^ (2 * (m + 2)) * x ^ 2 = x ^ (2 * N + 2 * m + 2) * x ^ 4 := by
    rw [← pow_add, ← pow_add]; ring
  have hnum_eq :
      (x ^ (2 * (N + 1)) * ∏ j : Fin (N + 1), (barmu j * x⁻¹ - 1) ^ 2) *
          (x ^ (2 * m) * ∏ j : Fin m, (p j * x⁻¹ - 1) ^ 2) =
        x ^ (2 * N + 2 * m + 2) * numS x := by rw [mul_mul_mul_comm, hpow_num]
  have hden_eq :
      (x ^ (2 * N) * ∏ j : Fin N, (lam j * x⁻¹ - 1) ^ 2) *
          (x ^ (2 * (m + 2)) * ∏ j : Fin (m + 2), (h j * x⁻¹ - 1) ^ 2) *
          (x ^ 2 * (hNew * x⁻¹ - 1) ^ 2) =
        x ^ (2 * N + 2 * m + 2) * (x ^ 4 * denS x) := by
    rw [mul_mul_mul_comm (x ^ (2 * N)), mul_mul_mul_comm, hpow_den, mul_assoc]
  have hmain : numS x / (x ^ 4 * denS x) = x⁻¹ ^ 4 * (numS x / denS x) := by
    rw [mul_comm (x ^ 4), ← div_div, div_eq_mul_inv, div_eq_mul_inv, inv_pow,
      mul_comm _ (x ^ 4)⁻¹]
  rw [hnum_eq, hden_eq, mul_div_mul_left _ _ (pow_ne_zero _ hx), hmain]

/-- General asymptotic vanishing $F_{m+1}(p_{m+3}) \to 0$ as $p_{m+3} \to +\infty$. -/
theorem tendsto_twoSpinonDressedFormFactor_succ_atTop {N m : ℕ}
    (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (hNew L : ℝ) :
    Tendsto (fun pNew : ℝ ↦
        twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) (Fin.snoc p pNew) L) atTop (𝓝 0) :=
  tendsto_twoSpinonDressedFormFactor_succ_of_inv barmu lam h p hNew L
    (eventually_ne_atTop 0) tendsto_inv_atTop_zero

/-- General asymptotic vanishing $F_{m+1}(p_{m+3}) \to 0$ as $p_{m+3} \to -\infty$. -/
theorem tendsto_twoSpinonDressedFormFactor_succ_atBot {N m : ℕ}
    (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (hNew L : ℝ) :
    Tendsto (fun pNew : ℝ ↦
        twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) (Fin.snoc p pNew) L) atBot (𝓝 0) :=
  tendsto_twoSpinonDressedFormFactor_succ_of_inv barmu lam h p hNew L
    (eventually_ne_atBot 0) tendsto_inv_atBot_zero

/-- General $p_{m+3} \to \pm\infty$ decreasing monotonicity theorem (repaired Sec. 4.1):
whenever $0 < F_m$, there exists a threshold $R \in \mathbb{R}$ such that $F_{m+1}(p_{m+3}) < F_m$
for all $|p_{m+3}| \ge R$. -/
theorem twoSpinonDressedFormFactor_succ_lt_eventually {N m : ℕ}
    (barmu : Fin (N + 1) → ℝ) (lam : Fin N → ℝ)
    (h : Fin (m + 2) → ℝ) (p : Fin m → ℝ) (hNew L : ℝ)
    (hFm : 0 < twoSpinonDressedFormFactor barmu lam h p L) :
    ∃ R : ℝ, ∀ pNew : ℝ, R ≤ |pNew| →
      twoSpinonDressedFormFactor barmu lam (Fin.snoc h hNew) (Fin.snoc p pNew) L <
        twoSpinonDressedFormFactor barmu lam h p L := by
  have htop := (tendsto_twoSpinonDressedFormFactor_succ_atTop barmu lam h p hNew L).eventually
    (Iio_mem_nhds hFm)
  have hbot := (tendsto_twoSpinonDressedFormFactor_succ_atBot barmu lam h p hNew L).eventually
    (Iio_mem_nhds hFm)
  rw [eventually_atTop] at htop; rw [eventually_atBot] at hbot
  rcases htop with ⟨R₁, hR₁⟩; rcases hbot with ⟨R₂, hR₂⟩
  refine ⟨max R₁ (-R₂) + 1, fun pNew hpNew ↦ ?_⟩
  rcases le_or_gt 0 pNew with hp0 | hp0
  · rw [abs_of_nonneg hp0] at hpNew; exact hR₁ pNew (by linarith [le_max_left R₁ (-R₂)])
  · rw [abs_of_neg hp0] at hpNew; exact hR₂ pNew (by linarith [le_max_right R₁ (-R₂)])

end Papers.arxiv_2410_20929

end
