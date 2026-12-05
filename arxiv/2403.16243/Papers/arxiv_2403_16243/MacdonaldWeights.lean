module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Frieden, Florian Schreier-Aigner,
   "$qt$RSK${}^*$: A probabilistic dual RSK correspondence for Macdonald polynomials",
   arXiv:2403.16243, https://arxiv.org/abs/2403.16243. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Basic
public import TauCeti.Combinatorics.Young.HookLength.Basic
public import TauCeti.Combinatorics.Young.Interlacing
public import TauCeti.Combinatorics.Young.Kostka
public import TauCeti.Combinatorics.Young.VerticalStrip
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Basic

import Mathlib.Algebra.Order.Ring.Pow
import TauCeti.RingTheory.MvPolynomial.Symmetric.Schur.Branching

/-!
# Macdonald Weights, Polynomials, and Probabilistic Bijections

This module formalizes the `(q, t)`-hook-length weights, skew weights `ψ_{λ/μ}`, `φ*_{λ/μ}`,
`φ_{λ/μ}`, tableau weights, combinatorial monomial expansions of the Macdonald polynomials `P_λ`
and `Q_λ`, probabilistic bijections between finite weighted sets, and the local weights
`ω_{λ,ρ}(μ)` and `ω̄_{λ,ρ}(ν)`.

All definitions and theorems are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2403_16243

open scoped BigOperators

/-! ### Generic `(q, t)` parameters and canonical witnesses -/

/-- Genericity condition on `(q, t)`: both parameters are nonzero and no nontrivial nonnegative
monomial `q ^ a * t ^ b` equals `1`, ensuring all `(q, t)`-hook-lengths are nonzero. -/
def IsGenericQT {K : Type*} [CommRing K] (q t : K) : Prop :=
  q ≠ 0 ∧ t ≠ 0 ∧ ∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) → q ^ a * t ^ b ≠ 1

/-- Unfolding characterization of `IsGenericQT`. -/
theorem isGenericQT_iff {K : Type*} [CommRing K] {q t : K} :
    IsGenericQT q t ↔ q ≠ 0 ∧ t ≠ 0 ∧ ∀ a b : ℕ, (a ≠ 0 ∨ b ≠ 0) → q ^ a * t ^ b ≠ 1 :=
  Iff.rfl

/-- Under `IsGenericQT q t`, `1 ≠ 0` in the base ring. -/
theorem IsGenericQT.one_ne_zero {K : Type*} [CommRing K] {q t : K} (h : IsGenericQT q t) :
    (1 : K) ≠ 0 :=
  fun h10 ↦ h.1 (by rw [← mul_one q, h10, mul_zero])

/-- Under `IsGenericQT q t`, every nontrivial factor `1 - q ^ a * t ^ b` is nonzero. -/
theorem IsGenericQT.one_sub_pow_mul_pow_ne_zero {K : Type*} [CommRing K] {q t : K}
    (h : IsGenericQT q t) {a b : ℕ} (hab : a ≠ 0 ∨ b ≠ 0) : 1 - q ^ a * t ^ b ≠ 0 :=
  sub_ne_zero.mpr (h.2.2 a b hab).symm

/-- Genericity is symmetric in `q` and `t`. -/
theorem isGenericQT_symm {K : Type*} [CommRing K] {q t : K} (h : IsGenericQT q t) :
    IsGenericQT t q :=
  ⟨h.2.1, h.1, fun a b hab ↦ by rw [mul_comm]; exact h.2.2 b a hab.symm⟩

/-- Over a field, genericity is preserved under inverting both parameters. -/
theorem isGenericQT_inv {K : Type*} [Field K] {q t : K} (h : IsGenericQT q t) :
    IsGenericQT q⁻¹ t⁻¹ := by
  refine ⟨inv_ne_zero h.1, inv_ne_zero h.2.1, fun a b hab h1 ↦ h.2.2 a b hab ?_⟩
  have hinv : (q ^ a * t ^ b)⁻¹ = 1 := by
    rw [mul_inv, ← inv_pow, ← inv_pow]
    exact h1
  simpa using congrArg Inv.inv hinv

/-- The field of rational functions `ℚ(q, t)` in two formal indeterminates over `ℚ`. -/
abbrev QTRatFunc : Type := FractionRing (MvPolynomial (Fin 2) ℚ)

/-- The formal indeterminate `q` in `ℚ(q, t)`. -/
noncomputable def qVar : QTRatFunc :=
  algebraMap (MvPolynomial (Fin 2) ℚ) QTRatFunc (MvPolynomial.X 0)

/-- The formal indeterminate `t` in `ℚ(q, t)`. -/
noncomputable def tVar : QTRatFunc :=
  algebraMap (MvPolynomial (Fin 2) ℚ) QTRatFunc (MvPolynomial.X 1)

/-- Defining equation for `qVar`. -/
theorem qVar_def :
    qVar = algebraMap (MvPolynomial (Fin 2) ℚ) QTRatFunc (MvPolynomial.X 0) :=
  (rfl)

/-- Defining equation for `tVar`. -/
theorem tVar_def :
    tVar = algebraMap (MvPolynomial (Fin 2) ℚ) QTRatFunc (MvPolynomial.X 1) :=
  (rfl)

/-- The formal indeterminates `q, t ∈ ℚ(q, t)` satisfy `IsGenericQT`. -/
theorem isGenericQT_qVar_tVar : IsGenericQT qVar tVar := by
  have hinj := IsFractionRing.injective (MvPolynomial (Fin 2) ℚ) QTRatFunc
  refine ⟨?_, ?_, ?_⟩
  · intro hq
    rw [qVar_def] at hq
    exact MvPolynomial.X_ne_zero 0 (hinj (hq.trans (map_zero _).symm))
  · intro ht
    rw [tVar_def] at ht
    exact MvPolynomial.X_ne_zero 1 (hinj (ht.trans (map_zero _).symm))
  · intro a b hab h1
    have hpoly : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ^ a *
        (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ^ b = 1 := by
      apply hinj
      simpa [qVar_def, tVar_def] using h1
    have heval := congrArg (MvPolynomial.eval (fun _ : Fin 2 ↦ (2 : ℚ))) hpoly
    simp only [map_mul, map_pow, MvPolynomial.eval_X, map_one, ← pow_add] at heval
    have hnat : (2 : ℕ) ^ (a + b) = 1 := by exact_mod_cast heval
    have hgt : 1 < 2 ^ (a + b) := one_lt_pow₀ (by norm_num) (by omega)
    omega

/-- Real parameters `q, t ∈ (0, 1)` satisfy `IsGenericQT`. -/
theorem isGenericQT_real_Ioo {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht0 : 0 < t) (ht1 : t < 1) :
    IsGenericQT q t := by
  refine ⟨hq0.ne', ht0.ne', fun a b hab ↦ ne_of_lt ?_⟩
  rcases hab with ha | hb
  · calc q ^ a * t ^ b ≤ q ^ a * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ ht0.le ht1.le) (pow_pos hq0 a).le
      _ = q ^ a := mul_one _
      _ < 1 := pow_lt_one₀ hq0.le hq1 ha
  · calc q ^ a * t ^ b ≤ 1 * t ^ b :=
        mul_le_mul_of_nonneg_right (pow_le_one₀ hq0.le hq1.le) (pow_pos ht0 b).le
      _ = t ^ b := one_mul _
      _ < 1 := pow_lt_one₀ ht0.le ht1 hb

/-- Real parameters `q, t ∈ (1, ∞)` satisfy `IsGenericQT`. -/
theorem isGenericQT_real_Ioi {q t : ℝ} (hq : 1 < q) (ht : 1 < t) : IsGenericQT q t := by
  have hinv := isGenericQT_inv
    (isGenericQT_real_Ioo (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ hq)
      (inv_pos.mpr (by linarith)) (inv_lt_one_of_one_lt₀ ht))
  simpa [inv_inv] using hinv

/-! ### `(q, t)`-hook-lengths and `b_λ(c)` -/

section HookWeights

variable {K : Type*}

/-- Lower `(q, t)`-hook-length `1 - q^{a_λ(c)} t^{ℓ_λ(c) + 1}` for `c ∈ λ`, and `1` otherwise. -/
def hl [CommRing K] (q t : K) (lam : YoungDiagram) (c : ℕ × ℕ) : K :=
  if c ∈ lam then 1 - q ^ lam.armLength c * t ^ (lam.legLength c + 1) else 1

/-- Upper `(q, t)`-hook-length `1 - q^{a_λ(c) + 1} t^{ℓ_λ(c)}` for `c ∈ λ`, and `1` otherwise. -/
def ha [CommRing K] (q t : K) (lam : YoungDiagram) (c : ℕ × ℕ) : K :=
  if c ∈ lam then 1 - q ^ (lam.armLength c + 1) * t ^ lam.legLength c else 1

/-- Ratio `b_λ(c) = h_λ^ℓ(c) / h_λ^a(c)` of lower to upper `(q, t)`-hook-lengths. -/
def bWeight [Field K] (q t : K) (lam : YoungDiagram) (c : ℕ × ℕ) : K :=
  hl q t lam c / ha q t lam c

/-- Defining formula for `hl`. -/
theorem hl_def [CommRing K] (q t : K) (lam : YoungDiagram) (c : ℕ × ℕ) :
    hl q t lam c =
      if c ∈ lam then 1 - q ^ lam.armLength c * t ^ (lam.legLength c + 1) else 1 :=
  (rfl)

/-- Defining formula for `ha`. -/
theorem ha_def [CommRing K] (q t : K) (lam : YoungDiagram) (c : ℕ × ℕ) :
    ha q t lam c =
      if c ∈ lam then 1 - q ^ (lam.armLength c + 1) * t ^ lam.legLength c else 1 :=
  (rfl)

/-- Defining formula for `bWeight`. -/
theorem bWeight_def [Field K] (q t : K) (lam : YoungDiagram) (c : ℕ × ℕ) :
    bWeight q t lam c = hl q t lam c / ha q t lam c :=
  (rfl)

/-- Evaluation of `hl` on a cell in `lam`. -/
@[simp]
theorem hl_of_mem [CommRing K] (q t : K) {lam : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ lam) :
    hl q t lam c = 1 - q ^ lam.armLength c * t ^ (lam.legLength c + 1) := by
  rw [hl_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hc h

/-- Evaluation of `hl` on a cell outside `lam`. -/
@[simp]
theorem hl_of_notMem [CommRing K] (q t : K) {lam : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ lam) :
    hl q t lam c = 1 := by
  rw [hl_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc

/-- Evaluation of `ha` on a cell in `lam`. -/
@[simp]
theorem ha_of_mem [CommRing K] (q t : K) {lam : YoungDiagram} {c : ℕ × ℕ} (hc : c ∈ lam) :
    ha q t lam c = 1 - q ^ (lam.armLength c + 1) * t ^ lam.legLength c := by
  rw [ha_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hc h

/-- Evaluation of `ha` on a cell outside `lam`. -/
@[simp]
theorem ha_of_notMem [CommRing K] (q t : K) {lam : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ lam) :
    ha q t lam c = 1 := by
  rw [ha_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hc

/-- Outside `lam`, `bWeight q t lam c = 1`. -/
@[simp]
theorem bWeight_of_notMem [Field K] (q t : K) {lam : YoungDiagram} {c : ℕ × ℕ} (hc : c ∉ lam) :
    bWeight q t lam c = 1 := by
  rw [bWeight_def, hl_of_notMem q t hc, ha_of_notMem q t hc, div_one]

/-- Under generic `(q, t)`, `hl q t lam c` is nonzero. -/
theorem hl_ne_zero [CommRing K] {q t : K} (hqt : IsGenericQT q t) (lam : YoungDiagram)
    (c : ℕ × ℕ) : hl q t lam c ≠ 0 := by
  by_cases hc : c ∈ lam
  · rw [hl_of_mem q t hc]
    exact hqt.one_sub_pow_mul_pow_ne_zero (Or.inr (Nat.succ_ne_zero _))
  · rw [hl_of_notMem q t hc]
    exact hqt.one_ne_zero

/-- Under generic `(q, t)`, `ha q t lam c` is nonzero. -/
theorem ha_ne_zero [CommRing K] {q t : K} (hqt : IsGenericQT q t) (lam : YoungDiagram)
    (c : ℕ × ℕ) : ha q t lam c ≠ 0 := by
  by_cases hc : c ∈ lam
  · rw [ha_of_mem q t hc]
    exact hqt.one_sub_pow_mul_pow_ne_zero (Or.inl (Nat.succ_ne_zero _))
  · rw [ha_of_notMem q t hc]
    exact hqt.one_ne_zero

/-- Under generic `(q, t)`, `bWeight q t lam c` is nonzero. -/
theorem bWeight_ne_zero [Field K] {q t : K} (hqt : IsGenericQT q t) (lam : YoungDiagram)
    (c : ℕ × ℕ) : bWeight q t lam c ≠ 0 :=
  div_ne_zero (hl_ne_zero hqt lam c) (ha_ne_zero hqt lam c)

/-- Transposing a diagram and swapping `(q, t)` sends `hl` to `ha` at the swapped cell. -/
theorem hl_transpose [CommRing K] (q t : K) (lam : YoungDiagram) (c : ℕ × ℕ) :
    hl t q lam.transpose c = ha q t lam c.swap := by
  simp only [hl_def, ha_def, YoungDiagram.mem_transpose, YoungDiagram.armLength_transpose,
    YoungDiagram.legLength_transpose]
  by_cases hc : c.swap ∈ lam <;> simp [hc, mul_comm]

/-- Transposing a diagram and swapping `(q, t)` sends `ha` to `hl` at the swapped cell. -/
theorem ha_transpose [CommRing K] (q t : K) (lam : YoungDiagram) (c : ℕ × ℕ) :
    ha t q lam.transpose c = hl q t lam c.swap := by
  simp only [hl_def, ha_def, YoungDiagram.mem_transpose, YoungDiagram.armLength_transpose,
    YoungDiagram.legLength_transpose]
  by_cases hc : c.swap ∈ lam <;> simp [hc, mul_comm]

/-- Transposing a diagram and swapping `(q, t)` inverts `bWeight` at the swapped cell. -/
theorem bWeight_transpose [Field K] (q t : K) (lam : YoungDiagram) (c : ℕ × ℕ) :
    bWeight t q lam.transpose c = (bWeight q t lam c.swap)⁻¹ := by
  rw [bWeight_def, bWeight_def, hl_transpose, ha_transpose, inv_div]

/-- When `q = t`, lower and upper hook-lengths coincide. -/
theorem hl_eq_ha_of_eq [CommRing K] (t : K) (lam : YoungDiagram) (c : ℕ × ℕ) :
    hl t t lam c = ha t t lam c := by
  simp only [hl_def, ha_def]
  split_ifs
  · rw [← pow_add, ← pow_add]; congr 2; omega
  · rfl

/-- When `q = t` is not a root of unity, `bWeight t t lam c = 1`. -/
theorem bWeight_diag [Field K] {t : K} (ht : ∀ k > 0, t ^ k ≠ 1) (lam : YoungDiagram)
    (c : ℕ × ℕ) : bWeight t t lam c = 1 := by
  by_cases hc : c ∈ lam
  · rw [bWeight_def, hl_eq_ha_of_eq, div_self]
    rw [ha_of_mem t t hc, ← pow_add]
    exact sub_ne_zero.mpr (ht _ (by omega)).symm
  · exact bWeight_of_notMem t t hc

end HookWeights

/-! ### Row cells, column cells, and skew Macdonald weights -/

/-- Cells of `lam` lying in the same row as some cell of `lam \ mu`. -/
def rowCells (lam mu : YoungDiagram) : Finset (ℕ × ℕ) :=
  lam.cells.filter fun c ↦ ∃ d ∈ lam.cells \ mu.cells, d.1 = c.1

/-- Cells of `lam` lying in the same column as some cell of `lam \ mu`. -/
def colCells (lam mu : YoungDiagram) : Finset (ℕ × ℕ) :=
  lam.cells.filter fun c ↦ ∃ d ∈ lam.cells \ mu.cells, d.2 = c.2

/-- Membership characterization for `rowCells`. -/
@[simp]
theorem mem_rowCells {lam mu : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ rowCells lam mu ↔ c ∈ lam ∧ ∃ d, d ∈ lam ∧ d ∉ mu ∧ d.1 = c.1 := by
  simp only [rowCells, Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells]; tauto

/-- Membership characterization for `colCells`. -/
@[simp]
theorem mem_colCells {lam mu : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ colCells lam mu ↔ c ∈ lam ∧ ∃ d, d ∈ lam ∧ d ∉ mu ∧ d.2 = c.2 := by
  simp only [colCells, Finset.mem_filter, Finset.mem_sdiff, YoungDiagram.mem_cells]; tauto

/-- Row-length characterization:
`c ∈ rowCells lam mu ↔ c ∈ lam ∧ mu.rowLen c.1 < lam.rowLen c.1`. -/
theorem mem_rowCells_iff_rowLen_lt {lam mu : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ rowCells lam mu ↔ c ∈ lam ∧ mu.rowLen c.1 < lam.rowLen c.1 := by
  rw [mem_rowCells]
  refine and_congr_right fun _ ↦ ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨⟨i, j⟩, hlam, hmu, rfl⟩
    rw [YoungDiagram.mem_iff_lt_rowLen] at hlam hmu; omega
  · exact ⟨(c.1, mu.rowLen c.1), YoungDiagram.mem_iff_lt_rowLen.mpr hlt,
      by simp [YoungDiagram.mem_iff_lt_rowLen], rfl⟩

/-- Column-length characterization:
`c ∈ colCells lam mu ↔ c ∈ lam ∧ mu.colLen c.2 < lam.colLen c.2`. -/
theorem mem_colCells_iff_colLen_lt {lam mu : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ colCells lam mu ↔ c ∈ lam ∧ mu.colLen c.2 < lam.colLen c.2 := by
  rw [mem_colCells]
  refine and_congr_right fun _ ↦ ⟨?_, fun hlt ↦ ?_⟩
  · rintro ⟨⟨i, j⟩, hlam, hmu, rfl⟩
    rw [YoungDiagram.mem_iff_lt_colLen] at hlam hmu; omega
  · exact ⟨(mu.colLen c.2, c.2), YoungDiagram.mem_iff_lt_colLen.mpr hlt,
      by simp [YoungDiagram.mem_iff_lt_colLen], rfl⟩

/-- Transposition sends `colCells` to `rowCells`. -/
theorem rowCells_transpose (lam mu : YoungDiagram) :
    rowCells lam.transpose mu.transpose =
      (colCells lam mu).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext c
  rw [Finset.mem_map_equiv, mem_rowCells_iff_rowLen_lt, mem_colCells_iff_colLen_lt]
  simp [YoungDiagram.mem_transpose, YoungDiagram.rowLen_transpose]

/-- Transposition sends `rowCells` to `colCells`. -/
theorem colCells_transpose (lam mu : YoungDiagram) :
    colCells lam.transpose mu.transpose =
      (rowCells lam mu).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
  ext c
  rw [Finset.mem_map_equiv, mem_colCells_iff_colLen_lt, mem_rowCells_iff_rowLen_lt]
  simp [YoungDiagram.mem_transpose, YoungDiagram.colLen_transpose]

/-- `rowCells lam lam` is empty. -/
@[simp]
theorem rowCells_self (lam : YoungDiagram) : rowCells lam lam = ∅ := by
  ext c; simp

/-- `colCells lam lam` is empty. -/
@[simp]
theorem colCells_self (lam : YoungDiagram) : colCells lam lam = ∅ := by
  ext c; simp

section SkewWeights

variable {K : Type*} [Field K]

/-- The skew Macdonald weight `ψ_{λ/μ}(q, t)`. -/
def psiSkew (q t : K) (lam mu : YoungDiagram) : K :=
  ∏ c ∈ rowCells lam mu \ colCells lam mu, bWeight q t mu c / bWeight q t lam c

/-- The dual skew Macdonald weight `φ*_{λ/μ}(q, t)`. -/
def phiStarSkew (q t : K) (lam mu : YoungDiagram) : K :=
  ∏ c ∈ colCells lam mu \ rowCells lam mu, bWeight q t lam c / bWeight q t mu c

/-- The skew Macdonald weight `φ_{λ/μ}(q, t)` used in the monomial expansion of `Q_λ`. -/
def phiSkew (q t : K) (lam mu : YoungDiagram) : K :=
  ∏ c ∈ colCells lam mu, bWeight q t lam c / bWeight q t mu c

/-- Defining product formula for `psiSkew`. -/
theorem psiSkew_def (q t : K) (lam mu : YoungDiagram) :
    psiSkew q t lam mu =
      ∏ c ∈ rowCells lam mu \ colCells lam mu, bWeight q t mu c / bWeight q t lam c :=
  (rfl)

/-- Defining product formula for `phiStarSkew`. -/
theorem phiStarSkew_def (q t : K) (lam mu : YoungDiagram) :
    phiStarSkew q t lam mu =
      ∏ c ∈ colCells lam mu \ rowCells lam mu, bWeight q t lam c / bWeight q t mu c :=
  (rfl)

/-- Defining product formula for `phiSkew`. -/
theorem phiSkew_def (q t : K) (lam mu : YoungDiagram) :
    phiSkew q t lam mu =
      ∏ c ∈ colCells lam mu, bWeight q t lam c / bWeight q t mu c :=
  (rfl)

/-- `ψ_{λ/λ}(q, t) = 1`. -/
@[simp]
theorem psiSkew_self (q t : K) (lam : YoungDiagram) : psiSkew q t lam lam = 1 := by
  simp [psiSkew_def]

/-- `φ*_{λ/λ}(q, t) = 1`. -/
@[simp]
theorem phiStarSkew_self (q t : K) (lam : YoungDiagram) : phiStarSkew q t lam lam = 1 := by
  simp [phiStarSkew_def]

/-- `φ_{λ/λ}(q, t) = 1`. -/
@[simp]
theorem phiSkew_self (q t : K) (lam : YoungDiagram) : phiSkew q t lam lam = 1 := by
  simp [phiSkew_def]

/-- Under generic `(q, t)`, `psiSkew q t lam mu` is nonzero. -/
theorem psiSkew_ne_zero {q t : K} (hqt : IsGenericQT q t) (lam mu : YoungDiagram) :
    psiSkew q t lam mu ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun c _ ↦
    div_ne_zero (bWeight_ne_zero hqt mu c) (bWeight_ne_zero hqt lam c)

/-- Under generic `(q, t)`, `phiStarSkew q t lam mu` is nonzero. -/
theorem phiStarSkew_ne_zero {q t : K} (hqt : IsGenericQT q t) (lam mu : YoungDiagram) :
    phiStarSkew q t lam mu ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun c _ ↦
    div_ne_zero (bWeight_ne_zero hqt lam c) (bWeight_ne_zero hqt mu c)

/-- Under generic `(q, t)`, `phiSkew q t lam mu` is nonzero. -/
theorem phiSkew_ne_zero {q t : K} (hqt : IsGenericQT q t) (lam mu : YoungDiagram) :
    phiSkew q t lam mu ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun c _ ↦
    div_ne_zero (bWeight_ne_zero hqt lam c) (bWeight_ne_zero hqt mu c)

/-- Duality `φ*_{λ/μ}(q, t) = ψ_{λ'/μ'}(t, q)`. -/
theorem phiStarSkew_eq_psiSkew_transpose (q t : K) (lam mu : YoungDiagram) :
    phiStarSkew q t lam mu = psiSkew t q lam.transpose mu.transpose := by
  rw [phiStarSkew_def, psiSkew_def, rowCells_transpose, colCells_transpose]
  have hsdiff :
      (colCells lam mu).map (Equiv.prodComm ℕ ℕ).toEmbedding \
        (rowCells lam mu).map (Equiv.prodComm ℕ ℕ).toEmbedding =
      (colCells lam mu \ rowCells lam mu).map (Equiv.prodComm ℕ ℕ).toEmbedding := by
    ext c; simp [Finset.mem_map_equiv]
  rw [hsdiff, Finset.prod_map]
  refine Finset.prod_congr rfl fun c _ ↦ ?_
  simp only [Equiv.coe_toEmbedding, Equiv.prodComm_apply, bWeight_transpose, Prod.swap_swap]
  exact (inv_div_inv (bWeight q t mu c) (bWeight q t lam c)).symm

/-- When `q = t` is not a root of unity, `ψ_{λ/μ}(t, t) = 1`. -/
theorem psiSkew_diag {t : K} (ht : ∀ k > 0, t ^ k ≠ 1) (lam mu : YoungDiagram) :
    psiSkew t t lam mu = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by rw [bWeight_diag ht, bWeight_diag ht, div_one]

/-- When `q = t` is not a root of unity, `φ*_{λ/μ}(t, t) = 1`. -/
theorem phiStarSkew_diag {t : K} (ht : ∀ k > 0, t ^ k ≠ 1) (lam mu : YoungDiagram) :
    phiStarSkew t t lam mu = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by rw [bWeight_diag ht, bWeight_diag ht, div_one]

/-- When `q = t` is not a root of unity, `φ_{λ/μ}(t, t) = 1`. -/
theorem phiSkew_diag {t : K} (ht : ∀ k > 0, t ^ k ≠ 1) (lam mu : YoungDiagram) :
    phiSkew t t lam mu = 1 :=
  Finset.prod_eq_one fun _ _ ↦ by rw [bWeight_diag ht, bWeight_diag ht, div_one]

/-- When `rho \ mu` has a single cell, `φ_{ρ/μ}(q, t) = ((1 - t) / (1 - q)) * φ*_{ρ/μ}(q, t)`. -/
theorem phiSkew_eq_of_sdiff_card_eq_one (q t : K) {rho mu : YoungDiagram}
    (hcard : (rho.cells \ mu.cells).card = 1) :
    phiSkew q t rho mu = ((1 - t) / (1 - q)) * phiStarSkew q t rho mu := by
  obtain ⟨c₀, hc₀⟩ := Finset.card_eq_one.mp hcard
  have hc₀_mem : c₀ ∈ rho.cells \ mu.cells := hc₀ ▸ Finset.mem_singleton_self c₀
  have hc₀_rho : c₀ ∈ rho := (YoungDiagram.mem_cells _).mp (Finset.mem_sdiff.mp hc₀_mem).1
  have hc₀_not_mu : c₀ ∉ mu := fun h ↦
    (Finset.mem_sdiff.mp hc₀_mem).2 ((YoungDiagram.mem_cells _).mpr h)
  have huniq : ∀ d, d ∈ rho → d ∉ mu → d = c₀ := fun d hdr hdm ↦
    Finset.mem_singleton.mp (hc₀ ▸ Finset.mem_sdiff.mpr
      ⟨(YoungDiagram.mem_cells _).mpr hdr, by simpa using hdm⟩)
  have hcol_eq : colCells rho mu = insert c₀ (colCells rho mu \ rowCells rho mu) := by
    ext c
    simp only [Finset.mem_insert, Finset.mem_sdiff, mem_colCells, mem_rowCells]
    constructor
    · intro hc
      by_cases hr : c ∈ rho ∧ ∃ d, d ∈ rho ∧ d ∉ mu ∧ d.1 = c.1
      · left
        obtain ⟨_, d₁, hd₁r, hd₁m, hd₁eq⟩ := hc
        obtain ⟨_, d₂, hd₂r, hd₂m, hd₂eq⟩ := hr
        ext
        · rw [← hd₂eq, huniq d₂ hd₂r hd₂m]
        · rw [← hd₁eq, huniq d₁ hd₁r hd₁m]
      · exact Or.inr ⟨hc, hr⟩
    · rintro (h | ⟨hc, _⟩)
      · rw [h]; exact ⟨hc₀_rho, c₀, hc₀_rho, hc₀_not_mu, rfl⟩
      · exact hc
  have hc₀_not_sdiff : c₀ ∉ colCells rho mu \ rowCells rho mu := fun h ↦
    (Finset.mem_sdiff.mp h).2 (mem_rowCells.mpr ⟨hc₀_rho, c₀, hc₀_rho, hc₀_not_mu, rfl⟩)
  have harm : rho.armLength c₀ = 0 := by
    rw [YoungDiagram.armLength_eq_zero_iff]
    intro hmem
    have heq := huniq _ hmem fun hm ↦ hc₀_not_mu (mu.up_left_mem le_rfl (Nat.le_succ _) hm)
    have := congrArg Prod.snd heq; omega
  have hleg : rho.legLength c₀ = 0 := by
    rw [YoungDiagram.legLength_eq_zero_iff]
    intro hmem
    have heq := huniq _ hmem fun hm ↦ hc₀_not_mu (mu.up_left_mem (Nat.le_succ _) le_rfl hm)
    have := congrArg Prod.fst heq; omega
  rw [phiSkew_def, hcol_eq, Finset.prod_insert hc₀_not_sdiff, phiStarSkew_def]
  congr 1
  rw [bWeight_of_notMem q t hc₀_not_mu, div_one, bWeight_def, hl_of_mem q t hc₀_rho,
    ha_of_mem q t hc₀_rho, harm, hleg]
  simp

/-- When `mu ≤ rho` and `rho.card = mu.card + 1`,
`φ_{ρ/μ}(q, t) = ((1 - t) / (1 - q)) * φ*_{ρ/μ}(q, t)`. -/
theorem phiSkew_eq_of_covBy (q t : K) {rho mu : YoungDiagram} (hle : mu ≤ rho)
    (hcard : rho.card = mu.card + 1) :
    phiSkew q t rho mu = ((1 - t) / (1 - q)) * phiStarSkew q t rho mu := by
  refine phiSkew_eq_of_sdiff_card_eq_one q t ?_
  rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr hle)]
  change rho.card - mu.card = 1
  omega

end SkewWeights

/-! ### Sub-shapes, tableau weights, and Macdonald polynomials `P_λ`, `Q_λ` -/

/-- The sub-shape `T^{(k)}` consisting of cells of `lam` with entry strictly less than `k`. -/
def subShape {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) (k : ℕ) :
    YoungDiagram where
  cells := lam.cells.filter fun c ↦ T.1 c.1 c.2 < k
  isLowerSet := by
    rintro c d hdc hc
    simp only [Finset.coe_filter, Set.mem_ofPred_eq] at hc ⊢
    exact ⟨lam.isLowerSet hdc hc.1,
      lt_of_le_of_lt (SemistandardYoungTableau.entry_le_of_le T.1 hdc.1 hdc.2 hc.1) hc.2⟩

/-- Membership characterization for `subShape`. -/
@[simp]
theorem mem_subShape {m : ℕ} {lam : YoungDiagram} {T : TauCeti.BoundedSSYT m lam} {k : ℕ}
    {c : ℕ × ℕ} : c ∈ subShape T k ↔ c ∈ lam ∧ T.1 c.1 c.2 < k :=
  Finset.mem_filter

/-- The `0`-th sub-shape is empty. -/
@[simp]
theorem subShape_zero {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) :
    subShape T 0 = ⊥ := by
  ext c; simp

/-- Any sub-shape at threshold `k ≥ m` equals `lam`. -/
theorem subShape_of_le {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) {k : ℕ}
    (hm : m ≤ k) : subShape T k = lam := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_subShape, and_iff_left_iff_imp]
  exact fun hc ↦ lt_of_lt_of_le (TauCeti.BoundedSSYT.entry_lt T hc) hm

/-- The `m`-th sub-shape of a tableau in `m` letters equals `lam`. -/
@[simp]
theorem subShape_self {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) :
    subShape T m = lam :=
  subShape_of_le T le_rfl

/-- Sub-shapes are monotone in the entry threshold. -/
theorem subShape_mono {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) {j k : ℕ}
    (hjk : j ≤ k) : subShape T j ≤ subShape T k := fun _ hc ↦
  let ⟨hlam, hlt⟩ := mem_subShape.mp hc
  mem_subShape.mpr ⟨hlam, lt_of_lt_of_le hlt hjk⟩

/-- Consecutive sub-shapes of a bounded SSYT interlace. -/
theorem interlacedBy_subShape_succ {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam)
    (k : ℕ) : (subShape T (k + 1)).InterlacedBy (subShape T k) := by
  rw [YoungDiagram.interlacedBy_iff]
  intro i
  refine ⟨YoungDiagram.le_rowLen_of_forall_mem fun j hj ↦ ?_,
    YoungDiagram.rowLen_le_of_le (subShape_mono T (Nat.le_succ k)) i⟩
  obtain ⟨hlam, hlt⟩ := mem_subShape.mp (YoungDiagram.mem_iff_lt_rowLen.mpr hj)
  dsimp only at hlt
  have hcol : T.1 i j < T.1 (i + 1) j := T.1.col_strict (Nat.lt_succ_self i) hlam
  exact mem_subShape.mpr ⟨lam.up_left_mem (Nat.le_succ i) le_rfl hlam, by dsimp only; omega⟩

/-- The `m`-th sub-shape of an `(m + 1)`-bounded SSYT equals `TauCeti.BoundedSSYT.restrictShape`. -/
@[simp]
theorem subShape_eq_restrictShape {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT (m + 1) lam) :
    subShape T m = TauCeti.BoundedSSYT.restrictShape T := by
  ext ⟨i, j⟩; simp [TauCeti.BoundedSSYT.mem_restrictShape]

/-- Restricting a tableau preserves sub-shapes for thresholds `k ≤ m`. -/
theorem subShape_restrict {m : ℕ} {lam nu : YoungDiagram} (T : TauCeti.BoundedSSYT (m + 1) lam)
    (hnu : TauCeti.BoundedSSYT.restrictShape T = nu) {k : ℕ} (hk : k ≤ m) :
    subShape (TauCeti.BoundedSSYT.restrict T nu hnu) k = subShape T k := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_subShape, TauCeti.BoundedSSYT.restrict_apply]
  by_cases hmem : ((i, j) : ℕ × ℕ) ∈ nu
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmem h]
    have hmem' := (TauCeti.BoundedSSYT.mem_iff_of_restrictShape_eq hnu).mp hmem
    exact ⟨fun h ↦ ⟨hmem'.1, h.2⟩, fun h ↦ ⟨hmem, h.2⟩⟩
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
    refine ⟨fun h ↦ absurd h.1 hmem, fun ⟨hlam, hlt⟩ ↦ ?_⟩
    exact absurd ((TauCeti.BoundedSSYT.mem_iff_of_restrictShape_eq hnu).mpr
      ⟨hlam, lt_of_lt_of_le hlt hk⟩) hmem

/-- Extending a tableau preserves sub-shapes for thresholds `k ≤ m`. -/
theorem subShape_extend {m : ℕ} {lam nu : YoungDiagram} (h : lam.InterlacedBy nu)
    (T : TauCeti.BoundedSSYT m nu) {k : ℕ} (hk : k ≤ m) :
    subShape (TauCeti.BoundedSSYT.extend h T) k = subShape T k := by
  ext ⟨i, j⟩
  simp only [YoungDiagram.mem_cells, mem_subShape, TauCeti.BoundedSSYT.extend_apply]
  by_cases hnu : ((i, j) : ℕ × ℕ) ∈ nu
  · rw [ite_eq_left_iff.mpr fun h' ↦ absurd hnu h']
    exact ⟨fun h' ↦ ⟨hnu, h'.2⟩, fun h' ↦ ⟨h.le hnu, h'.2⟩⟩
  · rw [ite_eq_right_iff.mpr fun h' ↦ absurd h' hnu]
    refine ⟨fun ⟨hlam, hlt⟩ ↦ ?_, fun h' ↦ absurd h'.1 hnu⟩
    rw [ite_eq_left_iff.mpr fun h' ↦ absurd hlam h'] at hlt; omega

section TableauAndPolynomials

variable {K : Type*} [Field K]

/-- The `(q, t)`-weight `ψ_T(q, t)` of a bounded SSYT. -/
def psiTableau (q t : K) {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) : K :=
  ∏ i ∈ Finset.range m, psiSkew q t (subShape T (i + 1)) (subShape T i)

/-- The `(q, t)`-weight `φ_T(q, t)` of a bounded SSYT. -/
def phiTableau (q t : K) {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) : K :=
  ∏ i ∈ Finset.range m, phiSkew q t (subShape T (i + 1)) (subShape T i)

/-- The dual `(q, t)`-weight `φ*_{T*}(q, t)` of a dual SSYT of shape `lam`. -/
def phiStarDualTableau (q t : K) {n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) : K :=
  ∏ j ∈ Finset.range n,
    phiStarSkew q t (subShape Q (j + 1)).transpose (subShape Q j).transpose

/-- Defining product formula for `psiTableau`. -/
theorem psiTableau_def (q t : K) {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) :
    psiTableau q t T =
      ∏ i ∈ Finset.range m, psiSkew q t (subShape T (i + 1)) (subShape T i) :=
  (rfl)

/-- Defining product formula for `phiTableau`. -/
theorem phiTableau_def (q t : K) {m : ℕ} {lam : YoungDiagram} (T : TauCeti.BoundedSSYT m lam) :
    phiTableau q t T =
      ∏ i ∈ Finset.range m, phiSkew q t (subShape T (i + 1)) (subShape T i) :=
  (rfl)

/-- Defining product formula for `phiStarDualTableau`. -/
theorem phiStarDualTableau_def (q t : K) {n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) :
    phiStarDualTableau q t Q =
      ∏ j ∈ Finset.range n,
        phiStarSkew q t (subShape Q (j + 1)).transpose (subShape Q j).transpose :=
  (rfl)

/-- Duality `φ*_{T*}(q, t) = ψ_T(t, q)` on transposed tableaux. -/
theorem phiStarDualTableau_eq_psiTableau_transpose (q t : K) {n : ℕ} {lam : YoungDiagram}
    (Q : TauCeti.BoundedSSYT n lam.transpose) :
    phiStarDualTableau q t Q = psiTableau t q Q := by
  rw [phiStarDualTableau_def, psiTableau_def]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [phiStarSkew_eq_psiSkew_transpose, YoungDiagram.transpose_transpose,
    YoungDiagram.transpose_transpose]

/-- Factorization of `psiTableau` along restriction of the top letter. -/
theorem psiTableau_restrict (q t : K) {m : ℕ} {lam nu : YoungDiagram}
    (T : TauCeti.BoundedSSYT (m + 1) lam) (hnu : TauCeti.BoundedSSYT.restrictShape T = nu) :
    psiTableau q t T =
      psiSkew q t lam nu * psiTableau q t (TauCeti.BoundedSSYT.restrict T nu hnu) := by
  rw [psiTableau_def, Finset.prod_range_succ, subShape_self, subShape_eq_restrictShape, hnu,
    mul_comm, psiTableau_def]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  rw [subShape_restrict T hnu (by omega), subShape_restrict T hnu (by omega)]

/-- Factorization of `phiTableau` along restriction of the top letter. -/
theorem phiTableau_restrict (q t : K) {m : ℕ} {lam nu : YoungDiagram}
    (T : TauCeti.BoundedSSYT (m + 1) lam) (hnu : TauCeti.BoundedSSYT.restrictShape T = nu) :
    phiTableau q t T =
      phiSkew q t lam nu * phiTableau q t (TauCeti.BoundedSSYT.restrict T nu hnu) := by
  rw [phiTableau_def, Finset.prod_range_succ, subShape_self, subShape_eq_restrictShape, hnu,
    mul_comm, phiTableau_def]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  rw [subShape_restrict T hnu (by omega), subShape_restrict T hnu (by omega)]

/-- Factorization of `psiTableau` along extension by a top letter. -/
theorem psiTableau_extend (q t : K) {m : ℕ} {lam nu : YoungDiagram} (h : lam.InterlacedBy nu)
    (T : TauCeti.BoundedSSYT m nu) :
    psiTableau q t (TauCeti.BoundedSSYT.extend h T) = psiSkew q t lam nu * psiTableau q t T := by
  rw [psiTableau_def, Finset.prod_range_succ, subShape_self, subShape_extend h T le_rfl,
    subShape_self, mul_comm, psiTableau_def]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  rw [subShape_extend h T (by omega), subShape_extend h T (by omega)]

/-- Factorization of `phiTableau` along extension by a top letter. -/
theorem phiTableau_extend (q t : K) {m : ℕ} {lam nu : YoungDiagram} (h : lam.InterlacedBy nu)
    (T : TauCeti.BoundedSSYT m nu) :
    phiTableau q t (TauCeti.BoundedSSYT.extend h T) = phiSkew q t lam nu * phiTableau q t T := by
  rw [phiTableau_def, Finset.prod_range_succ, subShape_self, subShape_extend h T le_rfl,
    subShape_self, mul_comm, phiTableau_def]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have him : i < m := Finset.mem_range.mp hi
  rw [subShape_extend h T (by omega), subShape_extend h T (by omega)]

/-- When `q = t` is not a root of unity, `ψ_T(t, t) = 1`. -/
theorem psiTableau_diag {t : K} (ht : ∀ k > 0, t ^ k ≠ 1) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) : psiTableau t t T = 1 :=
  Finset.prod_eq_one fun _ _ ↦ psiSkew_diag ht _ _

/-- When `q = t` is not a root of unity, `φ_T(t, t) = 1`. -/
theorem phiTableau_diag {t : K} (ht : ∀ k > 0, t ^ k ≠ 1) {m : ℕ} {lam : YoungDiagram}
    (T : TauCeti.BoundedSSYT m lam) : phiTableau t t T = 1 :=
  Finset.prod_eq_one fun _ _ ↦ phiSkew_diag ht _ _

/-- Any tableau of empty shape has `ψ_T(q, t) = 1`. -/
@[simp]
theorem psiTableau_bot (q t : K) {m : ℕ} (T : TauCeti.BoundedSSYT m ⊥) :
    psiTableau q t T = 1 := by
  rw [psiTableau_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hbot : ∀ k, subShape T k = ⊥ := fun k ↦ by ext c; simp
  rw [hbot (i + 1), hbot i, psiSkew_self]

/-- Any tableau of empty shape has `φ_T(q, t) = 1`. -/
@[simp]
theorem phiTableau_bot (q t : K) {m : ℕ} (T : TauCeti.BoundedSSYT m ⊥) :
    phiTableau q t T = 1 := by
  rw [phiTableau_def]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  have hbot : ∀ k, subShape T k = ⊥ := fun k ↦ by ext c; simp
  rw [hbot (i + 1), hbot i, phiSkew_self]

/-- The Macdonald polynomial `P_λ(x_0, …, x_{m-1}; q, t)` via its tableau monomial expansion. -/
noncomputable def macdonaldP (q t : K) (m : ℕ) (lam : YoungDiagram) : MvPolynomial (Fin m) K :=
  ∑ T : TauCeti.BoundedSSYT m lam, MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T)
    (psiTableau q t T)

/-- The dual Macdonald polynomial `Q_λ(x_0, …, x_{m-1}; q, t)` via its tableau expansion. -/
noncomputable def macdonaldQ (q t : K) (m : ℕ) (lam : YoungDiagram) : MvPolynomial (Fin m) K :=
  ∑ T : TauCeti.BoundedSSYT m lam, MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T)
    (phiTableau q t T)

/-- Defining sum expansion of `macdonaldP`. -/
theorem macdonaldP_def (q t : K) (m : ℕ) (lam : YoungDiagram) :
    macdonaldP q t m lam =
      ∑ T : TauCeti.BoundedSSYT m lam, MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T)
        (psiTableau q t T) :=
  (rfl)

/-- Defining sum expansion of `macdonaldQ`. -/
theorem macdonaldQ_def (q t : K) (m : ℕ) (lam : YoungDiagram) :
    macdonaldQ q t m lam =
      ∑ T : TauCeti.BoundedSSYT m lam, MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T)
        (phiTableau q t T) :=
  (rfl)

/-- Dual SSYT expansion of `P_{λ'}(x; t, q)`. -/
theorem macdonaldP_transpose_eq_sum_dualSSYT (q t : K) (n : ℕ) (lam : YoungDiagram) :
    macdonaldP t q n lam.transpose =
      ∑ Q : TauCeti.BoundedSSYT n lam.transpose,
        MvPolynomial.monomial (TauCeti.BoundedSSYT.weight Q) (phiStarDualTableau q t Q) := by
  rw [macdonaldP_def]
  exact Finset.sum_congr rfl fun Q _ ↦ by rw [phiStarDualTableau_eq_psiTableau_transpose]

/-- At `q = t` (not a root of unity), `P_λ` specializes to the Schur polynomial `s_λ`. -/
theorem macdonaldP_diag_eq_diagramSchurPoly {t : K} (ht : ∀ k > 0, t ^ k ≠ 1) (m : ℕ)
    (lam : YoungDiagram) : macdonaldP t t m lam = TauCeti.diagramSchurPoly m K lam := by
  rw [macdonaldP_def, TauCeti.diagramSchurPoly_eq_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [psiTableau_diag ht]

/-- At `q = t` (not a root of unity), `Q_λ` specializes to the Schur polynomial `s_λ`. -/
theorem macdonaldQ_diag_eq_diagramSchurPoly {t : K} (ht : ∀ k > 0, t ^ k ≠ 1) (m : ℕ)
    (lam : YoungDiagram) : macdonaldQ t t m lam = TauCeti.diagramSchurPoly m K lam := by
  rw [macdonaldQ_def, TauCeti.diagramSchurPoly_eq_sum]
  exact Finset.sum_congr rfl fun T _ ↦ by rw [phiTableau_diag ht]

private theorem weight_default_bot (m : ℕ) :
    TauCeti.BoundedSSYT.weight (default : TauCeti.BoundedSSYT m ⊥) = 0 := by
  ext i
  rw [TauCeti.BoundedSSYT.weight_apply, Finsupp.coe_zero, Pi.zero_apply,
    SemistandardYoungTableau.content_apply]
  simp

/-- The Macdonald polynomial `P_⊥` of the empty diagram is `1`. -/
@[simp]
theorem macdonaldP_bot (q t : K) (m : ℕ) : macdonaldP q t m ⊥ = 1 := by
  rw [macdonaldP_def, Finset.univ_unique, Finset.sum_singleton, weight_default_bot, psiTableau_bot,
    MvPolynomial.monomial_zero', map_one]

/-- The Macdonald polynomial `Q_⊥` of the empty diagram is `1`. -/
@[simp]
theorem macdonaldQ_bot (q t : K) (m : ℕ) : macdonaldQ q t m ⊥ = 1 := by
  rw [macdonaldQ_def, Finset.univ_unique, Finset.sum_singleton, weight_default_bot, phiTableau_bot,
    MvPolynomial.monomial_zero', map_one]

private theorem sum_weighted_monomial_succ_eq_sum_interlacing (m : ℕ) (lam : YoungDiagram)
    (skewW : YoungDiagram → YoungDiagram → K)
    (tabW : ∀ {n : ℕ} {mu : YoungDiagram}, TauCeti.BoundedSSYT n mu → K)
    (hrec : ∀ T : TauCeti.BoundedSSYT (m + 1) lam,
      tabW T = skewW lam (TauCeti.BoundedSSYT.restrictShape T) *
        tabW (TauCeti.BoundedSSYT.restrict T _ rfl)) :
    ∑ T : TauCeti.BoundedSSYT (m + 1) lam,
      MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T) (tabW T) =
      ∑ nu ∈ YoungDiagram.interlacingShapes m lam,
        MvPolynomial.C (skewW lam nu) *
          MvPolynomial.X (Fin.last m) ^ (lam.card - nu.card) *
          MvPolynomial.rename Fin.castSucc
            (∑ S : TauCeti.BoundedSSYT m nu,
              MvPolynomial.monomial (TauCeti.BoundedSSYT.weight S) (tabW S)) := by
  have key : ∀ T : TauCeti.BoundedSSYT (m + 1) lam,
      MvPolynomial.monomial (TauCeti.BoundedSSYT.weight T) (tabW T) =
        MvPolynomial.C (skewW lam (TauCeti.BoundedSSYT.restrictShape T)) *
          MvPolynomial.X (Fin.last m) ^ (lam.card - (TauCeti.BoundedSSYT.restrictShape T).card) *
          MvPolynomial.rename Fin.castSucc
            (MvPolynomial.monomial
              (TauCeti.BoundedSSYT.weight (TauCeti.BoundedSSYT.restrict T _ rfl))
              (tabW (TauCeti.BoundedSSYT.restrict T _ rfl))) := by
    intro T
    have hcard := TauCeti.BoundedSSYT.card_add_weight_last T
    have hexp : lam.card - (TauCeti.BoundedSSYT.restrictShape T).card =
        TauCeti.BoundedSSYT.weight T (Fin.last m) := by omega
    have hw : TauCeti.BoundedSSYT.weight T =
        Finsupp.single (Fin.last m) (TauCeti.BoundedSSYT.weight T (Fin.last m)) +
          Finsupp.mapDomain Fin.castSucc
            (TauCeti.BoundedSSYT.weight (TauCeti.BoundedSSYT.restrict T _ rfl)) :=
      (TauCeti.BoundedSSYT.weight_eq_mapDomain_add_single T rfl).trans (add_comm _ _)
    rw [MvPolynomial.rename_monomial, MvPolynomial.X_pow_eq_monomial, MvPolynomial.C_mul_monomial,
      mul_one, MvPolynomial.monomial_mul_monomial, hexp, ← hw, ← hrec T]
  rw [Finset.sum_congr rfl fun T _ ↦ key T,
    TauCeti.BoundedSSYT.sum_eq_sum_interlacingShapes m lam fun nu S ↦
      MvPolynomial.C (skewW lam nu) *
        MvPolynomial.X (Fin.last m) ^ (lam.card - nu.card) *
        MvPolynomial.rename Fin.castSucc
          (MvPolynomial.monomial (TauCeti.BoundedSSYT.weight S) (tabW S))]
  exact Finset.sum_congr rfl fun nu _ ↦ by rw [← Finset.mul_sum, ← map_sum]

/-- Branching formula for `P_λ` in `m + 1` variables as a sum over interlacing sub-shapes. -/
theorem macdonaldP_succ_eq_sum_interlacing (q t : K) (m : ℕ) (lam : YoungDiagram) :
    macdonaldP q t (m + 1) lam =
      ∑ nu ∈ YoungDiagram.interlacingShapes m lam,
        MvPolynomial.C (psiSkew q t lam nu) *
          MvPolynomial.X (Fin.last m) ^ (lam.card - nu.card) *
          MvPolynomial.rename Fin.castSucc (macdonaldP q t m nu) :=
  sum_weighted_monomial_succ_eq_sum_interlacing m lam (psiSkew q t) (psiTableau q t)
    fun T ↦ psiTableau_restrict q t T rfl

/-- Branching formula for `Q_λ` in `m + 1` variables as a sum over interlacing sub-shapes. -/
theorem macdonaldQ_succ_eq_sum_interlacing (q t : K) (m : ℕ) (lam : YoungDiagram) :
    macdonaldQ q t (m + 1) lam =
      ∑ nu ∈ YoungDiagram.interlacingShapes m lam,
        MvPolynomial.C (phiSkew q t lam nu) *
          MvPolynomial.X (Fin.last m) ^ (lam.card - nu.card) *
          MvPolynomial.rename Fin.castSucc (macdonaldQ q t m nu) :=
  sum_weighted_monomial_succ_eq_sum_interlacing m lam (phiSkew q t) (phiTableau q t)
    fun T ↦ phiTableau_restrict q t T rfl

end TableauAndPolynomials

/-! ### Probabilistic bijections and local weights -/

/-- A probabilistic bijection between finite weighted sets `(X, w)` and `(Y, wBar)` over a
semiring `A`: forward and backward transition maps summing to `1` and satisfying detailed-balance
compatibility `w x * fwd x y = bwd x y * wBar y`. -/
structure ProbabilisticBijection {X Y A : Type*} [Fintype X] [Fintype Y] [Semiring A]
    (w : X → A) (wBar : Y → A) where
  /-- Forward transition probability `P(x → y)`. -/
  fwd : X → Y → A
  /-- Backward transition probability `P̄(x ← y)`. -/
  bwd : X → Y → A
  /-- Forward transition weights sum to `1` for every `x`. -/
  sum_fwd : ∀ x, ∑ y, fwd x y = 1
  /-- Backward transition weights sum to `1` for every `y`. -/
  sum_bwd : ∀ y, ∑ x, bwd x y = 1
  /-- Compatibility (detailed balance) condition. -/
  compat : ∀ x y, w x * fwd x y = bwd x y * wBar y

namespace ProbabilisticBijection

variable {X Y A : Type*} [Fintype X] [Fintype Y] [Semiring A] {w : X → A} {wBar : Y → A}

/-- Refined forward identity: pushing `w` forward recovers `wBar`. -/
theorem sum_weight_mul_fwd (pb : ProbabilisticBijection w wBar) (y : Y) :
    ∑ x, w x * pb.fwd x y = wBar y := by
  calc ∑ x, w x * pb.fwd x y
      = ∑ x, pb.bwd x y * wBar y := Finset.sum_congr rfl fun x _ ↦ pb.compat x y
    _ = (∑ x, pb.bwd x y) * wBar y := (Finset.sum_mul _ _ _).symm
    _ = 1 * wBar y := by rw [pb.sum_bwd y]
    _ = wBar y := one_mul _

/-- Refined backward identity: pulling `wBar` backward recovers `w`. -/
theorem sum_bwd_mul_weight (pb : ProbabilisticBijection w wBar) (x : X) :
    ∑ y, pb.bwd x y * wBar y = w x := by
  calc ∑ y, pb.bwd x y * wBar y
      = ∑ y, w x * pb.fwd x y := Finset.sum_congr rfl fun y _ ↦ (pb.compat x y).symm
    _ = w x * ∑ y, pb.fwd x y := (Finset.mul_sum _ _ _).symm
    _ = w x * 1 := by rw [pb.sum_fwd x]
    _ = w x := mul_one _

/-- A probabilistic bijection implies equality of total weights. -/
theorem sum_weight_eq (pb : ProbabilisticBijection w wBar) :
    ∑ x, w x = ∑ y, wBar y := by
  calc ∑ x, w x
      = ∑ x, ∑ y, w x * pb.fwd x y :=
        Finset.sum_congr rfl fun x _ ↦ by rw [← Finset.mul_sum, pb.sum_fwd x, mul_one]
    _ = ∑ y, ∑ x, w x * pb.fwd x y := Finset.sum_comm
    _ = ∑ y, wBar y := Finset.sum_congr rfl fun y _ ↦ pb.sum_weight_mul_fwd y

end ProbabilisticBijection

/-- Local weight `ω_{λ,ρ}(μ) = ψ_{λ/μ}(q, t) φ*_{ρ/μ}(q, t)`. -/
def omegaLocal {K : Type*} [Field K] (q t : K) (lam rho mu : YoungDiagram) : K :=
  psiSkew q t lam mu * phiStarSkew q t rho mu

/-- Local weight `ω̄_{λ,ρ}(ν) = ψ_{ν/ρ}(q, t) φ*_{ν/λ}(q, t)`. -/
def omegaBarLocal {K : Type*} [Field K] (q t : K) (lam rho nu : YoungDiagram) : K :=
  psiSkew q t nu rho * phiStarSkew q t nu lam

/-- Defining formula for `omegaLocal`. -/
theorem omegaLocal_def {K : Type*} [Field K] (q t : K) (lam rho mu : YoungDiagram) :
    omegaLocal q t lam rho mu = psiSkew q t lam mu * phiStarSkew q t rho mu :=
  (rfl)

/-- Defining formula for `omegaBarLocal`. -/
theorem omegaBarLocal_def {K : Type*} [Field K] (q t : K) (lam rho nu : YoungDiagram) :
    omegaBarLocal q t lam rho nu = psiSkew q t nu rho * phiStarSkew q t nu lam :=
  (rfl)

/-- Under generic `(q, t)`, `omegaLocal` is nonzero. -/
theorem omegaLocal_ne_zero {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho mu : YoungDiagram) : omegaLocal q t lam rho mu ≠ 0 :=
  mul_ne_zero (psiSkew_ne_zero hqt lam mu) (phiStarSkew_ne_zero hqt rho mu)

/-- Under generic `(q, t)`, `omegaBarLocal` is nonzero. -/
theorem omegaBarLocal_ne_zero {K : Type*} [Field K] {q t : K} (hqt : IsGenericQT q t)
    (lam rho nu : YoungDiagram) : omegaBarLocal q t lam rho nu ≠ 0 :=
  mul_ne_zero (psiSkew_ne_zero hqt nu rho) (phiStarSkew_ne_zero hqt nu lam)

end Papers.arxiv_2403_16243
