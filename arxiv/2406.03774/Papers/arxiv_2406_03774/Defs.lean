module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tian-Xiao He, Roksana Słowik, "Total
   Positivity of Almost-Riordan Arrays", arXiv:2406.03774 (v1),
   https://arxiv.org/abs/2406.03774, DOI: https://doi.org/10.1007/s00373-025-02979-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.AlmostRiordan
public import PaperLib.Combinatorics.Riordan.TotalPositivity

import TauCeti.RingTheory.PowerSeries.SubstInv
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Section 1: Almost-Riordan Arrays, Quasi-Riordan Arrays, Groups, and Sequence Formulas

This module formalizes Section 1 of Tian-Xiao He and Roksana Słowik,
*Total Positivity of Almost-Riordan Arrays* (`arXiv:2406.03774v1`), on canonical `Mathlib` and
`PaperLib` formal power series, Riordan, quasi-Riordan, almost-Riordan, and Pólya frequency
carriers. All results are proved under standard Lean axioms.

## Main declarations

- **Formal-order loci and Pólya frequency formal power series**:
  `Papers.arxiv_2406_03774.MemFormalOrder`, `Papers.arxiv_2406_03774.IsPolyaFreqSeries`,
  `Papers.arxiv_2406_03774.isPolyaFreqSeries_iff_lowerToeplitz`.
- **Definition 1.1 and Theorem 1.2 (almost-Riordan arrays and group `aℛ`)**:
  `Papers.arxiv_2406_03774.almostRiordan_block_decomp`,
  `Papers.arxiv_2406_03774.almostRiordan_appell_reduction`,
  `Papers.arxiv_2406_03774.almostRiordanGroup_mul_eq`.
- **Definition 1.3 and Theorem 1.4 (quasi-Riordan arrays, group `qℛ`, and FFTQRA)**:
  `Papers.arxiv_2406_03774.quasiRiordan_as_almostRiordan`,
  `Papers.arxiv_2406_03774.riordan_eq_quasiRiordan_ltMul_blockOne`,
  `Papers.arxiv_2406_03774.quasiRiordan_fftqra`,
  `Papers.arxiv_2406_03774.quasiRiordanGroup_mul_eq`,
  `Papers.arxiv_2406_03774.quasiRiordanSubgroup_normal_in_almostRiordan`,
  `Papers.arxiv_2406_03774.isTotallyNonneg_riordan_of_quasiRiordan`.
- **`(A, Z, W)`-sequence formulas for almost-Riordan and quasi-Riordan arrays**:
  `Papers.arxiv_2406_03774.almostRiordan_aSeries_formula`,
  `Papers.arxiv_2406_03774.almostRiordan_zSeries_formula`,
  `Papers.arxiv_2406_03774.almostRiordan_wSeries_formula`,
  `Papers.arxiv_2406_03774.quasiRiordan_azw_formulas`,
  `Papers.arxiv_2406_03774.quasiRiordan_pascal_azw_eq_one`.

## Source correspondence

- `main.tex`, Section 1 (`arXiv:2406.03774v1`):
  - L105–120 (TP Toeplitz characterization of PF power series and $\mathcal{F}_k$):
    `MemFormalOrder`, `IsPolyaFreqSeries`, `isPolyaFreqSeries_iff_lowerToeplitz`.
  - Definition 1.1, Eqs. (2)–(3) (L121–135):
    `almostRiordan_block_decomp`, `almostRiordan_appell_reduction`.
  - Theorem 1.2, Eq. (4) (L138–144): `almostRiordanGroup_mul_eq`.
  - Definition 1.3, Eqs. (5)–(8) (L148–173):
    `quasiRiordan_as_almostRiordan`, `riordan_eq_quasiRiordan_ltMul_blockOne`.
  - Theorem 1.4, Eqs. (9)–(10), L190, Eq. (11) (L177–205):
    `quasiRiordan_fftqra`, `quasiRiordanGroup_mul_eq`,
    `quasiRiordanSubgroup_normal_in_almostRiordan`,
    `isTotallyNonneg_riordan_of_quasiRiordan`.
  - Eqs. (12)–(14) and Eqs. (15)–(17), L227 (L210–228):
    `almostRiordan_aSeries_formula`, `almostRiordan_zSeries_formula`,
    `almostRiordan_wSeries_formula`, `quasiRiordan_azw_formulas`,
    `quasiRiordan_pascal_azw_eq_one`.
-/

public section

namespace Papers.arxiv_2406_03774

open Combinatorics
open PaperLib (IsPolyaFreq)
open scoped PowerSeries Matrix BigOperators

/-! ### 1. Formal-Order Loci `ℱ_k` and Pólya Frequency Formal Power Series -/

/-- Membership in the formal-order locus `ℱ_k` (`φ = ∑_{n ≥ k} a_n t^n` with `a_k ∈ Rˣ`). -/
def MemFormalOrder {R : Type*} [Semiring R] (k : ℕ) (φ : R⟦X⟧) : Prop :=
  (∀ m < k, PowerSeries.coeff m φ = 0) ∧ IsUnit (PowerSeries.coeff k φ)

theorem memFormalOrder_def {R : Type*} [Semiring R] (k : ℕ) (φ : R⟦X⟧) :
    MemFormalOrder k φ =
      ((∀ m < k, PowerSeries.coeff m φ = 0) ∧ IsUnit (PowerSeries.coeff k φ)) := by
  rfl

@[simp, grind =]
theorem memFormalOrder_zero_iff {R : Type*} [Semiring R] {φ : R⟦X⟧} :
    MemFormalOrder 0 φ ↔ IsUnit (PowerSeries.constantCoeff φ) := by
  simp [MemFormalOrder]

@[simp, grind =]
theorem memFormalOrder_one_iff {R : Type*} [Semiring R] {φ : R⟦X⟧} :
    MemFormalOrder 1 φ ↔ PowerSeries.constantCoeff φ = 0 ∧ IsUnit (PowerSeries.coeff 1 φ) := by
  refine ⟨fun ⟨h0, h1⟩ ↦ ⟨?_, h1⟩, fun ⟨h0, h1⟩ ↦ ⟨fun m hm ↦ ?_, h1⟩⟩
  · simpa using h0 0 Nat.zero_lt_one
  · have hm0 : m = 0 := by omega
    subst hm0
    simpa using h0

/-- A real formal power series `h ∈ ℝ⟦X⟧` is a *Pólya frequency formal power series* when its
coefficient sequence `n ↦ coeff n h` is a Pólya frequency sequence (`IsPolyaFreq`). -/
def IsPolyaFreqSeries (h : ℝ⟦X⟧) : Prop :=
  IsPolyaFreq (fun n ↦ PowerSeries.coeff n h)

theorem isPolyaFreqSeries_def (h : ℝ⟦X⟧) :
    IsPolyaFreqSeries h = IsPolyaFreq (fun n ↦ PowerSeries.coeff n h) := by
  rfl

@[simp, grind =]
theorem isPolyaFreqSeries_iff {h : ℝ⟦X⟧} :
    IsPolyaFreqSeries h ↔ IsPolyaFreq (fun n ↦ PowerSeries.coeff n h) := by
  rfl

/-- Lower-triangular Toeplitz characterization of Pólya frequency formal power series:
`h ∈ ℝ⟦X⟧` is Pólya frequency if and only if its infinite lower-triangular Toeplitz matrix
`[h_{i - j}]_{i, j ≥ 0}` is totally nonnegative. -/
theorem isPolyaFreqSeries_iff_lowerToeplitz (h : ℝ⟦X⟧) :
    IsPolyaFreqSeries h ↔
      (Matrix.of fun i j : ℕ ↦
        if j ≤ i then PowerSeries.coeff (i - j) h else 0).IsTotallyNonneg :=
  Combinatorics.isPolyaFreq_iff_isTotallyNonneg_lowerToeplitz (fun n ↦ PowerSeries.coeff n h)

/-! ### 2. Almost-Riordan Arrays and the Almost-Riordan Group `aℛ` -/

/-- Partitioned block presentation `(d | g, f)` (`Eq. (1.14)`): entry `(0, 0)` is `d(0)`, row `0`
vanishes for `k ≥ 1`, column `0` below row `0` is `shift d = (d - d(0)) / t`, and the `(i + 1, j +
1)` subblock is the Riordan matrix `(g, f)`. -/
theorem almostRiordan_block_decomp {R : Type*} [Semiring R] (d g f : R⟦X⟧) :
    almostRiordanMatrix d g f 0 0 = PowerSeries.constantCoeff d ∧
    (∀ k : ℕ, almostRiordanMatrix d g f 0 (k + 1) = 0) ∧
    (∀ i : ℕ, almostRiordanMatrix d g f (i + 1) 0 = PowerSeries.coeff i (PowerSeries.shift d)) ∧
    (∀ i j : ℕ, almostRiordanMatrix d g f (i + 1) (j + 1) = riordanMatrix g f i j) :=
  ⟨almostRiordanMatrix_zero_zero d g f,
   almostRiordanMatrix_zero_succ d g f,
   almostRiordanMatrix_succ_zero d g f,
   almostRiordanMatrix_succ_succ d g f⟩

/-- Appell reduction (`Section 1, L134`): when `d = g` and `f = X`, the almost-Riordan matrix
`(g | g, X)` reduces to the Appell Riordan matrix `(g, X)`. -/
theorem almostRiordan_appell_reduction {R : Type*} [CommRing R] (g : R⟦X⟧) :
    almostRiordanMatrix g g PowerSeries.X = riordanMatrix g PowerSeries.X :=
  almostRiordanMatrix_self_X g

/-- **Almost-Riordan Group Multiplication (`Theorem 1.2`, `Eq. (1.15)`).** The normalized
almost-Riordan arrays `aℛ(R) = AlmostRiordanArray.normalizedSubgroup R` form a group whose
multiplication `(a | g, f)(b | d, h)` represents `Matrix.ltMul` and satisfies
`f * ((A₁ * A₂).d - a) = X * g * (b(f) - 1)`, `(A₁ * A₂).g = g * d(f)`, and `(A₁ * A₂).f = h(f)`. -/
theorem almostRiordanGroup_mul_eq {R : Type*} [CommRing R]
    (A₁ A₂ : AlmostRiordanArray.normalizedSubgroup R) :
    ((A₁ * A₂ : AlmostRiordanArray.normalizedSubgroup R).1).toMatrix =
      A₁.1.toMatrix.ltMul A₂.1.toMatrix ∧
    ((A₁ * A₂ : AlmostRiordanArray.normalizedSubgroup R).1).g =
      A₁.1.g * A₂.1.g.subst A₁.1.f ∧
    ((A₁ * A₂ : AlmostRiordanArray.normalizedSubgroup R).1).f =
      A₂.1.f.subst A₁.1.f ∧
    A₁.1.f * (((A₁ * A₂ : AlmostRiordanArray.normalizedSubgroup R).1).d - A₁.1.d) =
      PowerSeries.X * A₁.1.g * (A₂.1.d.subst A₁.1.f - 1) := by
  have hb : PowerSeries.constantCoeff A₂.1.d = 1 :=
    (AlmostRiordanArray.isNormalized_iff.mp
      (AlmostRiordanArray.mem_normalizedSubgroup_iff.mp A₂.2)).1
  simp only [Subgroup.coe_mul]
  refine ⟨AlmostRiordanArray.toMatrix_mul A₁.1 A₂.1,
    AlmostRiordanArray.mul_g A₁.1 A₂.1,
    AlmostRiordanArray.mul_f A₁.1 A₂.1, ?_⟩
  rw [AlmostRiordanArray.mul_d, hb, one_smul, add_sub_cancel_left]
  have hbd : A₂.1.d = PowerSeries.X * PowerSeries.shift A₂.1.d + 1 := by
    have h := (PowerSeries.X_mul_shift_add_C A₂.1.d).symm
    rwa [hb, map_one] at h
  have hs : PowerSeries.HasSubst A₁.1.f := .of_constantCoeff_zero' A₁.1.constantCoeff_f
  conv_rhs => rw [hbd]
  rw [← PowerSeries.coe_substAlgHom hs, map_add, map_mul, map_one]
  simp only [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hs, add_sub_cancel_right]
  ring

/-! ### 3. Quasi-Riordan Arrays, the Quasi-Riordan Group `qℛ`, and Riordan Positivity Transfer -/

/-- Quasi-Riordan identity `[g, f] = (g | f / t, t)` (`Section 1, L160`) and Appell reduction
`[g, t * g] = (g, t)` (`L158`). -/
theorem quasiRiordan_as_almostRiordan {R : Type*} [CommRing R] (g : R⟦X⟧) {f : R⟦X⟧}
    (hf : PowerSeries.constantCoeff f = 0) :
    quasiRiordanMatrix g f = almostRiordanMatrix g (PowerSeries.shift f) PowerSeries.X ∧
    quasiRiordanMatrix g (PowerSeries.X * g) = riordanMatrix g PowerSeries.X := by
  refine ⟨quasiRiordanMatrix_eq_almostRiordanMatrix g hf, ?_⟩
  rw [← almostRiordanMatrix_eq_quasiRiordanMatrix_X, almostRiordanMatrix_self_X]

/-- Recursive factorization `(g, f) = [g, f]([1] ⊕ (g, f))` (`Definition 1.3, Eq. (2.9)`). -/
theorem riordan_eq_quasiRiordan_ltMul_blockOne {R : Type*} [CommRing R] (D : RiordanArray R) :
    D.toMatrix = (quasiRiordanMatrix D.g D.f).ltMul (blockOneMatrix D.toMatrix) :=
  D.toMatrix_eq_quasiRiordanMatrix_ltMul_blockOne

/-- **First Fundamental Theorem for Quasi-Riordan Arrays (`Theorem 1.4, Eq. (1.12)`).** -/
theorem quasiRiordan_fftqra {R : Type*} [CommRing R] (Q : QuasiRiordanArray R) (u : R⟦X⟧) :
    PowerSeries.mk (Q.toMatrix.ltMulVec (fun k ↦ PowerSeries.coeff k u)) =
      PowerSeries.constantCoeff u • Q.g +
        PowerSeries.shift Q.f * (u - PowerSeries.C (PowerSeries.constantCoeff u)) := by
  rw [QuasiRiordanArray.toMatrix_def]
  exact quasiRiordanMatrix_ltMulVec_mk Q.g Q.constantCoeff_f u

/-- **Quasi-Riordan Group Multiplication (`Theorem 1.4, Eq. (1.11)`).** On the normalized
quasi-Riordan group `qℛ(R) = QuasiRiordanArray.normalizedSubgroup R`, multiplication represents
`Matrix.ltMul` via `[g, f][d, h] = [g + shift f * (d - 1), shift f * h]`, with identity `[1, X]`. -/
theorem quasiRiordanGroup_mul_eq {R : Type*} [CommRing R]
    (Q₁ Q₂ : QuasiRiordanArray.normalizedSubgroup R) :
    ((Q₁ * Q₂ : QuasiRiordanArray.normalizedSubgroup R).1).toMatrix =
      Q₁.1.toMatrix.ltMul Q₂.1.toMatrix ∧
    ((Q₁ * Q₂ : QuasiRiordanArray.normalizedSubgroup R).1).g =
      Q₁.1.g + PowerSeries.shift Q₁.1.f * (Q₂.1.g - 1) ∧
    ((Q₁ * Q₂ : QuasiRiordanArray.normalizedSubgroup R).1).f =
      PowerSeries.shift Q₁.1.f * Q₂.1.f ∧
    ((1 : QuasiRiordanArray.normalizedSubgroup R).1).g = 1 ∧
    ((1 : QuasiRiordanArray.normalizedSubgroup R).1).f = PowerSeries.X := by
  simp only [Subgroup.coe_mul, Subgroup.coe_one]
  exact ⟨QuasiRiordanArray.toMatrix_mul Q₁.1 Q₂.1,
    QuasiRiordanArray.mul_g_of_isNormalized Q₁.1
      (QuasiRiordanArray.mem_normalizedSubgroup_iff.mp Q₂.2),
    QuasiRiordanArray.mul_f Q₁.1 Q₂.1,
    QuasiRiordanArray.one_g,
    QuasiRiordanArray.one_f⟩

/-- The quasi-Riordan group embeds as a normal subgroup of `AlmostRiordanArray R` (`L190`). -/
theorem quasiRiordanSubgroup_normal_in_almostRiordan (R : Type*) [CommRing R] :
    (AlmostRiordanArray.quasiRiordanSubgroup R).Normal ∧
      Function.Injective (AlmostRiordanArray.ofQuasiRiordanHom (R := R)) :=
  ⟨AlmostRiordanArray.quasiRiordanSubgroup_normal, AlmostRiordanArray.ofQuasiRiordanHom_injective⟩

/-- **Quasi-Riordan to Riordan Total Positivity Transfer (`Section 1, Eq. (eq:1), L191–205`).**
If the quasi-Riordan matrix `Q = [g, f]` (`QuasiRiordanArray ℝ`) is totally nonnegative, then the
corresponding proper Riordan matrix `R = (g, f)` is also totally nonnegative. -/
theorem isTotallyNonneg_riordan_of_quasiRiordan (Q : QuasiRiordanArray ℝ)
    (hQ : Q.toMatrix.IsTotallyNonneg) :
    Q.toRiordanArray.toMatrix.IsTotallyNonneg := by
  rw [Matrix.isTotallyNonneg_iff_forall_leadPrincipal] at hQ ⊢
  intro n
  induction n with
  | zero =>
    have h0 : Q.toRiordanArray.toMatrix.leadPrincipal 0 = Q.toMatrix.leadPrincipal 0 := by
      ext i j
      fin_cases i; fin_cases j
      simp [Matrix.leadPrincipal_apply]
    rw [h0]
    exact hQ 0
  | succ m ih =>
    rw [← RiordanArray.leadPrincipal_def, Q.leadPrincipal_toRiordanArray_succ m,
      QuasiRiordanArray.leadPrincipal_def]
    have hblk : (finBlockOneMatrix (Q.toRiordanArray.leadPrincipal m)).IsTotallyNonneg := by
      rw [RiordanArray.leadPrincipal_def]
      have h1 := Matrix.IsTotallyNonneg.blockOne ih
      convert h1 using 1
      ext i j
      refine Fin.cases ?_ (fun i' ↦ ?_) i <;> refine Fin.cases ?_ (fun j' ↦ ?_) j <;> simp
    exact (hQ (m + 1)).mul hblk

/-! ### 4. `(A, Z, W)`-Sequence Generating Function Identities (`Eqs. (11)–(16)`) -/

/-- **`A`-sequence generating series identity (`Eq. (eq:A-Z_general-1)`): `f̄(t) * A(t) = t`.** -/
theorem almostRiordan_aSeries_formula {R : Type*} [CommRing R] (M : AlmostRiordanArray R) :
    (M.toRiordanArray⁻¹).f * M.aSeries = PowerSeries.X := by
  rw [M.aSeries_def]
  exact M.toRiordanArray.inv_f_mul_aSeries_eq_X

/-- **`Z`-sequence generating series identity (`Eq. (eq:A-Z_general-2)`):** for `M = (d | g, f)`
with `d(0) = 1`, `f̄(t) * g(f̄(t)) * (Z(t) - z₀) = t * (g(f̄(t)) - z₀ • d(f̄(t)))` where
`z₀ = g(0)`. -/
theorem almostRiordan_zSeries_formula {R : Type*} [CommRing R] (M : AlmostRiordanArray R)
    (hd0 : M.IsUnitFirst) :
    let fbar := (M.toRiordanArray⁻¹).f
    let z₀ : R := PowerSeries.constantCoeff M.g
    M.zSeq 0 = z₀ ∧
      fbar * M.g.subst fbar * (M.zSeries - PowerSeries.C z₀) =
        PowerSeries.X * (M.g.subst fbar - z₀ • M.d.subst fbar) := by
  have hd_eq : PowerSeries.constantCoeff M.d = 1 := AlmostRiordanArray.isUnitFirst_iff.mp hd0
  have hu_inv : (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).1 = 1 := by
    calc
      (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).1 =
          1 * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).1 := (one_mul _).symm
      _ = PowerSeries.constantCoeff M.d * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).1 := by
          rw [← hd_eq]
      _ = 1 := M.isUnit_constantCoeff_d.mul_val_inv
  have hz0 : M.zSeq 0 = PowerSeries.constantCoeff M.g := by
    rw [M.zSeq_zero, hu_inv, mul_one]
  refine ⟨hz0, ?_⟩
  let fbar := (M.toRiordanArray⁻¹).f
  let z₀ : R := PowerSeries.constantCoeff M.g
  have hfbar0 : PowerSeries.constantCoeff fbar = 0 := (M.toRiordanArray⁻¹).constantCoeff_f
  have hconst_sub (ψ : R⟦X⟧) : PowerSeries.constantCoeff (ψ.subst fbar) =
      PowerSeries.constantCoeff ψ := by
    have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hfbar0 ψ
    simpa [PowerSeries.constantCoeff_eq] using h
  have hnum0 : PowerSeries.constantCoeff (M.g.subst fbar - z₀ • M.d.subst fbar) = 0 := by
    rw [map_sub, PowerSeries.constantCoeff_smul, smul_eq_mul, hconst_sub, hconst_sub, hd_eq,
      mul_one, sub_self]
  have hXsh : PowerSeries.X * PowerSeries.shift (M.g.subst fbar - z₀ • M.d.subst fbar) =
      M.g.subst fbar - z₀ • M.d.subst fbar :=
    PowerSeries.X_mul_shift_of_constantCoeff_zero hnum0
  have hfbar_a : fbar * M.aSeries = PowerSeries.X := almostRiordan_aSeries_formula M
  have hg_inv : (M.toRiordanArray⁻¹).g * M.g.subst fbar = 1 := by
    rw [← M.toRiordanArray_g]
    exact M.toRiordanArray.inv_g_mul_subst_inv
  have hz_unfold : M.zSeries - PowerSeries.C z₀ =
      PowerSeries.shift (M.g.subst fbar - z₀ • M.d.subst fbar) * PowerSeries.X *
        M.aSeries * (M.toRiordanArray⁻¹).g := by
    rw [M.zSeries_def]
    dsimp only
    rw [hu_inv, mul_one, add_sub_cancel_left]
  rw [hz_unfold]
  calc
    fbar * M.g.subst fbar *
        (PowerSeries.shift (M.g.subst fbar - z₀ • M.d.subst fbar) * PowerSeries.X *
          M.aSeries * (M.toRiordanArray⁻¹).g) =
      (fbar * M.aSeries) * ((M.toRiordanArray⁻¹).g * M.g.subst fbar) *
        (PowerSeries.X * PowerSeries.shift (M.g.subst fbar - z₀ • M.d.subst fbar)) := by ring
    _ = PowerSeries.X * (M.g.subst fbar - z₀ • M.d.subst fbar) := by
      rw [hfbar_a, hg_inv, mul_one, hXsh]

/-- **`W`-sequence generating series identity (`Eq. (eq:A-Z_general-3)`):** for `M = (d | g, f)`
with `d(0) = 1`, `f̄(t)^2 * g(f̄(t)) * (W(t) - w₀) = t * (d(f̄(t)) - 1 - w₀ • (fbar * d(f̄(t))))`
where `w₀ = [X¹] d`. -/
theorem almostRiordan_wSeries_formula {R : Type*} [CommRing R] (M : AlmostRiordanArray R)
    (hd0 : M.IsUnitFirst) :
    let fbar := (M.toRiordanArray⁻¹).f
    let w₀ : R := PowerSeries.coeff 1 M.d
    M.wSeq 0 = w₀ ∧
      fbar ^ 2 * M.g.subst fbar * (M.wSeries - PowerSeries.C w₀) =
        PowerSeries.X * (M.d.subst fbar - 1 - w₀ • (fbar * M.d.subst fbar)) := by
  have hd_eq : PowerSeries.constantCoeff M.d = 1 := AlmostRiordanArray.isUnitFirst_iff.mp hd0
  have hu_inv : (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).1 = 1 := by
    calc
      (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).1 =
          1 * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).1 := (one_mul _).symm
      _ = PowerSeries.constantCoeff M.d * (M.isUnit_constantCoeff_d.unit⁻¹ : Rˣ).1 := by
          rw [← hd_eq]
      _ = 1 := M.isUnit_constantCoeff_d.mul_val_inv
  have hw0 : M.wSeq 0 = PowerSeries.coeff 1 M.d := by
    rw [M.wSeq_zero, hu_inv, mul_one]
  refine ⟨hw0, ?_⟩
  let fbar := (M.toRiordanArray⁻¹).f
  let w₀ : R := PowerSeries.coeff 1 M.d
  have hfbar0 : PowerSeries.constantCoeff fbar = 0 := (M.toRiordanArray⁻¹).constantCoeff_f
  have hsfbar : PowerSeries.HasSubst fbar := .of_constantCoeff_zero' hfbar0
  have hconst_sub (ψ : R⟦X⟧) : PowerSeries.constantCoeff (ψ.subst fbar) =
      PowerSeries.constantCoeff ψ := by
    have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero hfbar0 ψ
    simpa [PowerSeries.constantCoeff_eq] using h
  let φw : R⟦X⟧ := (PowerSeries.shift M.d).subst fbar - w₀ • M.d.subst fbar
  have hφw0 : PowerSeries.constantCoeff φw = 0 := by
    dsimp [φw]
    rw [map_sub, PowerSeries.constantCoeff_smul, smul_eq_mul, hconst_sub, hconst_sub,
      ← PowerSeries.coeff_zero_eq_constantCoeff_apply (PowerSeries.shift M.d),
      PowerSeries.coeff_shift, hd_eq, mul_one, sub_self]
  have hXsh : PowerSeries.X * PowerSeries.shift φw = φw :=
    PowerSeries.X_mul_shift_of_constantCoeff_zero hφw0
  have hfbar_sh : fbar * φw = M.d.subst fbar - 1 - w₀ • (fbar * M.d.subst fbar) := by
    have hd_split : M.d = PowerSeries.X * PowerSeries.shift M.d + 1 := by
      have h := (PowerSeries.X_mul_shift_add_C M.d).symm
      rwa [hd_eq, map_one] at h
    have hd_sub : M.d.subst fbar - 1 = fbar * (PowerSeries.shift M.d).subst fbar := by
      conv_lhs => rw [hd_split]
      rw [← PowerSeries.coe_substAlgHom hsfbar, map_add, map_mul, map_one]
      simp only [PowerSeries.coe_substAlgHom, PowerSeries.subst_X hsfbar, add_sub_cancel_right]
    dsimp [φw]
    rw [mul_sub, ← hd_sub, Algebra.smul_def, Algebra.smul_def]
    ring
  have hfbar_a : fbar * M.aSeries = PowerSeries.X := almostRiordan_aSeries_formula M
  have hg_inv : (M.toRiordanArray⁻¹).g * M.g.subst fbar = 1 := by
    rw [← M.toRiordanArray_g]
    exact M.toRiordanArray.inv_g_mul_subst_inv
  have hw_unfold : M.wSeries - PowerSeries.C w₀ =
      PowerSeries.shift φw * PowerSeries.X * M.aSeries * (M.toRiordanArray⁻¹).g := by
    rw [M.wSeries_def]
    dsimp only [φw]
    rw [hu_inv, mul_one, add_sub_cancel_left]
  rw [hw_unfold]
  calc
    fbar ^ 2 * M.g.subst fbar *
        (PowerSeries.shift φw * PowerSeries.X * M.aSeries * (M.toRiordanArray⁻¹).g) =
      fbar * ((fbar * M.aSeries) * ((M.toRiordanArray⁻¹).g * M.g.subst fbar) *
        (PowerSeries.X * PowerSeries.shift φw)) := by ring
    _ = PowerSeries.X * (fbar * φw) := by
      rw [hfbar_a, hg_inv, mul_one, hXsh]
      ring
    _ = PowerSeries.X * (M.d.subst fbar - 1 - w₀ • (fbar * M.d.subst fbar)) := by
      rw [hfbar_sh]

/-- **Quasi-Riordan `(A, Z, W)` reduction (`Eqs. (eq:A_Z_W-1)–(eq:A_Z_W-3)`):** for `[d, g] =
(d | g/t, t)` (`Q : QuasiRiordanArray R` with `d(0) = 1`), `A(t) = 1`, `g(t) * (Z(t) - z₀) =
g(t) - z₀ • (t * d(t))`, and `g(t) * (W(t) - w₀) = (1 - w₀ • t) * d(t) - 1`. -/
theorem quasiRiordan_azw_formulas {R : Type*} [CommRing R] (Q : QuasiRiordanArray R)
    (hQ : Q.IsNormalized) :
    let M := AlmostRiordanArray.ofQuasiRiordanHom Q
    M.aSeries = 1 ∧
      Q.f * (M.zSeries - PowerSeries.C (M.zSeq 0)) =
        Q.f - M.zSeq 0 • (PowerSeries.X * Q.g) ∧
      Q.f * (M.wSeries - PowerSeries.C (M.wSeq 0)) =
        (1 - M.wSeq 0 • PowerSeries.X) * Q.g - 1 := by
  let M := AlmostRiordanArray.ofQuasiRiordanHom Q
  have hd0 : M.IsUnitFirst := by
    rw [AlmostRiordanArray.isUnitFirst_iff, AlmostRiordanArray.ofQuasiRiordanHom_d]
    exact QuasiRiordanArray.isNormalized_iff.mp hQ
  have hfbar : (M.toRiordanArray⁻¹).f = PowerSeries.X := by
    have h1 := congrArg RiordanArray.f (mul_inv_cancel M.toRiordanArray)
    rw [RiordanArray.mul_f, RiordanArray.one_f, M.toRiordanArray_f,
      AlmostRiordanArray.ofQuasiRiordanHom_f, PowerSeries.X_subst] at h1
    exact h1
  have ha : M.aSeries = 1 := by
    have ha_id := almostRiordan_aSeries_formula M
    rw [hfbar] at ha_id
    have hsh := congrArg PowerSeries.shift ha_id
    rwa [PowerSeries.shift_X_mul, PowerSeries.shift_X] at hsh
  have hMg : M.g = PowerSeries.shift Q.f := AlmostRiordanArray.ofQuasiRiordanHom_g Q
  have hMd : M.d = Q.g := AlmostRiordanArray.ofQuasiRiordanHom_d Q
  have hQf : PowerSeries.X * M.g = Q.f := by
    rw [hMg]
    exact PowerSeries.X_mul_shift_of_constantCoeff_zero Q.constantCoeff_f
  obtain ⟨hz0, hz⟩ := almostRiordan_zSeries_formula M hd0
  obtain ⟨hw0, hw⟩ := almostRiordan_wSeries_formula M hd0
  rw [hfbar, PowerSeries.X_subst, PowerSeries.X_subst, ← hz0, hMd, hQf] at hz
  rw [← hw0, hfbar, PowerSeries.X_subst, PowerSeries.X_subst, sq,
    mul_assoc PowerSeries.X PowerSeries.X, hQf, hMd] at hw
  refine ⟨ha, ?_, ?_⟩
  · rw [hz, mul_sub, hQf, Algebra.smul_def, Algebra.smul_def]
    ring
  · rw [mul_assoc] at hw
    have hsh := congrArg PowerSeries.shift hw
    rw [PowerSeries.shift_X_mul, PowerSeries.shift_X_mul] at hsh
    rw [hsh, Algebra.smul_def, Algebra.smul_def]
    ring

/-- Concrete check (`Section 1, L227`): for `[1 / (1 - t), t / (1 - t)]` over `ℝ`,
`A(t) = Z(t) = W(t) = 1`. -/
theorem quasiRiordan_pascal_azw_eq_one :
    let Q : QuasiRiordanArray ℝ := QuasiRiordanArray.ofRiordanArray (RiordanArray.pascal ℝ)
    let M := AlmostRiordanArray.ofQuasiRiordanHom Q
    M.aSeries = 1 ∧ M.zSeries = 1 ∧ M.wSeries = 1 := by
  let Q : QuasiRiordanArray ℝ := QuasiRiordanArray.ofRiordanArray (RiordanArray.pascal ℝ)
  let M := AlmostRiordanArray.ofQuasiRiordanHom Q
  have hQg : Q.g = invOneSubX ℝ := by
    simp [Q, QuasiRiordanArray.ofRiordanArray_g, RiordanArray.pascal_g]
  have hQf : Q.f = PowerSeries.X * invOneSubX ℝ := by
    simp [Q, QuasiRiordanArray.ofRiordanArray_f, RiordanArray.pascal_f, mul_comm]
  have hQn : Q.IsNormalized := by
    rw [QuasiRiordanArray.isNormalized_iff, hQg]
    simp
  have hd0 : M.IsUnitFirst := by
    rw [AlmostRiordanArray.isUnitFirst_iff, AlmostRiordanArray.ofQuasiRiordanHom_d]
    exact QuasiRiordanArray.isNormalized_iff.mp hQn
  obtain ⟨ha, hz, hw⟩ := quasiRiordan_azw_formulas Q hQn
  have hinv : (1 - PowerSeries.X) * invOneSubX ℝ = 1 :=
    Combinatorics.one_sub_X_mul_invOneSubX ℝ
  have hz0 : M.zSeq 0 = 1 := by
    rw [(almostRiordan_zSeries_formula M hd0).1, AlmostRiordanArray.ofQuasiRiordanHom_g,
      hQf, PowerSeries.shift_X_mul]
    simp
  have hw0 : M.wSeq 0 = 1 := by
    rw [(almostRiordan_wSeries_formula M hd0).1, AlmostRiordanArray.ofQuasiRiordanHom_d, hQg]
    simp
  have hkill {S : ℝ⟦X⟧} (hS : Q.f * S = 0) : S = 0 := by
    rw [hQf, mul_assoc] at hS
    have h1 := congrArg PowerSeries.shift hS
    rw [PowerSeries.shift_X_mul, PowerSeries.shift_zero] at h1
    calc
      S = ((1 - PowerSeries.X) * invOneSubX ℝ) * S := by rw [hinv, one_mul]
      _ = (1 - PowerSeries.X) * (invOneSubX ℝ * S) := by ring
      _ = 0 := by rw [h1, mul_zero]
  refine ⟨ha, ?_, ?_⟩
  · have hz' : Q.f * (M.zSeries - 1) = 0 := by
      have hz1 := hz
      rw [hz0, map_one, one_smul, hQg, ← hQf, sub_self] at hz1
      exact hz1
    exact sub_eq_zero.mp (hkill hz')
  · have hw' : Q.f * (M.wSeries - 1) = 0 := by
      have hw1 := hw
      rw [hw0, map_one, one_smul, hQg, hinv, sub_self] at hw1
      exact hw1
    exact sub_eq_zero.mp (hkill hw')

end Papers.arxiv_2406_03774
