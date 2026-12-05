module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bernard de Mathan, "Simultaneous
   Diophantine approximation with a divisibility condition", arXiv:2402.08850,
   https://arxiv.org/abs/2402.08850, DOI: https://doi.org/10.5802/jtnb.1303. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.NumberTheory.DiophantineApproximation.BadlyApproximable
public import Mathlib.Probability.ProductMeasure

import TauCeti.NumberTheory.DiophantineApproximation.Dirichlet

/-!
# Diophantine Divisibility Conditions, Pair Lagrange Constant, and Word Recurrence

This module formalizes the foundational Diophantine approximation conditions, pair Lagrange
constant, recurrent infinite words, and almost-sure recurrence theorem from Bernard de Mathan,
*Simultaneous Diophantine approximation with a divisibility condition* (`arXiv:2402.08850`,
`main.tex`, Section 1 and Section 4).

## Main declarations

- **Diophantine conditions and hierarchy**:
  - `SatisfiesLittlewood` (`(L)`), `satisfiesLittlewood_iff_tauCeti`, and
    `littlewoodConjecture_iff_forall_satisfiesLittlewood`.
  - `SatisfiesLittlewoodBounded` (`(LB)`), `SatisfiesLittlewood.satisfiesLittlewoodBounded`.
  - `SatisfiesLittlewoodDiv` (`(Ldiv)`), `SatisfiesLittlewoodDiv2` (`(Ldiv2)`),
    `SatisfiesLittlewoodDiv2.satisfiesLittlewoodDiv`,
    `SatisfiesLittlewoodDiv.satisfiesLittlewood`,
    `SatisfiesLittlewoodDiv.satisfiesLittlewoodBounded`, and `satisfiesLittlewoodDiv2_of_coprime_s`.
- **Badly approximable numbers and `(Ldiv2)`**:
  - `markovConstant_eq_zero_iff_not_badlyApproximable`,
    `satisfiesLittlewoodDiv2_of_not_badlyApproximable`, `satisfiesLittlewoodDiv2_ratCast_iff`,
    `satisfiesLittlewoodDiv2_ratCast_iff_markovConstant_eq_zero`,
    `satisfiesLittlewoodDiv2_zero_sqrt_two`, and `not_satisfiesLittlewoodDiv2_sqrt_two_zero`.
- **Simultaneously badly approximable pairs and pair Lagrange constant**:
  - `IsSimultaneouslyBadlyApproximable` (`(Bad2)`), `.symm`, `.irrational_fst`, `.irrational_snd`,
    `satisfiesLittlewood_of_not_isSimultaneouslyBadlyApproximable`, and
    `satisfiesLittlewood_sqrt_two_zero`.
  - `pairLagrangeConstant`, `isBoundedUnder_ge_pairLagrangeSeq`,
    `frequently_pairLagrangeSeq_le_one`, `isCoboundedUnder_ge_pairLagrangeSeq`,
    `pairLagrangeConstant_nonneg`, `pairLagrangeConstant_le_one`, and `pairLagrangeConstant_comm`.
- **Recurrent words and uniform product measure**:
  - `IsPrefixRecurrent`, `isPrefixRecurrent_iff_isRecurrentOneSided`,
    `ae_isPrefixRecurrent_uniform`, and `ae_isRecurrentOneSided_uniform`.

## Source correspondence

- `main.tex`, Section 1 (lines 83–109, 130–131, 142–144):
  conditions `(L)`, `(LB)`, `(Ldiv)`, `(Ldiv2)`, `(Bad2)`, remark on coprime `s`, Markov-constant
  characterization of `(Ldiv2)` at rational `β`, asymmetry witness `(0, √2)`, prefix recurrence,
  and pair Lagrange constant `c(α, β)`.
- `main.tex`, Section 4 (line 384): implication
  `¬(Bad2) → (L)` and almost-sure recurrence of infinite words over a finite alphabet under the
  uniform product probability measure.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory
open scoped ENNReal Topology

namespace Papers.arxiv_2402_08850

/-! ### 1. Diophantine conditions and hierarchy -/

/-- The Littlewood condition `(L)` for a pair `(α, β)` of real numbers: for every `ε > 0`,
there exist integers `q, r, s` with `q > 0` and `q |q α - r| |q β - s| ≤ ε`. -/
def SatisfiesLittlewood (α β : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∃ q r s : ℤ, 0 < q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε

/-- Definitional equality for `SatisfiesLittlewood`. -/
theorem satisfiesLittlewood_def (α β : ℝ) :
    SatisfiesLittlewood α β =
      (∀ ε > (0 : ℝ), ∃ q r s : ℤ, 0 < q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε) := by
  rfl

/-- Unfolding equivalence for `SatisfiesLittlewood`. -/
@[simp, grind =]
theorem satisfiesLittlewood_iff {α β : ℝ} :
    SatisfiesLittlewood α β ↔
      ∀ ε > (0 : ℝ), ∃ q r s : ℤ, 0 < q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε := by
  rfl

/-- Equivalence between `SatisfiesLittlewood α β` and the strict nearest-integer formulation
used in `TauCeti.LittlewoodConjecture`. -/
theorem satisfiesLittlewood_iff_tauCeti {α β : ℝ} :
    SatisfiesLittlewood α β ↔
      ∀ ε > (0 : ℝ), ∃ y : ℕ, 0 < y ∧
        (y : ℝ) * |(y : ℝ) * α - round ((y : ℝ) * α)| *
          |(y : ℝ) * β - round ((y : ℝ) * β)| < ε := by
  rw [satisfiesLittlewood_iff]
  refine ⟨fun h ε hε ↦ ?_, fun h ε hε ↦ ?_⟩
  · obtain ⟨q, r, s, hq, hle⟩ := h (ε / 2) (half_pos hε)
    refine ⟨q.toNat, Int.pos_iff_toNat_pos.mp hq, ?_⟩
    have hq_eq : ((q.toNat : ℕ) : ℝ) = (q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hq.le
    rw [hq_eq]
    have hr := round_le ((q : ℝ) * α) r
    have hs := round_le ((q : ℝ) * β) s
    calc
      (q : ℝ) * |(q : ℝ) * α - round ((q : ℝ) * α)| *
          |(q : ℝ) * β - round ((q : ℝ) * β)|
          ≤ (q : ℝ) * |(q : ℝ) * α - r| * |(q : ℝ) * β - s| := by gcongr
        _ ≤ ε / 2 := hle
        _ < ε := half_lt_self hε
  · obtain ⟨y, hy, hlt⟩ := h ε hε
    exact ⟨y, round ((y : ℝ) * α), round ((y : ℝ) * β), Int.natCast_pos.mpr hy, hlt.le⟩

/-- `TauCeti.LittlewoodConjecture` holds if and only if every pair `(α, β)` satisfies
`SatisfiesLittlewood α β`. -/
theorem littlewoodConjecture_iff_forall_satisfiesLittlewood :
    TauCeti.LittlewoodConjecture ↔ ∀ α β : ℝ, SatisfiesLittlewood α β := by
  rw [TauCeti.littlewoodConjecture_def]
  simp_rw [satisfiesLittlewood_iff_tauCeti]

/-- The bounded Littlewood divisibility condition `(LB)` for `(α, β)`: there exists `C > 0` such
that for every integer `D > 0`, some triple `(q, r, s)` with `q > 0` and `D ∣ q` satisfies
`q |q α - r| |q β - s| ≤ C`. -/
def SatisfiesLittlewoodBounded (α β : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ D : ℕ, 0 < D →
    ∃ q r s : ℤ, 0 < q ∧ (D : ℤ) ∣ q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ C

/-- Definitional equality for `SatisfiesLittlewoodBounded`. -/
theorem satisfiesLittlewoodBounded_def (α β : ℝ) :
    SatisfiesLittlewoodBounded α β =
      (∃ C > (0 : ℝ), ∀ D : ℕ, 0 < D →
        ∃ q r s : ℤ, 0 < q ∧ (D : ℤ) ∣ q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ C) := by
  rfl

/-- Unfolding equivalence for `SatisfiesLittlewoodBounded`. -/
@[simp, grind =]
theorem satisfiesLittlewoodBounded_iff {α β : ℝ} :
    SatisfiesLittlewoodBounded α β ↔
      ∃ C > (0 : ℝ), ∀ D : ℕ, 0 < D →
        ∃ q r s : ℤ, 0 < q ∧ (D : ℤ) ∣ q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ C := by
  rfl

/-- Condition `(L)` implies condition `(LB)` with constant `C = 1`. -/
theorem SatisfiesLittlewood.satisfiesLittlewoodBounded {α β : ℝ}
    (h : SatisfiesLittlewood α β) : SatisfiesLittlewoodBounded α β := by
  refine ⟨1, zero_lt_one, fun D hD ↦ ?_⟩
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  obtain ⟨q, r, s, hq, hle⟩ := h ((D : ℝ) ^ 3)⁻¹ (by positivity)
  refine ⟨(D : ℤ) * q, (D : ℤ) * r, (D : ℤ) * s, mul_pos (Int.natCast_pos.mpr hD) hq,
    dvd_mul_right _ _, ?_⟩
  have hmul : (((D : ℤ) * q : ℤ) : ℝ) * |(((D : ℤ) * q : ℤ) : ℝ) * α - ((D : ℤ) * r : ℤ)| *
      |(((D : ℤ) * q : ℤ) : ℝ) * β - ((D : ℤ) * s : ℤ)| =
      (D : ℝ) ^ 3 * ((q : ℝ) * |↑q * α - r| * |↑q * β - s|) := by
    push_cast
    rw [show (D : ℝ) * (q : ℝ) * α - (D : ℝ) * r = (D : ℝ) * ((q : ℝ) * α - r) by ring,
      show (D : ℝ) * (q : ℝ) * β - (D : ℝ) * s = (D : ℝ) * ((q : ℝ) * β - s) by ring,
      abs_mul, abs_mul, abs_of_pos hDR]
    ring
  rw [hmul]
  calc
    (D : ℝ) ^ 3 * ((q : ℝ) * |↑q * α - r| * |↑q * β - s|)
        ≤ (D : ℝ) ^ 3 * ((D : ℝ) ^ 3)⁻¹ := by gcongr
    _ = 1 := mul_inv_cancel₀ (pow_ne_zero 3 hDR.ne')

/-- The Littlewood divisibility condition `(Ldiv)` for `(α, β)`: for every `ε > 0` and integer
`D > 0`, there exist `q, r, s : ℤ` with `0 < q`, `q |q α - r| |q β - s| ≤ ε`, `D ∣ q`, and
`gcd(q, r, s) = 1`. -/
def SatisfiesLittlewoodDiv (α β : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
    ∃ q r s : ℤ, 0 < q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε ∧
      (D : ℤ) ∣ q ∧ Int.gcd q (Int.gcd r s) = 1

/-- Definitional equality for `SatisfiesLittlewoodDiv`. -/
theorem satisfiesLittlewoodDiv_def (α β : ℝ) :
    SatisfiesLittlewoodDiv α β =
      (∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
        ∃ q r s : ℤ, 0 < q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε ∧
          (D : ℤ) ∣ q ∧ Int.gcd q (Int.gcd r s) = 1) := by
  rfl

/-- Unfolding equivalence for `SatisfiesLittlewoodDiv`. -/
@[simp, grind =]
theorem satisfiesLittlewoodDiv_iff {α β : ℝ} :
    SatisfiesLittlewoodDiv α β ↔
      ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
        ∃ q r s : ℤ, 0 < q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε ∧
          (D : ℤ) ∣ q ∧ Int.gcd q (Int.gcd r s) = 1 := by
  rfl

/-- The stronger Littlewood divisibility condition `(Ldiv2)` for `(α, β)`: for every `ε > 0` and
integer `D > 0`, there exist `q, r, s : ℤ` with `0 < q`, `q |q α - r| |q β - s| ≤ ε`, `D ∣ q`,
`D ∣ r`, and `gcd(q, r, s) = 1`. -/
def SatisfiesLittlewoodDiv2 (α β : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
    ∃ q r s : ℤ, 0 < q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε ∧
      (D : ℤ) ∣ q ∧ (D : ℤ) ∣ r ∧ Int.gcd q (Int.gcd r s) = 1

/-- Definitional equality for `SatisfiesLittlewoodDiv2`. -/
theorem satisfiesLittlewoodDiv2_def (α β : ℝ) :
    SatisfiesLittlewoodDiv2 α β =
      (∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
        ∃ q r s : ℤ, 0 < q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε ∧
          (D : ℤ) ∣ q ∧ (D : ℤ) ∣ r ∧ Int.gcd q (Int.gcd r s) = 1) := by
  rfl

/-- Unfolding equivalence for `SatisfiesLittlewoodDiv2`. -/
@[simp, grind =]
theorem satisfiesLittlewoodDiv2_iff {α β : ℝ} :
    SatisfiesLittlewoodDiv2 α β ↔
      ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
        ∃ q r s : ℤ, 0 < q ∧ (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε ∧
          (D : ℤ) ∣ q ∧ (D : ℤ) ∣ r ∧ Int.gcd q (Int.gcd r s) = 1 := by
  rfl

/-- Condition `(Ldiv2)` implies condition `(Ldiv)`. -/
theorem SatisfiesLittlewoodDiv2.satisfiesLittlewoodDiv {α β : ℝ}
    (h : SatisfiesLittlewoodDiv2 α β) : SatisfiesLittlewoodDiv α β := by
  intro ε hε D hD
  obtain ⟨q, r, s, hq, hle, hDq, _, hgcd⟩ := h ε hε D hD
  exact ⟨q, r, s, hq, hle, hDq, hgcd⟩

/-- Condition `(Ldiv)` implies the Littlewood condition `(L)`. -/
theorem SatisfiesLittlewoodDiv.satisfiesLittlewood {α β : ℝ}
    (h : SatisfiesLittlewoodDiv α β) : SatisfiesLittlewood α β := by
  intro ε hε
  obtain ⟨q, r, s, hq, hle, -, -⟩ := h ε hε 1 Nat.zero_lt_one
  exact ⟨q, r, s, hq, hle⟩

/-- Condition `(Ldiv)` implies the bounded divisibility condition `(LB)`. -/
theorem SatisfiesLittlewoodDiv.satisfiesLittlewoodBounded {α β : ℝ}
    (h : SatisfiesLittlewoodDiv α β) : SatisfiesLittlewoodBounded α β := by
  refine ⟨1, zero_lt_one, fun D hD ↦ ?_⟩
  obtain ⟨q, r, s, hq, hle, hDq, -⟩ := h 1 zero_lt_one D hD
  exact ⟨q, r, s, hq, hDq, hle⟩

/-- To establish `(Ldiv2)`, it suffices to find for every `ε > 0` and `D > 0` integers
`q > 0, r, s` with `D ∣ q`, `D ∣ r`, `Nat.Coprime D s.natAbs`, and `q |q α - r| |q β - s| ≤ ε`.
Dividing by `Δ = gcd(q, r, s)` preserves divisibility by `D` and shrinks the product. -/
theorem satisfiesLittlewoodDiv2_of_coprime_s {α β : ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ D : ℕ, 0 < D →
      ∃ q r s : ℤ, 0 < q ∧ (D : ℤ) ∣ q ∧ (D : ℤ) ∣ r ∧ Nat.Coprime D s.natAbs ∧
        (q : ℝ) * |↑q * α - r| * |↑q * β - s| ≤ ε) :
    SatisfiesLittlewoodDiv2 α β := by
  intro ε hε D hD
  obtain ⟨q, r, s, hq, hDq, hDr, hs, hle⟩ := h ε hε D hD
  set Δ : ℕ := Int.gcd q (Int.gcd r s)
  have hΔ_pos : 0 < Δ := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hq.ne')
  have hΔ_dvd_s : Δ ∣ s.natAbs := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hDΔ : Nat.Coprime D Δ := hs.coprime_dvd_right hΔ_dvd_s
  have hΔq : (Δ : ℤ) ∣ q := Int.gcd_dvd_left q (Int.gcd r s)
  have hΔrs : (Δ : ℤ) ∣ (Int.gcd r s : ℤ) := Int.gcd_dvd_right q (Int.gcd r s)
  have hΔr : (Δ : ℤ) ∣ r := hΔrs.trans (Int.gcd_dvd_left r s)
  have hΔs : (Δ : ℤ) ∣ s := hΔrs.trans (Int.gcd_dvd_right r s)
  obtain ⟨q₁, hq₁_eq⟩ := hΔq
  obtain ⟨r₁, hr₁_eq⟩ := hΔr
  obtain ⟨s₁, hs₁_eq⟩ := hΔs
  have hΔZ : (0 : ℤ) < Δ := Int.natCast_pos.mpr hΔ_pos
  have hq₁_pos : 0 < q₁ := Int.pos_of_mul_pos_right (hq₁_eq ▸ hq) hΔZ
  have hDq₁ : (D : ℤ) ∣ q₁ := by
    rw [hq₁_eq] at hDq
    exact Int.natCast_dvd.mpr (hDΔ.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hDq |> fun hd ↦ by
      simpa [Int.natAbs_mul] using hd))
  have hDr₁ : (D : ℤ) ∣ r₁ := by
    rw [hr₁_eq] at hDr
    exact Int.natCast_dvd.mpr (hDΔ.dvd_of_dvd_mul_left (Int.natCast_dvd.mp hDr |> fun hd ↦ by
      simpa [Int.natAbs_mul] using hd))
  have hgcd₁ : Int.gcd q₁ (Int.gcd r₁ s₁) = 1 := by
    set g : ℕ := Int.gcd q₁ (Int.gcd r₁ s₁)
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr hq₁_pos.ne')
    have hΔg_dvd : Δ * g ∣ Δ := by
      refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ ?_)
      · rw [hq₁_eq, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_dvd_mul_left Δ (Int.natCast_dvd.mp (Int.gcd_dvd_left q₁ (Int.gcd r₁ s₁)))
      · rw [hr₁_eq, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_dvd_mul_left Δ
          (Int.natCast_dvd.mp ((Int.gcd_dvd_right q₁ (Int.gcd r₁ s₁)).trans
            (Int.gcd_dvd_left r₁ s₁)))
      · rw [hs₁_eq, Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.mul_dvd_mul_left Δ
          (Int.natCast_dvd.mp ((Int.gcd_dvd_right q₁ (Int.gcd r₁ s₁)).trans
            (Int.gcd_dvd_right r₁ s₁)))
    have hle_g : Δ * g ≤ Δ := Nat.le_of_dvd hΔ_pos hΔg_dvd
    have hg1 : g ≤ 1 := by nlinarith
    omega
  refine ⟨q₁, r₁, s₁, hq₁_pos, ?_, hDq₁, hDr₁, hgcd₁⟩
  have hΔR : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ_pos
  have hprod_nonneg : 0 ≤ (q₁ : ℝ) * |(q₁ : ℝ) * α - r₁| * |(q₁ : ℝ) * β - s₁| :=
    mul_nonneg (mul_nonneg (Int.cast_nonneg hq₁_pos.le) (abs_nonneg _)) (abs_nonneg _)
  have hscale : (q : ℝ) * |(q : ℝ) * α - r| * |(q : ℝ) * β - s| =
      (Δ : ℝ) ^ 3 * ((q₁ : ℝ) * |(q₁ : ℝ) * α - r₁| * |(q₁ : ℝ) * β - s₁|) := by
    rw [hq₁_eq, hr₁_eq, hs₁_eq]
    push_cast
    rw [show (Δ : ℝ) * (q₁ : ℝ) * α - (Δ : ℝ) * r₁ = (Δ : ℝ) * ((q₁ : ℝ) * α - r₁) by ring,
      show (Δ : ℝ) * (q₁ : ℝ) * β - (Δ : ℝ) * s₁ = (Δ : ℝ) * ((q₁ : ℝ) * β - s₁) by ring,
      abs_mul, abs_mul, abs_of_pos (by linarith)]
    ring
  calc
    (q₁ : ℝ) * |(q₁ : ℝ) * α - r₁| * |(q₁ : ℝ) * β - s₁|
        = 1 * ((q₁ : ℝ) * |(q₁ : ℝ) * α - r₁| * |(q₁ : ℝ) * β - s₁|) := (one_mul _).symm
    _ ≤ (Δ : ℝ) ^ 3 * ((q₁ : ℝ) * |(q₁ : ℝ) * α - r₁| * |(q₁ : ℝ) * β - s₁|) :=
          mul_le_mul_of_nonneg_right (one_le_pow₀ hΔR) hprod_nonneg
    _ = (q : ℝ) * |(q : ℝ) * α - r| * |(q : ℝ) * β - s| := hscale.symm
    _ ≤ ε := hle

/-! ### 2. Badly approximable numbers and `(Ldiv2)` -/

/-- The Markov–Lagrange constant of `α` vanishes if and only if `α` is not badly
approximable. -/
theorem markovConstant_eq_zero_iff_not_badlyApproximable {α : ℝ} :
    TauCeti.markovConstant α = 0 ↔ ¬ TauCeti.BadlyApproximable α := by
  rw [TauCeti.badlyApproximable_iff_markovConstant_pos, not_lt]
  exact ⟨fun h ↦ h.le, fun h ↦ le_antisymm h (TauCeti.markovConstant_nonneg α)⟩

/-- If `α` is not badly approximable (i.e., `α` is rational or has vanishing Markov–Lagrange
constant), then `(α, β)` satisfies `(Ldiv2)` for every `β : ℝ`. -/
theorem satisfiesLittlewoodDiv2_of_not_badlyApproximable {α : ℝ}
    (hα : ¬ TauCeti.BadlyApproximable α) (β : ℝ) : SatisfiesLittlewoodDiv2 α β := by
  refine satisfiesLittlewoodDiv2_of_coprime_s fun ε hε D hD ↦ ?_
  rw [TauCeti.badlyApproximable_iff] at hα
  push Not at hα
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD
  have hc_pos : 0 < ε / ((D : ℝ) ^ 2 * ((D : ℝ) + 1)) := by positivity
  obtain ⟨q₀, hq₀, hq₀_lt⟩ := hα (ε / ((D : ℝ) ^ 2 * ((D : ℝ) + 1))) hc_pos
  set r₀ : ℤ := round ((q₀ : ℝ) * α)
  set s₀ : ℤ := round ((q₀ : ℝ) * β)
  set q : ℤ := (D : ℤ) * (q₀ : ℤ)
  set r : ℤ := (D : ℤ) * r₀
  set s : ℤ := (D : ℤ) * s₀ + 1
  have hq_pos : 0 < q := mul_pos (Int.natCast_pos.mpr hD) (Int.natCast_pos.mpr hq₀)
  have hs_cop : Nat.Coprime D s.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpD hps ↦ ?_
    have hpZ : (p : ℤ) ∣ (D : ℤ) := Int.natCast_dvd_natCast.mpr hpD
    have hpsZ : (p : ℤ) ∣ s := Int.natCast_dvd.mpr hps
    have hp1 : (p : ℤ) ∣ 1 := by
      have := Int.dvd_sub hpsZ (hpZ.mul_right s₀)
      simpa [s] using this
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp hp1)
  have hβ_bd : |(q : ℝ) * β - s| ≤ (D : ℝ) + 1 := by
    have hs₀_bd : |(q₀ : ℝ) * β - s₀| ≤ 1 := (abs_sub_round _).trans (by norm_num)
    have hsub : (q : ℝ) * β - s = (D : ℝ) * ((q₀ : ℝ) * β - s₀) - 1 := by
      simp only [q, s]
      push_cast
      ring
    rw [hsub]
    calc
      |(D : ℝ) * ((q₀ : ℝ) * β - s₀) - 1|
          ≤ |(D : ℝ) * ((q₀ : ℝ) * β - s₀)| + |(1 : ℝ)| := abs_sub _ _
      _ = (D : ℝ) * |(q₀ : ℝ) * β - s₀| + 1 := by rw [abs_mul, abs_of_pos hDR, abs_one]
      _ ≤ (D : ℝ) * 1 + 1 := by gcongr
      _ = (D : ℝ) + 1 := by ring
  have hα_bd : (q : ℝ) * |(q : ℝ) * α - r| ≤ (D : ℝ) ^ 2 * (ε / ((D : ℝ) ^ 2 * ((D : ℝ) + 1))) := by
    have hscale : (q : ℝ) * |(q : ℝ) * α - r| =
        (D : ℝ) ^ 2 * ((q₀ : ℝ) * |(q₀ : ℝ) * α - r₀|) := by
      simp only [q, r]
      push_cast
      rw [show (D : ℝ) * (q₀ : ℝ) * α - (D : ℝ) * r₀ = (D : ℝ) * ((q₀ : ℝ) * α - r₀) by ring,
        abs_mul, abs_of_pos hDR]
      ring
    rw [hscale]
    exact mul_le_mul_of_nonneg_left hq₀_lt.le (by positivity)
  refine ⟨q, r, s, hq_pos, dvd_mul_right _ _, dvd_mul_right _ _, hs_cop, ?_⟩
  calc
    (q : ℝ) * |(q : ℝ) * α - r| * |(q : ℝ) * β - s|
        ≤ (D : ℝ) ^ 2 * (ε / ((D : ℝ) ^ 2 * ((D : ℝ) + 1))) * ((D : ℝ) + 1) := by gcongr
    _ = ε := by field_simp

/-- When `β : ℚ` is rational, `(α, β)` satisfies `(Ldiv2)` if and only if `α` is not badly
approximable. -/
theorem satisfiesLittlewoodDiv2_ratCast_iff {α : ℝ} {β : ℚ} :
    SatisfiesLittlewoodDiv2 α (β : ℝ) ↔ ¬ TauCeti.BadlyApproximable α := by
  refine ⟨fun h hbad ↦ ?_, fun h ↦ satisfiesLittlewoodDiv2_of_not_badlyApproximable h β⟩
  obtain ⟨c, hc, hα_lb⟩ := TauCeti.badlyApproximable_iff.mp hbad
  set C : ℕ := β.den
  have hC_pos : 0 < C := β.den_pos
  have hCR : (0 : ℝ) < C := Nat.cast_pos.mpr hC_pos
  set D : ℕ := C + 1
  have hD_pos : 0 < D := Nat.succ_pos C
  have hDR : (0 : ℝ) < D := Nat.cast_pos.mpr hD_pos
  set ε : ℝ := c * (D : ℝ) ^ 2 / (2 * (C : ℝ))
  have hε : 0 < ε := by positivity
  obtain ⟨q, r, s, hq, hle, ⟨Q, rfl⟩, ⟨R, rfl⟩, hgcd⟩ := h ε hε D hD_pos
  have hDZ : (0 : ℤ) < D := Int.natCast_pos.mpr hD_pos
  have hQ_pos : 0 < Q := Int.pos_of_mul_pos_right hq hDZ
  have hs_cop : Nat.Coprime D s.natAbs := by
    refine Nat.coprime_of_dvd fun p hp hpD hps ↦ ?_
    have hp_dvd : p ∣ Int.gcd ((D : ℤ) * Q) (Int.gcd ((D : ℤ) * R) s) := by
      refine Nat.dvd_gcd ?_ (Nat.dvd_gcd ?_ hps)
      · rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact hpD.mul_right Q.natAbs
      · rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact hpD.mul_right R.natAbs
    rw [hgcd] at hp_dvd
    exact hp.not_dvd_one hp_dvd
  have hnum_ne : (D : ℤ) * β.num * Q - s * (C : ℤ) ≠ 0 := by
    intro hzero
    have heq : (D : ℤ) * (β.num * Q) = s * (C : ℤ) := by linarith
    have hdvd_nat : D ∣ s.natAbs * C := by
      have h1 := congrArg Int.natAbs heq
      simp only [Int.natAbs_mul, Int.natAbs_natCast] at h1
      exact ⟨β.num.natAbs * Q.natAbs, h1.symm⟩
    have hDC : D ∣ C := hs_cop.dvd_of_dvd_mul_left hdvd_nat
    have hle_DC : D ≤ C := Nat.le_of_dvd hC_pos hDC
    omega
  have hβ_lb : (1 : ℝ) / (C : ℝ) ≤ |((D : ℤ) * Q : ℝ) * (β : ℝ) - s| := by
    have hcast : ((D : ℤ) * Q : ℝ) * (β : ℝ) - s =
        (((D : ℤ) * β.num * Q - s * (C : ℤ) : ℤ) : ℝ) / (C : ℝ) := by
      rw [Rat.cast_def β]
      push_cast
      field_simp
      ring
    rw [hcast, abs_div, abs_of_pos hCR]
    have h1 : (1 : ℝ) ≤ |(((D : ℤ) * β.num * Q - s * (C : ℤ) : ℤ) : ℝ)| := by
      exact_mod_cast Int.one_le_abs hnum_ne
    exact div_le_div_of_nonneg_right h1 hCR.le
  have hQ_ub : (Q : ℝ) * |(Q : ℝ) * α - R| ≤ c / 2 := by
    have h1 : (D : ℝ) ^ 2 / (C : ℝ) * ((Q : ℝ) * |(Q : ℝ) * α - R|) ≤
        (D : ℝ) ^ 2 / (C : ℝ) * (c / 2) := by
      calc
        (D : ℝ) ^ 2 / (C : ℝ) * ((Q : ℝ) * |(Q : ℝ) * α - R|)
            = ((D : ℝ) ^ 2 * ((Q : ℝ) * |(Q : ℝ) * α - R|)) * (1 / (C : ℝ)) := by ring
        _ = ((D : ℤ) * Q : ℝ) * |((D : ℤ) * Q : ℝ) * α - ((D : ℤ) * R : ℤ)| *
              ((1 : ℝ) / (C : ℝ)) := by
            push_cast
            rw [show (D : ℝ) * (Q : ℝ) * α - (D : ℝ) * R = (D : ℝ) * ((Q : ℝ) * α - R) by ring,
              abs_mul, abs_of_pos hDR]
            ring
        _ ≤ ((D : ℤ) * Q : ℝ) * |((D : ℤ) * Q : ℝ) * α - ((D : ℤ) * R : ℤ)| *
              |((D : ℤ) * Q : ℝ) * (β : ℝ) - s| := by
            gcongr
        _ ≤ ε := by simpa only [Int.cast_mul, Int.cast_natCast] using hle
        _ = (D : ℝ) ^ 2 / (C : ℝ) * (c / 2) := by simp only [ε]; ring
    exact le_of_mul_le_mul_left h1 (by positivity)
  have hQ_lb : c ≤ (Q : ℝ) * |(Q : ℝ) * α - R| := by
    have hQ_nat : (Q.toNat : ℝ) = (Q : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hQ_pos.le
    calc
      c ≤ (Q.toNat : ℝ) * |(Q.toNat : ℝ) * α - round ((Q.toNat : ℝ) * α)| :=
          hα_lb Q.toNat (Int.pos_iff_toNat_pos.mp hQ_pos)
      _ = (Q : ℝ) * |(Q : ℝ) * α - round ((Q : ℝ) * α)| := by rw [hQ_nat]
      _ ≤ (Q : ℝ) * |(Q : ℝ) * α - R| :=
          mul_le_mul_of_nonneg_left (round_le ((Q : ℝ) * α) R) (Int.cast_nonneg hQ_pos.le)
  linarith

/-- When `β : ℚ` is rational, `(α, β)` satisfies `(Ldiv2)` if and only if `α` has Markov–Lagrange
constant `0`. -/
theorem satisfiesLittlewoodDiv2_ratCast_iff_markovConstant_eq_zero {α : ℝ} {β : ℚ} :
    SatisfiesLittlewoodDiv2 α (β : ℝ) ↔ TauCeti.markovConstant α = 0 :=
  satisfiesLittlewoodDiv2_ratCast_iff.trans markovConstant_eq_zero_iff_not_badlyApproximable.symm

/-- The pair `(0, √2)` satisfies `(Ldiv2)`. -/
theorem satisfiesLittlewoodDiv2_zero_sqrt_two : SatisfiesLittlewoodDiv2 0 √2 := by
  have h0 : ¬ TauCeti.BadlyApproximable ((0 : ℚ) : ℝ) := Rat.not_badlyApproximable 0
  rw [Rat.cast_zero] at h0
  exact satisfiesLittlewoodDiv2_of_not_badlyApproximable h0 √2

/-- The pair `(√2, 0)` does not satisfy `(Ldiv2)`, demonstrating asymmetry of `(Ldiv2)`. -/
theorem not_satisfiesLittlewoodDiv2_sqrt_two_zero : ¬ SatisfiesLittlewoodDiv2 √2 0 := by
  rw [← Rat.cast_zero, satisfiesLittlewoodDiv2_ratCast_iff, not_not]
  exact TauCeti.badlyApproximable_sqrt_two

/-! ### 3. Simultaneously badly approximable pairs `(Bad2)` and pair Lagrange constant -/

/-- Condition `(Bad2)`: `(α, β)` is *simultaneously badly approximable* if there exists `C > 0`
such that `q ^ (1 / 2) * max |q α - r| |q β - s| ≥ C` for all integers `q > 0` and `r, s`. -/
def IsSimultaneouslyBadlyApproximable (α β : ℝ) : Prop :=
  ∃ C > (0 : ℝ), ∀ q r s : ℤ, 0 < q →
    C ≤ (q : ℝ) ^ (1 / 2 : ℝ) * max |↑q * α - r| |↑q * β - s|

/-- Definitional equality for `IsSimultaneouslyBadlyApproximable`. -/
theorem isSimultaneouslyBadlyApproximable_def (α β : ℝ) :
    IsSimultaneouslyBadlyApproximable α β =
      (∃ C > (0 : ℝ), ∀ q r s : ℤ, 0 < q →
        C ≤ (q : ℝ) ^ (1 / 2 : ℝ) * max |↑q * α - r| |↑q * β - s|) := by
  rfl

/-- Unfolding equivalence for `IsSimultaneouslyBadlyApproximable`. -/
@[simp, grind =]
theorem isSimultaneouslyBadlyApproximable_iff {α β : ℝ} :
    IsSimultaneouslyBadlyApproximable α β ↔
      ∃ C > (0 : ℝ), ∀ q r s : ℤ, 0 < q →
        C ≤ (q : ℝ) ^ (1 / 2 : ℝ) * max |↑q * α - r| |↑q * β - s| := by
  rfl

/-- Symmetry of simultaneous bad approximability. -/
theorem IsSimultaneouslyBadlyApproximable.symm {α β : ℝ}
    (h : IsSimultaneouslyBadlyApproximable α β) : IsSimultaneouslyBadlyApproximable β α := by
  obtain ⟨C, hC, hbd⟩ := h
  refine ⟨C, hC, fun q r s hq ↦ ?_⟩
  rw [max_comm]
  exact hbd q s r hq

/-- If `(α, β)` is simultaneously badly approximable, then `α` is irrational. -/
theorem IsSimultaneouslyBadlyApproximable.irrational_fst {α β : ℝ}
    (h : IsSimultaneouslyBadlyApproximable α β) : Irrational α := by
  obtain ⟨C, hC, hbd⟩ := h
  rintro ⟨p, rfl⟩
  have hinf := Real.infinite_setOf_mul_abs_mul_sub_round_le_one ((p.den : ℝ) * β)
  obtain ⟨N, hN⟩ := exists_nat_gt ((p.den : ℝ) / C ^ 2)
  obtain ⟨k, ⟨hk_pos, hk_le⟩, hk_gt⟩ := hinf.exists_gt N
  have hk_R : (0 : ℝ) < k := Nat.cast_pos.mpr hk_pos
  have hp_pos : (0 : ℝ) < p.den := Nat.cast_pos.mpr p.den_pos
  have hk_gt_R : (p.den : ℝ) / C ^ 2 < k := hN.trans (by exact_mod_cast hk_gt)
  set q : ℤ := (k : ℤ) * (p.den : ℤ)
  set r : ℤ := (k : ℤ) * p.num
  set s : ℤ := round ((k : ℝ) * ((p.den : ℝ) * β))
  have hq_pos : 0 < q := mul_pos (Int.natCast_pos.mpr hk_pos) (Int.natCast_pos.mpr p.den_pos)
  have hq_eq : (q : ℝ) = (k : ℝ) * (p.den : ℝ) := by simp [q]
  have hr_zero : |(q : ℝ) * (p : ℝ) - r| = 0 := by
    have hnum : (p.den : ℝ) * (p : ℝ) = (p.num : ℝ) := by exact_mod_cast Rat.den_mul_eq_num p
    rw [hq_eq, mul_assoc, hnum]
    simp only [r, Int.cast_mul, Int.cast_natCast, sub_self, abs_zero]
  have hs_le : |(q : ℝ) * β - s| ≤ (k : ℝ)⁻¹ := by
    rw [hq_eq, mul_assoc, inv_eq_one_div, le_div_iff₀ hk_R]
    simpa [mul_comm] using hk_le
  have hC_bound := hbd q r s hq_pos
  rw [hr_zero, max_eq_right (abs_nonneg _), ← Real.sqrt_eq_rpow] at hC_bound
  have hlt : Real.sqrt ((k : ℝ) * (p.den : ℝ)) * (k : ℝ)⁻¹ < C := by
    have hsqrt_k_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_R
    have hid : Real.sqrt ((k : ℝ) * (p.den : ℝ)) * (k : ℝ)⁻¹ =
        Real.sqrt (p.den : ℝ) / Real.sqrt (k : ℝ) := by
      rw [Real.sqrt_mul hk_R.le, eq_div_iff hsqrt_k_pos.ne']
      calc
        Real.sqrt (k : ℝ) * Real.sqrt (p.den : ℝ) * (k : ℝ)⁻¹ * Real.sqrt (k : ℝ)
            = Real.sqrt (p.den : ℝ) * ((Real.sqrt (k : ℝ) * Real.sqrt (k : ℝ)) * (k : ℝ)⁻¹) := by
              ring
        _ = Real.sqrt (p.den : ℝ) := by
              rw [Real.mul_self_sqrt hk_R.le, mul_inv_cancel₀ hk_R.ne', mul_one]
    rw [hid, div_lt_iff₀ hsqrt_k_pos, ← Real.sqrt_sq hC.le, ← Real.sqrt_mul (sq_nonneg C),
      Real.sqrt_lt_sqrt_iff (Nat.cast_nonneg _)]
    rw [div_lt_iff₀ (sq_pos_of_pos hC)] at hk_gt_R
    nlinarith
  have hle_C : C ≤ Real.sqrt ((k : ℝ) * (p.den : ℝ)) * (k : ℝ)⁻¹ := by
    calc
      C ≤ Real.sqrt (q : ℝ) * |(q : ℝ) * β - s| := hC_bound
      _ = Real.sqrt ((k : ℝ) * (p.den : ℝ)) * |(q : ℝ) * β - s| := by rw [hq_eq]
      _ ≤ Real.sqrt ((k : ℝ) * (p.den : ℝ)) * (k : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hs_le (Real.sqrt_nonneg _)
  linarith

/-- If `(α, β)` is simultaneously badly approximable, then `β` is irrational. -/
theorem IsSimultaneouslyBadlyApproximable.irrational_snd {α β : ℝ}
    (h : IsSimultaneouslyBadlyApproximable α β) : Irrational β :=
  h.symm.irrational_fst

/-- Any pair `(α, β)` that is not simultaneously badly approximable satisfies Littlewood's
condition `(L)`. -/
theorem satisfiesLittlewood_of_not_isSimultaneouslyBadlyApproximable {α β : ℝ}
    (h : ¬ IsSimultaneouslyBadlyApproximable α β) : SatisfiesLittlewood α β := by
  rw [isSimultaneouslyBadlyApproximable_iff] at h
  push Not at h
  intro ε hε
  obtain ⟨q, r, s, hq, hlt⟩ := h (Real.sqrt ε) (Real.sqrt_pos.mpr hε)
  refine ⟨q, r, s, hq, ?_⟩
  have hq_nonneg : (0 : ℝ) ≤ q := Int.cast_nonneg hq.le
  rw [← Real.sqrt_eq_rpow] at hlt
  have hsq : (q : ℝ) * |(q : ℝ) * α - r| * |(q : ℝ) * β - s| ≤
      (Real.sqrt (q : ℝ) * max |(q : ℝ) * α - r| |(q : ℝ) * β - s|) ^ 2 := by
    calc
      (q : ℝ) * |(q : ℝ) * α - r| * |(q : ℝ) * β - s|
          = (Real.sqrt (q : ℝ) * |(q : ℝ) * α - r|) *
              (Real.sqrt (q : ℝ) * |(q : ℝ) * β - s|) := by
            have hq_sq := Real.mul_self_sqrt hq_nonneg
            calc
              (q : ℝ) * |(q : ℝ) * α - r| * |(q : ℝ) * β - s|
                  = (Real.sqrt (q : ℝ) * Real.sqrt (q : ℝ)) *
                      |(q : ℝ) * α - r| * |(q : ℝ) * β - s| := by rw [hq_sq]
              _ = (Real.sqrt (q : ℝ) * |(q : ℝ) * α - r|) *
                      (Real.sqrt (q : ℝ) * |(q : ℝ) * β - s|) := by ring
      _ ≤ (Real.sqrt (q : ℝ) * max |(q : ℝ) * α - r| |(q : ℝ) * β - s|) *
            (Real.sqrt (q : ℝ) * max |(q : ℝ) * α - r| |(q : ℝ) * β - s|) := by
            gcongr
            · exact le_max_left _ _
            · exact le_max_right _ _
      _ = (Real.sqrt (q : ℝ) * max |(q : ℝ) * α - r| |(q : ℝ) * β - s|) ^ 2 := (sq _).symm
  have hlt_sq : (Real.sqrt (q : ℝ) * max |(q : ℝ) * α - r| |(q : ℝ) * β - s|) ^ 2 < ε := by
    calc
      (Real.sqrt (q : ℝ) * max |(q : ℝ) * α - r| |(q : ℝ) * β - s|) ^ 2
          < (Real.sqrt ε) ^ 2 := by gcongr
      _ = ε := Real.sq_sqrt hε.le
  exact (hsq.trans_lt hlt_sq).le

/-- `(√2, 0)` satisfies Littlewood's condition `(L)` (while failing `(Ldiv2)`). -/
theorem satisfiesLittlewood_sqrt_two_zero : SatisfiesLittlewood √2 0 :=
  satisfiesLittlewood_of_not_isSimultaneouslyBadlyApproximable fun h ↦
    Rat.not_irrational 0 (by simpa using h.irrational_snd)

/-- The pair Lagrange constant `c(α, β) = liminf_{Q → ∞} Q ^ (1 / 2) max(‖Q α‖, ‖Q β‖)`
of a pair `(α, β)` of real numbers. -/
noncomputable def pairLagrangeConstant (α β : ℝ) : ℝ :=
  Filter.liminf
    (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
      max (Real.distInt ((m + 1 : ℕ) * α)) (Real.distInt ((m + 1 : ℕ) * β)))
    Filter.atTop

/-- Definitional equality for `pairLagrangeConstant`. -/
theorem pairLagrangeConstant_def (α β : ℝ) :
    pairLagrangeConstant α β =
      Filter.liminf
        (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
          max (Real.distInt ((m + 1 : ℕ) * α)) (Real.distInt ((m + 1 : ℕ) * β)))
        Filter.atTop := by
  rfl

/-- Explicit lower-boundedness guard (`≥ 0`) for the defining sequence of `pairLagrangeConstant`. -/
theorem isBoundedUnder_ge_pairLagrangeSeq (α β : ℝ) :
    Filter.IsBoundedUnder (· ≥ ·) Filter.atTop
      (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        max (Real.distInt ((m + 1 : ℕ) * α)) (Real.distInt ((m + 1 : ℕ) * β))) :=
  Filter.isBoundedUnder_of
    ⟨0, fun _ ↦ mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (le_max_of_le_left (Real.distInt_nonneg _))⟩

/-- Simultaneous Dirichlet approximation gives infinitely many `m : ℕ` with
`(m + 1) ^ (1 / 2) * max(‖(m + 1) α‖, ‖(m + 1) β‖) ≤ 1`. -/
theorem frequently_pairLagrangeSeq_le_one (α β : ℝ) :
    ∃ᶠ m : ℕ in Filter.atTop,
      ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        max (Real.distInt ((m + 1 : ℕ) * α)) (Real.distInt ((m + 1 : ℕ) * β)) ≤ 1 := by
  rw [Filter.frequently_atTop]
  intro N
  have hinf := TauCeti.infinite_simultaneousApproximationDenominators_inv_card ![α, β]
  obtain ⟨q, hq_mem, hq_gt⟩ := hinf.exists_gt N
  rw [TauCeti.mem_simultaneousApproximationDenominators] at hq_mem
  obtain ⟨hq_pos, p, hp⟩ := hq_mem
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hq_pos.ne'
  refine ⟨m, by omega, ?_⟩
  have hqR : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr hq_pos
  have hp0 : Real.distInt (((m + 1 : ℕ) : ℝ) * α) ≤ ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine (Real.distInt_le_abs_sub_int _ (p 0)).trans ?_
    simpa [Fintype.card_fin] using hp 0
  have hp1 : Real.distInt (((m + 1 : ℕ) : ℝ) * β) ≤ ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine (Real.distInt_le_abs_sub_int _ (p 1)).trans ?_
    simpa [Fintype.card_fin] using hp 1
  calc
    ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        max (Real.distInt (((m + 1 : ℕ) : ℝ) * α)) (Real.distInt (((m + 1 : ℕ) : ℝ) * β))
        ≤ ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (-(1 / 2 : ℝ)) :=
          mul_le_mul_of_nonneg_left (max_le hp0 hp1) (Real.rpow_nonneg hqR.le _)
    _ = 1 := by
        rw [← Real.rpow_add hqR, add_neg_cancel, Real.rpow_zero]

/-- Explicit coboundedness guard (`≤ 1` frequently) for the defining sequence of
`pairLagrangeConstant`. -/
theorem isCoboundedUnder_ge_pairLagrangeSeq (α β : ℝ) :
    Filter.IsCoboundedUnder (· ≥ ·) Filter.atTop
      (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (1 / 2 : ℝ) *
        max (Real.distInt ((m + 1 : ℕ) * α)) (Real.distInt ((m + 1 : ℕ) * β))) :=
  Filter.IsCoboundedUnder.of_frequently_le (frequently_pairLagrangeSeq_le_one α β)

/-- The pair Lagrange constant `pairLagrangeConstant α β` is nonnegative. -/
theorem pairLagrangeConstant_nonneg (α β : ℝ) : 0 ≤ pairLagrangeConstant α β := by
  rw [pairLagrangeConstant_def]
  exact Filter.le_liminf_of_le (isCoboundedUnder_ge_pairLagrangeSeq α β)
    (Filter.Eventually.of_forall fun _ ↦
      mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (le_max_of_le_left (Real.distInt_nonneg _)))

/-- Simultaneous Dirichlet approximation bounds `pairLagrangeConstant α β ≤ 1`. -/
theorem pairLagrangeConstant_le_one (α β : ℝ) : pairLagrangeConstant α β ≤ 1 := by
  rw [pairLagrangeConstant_def]
  exact Filter.liminf_le_of_frequently_le
    (frequently_pairLagrangeSeq_le_one α β) (isBoundedUnder_ge_pairLagrangeSeq α β)

/-- Symmetry `c(α, β) = c(β, α)` of the pair Lagrange constant. -/
theorem pairLagrangeConstant_comm (α β : ℝ) :
    pairLagrangeConstant α β = pairLagrangeConstant β α := by
  simp only [pairLagrangeConstant_def, max_comm]

/-! ### 4. Recurrent words and uniform product measure -/

/-- A one-sided infinite word `w : ℕ → α` is *prefix-recurrent* if every initial prefix
`n ↦ w n` (`n ≤ N`) repeats at a strictly positive shift `k > 0`. -/
def IsPrefixRecurrent {α : Type*} (w : ℕ → α) : Prop :=
  ∀ N : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ n ≤ N, w n = w (n + k)

/-- Definitional equality for `IsPrefixRecurrent`. -/
theorem isPrefixRecurrent_def {α : Type*} (w : ℕ → α) :
    IsPrefixRecurrent w = (∀ N : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ n ≤ N, w n = w (n + k)) := by
  rfl

/-- Unfolding equivalence for `IsPrefixRecurrent`. -/
@[simp, grind =]
theorem isPrefixRecurrent_iff {α : Type*} {w : ℕ → α} :
    IsPrefixRecurrent w ↔ ∀ N : ℕ, ∃ k : ℕ, 0 < k ∧ ∀ n ≤ N, w n = w (n + k) := by
  rfl

private lemma exists_ge_forall_le_eq_of_isPrefixRecurrent {α : Type*} {w : ℕ → α}
    (hw : IsPrefixRecurrent w) (M N : ℕ) : ∃ k : ℕ, M ≤ k ∧ ∀ n ≤ N, w n = w (n + k) := by
  induction M with
  | zero => exact ⟨0, le_rfl, fun _ _ ↦ rfl⟩
  | succ M ih =>
    obtain ⟨k₁, hk₁_ge, hk₁_eq⟩ := ih
    obtain ⟨k₂, hk₂_pos, hk₂_eq⟩ := hw (N + k₁)
    refine ⟨k₁ + k₂, by omega, fun n hn ↦ ?_⟩
    rw [hk₁_eq n hn, hk₂_eq (n + k₁) (by omega), Nat.add_assoc]

/-- Prefix recurrence is equivalent to factor recurrence `InfiniteWord.IsRecurrentOneSided`. -/
theorem isPrefixRecurrent_iff_isRecurrentOneSided {α : Type*} {w : ℕ → α} :
    IsPrefixRecurrent w ↔ InfiniteWord.IsRecurrentOneSided w := by
  rw [isPrefixRecurrent_iff, InfiniteWord.isRecurrentOneSided_iff]
  refine ⟨fun hw u hu N ↦ ?_, fun hw N ↦ ?_⟩
  · obtain ⟨j, hj⟩ := hu
    obtain ⟨k, hk_ge, hk_eq⟩ := exists_ge_forall_le_eq_of_isPrefixRecurrent hw N (j + u.length)
    refine ⟨j + k, by omega, ?_⟩
    refine Eq.trans ?_ hj
    refine List.ext_getElem (by simp) fun t ht₁ ht₂ ↦ ?_
    rw [InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice]
    rw [InfiniteWord.length_infSlice] at ht₁
    have hadd : j + k + t = j + t + k := by omega
    rw [hadd]
    exact (hk_eq (j + t) (by omega)).symm
  · obtain ⟨i, hi_ge, hi_eq⟩ := hw (InfiniteWord.infSlice w 0 (N + 1)) ⟨0, by simp⟩ 1
    refine ⟨i, hi_ge, fun n hn ↦ ?_⟩
    rw [InfiniteWord.length_infSlice] at hi_eq
    have hget := congrArg (·[n]?) hi_eq
    rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega),
      InfiniteWord.getElem_infSlice, InfiniteWord.getElem_infSlice] at hget
    have hval := Option.some.inj hget
    simpa [Nat.zero_add, Nat.add_comm i n] using hval.symm

private lemma isProbabilityMeasure_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    IsProbabilityMeasure
      (((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count : Measure α)) := by
  refine ⟨?_⟩
  rw [smul_apply, smul_eq_mul, ← Finset.coe_univ, Measure.count_apply_finset, Finset.card_univ]
  exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

private lemma measure_nonrecurrent_block_eq_zero {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] (m : ℕ) (hm : 1 ≤ m) (u : Fin m → α) :
    Measure.infinitePi (fun _ : ℕ ↦ ((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count : Measure α))
      {w : ℕ → α | ∀ j : ℕ, 1 ≤ j → ∃ i : Fin m, w (j * m + i) ≠ u i} = 0 := by
  classical
  let lam : Measure α := (Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count
  have hlam : IsProbabilityMeasure lam := isProbabilityMeasure_uniform
  let μ : Measure (ℕ → α) := Measure.infinitePi (fun _ : ℕ ↦ lam)
  let bad : Set (ℕ → α) := {w : ℕ → α | ∀ j : ℕ, 1 ≤ j → ∃ i : Fin m, w (j * m + i) ≠ u i}
  let q : ℝ := ((Fintype.card α ^ m - 1 : ℕ) : ℝ) / (Fintype.card α : ℝ) ^ m
  have hcard_pos : 1 ≤ Fintype.card α := Fintype.card_pos
  have hpow_ge : 1 ≤ Fintype.card α ^ m := Nat.one_le_pow m _ hcard_pos
  have hpow_pos : (0 : ℝ) < (Fintype.card α : ℝ) ^ m := by
    exact_mod_cast (by omega : 0 < Fintype.card α ^ m)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q < 1 := by
    rw [div_lt_one hpow_pos]
    have hlt : Fintype.card α ^ m - 1 < Fintype.card α ^ m := by omega
    exact_mod_cast hlt
  have hbound : ∀ K : ℕ, μ bad ≤ ENNReal.ofReal (q ^ K) := by
    intro K
    let s : Finset ℕ := Finset.Ico m ((K + 1) * m)
    have hmem : ∀ j ∈ Finset.Icc 1 K, ∀ i : Fin m, j * m + i.1 ∈ s := fun j hj i ↦ by
      rw [Finset.mem_Icc] at hj
      rw [Finset.mem_Ico]
      have hlo : m ≤ j * m := Nat.le_mul_of_pos_left m hj.1
      have hhi : j * m + i.1 < (K + 1) * m := by
        have hi_lt : i.1 < m := i.2
        have hjm : (j + 1) * m ≤ (K + 1) * m := Nat.mul_le_mul_right m (Nat.succ_le_succ hj.2)
        nlinarith
      exact ⟨hlo.trans (Nat.le_add_right _ _), hhi⟩
    let S : Set (Π idx : s, α) :=
      {x | ∀ j (hj : j ∈ Finset.Icc 1 K), ∃ i : Fin m, x ⟨j * m + i.1, hmem j hj i⟩ ≠ u i}
    let A : Finset (Π idx : s, α) :=
      Finset.univ.filter (fun x ↦
        ∀ j (hj : j ∈ Finset.Icc 1 K), ∃ i : Fin m, x ⟨j * m + i.1, hmem j hj i⟩ ≠ u i)
    have hS_eq : S = (A : Set (Π idx : s, α)) := by
      ext x
      simp [S, A]
    have hS_biUnion : S = ⋃ x ∈ A, ({x} : Set (Π idx : s, α)) := by
      rw [hS_eq]
      ext x
      simp
    have hsing_meas : ∀ x : Π idx : s, α, MeasurableSet ({x} : Set (Π idx : s, α)) := by
      intro x
      rw [← Set.univ_pi_singleton]
      exact MeasurableSet.univ_pi fun _ ↦ measurableSet_singleton _
    have hmS : MeasurableSet S := by
      rw [hS_biUnion]
      exact Finset.measurableSet_biUnion A fun x _ ↦ hsing_meas x
    have hsub : bad ⊆ cylinder s S := by
      intro w hw
      rw [mem_cylinder]
      intro j hj
      exact hw j (Finset.mem_Icc.mp hj).1
    have hsing_val : ∀ x : Π idx : s, α,
        Measure.pi (fun _ : s ↦ lam) ({x} : Set (Π idx : s, α)) =
          ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (K * m) := by
      intro x
      rw [Measure.pi_singleton]
      have hlam_sing : ∀ a : α, lam {a} = (Fintype.card α : ℝ≥0∞)⁻¹ := fun a ↦ by
        simp [lam]
      simp only [hlam_sing, Finset.prod_const, Finset.card_univ, Fintype.card_coe, s, Nat.card_Ico]
      congr 1
      have hkm : (K + 1) * m - m = K * m := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]
      exact hkm
    have hA_card : A.card ≤ (Fintype.card α ^ m - 1) ^ K := by
      let φ : A → (Fin K → ↥(Finset.univ.erase u)) := fun x k ↦
        ⟨fun i : Fin m ↦ x.1 ⟨(k.1 + 1) * m + i.1,
            hmem (k.1 + 1) (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩) i⟩,
          Finset.mem_erase.mpr ⟨fun heq ↦ by
            have hx := (Finset.mem_filter.mp x.2).2 (k.1 + 1)
              (Finset.mem_Icc.mpr ⟨Nat.succ_pos _, k.2⟩)
            obtain ⟨i, hi⟩ := hx
            exact hi (congrFun heq i), Finset.mem_univ _⟩⟩
      have hφ_inj : Function.Injective φ := by
        intro x y hxy
        apply Subtype.ext
        ext ⟨n, hn⟩
        have hn_ico := Finset.mem_Ico.mp hn
        have hdiv_ge : 1 ≤ n / m := Nat.div_pos hn_ico.1 hm
        have hdiv_lt : n / m < K + 1 := Nat.div_lt_of_lt_mul (by linarith)
        let k₀ : Fin K := ⟨n / m - 1, by omega⟩
        let i₀ : Fin m := ⟨n % m, Nat.mod_lt n hm⟩
        have hidx : (k₀.1 + 1) * m + i₀.1 = n := by
          have hk0 : k₀.1 + 1 = n / m := by simp [k₀]; omega
          rw [hk0, mul_comm, Nat.div_add_mod]
        have hxy_at := congrFun (congrArg Subtype.val (congrFun hxy k₀)) i₀
        dsimp [φ] at hxy_at
        convert hxy_at using 2 <;> exact Subtype.ext hidx.symm
      have hcard_le := Fintype.card_le_of_injective φ hφ_inj
      simp only [Fintype.card_coe, Fintype.card_fun, Fintype.card_fin,
        Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ] at hcard_le
      exact hcard_le
    calc
      μ bad ≤ μ (cylinder s S) := measure_mono hsub
      _ = Measure.pi (fun _ : s ↦ lam) S := Measure.infinitePi_cylinder _ hmS
      _ = ∑ x ∈ A, Measure.pi (fun _ : s ↦ lam) ({x} : Set (Π idx : s, α)) := by
          rw [hS_biUnion, measure_biUnion_finset]
          · intro x _ y _ hxy
            exact Set.disjoint_singleton.mpr hxy
          · exact fun x _ ↦ hsing_meas x
      _ = (A.card : ℝ≥0∞) * ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (K * m) := by
          simp_rw [hsing_val, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((Fintype.card α ^ m - 1 : ℕ) ^ K : ℕ) : ℝ≥0∞) *
            ((Fintype.card α : ℝ≥0∞)⁻¹) ^ (K * m) := by
          gcongr
      _ = ENNReal.ofReal (q ^ K) := by
          rw [ENNReal.ofReal_pow hq0, ENNReal.ofReal_div_of_pos hpow_pos,
            ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg _),
            ENNReal.ofReal_natCast, Nat.cast_pow, div_eq_mul_inv, mul_pow,
            ENNReal.inv_pow, ← pow_mul, mul_comm m K]
  have htend : Tendsto (fun K : ℕ ↦ ENNReal.ofReal (q ^ K)) atTop (𝓝 0) := by
    simpa [ENNReal.ofReal_zero] using
      ENNReal.tendsto_ofReal (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1)
  exact nonpos_iff_eq_zero.mp (le_of_tendsto_of_tendsto' tendsto_const_nhds htend hbound)

/-- Almost every infinite word `w : ℕ → α` over a nonempty finite alphabet under the uniform
product measure is prefix-recurrent. -/
theorem ae_isPrefixRecurrent_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∀ᵐ w ∂(Measure.infinitePi (fun _ : ℕ ↦
      ((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count : Measure α))),
      IsPrefixRecurrent w := by
  let μ : Measure (ℕ → α) :=
    Measure.infinitePi (fun _ : ℕ ↦ ((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count : Measure α))
  rw [ae_iff]
  change μ {w : ℕ → α | ¬ IsPrefixRecurrent w} = 0
  refine measure_mono_null (t := ⋃ m : {m : ℕ // 1 ≤ m}, ⋃ u : Fin m.1 → α,
      {w : ℕ → α | ∀ j : ℕ, 1 ≤ j → ∃ i : Fin m.1, w (j * m.1 + i) ≠ u i}) ?_ ?_
  · intro w hw
    rw [Set.mem_ofPred_eq] at hw
    rw [isPrefixRecurrent_iff] at hw
    push Not at hw
    obtain ⟨N, hN⟩ := hw
    refine Set.mem_iUnion.mpr ⟨⟨N + 1, Nat.succ_pos N⟩, Set.mem_iUnion.mpr
      ⟨fun i : Fin (N + 1) ↦ w i.1, fun j hj ↦ ?_⟩⟩
    by_contra hcon
    push Not at hcon
    have hmul : 0 < j * (N + 1) := Nat.mul_pos hj (Nat.succ_pos N)
    obtain ⟨n, hn, hne⟩ := hN (j * (N + 1)) hmul
    exact hne (by simpa [Nat.add_comm n] using (hcon ⟨n, Nat.lt_succ_of_le hn⟩).symm)
  · exact measure_iUnion_null fun m ↦ measure_iUnion_null fun u ↦
      measure_nonrecurrent_block_eq_zero m.1 m.2 u

/-- Almost every infinite word `w : ℕ → α` over a nonempty finite alphabet under the uniform
product measure is recurrent (`InfiniteWord.IsRecurrentOneSided`). -/
theorem ae_isRecurrentOneSided_uniform {α : Type*} [Fintype α] [Nonempty α]
    [MeasurableSpace α] [MeasurableSingletonClass α] :
    ∀ᵐ w ∂(Measure.infinitePi (fun _ : ℕ ↦
      ((Fintype.card α : ℝ≥0∞)⁻¹ • Measure.count : Measure α))),
      InfiniteWord.IsRecurrentOneSided w :=
  ae_isPrefixRecurrent_uniform.mono fun _ hw ↦ isPrefixRecurrent_iff_isRecurrentOneSided.mp hw

end Papers.arxiv_2402_08850
