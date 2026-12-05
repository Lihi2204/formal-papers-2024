module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Jörg Brüdern and Simon L. Rydin Myerson, "Expander estimates for cubes",
arXiv:2409.16795v2, https://arxiv.org/abs/2409.16795v2.
Original paper copyright (c) 2024-2025 Jörg Brüdern and Simon L. Rydin Myerson,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied.
See Papers/arxiv-2409.16795/README.md.
-/

public import Papers.arxiv_2409_16795.MinorArcsDagger

import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Minor-Arc Dyadic Slicing Endgame and Minor-Arc Weyl Sum Bound

This module formalizes the dyadic slicing of the second minor-arc divisor set
$\mathscr{D}^\ddagger$, the rational-spacing and fiber-divisor counting bound on
$\mathscr{D}^\ddagger(D, R, B)$, the resulting bound
$\mathfrak{f}_w^\ddagger \ll P^{\varepsilon - 1/2}$, and the deduction of
$\|F_w(\alpha)\| \ll P^{1 + \varepsilon}$ on minor arcs from Section 7 of
Jörg Brüdern and Simon L. Rydin Myerson, *"Expander estimates for cubes"* (`arXiv:2409.16795`).

## Main declarations

- `Papers.«arxiv-2409.16795».minorSliceSet`,
  `Papers.«arxiv-2409.16795».minorSumDdoubleDaggerSlice`,
  `Papers.«arxiv-2409.16795».minorSumDdoubleDaggerSlice_le`: dyadic slice
  $\mathscr{D}^\ddagger(D, R, B)$ and its slice sum $\mathfrak{f}_w^\ddagger(D, R, B)$.
- `Papers.«arxiv-2409.16795».card_minorSliceSet_le`: cardinality bound on
  $\mathscr{D}^\ddagger(D, R, B)$ via rational gap spacing and divisor-fiber counting.
- `Papers.«arxiv-2409.16795».minorSumDdoubleDagger_le`: global bound
  $\mathfrak{f}_w^\ddagger \ll P^{\varepsilon - 1/2}$.
- `Papers.«arxiv-2409.16795».norm_cubicDiffWeylSum_minorArcs_of_L73`: minor-arc bound
  $\|F_w(\alpha)\| \ll P^{1 + \varepsilon}$ from the Section 6 minor-arc reduction.

## Source correspondence

- `expander-accepted-arxiv.tex` (`\eqref{82}`–`\eqref{84}`,
  `\label{L82}`, `\eqref{86}`–`\eqref{89}`, lines 953–1019): `minorSliceSet`,
  `minorSumDdoubleDaggerSlice`, `minorSumDdoubleDaggerSlice_le`, `card_minorSliceSet_le`,
  `minorSumDdoubleDagger_le`.
- `expander-accepted-arxiv.tex` (`\label{L73}`, `\label{thm31}`,
  lines 907–910, 975–979): `norm_cubicDiffWeylSum_minorArcs_of_L73`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open Finset

/-! ### Arithmetic helper lemmas for good minor-arc divisors -/

private lemma goodDivisor_r_le_P {P η : ℝ} (hP : 1 ≤ P) (hη : 0 < η) {q d r : ℕ} {b : ℤ} {α : ℝ}
    (hgood : isMinorGoodDivisor P η q d r b α) : (r : ℝ) ≤ P := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  rcases hgood with ⟨_, hd1, _, _, _, hr_le, _⟩
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hdq_le : (coprimePart d q : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.div_le_self d _)
  have hd_pow : (d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 2 ≤ 1 := by
    rw [← Real.rpow_natCast (d : ℝ) 2, ← Real.rpow_add hdp,
      show (-4 : ℝ) + (2 : ℕ) = -2 by norm_num]
    exact Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hd1) (by norm_num)
  have hP_exp : P ^ (1 - 2 * η) ≤ P :=
    (Real.rpow_le_rpow_of_exponent_le hP (by linarith)).trans_eq (Real.rpow_one P)
  have hstep : P ^ (1 - 2 * η) * (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2 ≤
      P * ((d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 2) := by
    calc P ^ (1 - 2 * η) * (d : ℝ) ^ (-4 : ℝ) * (coprimePart d q : ℝ) ^ 2
        ≤ P * (d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 2 := by gcongr
      _ = P * ((d : ℝ) ^ (-4 : ℝ) * (d : ℝ) ^ 2) := by ring
  exact hr_le.trans (hstep.trans ((mul_le_mul_of_nonneg_left hd_pow hPp.le).trans_eq (mul_one P)))

private lemma abs_sub_div_cube_eq {α b r d : ℝ} (hd : 0 < d) :
    |α - b / (r * d ^ 3)| = |d ^ 3 * α - b / r| / d ^ 3 := by
  rw [show α - b / (r * d ^ 3) = (d ^ 3 * α - b / r) / d ^ 3 by field_simp [hd.ne'],
    abs_div, abs_of_pos (by positivity : 0 < d ^ 3)]

private lemma coprimePart_sq_div_lt_two_D {D : ℝ} {d : ℕ} (q : ℕ) (hd1 : 1 ≤ d)
    (hd_lt : (d : ℝ) < 2 * D) :
    (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹ < 2 * D := by
  have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hdq_le : (coprimePart d q : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.div_le_self d _)
  have hsq : (coprimePart d q : ℝ) ^ 2 * (d : ℝ)⁻¹ ≤ (d : ℝ) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hdq_le 2)
      (by positivity)).trans_eq (by field_simp [hdp.ne'])
  exact hsq.trans_lt hd_lt

/-! ### Dyadic slicing and counting bound on $\mathscr{D}^\ddagger$ -/

/-- Dyadic slice $\mathscr{D}^\ddagger(D, R, B)$ of $\mathscr{D}^\ddagger$: divisors
$d \in \mathscr{D}^\ddagger$ satisfying $D \le d < 2D$, $R \le r_d < 2R$, and
$|\alpha - b_d / (r_d d^3)| \le P^{-5/2}$ when $B = 0$ or
$B P^{-5/2} < |\alpha - b_d / (r_d d^3)| \le 2 B P^{-5/2}$ otherwise. -/
noncomputable def minorSliceSet (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ)
    (α D R B : ℝ) : Finset ℕ := by
  classical
  exact (minorDdoubleDaggerSet P η w q r_d b_d α).filter fun (d : ℕ) ↦
    D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧
      R ≤ (r_d d : ℝ) ∧ (r_d d : ℝ) < 2 * R ∧
      if B = 0 then
        |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)| ≤ P ^ (-(5 / 2 : ℝ))
      else
        B * P ^ (-(5 / 2 : ℝ)) < |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)| ∧
          |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)| ≤ 2 * B * P ^ (-(5 / 2 : ℝ))

/-- Membership characterization for `minorSliceSet`. -/
@[simp, grind =]
theorem mem_minorSliceSet_iff {P η : ℝ} {w q : ℕ} {r_d : ℕ → ℕ} {b_d : ℕ → ℤ}
    {α D R B : ℝ} {d : ℕ} :
    d ∈ minorSliceSet P η w q r_d b_d α D R B ↔
      d ∈ minorDdoubleDaggerSet P η w q r_d b_d α ∧
        D ≤ (d : ℝ) ∧ (d : ℝ) < 2 * D ∧
        R ≤ (r_d d : ℝ) ∧ (r_d d : ℝ) < 2 * R ∧
        (if B = 0 then
          |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)| ≤ P ^ (-(5 / 2 : ℝ))
        else
          B * P ^ (-(5 / 2 : ℝ)) < |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)| ∧
            |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)| ≤
              2 * B * P ^ (-(5 / 2 : ℝ))) := by
  classical
  rw [minorSliceSet, Finset.mem_filter]

/-- Dyadic slice sum $\mathfrak{f}_w^\ddagger(D, R, B)$ over $\mathscr{D}^\ddagger(D, R, B)$. -/
noncomputable def minorSumDdoubleDaggerSlice (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ)
    (α D R B : ℝ) : ℝ :=
  ∑ d ∈ minorSliceSet P η w q r_d b_d α D R B,
    (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
      (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹

/-- Definitional equality for `minorSumDdoubleDaggerSlice`. -/
theorem minorSumDdoubleDaggerSlice_def (P η : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ)
    (α D R B : ℝ) :
    minorSumDdoubleDaggerSlice P η w q r_d b_d α D R B =
      ∑ d ∈ minorSliceSet P η w q r_d b_d α D R B,
        (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
          (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹ := rfl

/-- Nonnegativity of `minorSumDdoubleDaggerSlice`. -/
theorem minorSumDdoubleDaggerSlice_nonneg (P η : ℝ) (w q : ℕ)
    (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α D R B : ℝ) :
    0 ≤ minorSumDdoubleDaggerSlice P η w q r_d b_d α D R B := by
  rw [minorSumDdoubleDaggerSlice_def]
  exact Finset.sum_nonneg fun d _ ↦ by positivity

/-- Termwise upper bound on a dyadic slice sum $\mathfrak{f}_w^\ddagger(D, R, B)$: for
$P, D, R \ge 1$ and $B = 0$ or $B \ge 1$,
$\mathfrak{f}_w^\ddagger(D, R, B) \le R^{-1/2} D^{-2} (1 + B)^{-1}
\#\mathscr{D}^\ddagger(D, R, B)$. -/
theorem minorSumDdoubleDaggerSlice_le {P : ℝ} (hP : 1 ≤ P) (η : ℝ) (w q : ℕ)
    (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) {D R B : ℝ} (hD : 1 ≤ D) (hR : 1 ≤ R)
    (hB : B = 0 ∨ 1 ≤ B) :
    minorSumDdoubleDaggerSlice P η w q r_d b_d α D R B ≤
      R ^ (-(1 / 2 : ℝ)) / D ^ 2 * (1 + B)⁻¹ *
        ((minorSliceSet P η w q r_d b_d α D R B).card : ℝ) := by
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hDp : 0 < D := zero_lt_one.trans_le hD; have hRp : 0 < R := zero_lt_one.trans_le hR
  have hB_nn : 0 ≤ B := by rcases hB with rfl | h1 <;> linarith
  rw [minorSumDdoubleDaggerSlice_def]
  refine (Finset.sum_le_sum fun d hd ↦ ?_).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul, mul_comm])
  rcases mem_minorSliceSet_iff.mp hd with ⟨_, hdD, _, hrR, _, happrox⟩
  have hr_le : (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ R ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hRp hrR (by norm_num)
  have hd_le : ((d : ℝ) ^ 2)⁻¹ ≤ (D ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ hDp.le hdD 2)
  have hden_ge : 1 + B ≤
      1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)| := by
    rcases hB with rfl | hB1
    · linarith [show 0 ≤ Real.sqrt P * P ^ 2 *
        |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)| by positivity]
    · simp only [show B ≠ 0 by linarith, ↓reduceIte] at happrox
      have hHP : Real.sqrt P * P ^ 2 = P ^ (5 / 2 : ℝ) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast P 2, ← Real.rpow_add hPp]; congr 1; norm_num
      have hP_cancel : P ^ (5 / 2 : ℝ) * (B * P ^ (-(5 / 2 : ℝ))) = B := by
        rw [← mul_assoc, mul_comm (P ^ (5 / 2 : ℝ)) B, mul_assoc, ← Real.rpow_add hPp]
        norm_num [Real.rpow_zero]
      have hmul := mul_le_mul_of_nonneg_left happrox.1.le (by positivity : 0 ≤ P ^ (5 / 2 : ℝ))
      rw [hP_cancel, ← hHP] at hmul; linarith
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul (mul_le_mul hr_le hd_le (by positivity) (by positivity))
    (inv_anti₀ (by linarith) hden_ge) (by positivity) (by positivity)

private lemma finset_rat_min_gap_le {Q : Finset ℚ} (hQ : 2 ≤ Q.card) {α L : ℝ}
    (hbound : ∀ q ∈ Q, α - L ≤ (q : ℝ) ∧ (q : ℝ) ≤ α + L) :
    ∃ q₁ ∈ Q, ∃ q₂ ∈ Q, q₁ ≠ q₂ ∧
      |(q₁ : ℝ) - (q₂ : ℝ)| ≤ (2 * L) / ((Q.card - 1 : ℕ) : ℝ) := by
  set ν : ℕ := Q.card; set f : Fin ν ↪o ℚ := Q.orderEmbOfFin rfl
  have hν_pos : (0 : ℝ) < ((ν - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  by_contra! hall
  let g : ℕ → ℝ := fun i ↦ if h : i < ν then (f ⟨i, h⟩ : ℝ) else 0
  have hstep : ∀ i ∈ Finset.range (ν - 1),
      (2 * L) / ((ν - 1 : ℕ) : ℝ) < g (i + 1) - g i := by
    intro i hi
    have hi' : i < ν - 1 := Finset.mem_range.mp hi
    have h0 : i < ν := by omega
    have h1 : i + 1 < ν := by omega
    dsimp [g]; simp only [h0, h1, ↓reduceDIte]
    have hltQ : f ⟨i, h0⟩ < f ⟨i + 1, h1⟩ := f.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hgap := hall (f ⟨i, h0⟩) (Q.orderEmbOfFin_mem rfl ⟨i, h0⟩)
      (f ⟨i + 1, h1⟩) (Q.orderEmbOfFin_mem rfl ⟨i + 1, h1⟩) hltQ.ne
    rwa [abs_sub_comm, abs_of_pos (sub_pos.mpr (Rat.cast_lt.mpr hltQ))] at hgap
  have hsum_lt := Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega)) hstep
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hν_pos.ne',
    Finset.sum_range_sub g (ν - 1)] at hsum_lt
  have htop : g (ν - 1) = (f ⟨ν - 1, by omega⟩ : ℝ) := by
    dsimp [g]; simp only [show ν - 1 < ν by omega, ↓reduceDIte]
  have hbot : g 0 = (f ⟨0, by omega⟩ : ℝ) := by
    dsimp [g]; simp only [show 0 < ν by omega, ↓reduceDIte]
  rw [htop, hbot] at hsum_lt
  linarith [(hbound (f ⟨ν - 1, by omega⟩) (Q.orderEmbOfFin_mem rfl ⟨ν - 1, by omega⟩)).2,
    (hbound (f ⟨0, by omega⟩) (Q.orderEmbOfFin_mem rfl ⟨0, by omega⟩)).1]

private lemma card_image_rat_slice_le {P η α D R B A : ℝ} {w q : ℕ} {r_d : ℕ → ℕ} {b_d : ℕ → ℤ}
    (hP : 1 ≤ P) (hD : 1 ≤ D) (hR : 1 ≤ R) (hA : 1 ≤ A) (hB : B = 0 ∨ 1 ≤ B) :
    let S_A := (minorSliceSet P η w q r_d b_d α D R B).filter fun d ↦
      A ≤ (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) ∧
        (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) < 2 * A
    let φ : ℕ → ℚ := fun d ↦ (b_d d : ℚ) / ((r_d d : ℚ) * (d : ℚ) ^ 3)
    ((S_A.image φ).card : ℝ) ≤
      1 + 2 ^ 10 * (1 + B) * R ^ 2 * D ^ 6 * A ^ (-2 : ℝ) * P ^ (-(5 / 2 : ℝ)) := by
  intro S_A φ
  have hPp : 0 < P := zero_lt_one.trans_le hP; have hDp : 0 < D := zero_lt_one.trans_le hD
  have hRp : 0 < R := zero_lt_one.trans_le hR; have hAp : 0 < A := zero_lt_one.trans_le hA
  have hB_nn : 0 ≤ B := by rcases hB with rfl | h1 <;> linarith
  set Q : Finset ℚ := S_A.image φ; set ν : ℕ := Q.card
  rcases le_or_gt ν 1 with hν1 | hν2
  · have hνR : (ν : ℝ) ≤ 1 := by exact_mod_cast hν1
    have : 0 ≤ 2 ^ 10 * (1 + B) * R ^ 2 * D ^ 6 * A ^ (-2 : ℝ) * P ^ (-(5 / 2 : ℝ)) := by
      positivity
    linarith
  · set L : ℝ := if B = 0 then P ^ (-(5 / 2 : ℝ)) else 2 * B * P ^ (-(5 / 2 : ℝ))
    have h2L_le : 2 * L ≤ 4 * (1 + B) * P ^ (-(5 / 2 : ℝ)) := by
      dsimp [L]; rcases hB with rfl | hB1
      · simp only [↓reduceIte]; linarith [show 0 < P ^ (-(5 / 2 : ℝ)) by positivity]
      · simp only [show B ≠ 0 by linarith, ↓reduceIte]
        nlinarith [show 0 < P ^ (-(5 / 2 : ℝ)) by positivity]
    have hbound : ∀ rat ∈ Q, α - L ≤ (rat : ℝ) ∧ (rat : ℝ) ≤ α + L := by
      intro rat hrat
      rcases Finset.mem_image.mp hrat with ⟨d, hdA, rfl⟩
      have happrox := (mem_minorSliceSet_iff.mp (Finset.mem_filter.mp hdA).1).2.2.2.2.2
      rw [show ((φ d : ℚ) : ℝ) = (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3) by
        dsimp [φ]; push_cast; rfl]
      have habs : |(b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3) - α| ≤ L := by
        rw [abs_sub_comm]; dsimp [L]; split_ifs at happrox ⊢; exacts [happrox, happrox.2]
      exact ⟨by linarith [(abs_sub_le_iff.mp habs).2], by linarith [(abs_sub_le_iff.mp habs).1]⟩
    obtain ⟨q₁, hq₁, q₂, hq₂, hne, hgap⟩ := finset_rat_min_gap_le hν2 hbound
    rcases Finset.mem_image.mp hq₁ with ⟨d', hd'A, rfl⟩
    rcases Finset.mem_image.mp hq₂ with ⟨d'', hd''A, rfl⟩
    have hd'_mem := Finset.mem_filter.mp hd'A
    have hd''_mem := Finset.mem_filter.mp hd''A
    have hd'S := mem_minorSliceSet_iff.mp hd'_mem.1
    have hd''S := mem_minorSliceSet_iff.mp hd''_mem.1
    have hd'1 : 1 ≤ d' := (mem_minorDdoubleDaggerSet_iff.mp hd'S.1).2.1.2.1
    have hr'1 : 1 ≤ r_d d' := (mem_minorDdoubleDaggerSet_iff.mp hd'S.1).2.1.2.2.2.1
    have hd''1 : 1 ≤ d'' := (mem_minorDdoubleDaggerSet_iff.mp hd''S.1).2.1.2.1
    have hr''1 : 1 ≤ r_d d'' := (mem_minorDdoubleDaggerSet_iff.mp hd''S.1).2.1.2.2.2.1
    set r' : ℕ := r_d d'; set b' : ℤ := b_d d'
    set r'' : ℕ := r_d d''; set b'' : ℤ := b_d d''
    have hr'p : (0 : ℝ) < r' := Nat.cast_pos.mpr hr'1
    have hd'p : (0 : ℝ) < d' := Nat.cast_pos.mpr hd'1
    have hr''p : (0 : ℝ) < r'' := Nat.cast_pos.mpr hr''1
    have hd''p : (0 : ℝ) < d'' := Nat.cast_pos.mpr hd''1
    set Δ : ℤ := b'' * (r' : ℤ) * (d' : ℤ) ^ 3 - b' * (r'' : ℤ) * (d'' : ℤ) ^ 3
    have hΔ_ne : Δ ≠ 0 := by
      intro h0; apply hne; dsimp [φ]
      rw [div_eq_div_iff (by positivity) (by positivity)]
      exact_mod_cast (show b' * ((r'' : ℤ) * (d'' : ℤ) ^ 3) = b'' * ((r' : ℤ) * (d' : ℤ) ^ 3) by
        linarith [show Δ = b'' * (r' : ℤ) * (d' : ℤ) ^ 3 - b' * (r'' : ℤ) * (d'' : ℤ) ^ 3 from rfl])
    set g' : ℕ := Nat.gcd b'.natAbs (d' ^ 3); set g'' : ℕ := Nat.gcd b''.natAbs (d'' ^ 3)
    have hgg_dvd : (g' * g'' : ℤ) ∣ Δ := by
      obtain ⟨k₁, hk₁⟩ := mul_dvd_mul
        (by exact_mod_cast Nat.gcd_dvd_right b'.natAbs (d' ^ 3) : (g' : ℤ) ∣ (d' : ℤ) ^ 3)
        (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left b''.natAbs (d'' ^ 3)))
      obtain ⟨k₂, hk₂⟩ := mul_dvd_mul
        (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left b'.natAbs (d' ^ 3)))
        (by exact_mod_cast Nat.gcd_dvd_right b''.natAbs (d'' ^ 3) : (g'' : ℤ) ∣ (d'' : ℤ) ^ 3)
      refine dvd_sub ⟨k₁ * (r' : ℤ), ?_⟩ ⟨k₂ * (r'' : ℤ), ?_⟩
      · calc b'' * (r' : ℤ) * (d' : ℤ) ^ 3 = ((d' : ℤ) ^ 3 * b'') * (r' : ℤ) := by ring
          _ = (g' * g'' : ℤ) * (k₁ * (r' : ℤ)) := by rw [hk₁]; ring
      · calc b' * (r'' : ℤ) * (d'' : ℤ) ^ 3 = (b' * (d'' : ℤ) ^ 3) * (r'' : ℤ) := by ring
          _ = (g' * g'' : ℤ) * (k₂ * (r'' : ℤ)) := by rw [hk₂]; ring
    have hA2_le_Δ : A ^ 2 ≤ (|Δ| : ℝ) := by
      have hleR : (g' : ℝ) * (g'' : ℝ) ≤ (|Δ| : ℝ) := by
        exact_mod_cast Int.le_abs_of_dvd hΔ_ne (by simpa using hgg_dvd : ((g' * g'' : ℕ) : ℤ) ∣ Δ)
      nlinarith [hd'_mem.2.1, hd''_mem.2.1]
    have hΔ_eq : (|Δ| : ℝ) =
        ((r' : ℝ) * (d' : ℝ) ^ 3 * (r'' : ℝ) * (d'' : ℝ) ^ 3) *
          |((φ d' : ℚ) : ℝ) - ((φ d'' : ℚ) : ℝ)| := by
      rw [show ((φ d' : ℚ) : ℝ) = (b' : ℝ) / ((r' : ℝ) * (d' : ℝ) ^ 3) by
            dsimp [φ]; push_cast; rfl,
        show ((φ d'' : ℚ) : ℝ) = (b'' : ℝ) / ((r'' : ℝ) * (d'' : ℝ) ^ 3) by
          dsimp [φ]; push_cast; rfl]
      have hid : (|Δ| : ℝ) = |(b' : ℝ) * (r'' : ℝ) * (d'' : ℝ) ^ 3 -
          (b'' : ℝ) * (r' : ℝ) * (d' : ℝ) ^ 3| := by
        rw [abs_sub_comm]; dsimp [Δ]; push_cast; rfl
      have hden_pos : 0 < (r' : ℝ) * (d' : ℝ) ^ 3 * (r'' : ℝ) * (d'' : ℝ) ^ 3 := by positivity
      rw [hid, ← abs_of_pos hden_pos, ← abs_mul]
      congr 1; field_simp [hr'p.ne', hd'p.ne', hr''p.ne', hd''p.ne']
    have hprod_le : (r' : ℝ) * (d' : ℝ) ^ 3 * (r'' : ℝ) * (d'' : ℝ) ^ 3 ≤
        2 ^ 8 * R ^ 2 * D ^ 6 := by
      have hd'D : (d' : ℝ) ^ 3 ≤ (2 * D) ^ 3 := pow_le_pow_left₀ hd'p.le hd'S.2.2.1.le 3
      have hd''D : (d'' : ℝ) ^ 3 ≤ (2 * D) ^ 3 := pow_le_pow_left₀ hd''p.le hd''S.2.2.1.le 3
      exact (by gcongr; exacts [hd'S.2.2.2.2.1.le, hd''S.2.2.2.2.1.le] :
        (r' : ℝ) * (d' : ℝ) ^ 3 * (r'' : ℝ) * (d'' : ℝ) ^ 3 ≤
          (2 * R) * (2 * D) ^ 3 * (2 * R) * (2 * D) ^ 3).trans_eq (by ring)
    have hν1_pos : (0 : ℝ) < ((ν - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hA2_upper : ((ν - 1 : ℕ) : ℝ) * A ^ 2 ≤
        2 ^ 10 * (1 + B) * R ^ 2 * D ^ 6 * P ^ (-(5 / 2 : ℝ)) := by
      rw [mul_comm, ← le_div_iff₀ hν1_pos]
      calc A ^ 2 ≤ (|Δ| : ℝ) := hA2_le_Δ
        _ ≤ (2 ^ 8 * R ^ 2 * D ^ 6) * ((2 * L) / ((ν - 1 : ℕ) : ℝ)) := by
            rw [hΔ_eq]; exact mul_le_mul hprod_le hgap (abs_nonneg _) (by positivity)
        _ ≤ ((2 ^ 8 * R ^ 2 * D ^ 6) * (4 * (1 + B) * P ^ (-(5 / 2 : ℝ)))) /
              ((ν - 1 : ℕ) : ℝ) := by
            rw [← mul_div_assoc]
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h2L_le (by positivity))
              hν1_pos.le
        _ = (2 ^ 10 * (1 + B) * R ^ 2 * D ^ 6 * P ^ (-(5 / 2 : ℝ))) / ((ν - 1 : ℕ) : ℝ) := by ring
    have hA2_inv : A ^ 2 * A ^ (-2 : ℝ) = 1 := by
      rw [← Real.rpow_natCast A 2, ← Real.rpow_add hAp]; norm_num [Real.rpow_zero]
    have hν_sub : ((ν - 1 : ℕ) : ℝ) ≤
        2 ^ 10 * (1 + B) * R ^ 2 * D ^ 6 * A ^ (-2 : ℝ) * P ^ (-(5 / 2 : ℝ)) :=
      (by rw [mul_assoc, hA2_inv, mul_one] :
        ((ν - 1 : ℕ) : ℝ) = (((ν - 1 : ℕ) : ℝ) * A ^ 2) * A ^ (-2 : ℝ)).trans_le
        ((mul_le_mul_of_nonneg_right hA2_upper (by positivity)).trans_eq (by ring))
    have hcast_sub : ((ν - 1 : ℕ) : ℝ) = (ν : ℝ) - 1 := by
      exact_mod_cast Nat.cast_sub (by omega : 1 ≤ ν)
    linarith

private lemma card_fiber_rat_slice_le {P η α D R B A : ℝ} {w q : ℕ} {r_d : ℕ → ℕ} {b_d : ℕ → ℤ}
    (hP : 1 ≤ P) (hη : 0 < η) (hD : 1 ≤ D) (hR : 1 ≤ R) (hA : 1 ≤ A)
    {ε : ℝ} (hε : 0 < ε) (q_val : ℚ) :
    let S_A := (minorSliceSet P η w q r_d b_d α D R B).filter fun d ↦
      A ≤ (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) ∧
        (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) < 2 * A
    let φ : ℕ → ℚ := fun d ↦ (b_d d : ℚ) / ((r_d d : ℚ) * (d : ℚ) ^ 3)
    ((S_A.filter fun d ↦ φ d = q_val).card : ℝ) ≤
      32 * Nat.divisorRpowBoundConst (ε / 5) * (512 : ℝ) ^ (ε / 5) * A * P ^ (ε / 2) := by
  intro S_A φ
  have hPp : 0 < P := zero_lt_one.trans_le hP; have hDp : 0 < D := zero_lt_one.trans_le hD
  have hRp : 0 < R := zero_lt_one.trans_le hR; have hAp : 0 < A := zero_lt_one.trans_le hA
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (show 0 < ε / 5 by positivity)
  have h512_ge1 : (1 : ℝ) ≤ (512 : ℝ) ^ (ε / 5) := Real.one_le_rpow (by norm_num) (by positivity)
  have hP_ge1 : (1 : ℝ) ≤ P ^ (ε / 2) := Real.one_le_rpow hP (by positivity)
  have hdiv_ge1 : (1 : ℝ) ≤ Nat.divisorRpowBoundConst (ε / 5) := by
    simpa using Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (show 0 < ε / 5 by positivity) 1
  set F : Finset ℕ := S_A.filter fun d ↦ φ d = q_val
  rcases F.eq_empty_or_nonempty with hF_empty | ⟨d₀, hd₀F⟩
  · simp only [hF_empty, Finset.card_empty, Nat.cast_zero]; positivity
  · have hd₀A := (Finset.mem_filter.mp hd₀F).1
    have hd₀φ : φ d₀ = q_val := (Finset.mem_filter.mp hd₀F).2
    have hd₀_mem := Finset.mem_filter.mp hd₀A
    have hd₀S := mem_minorSliceSet_iff.mp hd₀_mem.1
    have hd₀1 : 1 ≤ d₀ := (mem_minorDdoubleDaggerSet_iff.mp hd₀S.1).2.1.2.1
    have hr₀1 : 1 ≤ r_d d₀ := (mem_minorDdoubleDaggerSet_iff.mp hd₀S.1).2.1.2.2.2.1
    set r₀ : ℕ := r_d d₀; set b₀ : ℤ := b_d d₀; set g₀ : ℕ := Nat.gcd b₀.natAbs (d₀ ^ 3)
    have hg₀_pos : 0 < g₀ := Nat.gcd_pos_of_pos_right _ (pow_pos hd₀1 3)
    have hg₀p : (0 : ℝ) < g₀ := Nat.cast_pos.mpr hg₀_pos
    by_cases hb₀ : b₀ = 0
    · have hg₀_eq : g₀ = d₀ ^ 3 := by dsimp [g₀]; rw [hb₀, Int.natAbs_zero, Nat.gcd_zero_left]
      have hD_le : D ≤ 2 * A := by
        have hd₀3 : D ^ 3 ≤ (d₀ : ℝ) ^ 3 := pow_le_pow_left₀ hDp.le hd₀S.2.1 3
        have hg₀_cast : (g₀ : ℝ) = (d₀ : ℝ) ^ 3 := by exact_mod_cast hg₀_eq
        have : D ≤ D ^ 2 := by nlinarith
        have : D ≤ D ^ 3 := by nlinarith
        linarith [hd₀_mem.2.2]
      have hsub : F ⊆ Finset.Icc 1 ⌊4 * A⌋₊ := fun d' hd'F ↦ by
        have hd'S := mem_minorSliceSet_iff.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd'F).1).1
        exact Finset.mem_Icc.mpr ⟨(mem_minorDdoubleDaggerSet_iff.mp hd'S.1).2.1.2.1,
          Nat.le_floor (by linarith [hd'S.2.2.1])⟩
      have hcard : (F.card : ℝ) ≤ 4 * A :=
        (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans
          (by simpa [Nat.card_Icc] using Nat.floor_le (by positivity : 0 ≤ 4 * A))
      exact hcard.trans ((by ring : 4 * A = 4 * 1 * 1 * A * 1).trans_le (by gcongr; norm_num))
    · set u₀ : ℕ := b₀.natAbs / g₀; set v₀ : ℕ := r₀ * (d₀ ^ 3 / g₀)
      have hu₀_pos : 0 < u₀ := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hb₀)
        (Nat.gcd_dvd_left _ _)) hg₀_pos
      have hv₀_pos : 0 < v₀ := Nat.mul_pos hr₀1 (Nat.div_pos (Nat.le_of_dvd (pow_pos hd₀1 3)
        (Nat.gcd_dvd_right _ _)) hg₀_pos)
      have hcop_u₀v₀ : Nat.Coprime u₀ v₀ :=
        ((mem_minorDdoubleDaggerSet_iff.mp hd₀S.1).2.1.2.2.2.2.1.coprime_dvd_left
          (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _))).mul_right
            (Nat.coprime_div_gcd_div_gcd hg₀_pos)
      have hv₀R : (v₀ : ℝ) = (r₀ : ℝ) * (d₀ : ℝ) ^ 3 / (g₀ : ℝ) := by
        dsimp [v₀]
        rw [Nat.cast_mul, Nat.cast_div (Nat.gcd_dvd_right b₀.natAbs (d₀ ^ 3)) hg₀p.ne',
          Nat.cast_pow]; ring
      have hrel : ∀ d' ∈ F, ∃ c ∈ Finset.Icc 1 ⌊32 * A⌋₊, r_d d' * d' ^ 3 = c * v₀ := by
        intro d' hd'F
        have hd'A := (Finset.mem_filter.mp hd'F).1
        have hd'φ : φ d' = q_val := (Finset.mem_filter.mp hd'F).2
        have hd'S := mem_minorSliceSet_iff.mp (Finset.mem_filter.mp hd'A).1
        have hd'1 : 1 ≤ d' := (mem_minorDdoubleDaggerSet_iff.mp hd'S.1).2.1.2.1
        have hr'1 : 1 ≤ r_d d' := (mem_minorDdoubleDaggerSet_iff.mp hd'S.1).2.1.2.2.2.1
        have hφ_eq : φ d' = φ d₀ := hd'φ.trans hd₀φ.symm
        dsimp [φ] at hφ_eq; rw [div_eq_div_iff (by positivity) (by positivity)] at hφ_eq
        have heqZ : b_d d' * ((r₀ : ℤ) * (d₀ : ℤ) ^ 3) =
            b₀ * ((r_d d' : ℤ) * (d' : ℤ) ^ 3) := by exact_mod_cast hφ_eq
        have heqN : (b_d d').natAbs * (r₀ * d₀ ^ 3) = b₀.natAbs * (r_d d' * d' ^ 3) := by
          simpa [Int.natAbs_mul] using congrArg Int.natAbs heqZ
        have hcancel : (b_d d').natAbs * v₀ = u₀ * (r_d d' * d' ^ 3) := by
          apply Nat.eq_of_mul_eq_mul_left hg₀_pos
          have hd₀3 := Nat.mul_div_cancel' (Nat.gcd_dvd_right b₀.natAbs (d₀ ^ 3))
          have hb₀_eq := Nat.mul_div_cancel' (Nat.gcd_dvd_left b₀.natAbs (d₀ ^ 3))
          calc g₀ * ((b_d d').natAbs * v₀)
              = (b_d d').natAbs * (r₀ * (g₀ * (d₀ ^ 3 / g₀))) := by dsimp [v₀]; ring
            _ = (g₀ * u₀) * (r_d d' * d' ^ 3) := by rw [hd₀3, heqN, ← hb₀_eq]
            _ = g₀ * (u₀ * (r_d d' * d' ^ 3)) := by ring
        set c : ℕ := (b_d d').natAbs / u₀
        have hc_eq : u₀ * c = (b_d d').natAbs :=
          Nat.mul_div_cancel' (hcop_u₀v₀.dvd_of_dvd_mul_right ⟨r_d d' * d' ^ 3, by linarith⟩)
        have h89 : r_d d' * d' ^ 3 = c * v₀ :=
          Nat.eq_of_mul_eq_mul_left hu₀_pos (by rw [← hcancel, ← hc_eq, mul_assoc])
        have hc1 : 1 ≤ c := by
          by_contra! hc0
          have : c = 0 := Nat.lt_one_iff.mp hc0
          rw [this, zero_mul] at h89; exact (mul_pos hr'1 (pow_pos hd'1 3)).ne' h89
        have hv₀_ge : R * D ^ 3 / (2 * A) ≤ (v₀ : ℝ) := by
          rw [hv₀R, div_le_div_iff₀ (by positivity) hg₀p]
          exact mul_le_mul (mul_le_mul hd₀S.2.2.2.1 (pow_le_pow_left₀ hDp.le hd₀S.2.1 3)
            (by positivity) (by positivity)) hd₀_mem.2.2.le (Nat.cast_nonneg _) (by positivity)
        have hlhs_le : ((r_d d' * d' ^ 3 : ℕ) : ℝ) ≤ 16 * R * D ^ 3 := by
          push_cast
          have : (d' : ℝ) ^ 3 ≤ (2 * D) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg d') hd'S.2.2.1.le 3
          exact (by gcongr; exact hd'S.2.2.2.2.1.le :
            (r_d d' : ℝ) * (d' : ℝ) ^ 3 ≤ (2 * R) * (2 * D) ^ 3).trans_eq (by ring)
        have hc_le : (c : ℝ) ≤ 32 * A := by
          have heqR : ((r_d d' * d' ^ 3 : ℕ) : ℝ) = (c : ℝ) * (v₀ : ℝ) := by exact_mod_cast h89
          have h1 : (c : ℝ) * (R * D ^ 3 / (2 * A)) ≤ 16 * R * D ^ 3 :=
            (mul_le_mul_of_nonneg_left hv₀_ge (Nat.cast_nonneg c)).trans
              (heqR.symm.trans_le hlhs_le)
          rw [mul_div_assoc', div_le_iff₀ (by positivity)] at h1
          exact le_of_mul_le_mul_right
            (by linarith : (c : ℝ) * (R * D ^ 3) ≤ (32 * A) * (R * D ^ 3))
            (by positivity : 0 < R * D ^ 3)
        exact ⟨c, Finset.mem_Icc.mpr ⟨hc1, Nat.le_floor hc_le⟩, h89⟩
      have hF_sub : F ⊆ (Finset.Icc 1 ⌊32 * A⌋₊).biUnion fun c ↦ (c * v₀).divisors :=
        fun d' hd'F ↦ by
        obtain ⟨c, hc, h89⟩ := hrel d' hd'F
        refine Finset.mem_biUnion.mpr ⟨c, hc, Nat.mem_divisors.mpr ⟨?_, ?_⟩⟩
        · have hd3 : d' ∣ r_d d' * d' ^ 3 := ⟨d' ^ 2 * r_d d', by ring⟩; rwa [h89] at hd3
        · have hc1 := (Finset.mem_Icc.mp hc).1; exact mul_ne_zero (by omega) hv₀_pos.ne'
      have hRD3_le : R * D ^ 3 ≤ P ^ (5 / 2 : ℝ) := by
        have hd₀_good := (mem_minorDdoubleDaggerSet_iff.mp hd₀S.1).2.1
        have hD3_le : D ^ 3 ≤ P ^ (3 / 2 : ℝ) :=
          ((pow_le_pow_left₀ hDp.le hd₀S.2.1 3).trans
            (pow_le_pow_left₀ (Nat.cast_nonneg d₀) hd₀_good.2.2.1 3)).trans_eq
            (by rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (P ^ (1 / 2 : ℝ)) 3,
              ← Real.rpow_mul hPp.le]; congr 1; norm_num)
        exact (mul_le_mul (hd₀S.2.2.2.1.trans (goodDivisor_r_le_P hP hη hd₀_good))
          hD3_le (by positivity) (by positivity)).trans_eq
          (by conv_lhs => arg 1; rw [← Real.rpow_one P]
              rw [← Real.rpow_add hPp]; congr 1; norm_num)
      have hcv₀_le :
          ∀ c ∈ Finset.Icc 1 ⌊32 * A⌋₊, ((c * v₀ : ℕ) : ℝ) ≤ 512 * P ^ (5 / 2 : ℝ) := by
        intro c hc
        have hcA : (c : ℝ) ≤ 32 * A :=
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hc).2).trans (Nat.floor_le (by positivity))
        have hnum : (r₀ : ℝ) * (d₀ : ℝ) ^ 3 ≤ 16 * R * D ^ 3 := by
          have : (d₀ : ℝ) ^ 3 ≤ (2 * D) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg d₀) hd₀S.2.2.1.le 3
          exact (by gcongr; exact hd₀S.2.2.2.2.1.le :
            (r₀ : ℝ) * (d₀ : ℝ) ^ 3 ≤ (2 * R) * (2 * D) ^ 3).trans_eq (by ring)
        have h1 : (c : ℝ) / (g₀ : ℝ) ≤ 32 := by rw [div_le_iff₀ hg₀p]; linarith [hd₀_mem.2.1]
        push_cast; rw [hv₀R]
        have hmul := mul_le_mul h1 hnum (by positivity) (by positivity)
        linarith [show (c : ℝ) * ((r₀ : ℝ) * (d₀ : ℝ) ^ 3 / (g₀ : ℝ)) =
          ((c : ℝ) / (g₀ : ℝ)) * ((r₀ : ℝ) * (d₀ : ℝ) ^ 3) by ring]
      calc (F.card : ℝ)
          ≤ ∑ c ∈ Finset.Icc 1 ⌊32 * A⌋₊, ((c * v₀).divisors.card : ℝ) :=
            (Nat.cast_le.mpr (Finset.card_le_card hF_sub)).trans
              (by exact_mod_cast Finset.card_biUnion_le)
        _ ≤ ∑ _c ∈ Finset.Icc 1 ⌊32 * A⌋₊,
              Nat.divisorRpowBoundConst (ε / 5) * (512 : ℝ) ^ (ε / 5) * P ^ (ε / 2) :=
            Finset.sum_le_sum fun c hc ↦ (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow
              (show 0 < ε / 5 by positivity) (c * v₀)).trans
              ((mul_le_mul_of_nonneg_left ((Real.rpow_le_rpow (Nat.cast_nonneg _)
                (hcv₀_le c hc) (show 0 ≤ ε / 5 by positivity)).trans_eq (by
                  rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hPp.le,
                    show (5 / 2 : ℝ) * (ε / 5) = ε / 2 by ring])) hdiv_pos.le).trans_eq (by ring))
        _ ≤ (32 * A) *
              (Nat.divisorRpowBoundConst (ε / 5) * (512 : ℝ) ^ (ε / 5) * P ^ (ε / 2)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by
              simpa [Nat.card_Icc] using Nat.floor_le (by positivity : 0 ≤ 32 * A)) (by positivity)
        _ = 32 * Nat.divisorRpowBoundConst (ε / 5) * (512 : ℝ) ^ (ε / 5) * A *
              P ^ (ε / 2) := by ring

private lemma card_dyadic_gcd_slice_le {P η α D R B A : ℝ} {w q : ℕ} {r_d : ℕ → ℕ} {b_d : ℕ → ℤ}
    (hP : 1 ≤ P) (hη : 0 < η) (hD : 1 ≤ D) (hR : 1 ≤ R) (hA : 1 ≤ A) (hB : B = 0 ∨ 1 ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    let S_A := (minorSliceSet P η w q r_d b_d α D R B).filter fun d ↦
      A ≤ (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) ∧
        (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) < 2 * A
    let C_fib := 32 * Nat.divisorRpowBoundConst (ε / 5) * (512 : ℝ) ^ (ε / 5)
    (S_A.card : ℝ) ≤
      C_fib * A * P ^ (ε / 2) +
        2 ^ 10 * C_fib * (1 + B) * R ^ 2 * D ^ 6 * A⁻¹ * P ^ (ε / 2 - 5 / 2 : ℝ) := by
  intro S_A C_fib
  have hPp : 0 < P := zero_lt_one.trans_le hP; have hAp : 0 < A := zero_lt_one.trans_le hA
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (show 0 < ε / 5 by positivity)
  have hC_pos : 0 < C_fib := by dsimp [C_fib]; positivity
  let φ : ℕ → ℚ := fun d ↦ (b_d d : ℚ) / ((r_d d : ℚ) * (d : ℚ) ^ 3)
  have hcard_eq : (S_A.card : ℝ) =
      ∑ q_val ∈ S_A.image φ, ((S_A.filter fun d ↦ φ d = q_val).card : ℝ) := by
    exact_mod_cast Finset.card_eq_sum_card_fiberwise (f := φ) (t := S_A.image φ)
      (fun d hd ↦ Finset.mem_image_of_mem φ hd)
  have hA_pow : A ^ (-2 : ℝ) * A = A⁻¹ := by
    conv_lhs => arg 2; rw [← Real.rpow_one A]
    rw [← Real.rpow_add hAp, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]
  have hP_pow : P ^ (-(5 / 2 : ℝ)) * P ^ (ε / 2) = P ^ (ε / 2 - 5 / 2 : ℝ) := by
    rw [← Real.rpow_add hPp]; congr 1; ring
  calc (S_A.card : ℝ)
      ≤ ((S_A.image φ).card : ℝ) * (C_fib * A * P ^ (ε / 2)) :=
        hcard_eq.le.trans ((Finset.sum_le_sum fun q_val _ ↦
          card_fiber_rat_slice_le hP hη hD hR hA hε q_val).trans_eq
            (by rw [Finset.sum_const, nsmul_eq_mul]))
    _ ≤ (1 + 2 ^ 10 * (1 + B) * R ^ 2 * D ^ 6 * A ^ (-2 : ℝ) * P ^ (-(5 / 2 : ℝ))) *
          (C_fib * A * P ^ (ε / 2)) :=
        mul_le_mul_of_nonneg_right (card_image_rat_slice_le hP hD hR hA hB) (by positivity)
    _ = C_fib * A * P ^ (ε / 2) +
          2 ^ 10 * C_fib * (1 + B) * R ^ 2 * D ^ 6 * (A ^ (-2 : ℝ) * A) *
            (P ^ (-(5 / 2 : ℝ)) * P ^ (ε / 2)) := by ring
    _ = C_fib * A * P ^ (ε / 2) +
          2 ^ 10 * C_fib * (1 + B) * R ^ 2 * D ^ 6 * A⁻¹ * P ^ (ε / 2 - 5 / 2 : ℝ) := by
        rw [hA_pow, hP_pow]

private lemma sum_Icc_two_pow_le (K : ℕ) :
    ∑ k ∈ Finset.Icc 0 K, (2 : ℝ) ^ k ≤ 2 * (2 : ℝ) ^ K := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_Icc_succ_top (Nat.zero_le (K + 1))]
    linarith [show (2 : ℝ) ^ (K + 1) = 2 * (2 : ℝ) ^ K by ring]

private lemma sum_Icc_two_pow_inv_le (K : ℕ) : ∑ k ∈ Finset.Icc 0 K, ((2 : ℝ) ^ k)⁻¹ ≤ 2 := by
  have hexact : ∀ n : ℕ, ∑ k ∈ Finset.Icc 0 n, ((2 : ℝ) ^ k)⁻¹ = 2 - ((2 : ℝ) ^ n)⁻¹ := by
    intro n; induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (Nat.zero_le (n + 1)), ih, pow_succ', mul_inv]; ring
  rw [hexact K]; linarith [show (0 : ℝ) ≤ ((2 : ℝ) ^ K)⁻¹ by positivity]

/-- Cardinality bound on a dyadic slice $\mathscr{D}^\ddagger(D, R, B)$: for $\varepsilon > 0$
and $\eta > 0$, there exists $C > 0$ such that for all $P, D, R \ge 1$, $w, q \in \mathbb{N}$,
approximation maps $r_d, b_d$, $\alpha \in \mathbb{R}$, and $B = 0$ or $B \ge 1$,
$\# \mathscr{D}^\ddagger(D, R, B) \le C ((1 + B) R^2 D^6 P^{\varepsilon - 5/2}
+ D P^{\varepsilon - 1/4})$. -/
theorem card_minorSliceSet_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ (P : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α D R B : ℝ),
      1 ≤ P → 1 ≤ D → 1 ≤ R → (B = 0 ∨ 1 ≤ B) →
        ((minorSliceSet P η w q r_d b_d α D R B).card : ℝ) ≤
          C * ((1 + B) * R ^ 2 * D ^ 6 * P ^ (ε - 5 / 2 : ℝ) + D * P ^ (ε - 1 / 4 : ℝ)) := by
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (show 0 < ε / 5 by positivity)
  set C_fib : ℝ := 32 * Nat.divisorRpowBoundConst (ε / 5) * (512 : ℝ) ^ (ε / 5)
  refine ⟨2 ^ 11 * C_fib, by positivity, fun P w q r_d b_d α D R B hP hD hR hB ↦ ?_⟩
  have hPp : 0 < P := zero_lt_one.trans_le hP
  have hDp : 0 < D := zero_lt_one.trans_le hD; have hRp : 0 < R := zero_lt_one.trans_le hR
  have hB_nn : 0 ≤ B := by rcases hB with rfl | h1 <;> linarith
  set S := minorSliceSet P η w q r_d b_d α D R B
  rcases S.eq_empty_or_nonempty with hS_empty | ⟨d₀, hd₀S⟩
  · simp only [hS_empty, Finset.card_empty, Nat.cast_zero]; positivity
  · have hg_lt_bound : ∀ d ∈ S,
        1 ≤ Nat.gcd (b_d d).natAbs (d ^ 3) ∧
          (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) < 2 * D * P ^ (-(1 / 4 : ℝ)) := by
      intro d hd
      rcases mem_minorSliceSet_iff.mp hd with ⟨hd_dd, _, hd_lt, _, _, _⟩
      rcases mem_minorDdoubleDaggerSet_iff.mp hd_dd with ⟨_, ⟨_, hd1, _, _, _, _, _⟩, hdd_ineq⟩
      refine ⟨Nat.gcd_pos_of_pos_right _ (pow_pos hd1 3), ?_⟩
      have h1 := hdd_ineq.trans (coprimePart_sq_div_lt_two_D q hd1 hd_lt)
      rw [Real.rpow_neg hPp.le, ← div_eq_mul_inv, lt_div_iff₀ (by positivity)]; exact h1
    have hM_ge1 : 1 ≤ 2 * D * P ^ (-(1 / 4 : ℝ)) := by
      obtain ⟨hg1, hg_lt⟩ := hg_lt_bound d₀ hd₀S
      have : (1 : ℝ) ≤ Nat.gcd (b_d d₀).natAbs (d₀ ^ 3) := Nat.one_le_cast.mpr hg1
      linarith
    set K : ℕ := Nat.log 2 ⌊2 * D * P ^ (-(1 / 4 : ℝ))⌋₊
    have hK_pow_le : (2 : ℝ) ^ K ≤ 2 * D * P ^ (-(1 / 4 : ℝ)) := by
      have h1 : ((2 ^ K : ℕ) : ℝ) ≤ (⌊2 * D * P ^ (-(1 / 4 : ℝ))⌋₊ : ℝ) :=
        Nat.cast_le.mpr (Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hM_ge1).ne')
      push_cast at h1; exact h1.trans (Nat.floor_le (by positivity))
    have hS_sub : S ⊆ (Finset.Icc 0 K).biUnion fun k ↦
        S.filter fun d ↦
          (2 : ℝ) ^ k ≤ (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) ∧
            (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) < 2 * (2 : ℝ) ^ k := by
      intro d hd
      obtain ⟨hg1, hg_lt⟩ := hg_lt_bound d hd
      set g := Nat.gcd (b_d d).natAbs (d ^ 3); set k := Nat.log 2 g
      refine Finset.mem_biUnion.mpr
        ⟨k, Finset.mem_Icc.mpr ⟨Nat.zero_le k, Nat.log_mono_right (Nat.le_floor hg_lt.le)⟩,
          Finset.mem_filter.mpr ⟨hd, ?_, ?_⟩⟩
      · exact_mod_cast Nat.pow_log_le_self 2 (by omega : g ≠ 0)
      · have hltR : (g : ℝ) < ((2 ^ (k + 1) : ℕ) : ℝ) :=
          Nat.cast_lt.mpr (Nat.lt_pow_succ_log_self (by decide) g)
        push_cast at hltR; linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring]
    have hbi_le : (S.card : ℝ) ≤ ∑ k ∈ Finset.Icc 0 K,
        ((S.filter fun d ↦
          (2 : ℝ) ^ k ≤ (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) ∧
            (Nat.gcd (b_d d).natAbs (d ^ 3) : ℝ) < 2 * (2 : ℝ) ^ k).card : ℝ) :=
      (Nat.cast_le.mpr (Finset.card_le_card hS_sub)).trans
        (by exact_mod_cast Finset.card_biUnion_le)
    calc (S.card : ℝ)
        ≤ ∑ k ∈ Finset.Icc 0 K,
            (C_fib * (2 : ℝ) ^ k * P ^ (ε / 2) +
              2 ^ 10 * C_fib * (1 + B) * R ^ 2 * D ^ 6 * ((2 : ℝ) ^ k)⁻¹ *
                P ^ (ε / 2 - 5 / 2 : ℝ)) :=
          hbi_le.trans (Finset.sum_le_sum fun k _ ↦
            card_dyadic_gcd_slice_le hP hη hD hR (one_le_pow₀ one_le_two) hB hε)
      _ = C_fib * P ^ (ε / 2) * (∑ k ∈ Finset.Icc 0 K, (2 : ℝ) ^ k) +
            2 ^ 10 * C_fib * (1 + B) * R ^ 2 * D ^ 6 * P ^ (ε / 2 - 5 / 2 : ℝ) *
              (∑ k ∈ Finset.Icc 0 K, ((2 : ℝ) ^ k)⁻¹) := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]; congr 1 <;>
            refine Finset.sum_congr rfl fun k _ ↦ by ring
      _ ≤ C_fib * P ^ (ε / 2) * (4 * D * P ^ (-(1 / 4 : ℝ))) +
            2 ^ 10 * C_fib * (1 + B) * R ^ 2 * D ^ 6 * P ^ (ε / 2 - 5 / 2 : ℝ) * 2 :=
          add_le_add (mul_le_mul_of_nonneg_left
              (by linarith [sum_Icc_two_pow_le K]) (by positivity))
            (mul_le_mul_of_nonneg_left (sum_Icc_two_pow_inv_le K) (by positivity))
      _ = 4 * C_fib * (D * P ^ (ε / 2 - 1 / 4 : ℝ)) +
            2 ^ 11 * C_fib * ((1 + B) * R ^ 2 * D ^ 6 * P ^ (ε / 2 - 5 / 2 : ℝ)) := by
          have hP_split : P ^ (-(1 / 4 : ℝ)) * P ^ (ε / 2) = P ^ (ε / 2 - 1 / 4 : ℝ) := by
            rw [← Real.rpow_add hPp]; congr 1; ring
          rw [← hP_split]; ring
      _ ≤ (2 ^ 11 * C_fib) *
            ((1 + B) * R ^ 2 * D ^ 6 * P ^ (ε - 5 / 2 : ℝ) + D * P ^ (ε - 1 / 4 : ℝ)) := by
          have h1 : P ^ (ε / 2 - 1 / 4 : ℝ) ≤ P ^ (ε - 1 / 4 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hP (by linarith)
          have h2 : P ^ (ε / 2 - 5 / 2 : ℝ) ≤ P ^ (ε - 5 / 2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hP (by linarith)
          have hstep : 4 * C_fib * (D * P ^ (ε / 2 - 1 / 4 : ℝ)) +
              2 ^ 11 * C_fib * ((1 + B) * R ^ 2 * D ^ 6 * P ^ (ε / 2 - 5 / 2 : ℝ)) ≤
              (2 ^ 11 * C_fib) * (D * P ^ (ε - 1 / 4 : ℝ)) +
                (2 ^ 11 * C_fib) * ((1 + B) * R ^ 2 * D ^ 6 * P ^ (ε - 5 / 2 : ℝ)) := by
            gcongr; norm_num
          linarith

private lemma minorSumDdoubleDagger_le_sum_slices {P η : ℝ} (hP : 1 ≤ P) (hη : 0 < η)
    (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ) :
    let L : ℕ := Nat.log 2 ⌊P⌋₊
    let B_of : ℕ → ℝ := fun opt_k ↦ if opt_k = 0 then 0 else (2 : ℝ) ^ (opt_k - 1)
    minorSumDdoubleDagger P η w q r_d b_d α ≤
      ∑ idx ∈ Finset.Icc 0 L ×ˢ (Finset.Icc 0 L ×ˢ Finset.Icc 0 (L + 1)),
        minorSumDdoubleDaggerSlice P η w q r_d b_d α
          ((2 : ℝ) ^ idx.1) ((2 : ℝ) ^ idx.2.1) (B_of idx.2.2) := by
  intro L B_of
  have hPp : 0 < P := zero_lt_one.trans_le hP
  set Idx := Finset.Icc 0 L ×ˢ (Finset.Icc 0 L ×ˢ Finset.Icc 0 (L + 1))
  have hpow_succ_lt : ∀ n : ℕ, (n : ℝ) < 2 * (2 : ℝ) ^ Nat.log 2 n := fun n ↦ by
    have hltR : (n : ℝ) < ((2 ^ (Nat.log 2 n + 1) : ℕ) : ℝ) :=
      Nat.cast_lt.mpr (Nat.lt_pow_succ_log_self (by decide) n)
    push_cast at hltR
    linarith [show (2 : ℝ) ^ (Nat.log 2 n + 1) = 2 * (2 : ℝ) ^ Nat.log 2 n by ring]
  have hcover : minorDdoubleDaggerSet P η w q r_d b_d α ⊆
      Idx.biUnion fun idx ↦
        minorSliceSet P η w q r_d b_d α ((2 : ℝ) ^ idx.1) ((2 : ℝ) ^ idx.2.1) (B_of idx.2.2) := by
    intro d hd
    obtain ⟨_, hgood, _⟩ := mem_minorDdoubleDaggerSet_iff.mp hd
    have hd1 := hgood.2.1; have hd_sqrt := hgood.2.2.1
    have hr1 := hgood.2.2.2.1; have hα_le := hgood.2.2.2.2.2.2
    have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
    have hd_le_P : (d : ℝ) ≤ P := hd_sqrt.trans (Real.sqrt_le_iff.mpr ⟨hPp.le, by nlinarith⟩)
    set i : ℕ := Nat.log 2 d; set j : ℕ := Nat.log 2 (r_d d)
    have hiL : i ≤ L := Nat.log_mono_right (Nat.le_floor hd_le_P)
    have hjL : j ≤ L := Nat.log_mono_right (Nat.le_floor (goodDivisor_r_le_P hP hη hgood))
    have hDi_le : (2 : ℝ) ^ i ≤ (d : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : d ≠ 0)
    have hRj_le : (2 : ℝ) ^ j ≤ (r_d d : ℝ) := by
      exact_mod_cast Nat.pow_log_le_self 2 (by omega : r_d d ≠ 0)
    have hmem_idx : ∀ m ≤ L + 1, (i, j, m) ∈ Idx := fun m hm ↦
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le i, hiL⟩,
        Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.zero_le j, hjL⟩,
          Finset.mem_Icc.mpr ⟨Nat.zero_le m, hm⟩⟩⟩
    set diff : ℝ := |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|
    rw [Finset.mem_biUnion]
    rcases le_or_gt diff (P ^ (-(5 / 2 : ℝ))) with hdiff0 | hdiff1
    · refine ⟨(i, j, 0), hmem_idx 0 (Nat.zero_le _), ?_⟩
      rw [mem_minorSliceSet_iff]
      refine ⟨hd, hDi_le, hpow_succ_lt d, hRj_le, hpow_succ_lt (r_d d), ?_⟩
      simp [B_of, diff, hdiff0]
    · set x : ℝ := diff * P ^ (5 / 2 : ℝ)
      have hx_gt1 : 1 < x := by
        have hP_cancel : P ^ (-(5 / 2 : ℝ)) * P ^ (5 / 2 : ℝ) = 1 := by
          rw [← Real.rpow_add hPp]; norm_num [Real.rpow_zero]
        dsimp [x]; nlinarith [mul_lt_mul_of_pos_right hdiff1 (by positivity : 0 < P ^ (5 / 2 : ℝ))]
      have hx_le_P : x ≤ P := by
        have hdiff_upper : diff ≤
            (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 - η) *
              (coprimePart d q : ℝ) / (d : ℝ) ^ 2 := by
          rw [show diff = |(d : ℝ) ^ 3 * α - (b_d d : ℝ) / (r_d d : ℝ)| / (d : ℝ) ^ 3 from
            abs_sub_div_cube_eq hdp, div_le_div_iff₀ (by positivity) (by positivity)]
          exact (mul_le_mul_of_nonneg_right hα_le (by positivity)).trans_eq (by ring)
        have hdq_le : (coprimePart d q : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr (Nat.div_le_self d _)
        have hr_le1 : (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hr1) (by norm_num)
        have hP_exp : P ^ (-2 - η) * P ^ (5 / 2 : ℝ) ≤ P :=
          (by rw [← Real.rpow_add hPp]; exact Real.rpow_le_rpow_of_exponent_le hP (by linarith) :
            P ^ (-2 - η) * P ^ (5 / 2 : ℝ) ≤ P ^ (1 : ℝ)).trans_eq (Real.rpow_one P)
        have hstep : ((r_d d : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 - η) * (coprimePart d q : ℝ) /
            (d : ℝ) ^ 2) * P ^ (5 / 2 : ℝ) ≤ (d : ℝ)⁻¹ * (P ^ (-2 - η) * P ^ (5 / 2 : ℝ)) := by
          calc ((r_d d : ℝ) ^ (-(1 / 2 : ℝ)) * P ^ (-2 - η) * (coprimePart d q : ℝ) /
                  (d : ℝ) ^ 2) * P ^ (5 / 2 : ℝ)
              ≤ (1 * P ^ (-2 - η) * (d : ℝ) / (d : ℝ) ^ 2) * P ^ (5 / 2 : ℝ) := by gcongr
            _ = (d : ℝ)⁻¹ * (P ^ (-2 - η) * P ^ (5 / 2 : ℝ)) := by field_simp [hdp.ne']
        exact (mul_le_mul_of_nonneg_right hdiff_upper (by positivity)).trans
          (hstep.trans ((mul_le_mul (inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr hd1))
            hP_exp (by positivity) zero_le_one).trans_eq (one_mul P)))
      set k : ℕ := Nat.log 2 ⌊x⌋₊
      have hkL : k ≤ L := Nat.log_mono_right (Nat.floor_mono hx_le_P)
      have h2k_le : (2 : ℝ) ^ k ≤ x :=
        (by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hx_gt1.le).ne' :
          (2 : ℝ) ^ k ≤ (⌊x⌋₊ : ℝ)).trans (Nat.floor_le (by positivity))
      have hx_lt_2k1 : x < 2 * (2 : ℝ) ^ k :=
        (Nat.lt_floor_add_one x).trans_le (by
          have h3 : (⌊x⌋₊ : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by
            exact_mod_cast Nat.lt_pow_succ_log_self (by decide) ⌊x⌋₊
          linarith [show (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k by ring])
      have hP_neg_pos : 0 < P ^ (-(5 / 2 : ℝ)) := by positivity
      have hdiff_eq : diff = x * P ^ (-(5 / 2 : ℝ)) := by
        dsimp [x]; rw [mul_assoc, ← Real.rpow_add hPp]; norm_num [Real.rpow_zero]
      dsimp [diff] at hdiff_eq
      set k' : ℕ := if (2 : ℝ) ^ k = x then k else k + 1
      have hk'_bounds : 1 ≤ k' ∧ k' ≤ L + 1 ∧
          (2 : ℝ) ^ (k' - 1) < x ∧ x ≤ 2 * (2 : ℝ) ^ (k' - 1) := by
        dsimp [k']; split_ifs with h2k_eq
        · have hk1 : 1 ≤ k := by
            by_contra! hk0; have : k = 0 := by omega
            rw [this, pow_zero] at h2k_eq; linarith
          have h2B : 2 * (2 : ℝ) ^ (k - 1) = (2 : ℝ) ^ k := by
            conv_rhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          refine ⟨hk1, by omega, ?_, by rw [← h2k_eq, h2B]⟩
          rw [← h2k_eq]; linarith [show (0 : ℝ) < (2 : ℝ) ^ (k - 1) by positivity]
        · rw [Nat.add_sub_cancel]
          exact ⟨by omega, by omega, lt_of_le_of_ne h2k_le h2k_eq, hx_lt_2k1.le⟩
      refine ⟨(i, j, k'), hmem_idx k' hk'_bounds.2.1, ?_⟩
      rw [mem_minorSliceSet_iff]
      refine ⟨hd, hDi_le, hpow_succ_lt d, hRj_le, hpow_succ_lt (r_d d), ?_⟩
      have hk'0 : k' ≠ 0 := by omega
      have hB_pos : 0 < B_of k' := by simp only [B_of, hk'0, ↓reduceIte]; positivity
      split_ifs with h0
      · exact absurd h0 hB_pos.ne'
      · simp only [B_of, hk'0, ↓reduceIte]
        rw [hdiff_eq]
        exact ⟨mul_lt_mul_of_pos_right hk'_bounds.2.2.1 hP_neg_pos,
          mul_le_mul_of_nonneg_right hk'_bounds.2.2.2 hP_neg_pos.le⟩
  let term : ℕ → ℝ := fun d ↦
    (r_d d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ 2 *
      (1 + Real.sqrt P * P ^ 2 * |α - (b_d d : ℝ) / ((r_d d : ℝ) * (d : ℝ) ^ 3)|)⁻¹
  let slice : ℕ × ℕ × ℕ → Finset ℕ := fun idx ↦
    minorSliceSet P η w q r_d b_d α ((2 : ℝ) ^ idx.1) ((2 : ℝ) ^ idx.2.1) (B_of idx.2.2)
  have hbiUnion_le :
      ∑ d ∈ Idx.biUnion slice, term d ≤ ∑ idx ∈ Idx, ∑ d ∈ slice idx, term d := by
    calc ∑ d ∈ Idx.biUnion slice, term d
        ≤ ∑ d ∈ Idx.biUnion slice, ∑ idx ∈ Idx, if d ∈ slice idx then term d else 0 :=
          Finset.sum_le_sum fun d hd ↦ by
            rcases Finset.mem_biUnion.mp hd with ⟨idx₀, hidx₀, hd₀⟩
            simpa [hd₀] using Finset.single_le_sum
              (f := fun idx ↦ if d ∈ slice idx then term d else 0)
              (fun idx _ ↦ by split_ifs <;> positivity) hidx₀
      _ = ∑ idx ∈ Idx, ∑ d ∈ slice idx, term d := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun idx hidx ↦ ?_
          rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
          ext d; simp only [Finset.mem_filter, Finset.mem_biUnion]
          exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨idx, hidx, h⟩, h⟩⟩
  rw [minorSumDdoubleDagger_def]
  exact ((Finset.sum_le_sum_of_subset_of_nonneg hcover fun _ _ _ ↦ by positivity).trans
    hbiUnion_le).trans_eq (Finset.sum_congr rfl fun idx _ ↦ minorSumDdoubleDaggerSlice_def ..)

/-- Global bound on $\mathfrak{f}_w^\ddagger$: for $\varepsilon > 0$ and $\eta > 0$, there exists
$C > 0$ such that for all $P \ge 1$, $w, q \in \mathbb{N}$, approximation maps $r_d, b_d$, and
$\alpha \in \mathbb{R}$, $\mathfrak{f}_w^\ddagger \le C P^{\varepsilon - 1/2}$. -/
theorem minorSumDdoubleDagger_le {ε η : ℝ} (hε : 0 < ε) (hη : 0 < η) :
    ∃ C > (0 : ℝ), ∀ (P : ℝ) (w q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ) (α : ℝ),
      1 ≤ P → minorSumDdoubleDagger P η w q r_d b_d α ≤ C * P ^ (ε - 1 / 2 : ℝ) := by
  obtain ⟨C₁, hC₁, hcard_slice⟩ := card_minorSliceSet_le (half_pos hε) hη
  set C_log : ℝ := (1 / Real.log 2 * (6 / ε) + 2) ^ 3
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC_log_pos : 0 < C_log := by dsimp [C_log]; positivity
  refine ⟨3 * C₁ * C_log, by positivity, fun P w q r_d b_d α hP ↦ ?_⟩
  have hPp : 0 < P := zero_lt_one.trans_le hP
  set L : ℕ := Nat.log 2 ⌊P⌋₊
  let B_of : ℕ → ℝ := fun opt_k ↦ if opt_k = 0 then 0 else (2 : ℝ) ^ (opt_k - 1)
  set Idx := Finset.Icc 0 L ×ˢ (Finset.Icc 0 L ×ˢ Finset.Icc 0 (L + 1))
  have hslice_bound : ∀ idx ∈ Idx,
      minorSumDdoubleDaggerSlice P η w q r_d b_d α
        ((2 : ℝ) ^ idx.1) ((2 : ℝ) ^ idx.2.1) (B_of idx.2.2) ≤
        3 * C₁ * P ^ (ε / 2 - 1 / 2 : ℝ) := by
    intro idx _
    set D : ℝ := (2 : ℝ) ^ idx.1; set R : ℝ := (2 : ℝ) ^ idx.2.1; set B : ℝ := B_of idx.2.2
    have hD : 1 ≤ D := one_le_pow₀ one_le_two; have hR : 1 ≤ R := one_le_pow₀ one_le_two
    have hDp : 0 < D := zero_lt_one.trans_le hD; have hRp : 0 < R := zero_lt_one.trans_le hR
    have hB01 : B = 0 ∨ 1 ≤ B := by
      dsimp [B, B_of]; split_ifs with h0; exacts [Or.inl rfl, Or.inr (one_le_pow₀ one_le_two)]
    set S := minorSliceSet P η w q r_d b_d α D R B
    rcases S.eq_empty_or_nonempty with hS_empty | ⟨d₀, hd₀S⟩
    · rw [minorSumDdoubleDaggerSlice_def]; change ∑ d ∈ S, _ ≤ _
      rw [hS_empty, Finset.sum_empty]; positivity
    · obtain ⟨hd₀_dd, hd₀D, hd₀_lt, hr₀R, _, _⟩ := mem_minorSliceSet_iff.mp hd₀S
      obtain ⟨_, ⟨_, hd₀1, hd₀_sqrt, _, _, hr₀_le, _⟩, hdd_ineq⟩ :=
        mem_minorDdoubleDaggerSet_iff.mp hd₀_dd
      have hd₀p : (0 : ℝ) < d₀ := Nat.cast_pos.mpr hd₀1
      have hdq_le : (coprimePart d₀ q : ℝ) ≤ (d₀ : ℝ) := Nat.cast_le.mpr (Nat.div_le_self d₀ _)
      have hD_ge_P4 : (1 / 2 : ℝ) * P ^ (1 / 4 : ℝ) ≤ D := by
        have hg1 : (1 : ℝ) ≤ Nat.gcd (b_d d₀).natAbs (d₀ ^ 3) :=
          Nat.one_le_cast.mpr (Nat.gcd_pos_of_pos_right _ (pow_pos hd₀1 3))
        have h1 := (mul_le_mul_of_nonneg_right hg1 (by positivity : 0 ≤ P ^ (1 / 4 : ℝ))).trans_lt
          (hdd_ineq.trans (coprimePart_sq_div_lt_two_D q hd₀1 hd₀_lt))
        linarith
      have hRD2_le : R * D ^ 2 ≤ P ^ (1 - 2 * η) := by
        have hd_pow : (d₀ : ℝ) ^ (-4 : ℝ) * (d₀ : ℝ) ^ 2 = (d₀ : ℝ) ^ (-2 : ℝ) := by
          rw [← Real.rpow_natCast (d₀ : ℝ) 2, ← Real.rpow_add hd₀p]; norm_num
        have hd_inv2 : (d₀ : ℝ) ^ (-2 : ℝ) * (d₀ : ℝ) ^ 2 = 1 := by
          rw [← Real.rpow_natCast (d₀ : ℝ) 2, ← Real.rpow_add hd₀p]; norm_num [Real.rpow_zero]
        have hstep1 : R * D ^ 2 ≤ (P ^ (1 - 2 * η) * (d₀ : ℝ) ^ (-4 : ℝ) * (d₀ : ℝ) ^ 2) *
            (d₀ : ℝ) ^ 2 := by
          calc R * D ^ 2
              ≤ (P ^ (1 - 2 * η) * (d₀ : ℝ) ^ (-4 : ℝ) * (coprimePart d₀ q : ℝ) ^ 2) *
                  (d₀ : ℝ) ^ 2 :=
                mul_le_mul (hr₀R.trans hr₀_le) (pow_le_pow_left₀ hDp.le hd₀D 2)
                  (by positivity) (by positivity)
            _ ≤ (P ^ (1 - 2 * η) * (d₀ : ℝ) ^ (-4 : ℝ) * (d₀ : ℝ) ^ 2) * (d₀ : ℝ) ^ 2 := by
                gcongr
        exact hstep1.trans_eq (by
          calc (P ^ (1 - 2 * η) * (d₀ : ℝ) ^ (-4 : ℝ) * (d₀ : ℝ) ^ 2) * (d₀ : ℝ) ^ 2
              = P ^ (1 - 2 * η) *
                  (((d₀ : ℝ) ^ (-4 : ℝ) * (d₀ : ℝ) ^ 2) * (d₀ : ℝ) ^ 2) := by ring
            _ = P ^ (1 - 2 * η) := by rw [hd_pow, hd_inv2, mul_one])
      have hB_nn : 0 ≤ B := by rcases hB01 with hB0 | h1 <;> linarith
      have h1B_pos : 0 < 1 + B := by linarith
      have h1B_inv_le1 : (1 + B)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have hR_inv_le1 : R ^ (-(1 / 2 : ℝ)) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hR (by norm_num)
      have hD_inv_le : D⁻¹ ≤ 2 * P ^ (-(1 / 4 : ℝ)) :=
        (inv_anti₀ (by positivity) hD_ge_P4).trans_eq (by rw [Real.rpow_neg hPp.le]; field_simp)
      have hR32_D4 : R ^ (3 / 2 : ℝ) * D ^ 4 ≤ P ^ 2 := by
        have hD_le_P12 : D ≤ P ^ (1 / 2 : ℝ) :=
          hd₀D.trans (hd₀_sqrt.trans_eq (Real.sqrt_eq_rpow P))
        have hRD2_32 : (R * D ^ 2) ^ (3 / 2 : ℝ) ≤ P ^ (3 / 2 - 3 * η) :=
          (Real.rpow_le_rpow (by positivity) hRD2_le (by positivity)).trans_eq
            (by rw [← Real.rpow_mul hPp.le]; congr 1; ring)
        have hRD2_expand : (R * D ^ 2) ^ (3 / 2 : ℝ) = R ^ (3 / 2 : ℝ) * D ^ 3 := by
          rw [Real.mul_rpow hRp.le (by positivity), ← Real.rpow_natCast D 2,
            ← Real.rpow_mul hDp.le, show (2 : ℕ) * (3 / 2 : ℝ) = (3 : ℕ) by norm_num,
            Real.rpow_natCast]
        have hprod1 : R ^ (3 / 2 : ℝ) * D ^ 4 ≤ P ^ (3 / 2 - 3 * η) * P ^ (1 / 2 : ℝ) := by
          rw [show R ^ (3 / 2 : ℝ) * D ^ 4 = (R * D ^ 2) ^ (3 / 2 : ℝ) * D by
            rw [hRD2_expand]; ring]
          exact mul_le_mul hRD2_32 hD_le_P12 hDp.le (by positivity)
        refine hprod1.trans ?_
        rw [← Real.rpow_add hPp, ← Real.rpow_natCast P 2]
        exact Real.rpow_le_rpow_of_exponent_le hP (by linarith)
      have hterm1 : R ^ (3 / 2 : ℝ) * D ^ 4 * P ^ (ε / 2 - 5 / 2 : ℝ) ≤ P ^ (ε / 2 - 1 / 2 : ℝ) :=
        (mul_le_mul_of_nonneg_right hR32_D4 (by positivity)).trans_eq
          (by rw [← Real.rpow_natCast P 2, ← Real.rpow_add hPp]; congr 1; ring)
      have hterm2 :
          R ^ (-(1 / 2 : ℝ)) * D⁻¹ * (1 + B)⁻¹ * P ^ (ε / 2 - 1 / 4 : ℝ) ≤
            2 * P ^ (ε / 2 - 1 / 2 : ℝ) :=
        (mul_le_mul_of_nonneg_right (by gcongr :
            R ^ (-(1 / 2 : ℝ)) * D⁻¹ * (1 + B)⁻¹ ≤ 1 * (2 * P ^ (-(1 / 4 : ℝ))) * 1)
          (by positivity)).trans_eq
          (by rw [one_mul, mul_one, mul_assoc, ← Real.rpow_add hPp]; congr 2; ring)
      have hR_split : R ^ (-(1 / 2 : ℝ)) * R ^ 2 = R ^ (3 / 2 : ℝ) := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_add hRp]; congr 1; norm_num
      have h1B : (1 + B)⁻¹ * (1 + B) = 1 := inv_mul_cancel₀ h1B_pos.ne'
      have hD1 : D⁻¹ = D / D ^ 2 := by field_simp [hDp.ne']
      have hD4 : D ^ 4 = D ^ 6 / D ^ 2 := by field_simp [hDp.ne']
      have hslice_prod : R ^ (-(1 / 2 : ℝ)) / D ^ 2 * (1 + B)⁻¹ *
          (C₁ * ((1 + B) * R ^ 2 * D ^ 6 * P ^ (ε / 2 - 5 / 2 : ℝ) +
            D * P ^ (ε / 2 - 1 / 4 : ℝ))) =
          C₁ * (R ^ (3 / 2 : ℝ) * D ^ 4 * P ^ (ε / 2 - 5 / 2 : ℝ) +
            R ^ (-(1 / 2 : ℝ)) * D⁻¹ * (1 + B)⁻¹ * P ^ (ε / 2 - 1 / 4 : ℝ)) := by
        have hring : R ^ (-(1 / 2 : ℝ)) / D ^ 2 * (1 + B)⁻¹ *
            (C₁ * ((1 + B) * R ^ 2 * D ^ 6 * P ^ (ε / 2 - 5 / 2 : ℝ) +
              D * P ^ (ε / 2 - 1 / 4 : ℝ))) =
            C₁ * ((R ^ (-(1 / 2 : ℝ)) * R ^ 2) * (D ^ 6 / D ^ 2) *
              ((1 + B)⁻¹ * (1 + B)) * P ^ (ε / 2 - 5 / 2 : ℝ) +
              R ^ (-(1 / 2 : ℝ)) * (D / D ^ 2) * (1 + B)⁻¹ * P ^ (ε / 2 - 1 / 4 : ℝ)) := by ring
        rw [hring, hR_split, ← hD1, ← hD4, h1B, mul_one]
      have hslice_le := (minorSumDdoubleDaggerSlice_le hP η w q r_d b_d α hD hR hB01).trans
        ((mul_le_mul_of_nonneg_left
          (hcard_slice P w q r_d b_d α D R B hP hD hR hB01)
          (by positivity)).trans_eq hslice_prod)
      linarith [mul_le_mul_of_nonneg_left (add_le_add hterm1 hterm2) hC₁.le]
  have hIdx_card : (Idx.card : ℝ) ≤ C_log * P ^ (ε / 2) := by
    have hL_le_log : (L : ℝ) ≤ (1 / Real.log 2) * Real.log P := by
      have hlog := Real.log_le_log (by positivity)
        ((by exact_mod_cast Nat.pow_log_le_self 2 (Nat.floor_pos.mpr hP).ne' :
          (2 : ℝ) ^ L ≤ (⌊P⌋₊ : ℝ)).trans (Nat.floor_le hPp.le))
      rw [Real.log_pow] at hlog; rw [div_mul_eq_mul_div, le_div_iff₀' hlog2_pos]; linarith
    have hlog_le_P6 : Real.log P ≤ (6 / ε) * P ^ (ε / 6) := by
      have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hPp (ε / 6))
      rw [Real.log_rpow hPp] at h1
      calc Real.log P = (6 / ε) * ((ε / 6) * Real.log P) := by field_simp [hε.ne']
        _ ≤ (6 / ε) * P ^ (ε / 6) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have hcard_eq : (Idx.card : ℝ) = ((L + 1 : ℕ) : ℝ) ^ 2 * ((L + 2 : ℕ) : ℝ) := by
      dsimp [Idx]; simp only [Finset.card_product, Nat.card_Icc, Nat.sub_zero]; push_cast; ring
    have hP16 : 1 ≤ P ^ (ε / 6) := Real.one_le_rpow hP (by positivity)
    have hL2_le : ((L + 2 : ℕ) : ℝ) ≤ (1 / Real.log 2 * (6 / ε) + 2) * P ^ (ε / 6) := by
      have hL_step : (L : ℝ) ≤ (1 / Real.log 2 * (6 / ε)) * P ^ (ε / 6) :=
        hL_le_log.trans ((mul_le_mul_of_nonneg_left hlog_le_P6 (by positivity)).trans_eq (by ring))
      push_cast; nlinarith
    have hL1_bound := (show ((L + 1 : ℕ) : ℝ) ≤ ((L + 2 : ℕ) : ℝ) by
      exact_mod_cast Nat.le_succ (L + 1)).trans hL2_le
    have hcube_P : (P ^ (ε / 6)) ^ 3 = P ^ (ε / 2) := by
      rw [← Real.rpow_natCast (P ^ (ε / 6)) 3, ← Real.rpow_mul hPp.le]; congr 1; ring
    exact (hcard_eq ▸ by gcongr : (Idx.card : ℝ) ≤
      ((1 / Real.log 2 * (6 / ε) + 2) * P ^ (ε / 6)) ^ 2 *
        ((1 / Real.log 2 * (6 / ε) + 2) * P ^ (ε / 6))).trans_eq
      (by rw [← hcube_P]; dsimp [C_log]; ring)
  have hP_comb : P ^ (ε / 2) * P ^ (ε / 2 - 1 / 2 : ℝ) = P ^ (ε - 1 / 2 : ℝ) := by
    rw [← Real.rpow_add hPp]; congr 1; ring
  calc minorSumDdoubleDagger P η w q r_d b_d α
      ≤ (Idx.card : ℝ) * (3 * C₁ * P ^ (ε / 2 - 1 / 2 : ℝ)) :=
        (minorSumDdoubleDagger_le_sum_slices hP hη w q r_d b_d α).trans
          ((Finset.sum_le_sum hslice_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul]))
    _ ≤ (C_log * P ^ (ε / 2)) * (3 * C₁ * P ^ (ε / 2 - 1 / 2 : ℝ)) :=
        mul_le_mul_of_nonneg_right hIdx_card (by positivity)
    _ = 3 * C₁ * C_log * P ^ (ε - 1 / 2 : ℝ) := by rw [← hP_comb]; ring

/-! ### Deduction of the minor-arc Weyl sum bound -/

/-- Minor-arc bound on the differenced cubic Weyl sum $F_w(\alpha)$: given the minor-arc reduction
expressing $\|F_w(\alpha)\|$ in terms of $\mathfrak{f}_w^\dagger$ and $\mathfrak{f}_w^\ddagger$
for $P$-smooth parameters $w$, for every $\varepsilon > 0$ there exists $C > 0$ such that
$\|F_w(\alpha)\| \le C P^{1 + \varepsilon}$ uniformly for all $P \ge 1$, $w \ge 1$, and
$\alpha \in \mathfrak{m}$ with $H = \sqrt{P}$. -/
theorem norm_cubicDiffWeylSum_minorArcs_of_L73
    (h73 : ∀ ε > (0 : ℝ), ∀ η > (0 : ℝ), ∃ C > (0 : ℝ),
      ∀ P ≥ (1 : ℝ), ∀ w ≥ 1, (∀ p : ℕ, p.Prime → p ∣ w → (p : ℝ) ≤ P) →
        ∀ α ∈ cubeMinorArcs P (Real.sqrt P),
          ∃ (q : ℕ) (r_d : ℕ → ℕ) (b_d : ℕ → ℤ),
            ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤
              C * (P ^ (1 + 2 * η) + Real.sqrt P * P ^ (1 + ε) *
                (minorSumDagger P η w q r_d b_d α + minorSumDdoubleDagger P η w q r_d b_d α))) :
    ∀ ε > (0 : ℝ), ∃ C > (0 : ℝ), ∀ P ≥ (1 : ℝ), ∀ w ≥ 1,
      ∀ α ∈ cubeMinorArcs P (Real.sqrt P),
        ‖cubicDiffWeylSum P (Real.sqrt P) w α‖ ≤ C * P ^ (1 + ε) := by
  intro ε hε
  set η : ℝ := ε / 2
  have hη_pos : 0 < η := half_pos hε
  obtain ⟨C₀, hC₀, hbound73⟩ := h73 (ε / 2) (half_pos hε) η hη_pos
  obtain ⟨C₁, hC₁, hbound_dag⟩ := minorSumDagger_le hε hη_pos
  obtain ⟨C₂, hC₂, hbound_ddag⟩ := minorSumDdoubleDagger_le (half_pos hε) hη_pos
  refine ⟨C₀ * (1 + C₁ + C₂), by positivity, fun P hP w hw α hα ↦ ?_⟩
  have hPp : 0 < P := zero_lt_one.trans_le hP
  set w' : ℕ := smoothSquarefreePart (Real.sqrt P) w
  have hw'_pos : 1 ≤ w' := by
    dsimp [w']; rw [smoothSquarefreePart_def]
    exact Nat.one_le_iff_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun p hp ↦
      (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hp).1).ne_zero)
  have hw'_smooth : ∀ p : ℕ, p.Prime → p ∣ w' → (p : ℝ) ≤ P := fun p hp hpdvd ↦
    (dvd_and_le_of_prime_dvd_smoothSquarefreePart hp hpdvd).2.trans
      (Real.sqrt_le_iff.mpr ⟨hPp.le, by nlinarith⟩)
  obtain ⟨q, r_d, b_d, h73_w'⟩ := hbound73 P hP w' hw'_pos hw'_smooth α hα
  have hterm0 : P ^ (1 + 2 * η) = P ^ (1 + ε) := by congr 1; dsimp [η]; ring
  have hterm1 : Real.sqrt P * P ^ (1 + ε / 2) * minorSumDagger P η w' q r_d b_d α ≤
      C₁ * P ^ (1 + ε) :=
    (mul_le_mul_of_nonneg_left (hbound_dag P w' q r_d b_d α hP hw'_pos hα)
      (by positivity)).trans_eq
      (by rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hPp.le]
          calc P ^ (1 / 2 : ℝ) * P ^ (1 + ε / 2) * (C₁ * P ^ ((1 / 2 : ℝ) * (ε - 1)))
              = C₁ * (P ^ (1 / 2 : ℝ) *
                  (P ^ (1 + ε / 2) * P ^ ((1 / 2 : ℝ) * (ε - 1)))) := by ring
            _ = C₁ * P ^ (1 + ε) := by
                rw [← Real.rpow_add hPp, ← Real.rpow_add hPp]; congr 2; ring)
  have hterm2 : Real.sqrt P * P ^ (1 + ε / 2) * minorSumDdoubleDagger P η w' q r_d b_d α ≤
      C₂ * P ^ (1 + ε) :=
    (mul_le_mul_of_nonneg_left (hbound_ddag P w' q r_d b_d α hP)
      (by positivity)).trans_eq
      (by rw [Real.sqrt_eq_rpow]
          calc P ^ (1 / 2 : ℝ) * P ^ (1 + ε / 2) * (C₂ * P ^ (ε / 2 - 1 / 2 : ℝ))
              = C₂ * (P ^ (1 / 2 : ℝ) * (P ^ (1 + ε / 2) * P ^ (ε / 2 - 1 / 2 : ℝ))) := by ring
            _ = C₂ * P ^ (1 + ε) := by
                rw [← Real.rpow_add hPp, ← Real.rpow_add hPp]; congr 2; ring)
  rw [cubicDiffWeylSum_eq_smoothSquarefreePart (Real.sqrt_nonneg P) hw α]
  have hadd : P ^ (1 + 2 * η) + Real.sqrt P * P ^ (1 + ε / 2) *
      (minorSumDagger P η w' q r_d b_d α + minorSumDdoubleDagger P η w' q r_d b_d α) ≤
      (1 + C₁ + C₂) * P ^ (1 + ε) := by linarith
  exact h73_w'.trans ((mul_le_mul_of_nonneg_left hadd hC₀.le).trans_eq (by ring))

end Papers.arxiv_2409_16795
