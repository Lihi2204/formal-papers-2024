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

public import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
public import PaperLib.NumberTheory.ExponentialSum.WeylInequality
public import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
public import Papers.arxiv_2409_16795.Defs

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum

/-!
# Minor-Arc Weyl Differencing and Divisor-GCD Reciprocal Bounds

This module formalizes the foundational minor-arc reduction bounds from Section 6 of Jörg Brüdern
and Simon L. Rydin Myerson, *"Expander estimates for cubes"* (`arXiv:2409.16795`):

- Weyl's inequality for the differenced cubic exponential sum $G(\alpha; X, Y)$, proved via
  one-step Weyl differencing on the dyadic interval $(X, 2X]$, Cauchy--Schwarz over $1 \le h \le Y$,
  divisor-multiplicity grouping of $l = 6 h h_1$, and rational-approximation reciprocal sum bounds.
- The divisor-gcd reciprocal sum estimate over $1 \le h \le H$.
- The coprime-part decomposition $d = d_q \cdot \gcd(d, q)$ and reciprocal sum bound over
  squarefree divisors $d \mid w$ with $d \le \sqrt{P}$.

## Main declarations

- `Papers.«arxiv-2409.16795».weylCubicDiffConst`,
  `Papers.«arxiv-2409.16795».weylCubicDiffConst_pos`,
  `Papers.«arxiv-2409.16795».norm_cubicDiffRawSum_le_weyl`: explicit constant and Weyl's inequality
  for $G(\alpha; X, Y)$ (`\label{L71}`).
- `Papers.«arxiv-2409.16795».sum_Icc_gcd_div_one_add_le`: divisor-gcd reciprocal sum bound
  (`\label{L72}`).
- `Papers.«arxiv-2409.16795».coprimePart`, `Papers.«arxiv-2409.16795».coprimePart_mul_gcd`,
  `Papers.«arxiv-2409.16795».sum_divisors_inv_coprimePart_le`: coprime divisor part $d_q$ and
  reciprocal sum bound (`\eqref{72}`).

## Source correspondence

- `expander-accepted-arxiv.tex` (`\label{L71}`, lines 804–818):
  `weylCubicDiffConst`, `weylCubicDiffConst_pos`, `norm_cubicDiffRawSum_le_weyl`.
- `expander-accepted-arxiv.tex` (`\label{L72}`, lines 871–886):
  `sum_Icc_gcd_div_one_add_le`.
- `expander-accepted-arxiv.tex` (`\eqref{72}`, lines 823–830):
  `coprimePart`, `coprimePart_mul_gcd`, `sum_divisors_inv_coprimePart_le`.
-/

@[expose] public section

namespace Papers.arxiv_2409_16795

open CircleMethod Finset
open scoped fwdDiff

/-! ### Weyl's inequality for the differenced cubic sum $G(\alpha; X, Y)$ -/

private lemma norm_dyadic_inner_sum_sq_le {X : ℝ} (hX : 1 ≤ X) (α : ℝ) (h : ℕ) :
    ‖∑ x ∈ dyadicNatInterval X,
        stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ ^ 2 ≤
      2 * X + 2 * ∑ h₁ ∈ Finset.Icc 1 ⌊X⌋₊,
        Real.expSumCap (2 * X) (6 * α * (h : ℝ) * (h₁ : ℝ)) := by
  have hX0 : 0 ≤ X := zero_le_one.trans hX
  set A : ℤ := (⌊X⌋₊ : ℤ)
  set B : ℤ := (⌊2 * X⌋₊ : ℤ)
  set N : ℕ := ⌊X⌋₊ + 1
  let f : ℤ → ℝ := fun j ↦
    α * (h : ℝ) * (3 * (j : ℝ) ^ 2 + 3 * (j : ℝ) * (h : ℝ) + (h : ℝ) ^ 2)
  have hAB_le : B - A ≤ (N : ℤ) := by
    have h2X : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
    have hX_lt : X < (⌊X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one X
    have hnat : ⌊2 * X⌋₊ ≤ 2 * ⌊X⌋₊ + 1 := by
      rw [← Nat.lt_succ_iff, ← Nat.cast_lt (α := ℝ)]
      push_cast
      linarith
    dsimp [A, B, N]
    omega
  have hrew :
      (∑ x ∈ dyadicNatInterval X,
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))) =
        ∑ j ∈ Finset.Ico (A + 1) (B + 1), stdExp (f j) := by
    rw [dyadicNatInterval_def]
    refine Finset.sum_nbij (fun x : ℕ ↦ (x : ℤ)) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_Ioc] at hx
      rw [Finset.mem_Ico]
      dsimp [A, B]
      omega
    · exact fun _ _ _ _ h_eq ↦ Int.ofNat.inj h_eq
    · intro j hj
      rw [Set.mem_image]
      rw [Finset.mem_coe, Finset.mem_Ico] at hj
      dsimp [A, B] at hj
      refine ⟨j.toNat, Finset.mem_coe.mpr (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩),
        Int.toNat_of_nonneg (by omega)⟩
    · intro x _
      dsimp [f]
      simp
  rw [hrew]
  have hdiff := norm_sum_stdExp_sq_le_add_two_mul (a := A + 1) (b := B + 1) (N := N)
    (by omega) f
  have hIco_eq : Finset.Ico 1 N = Finset.Icc 1 ⌊X⌋₊ := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_Icc, N]
    omega
  have hN_le : (N : ℝ) ≤ 2 * X := by
    have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX0
    dsimp [N]
    push_cast
    linarith
  have hterm : ∀ k ∈ Finset.Icc 1 ⌊X⌋₊,
      ‖∑ j ∈ Finset.Ico (max (A + 1) (A + 1 - (k : ℤ))) (min (B + 1) (B + 1 - (k : ℤ))),
          stdExp (fwdDiff (k : ℤ) f j)‖ ≤
        Real.expSumCap (2 * X) (6 * α * (h : ℝ) * (k : ℝ)) := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    set a' : ℤ := max (A + 1) (A + 1 - (k : ℤ))
    set b' : ℤ := min (B + 1) (B + 1 - (k : ℤ))
    have hshift :
        (∑ j ∈ Finset.Ico a' b', stdExp (fwdDiff (k : ℤ) f j)) =
          stdExp (α * (h : ℝ) * (k : ℝ) * (3 * (k : ℝ) + 3 * (h : ℝ))) *
            ∑ j ∈ Finset.Ico a' b', stdExp ((j : ℝ) * (6 * α * (h : ℝ) * (k : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← stdExp_add]
      congr 1
      dsimp [fwdDiff, f]
      push_cast
      ring
    rw [hshift, norm_mul, norm_stdExp, one_mul]
    rcases le_or_gt b' a' with hba | hab
    · rw [Finset.Ico_eq_empty_of_le hba, Finset.sum_empty, norm_zero]
      exact Real.expSumCap_nonneg (by positivity) _
    · have hIoc : (∑ j ∈ Finset.Ico a' b', stdExp ((j : ℝ) * (6 * α * (h : ℝ) * (k : ℝ)))) =
          ∑ j ∈ Finset.Ioc (a' - 1) (b' - 1), stdExp ((j : ℝ) * (6 * α * (h : ℝ) * (k : ℝ))) := by
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext j
        simp only [Finset.mem_Ico, Finset.mem_Ioc]
        omega
      rw [hIoc]
      refine (norm_sum_Ioc_stdExp_le_expSumCap (by omega) _).trans
        (Real.expSumCap_mono_left ?_ _)
      have hba_le : ((b' - 1 - (a' - 1) : ℤ) : ℝ) ≤ (N : ℝ) := by
        exact_mod_cast (show b' - 1 - (a' - 1) ≤ (N : ℤ) by dsimp [a', b']; omega)
      linarith
  rw [hIco_eq] at hdiff
  calc ‖∑ j ∈ Finset.Ico (A + 1) (B + 1), stdExp (f j)‖ ^ 2
      ≤ (N : ℝ) + 2 * ∑ k ∈ Finset.Icc 1 ⌊X⌋₊,
          ‖∑ j ∈ Finset.Ico (max (A + 1) (A + 1 - (k : ℤ))) (min (B + 1) (B + 1 - (k : ℤ))),
              stdExp (fwdDiff (k : ℤ) f j)‖ := hdiff
    _ ≤ 2 * X + 2 * ∑ k ∈ Finset.Icc 1 ⌊X⌋₊,
          Real.expSumCap (2 * X) (6 * α * (h : ℝ) * (k : ℝ)) := by
        linarith [Finset.sum_le_sum hterm]

private lemma sum_Icc_mul_expSumCap_le {X Y α : ℝ} (hX : 1 ≤ X) (hY : 1 ≤ Y) :
    (∑ h ∈ Finset.Icc 1 ⌊Y⌋₊, ∑ h₁ ∈ Finset.Icc 1 ⌊X⌋₊,
        Real.expSumCap (2 * X) (6 * α * (h : ℝ) * (h₁ : ℝ))) ≤
      ∑ l ∈ Finset.Icc 1 (6 * ⌊Y⌋₊ * ⌊X⌋₊),
        (l.divisors.card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α) := by
  set MY : ℕ := ⌊Y⌋₊
  set MX : ℕ := ⌊X⌋₊
  set L : ℕ := 6 * MY * MX
  have hMY : 1 ≤ MY := Nat.floor_pos.mpr hY
  have hMX : 1 ≤ MX := Nat.floor_pos.mpr hX
  let S := Finset.Icc 1 MY ×ˢ Finset.Icc 1 MX
  have hprod_sum :
      (∑ h ∈ Finset.Icc 1 MY, ∑ h₁ ∈ Finset.Icc 1 MX,
          Real.expSumCap (2 * X) (6 * α * (h : ℝ) * (h₁ : ℝ))) =
        ∑ p ∈ S, Real.expSumCap (2 * X) (((6 * p.1 * p.2 : ℕ) : ℝ) * α) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun h₁ _ ↦ ?_
    congr 1
    push_cast
    ring
  have hmaps : ∀ p ∈ S, 6 * p.1 * p.2 ∈ Finset.Icc 1 L := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hp
    rw [Finset.mem_Icc]
    refine ⟨by nlinarith, ?_⟩
    dsimp [L]
    nlinarith
  rw [hprod_sum, ← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun l hl ↦ ?_
  rw [Finset.mem_Icc] at hl
  have hl0 : l ≠ 0 := by omega
  have hcongr :
      (∑ p ∈ S with 6 * p.1 * p.2 = l,
          Real.expSumCap (2 * X) (((6 * p.1 * p.2 : ℕ) : ℝ) * α)) =
        ((S.filter fun p ↦ 6 * p.1 * p.2 = l).card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α) := by
    have h1 :
        (∑ p ∈ S with 6 * p.1 * p.2 = l,
            Real.expSumCap (2 * X) (((6 * p.1 * p.2 : ℕ) : ℝ) * α)) =
          ∑ _p ∈ S.filter (fun p ↦ 6 * p.1 * p.2 = l),
            Real.expSumCap (2 * X) ((l : ℝ) * α) :=
      Finset.sum_congr rfl fun p hp ↦ by rw [(Finset.mem_filter.mp hp).2]
    rw [h1, Finset.sum_const, nsmul_eq_mul]
  rw [hcongr]
  refine mul_le_mul_of_nonneg_right ?_ (Real.expSumCap_nonneg (by positivity) _)
  have hcard_le : (S.filter fun p ↦ 6 * p.1 * p.2 = l).card ≤ l.divisors.card := by
    refine Finset.card_le_card_of_injOn (fun p ↦ p.1) (fun p hp ↦ ?_) (fun p₁ hp₁ p₂ hp₂ h_eq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter] at hp
      rw [Finset.mem_coe, Nat.mem_divisors]
      exact ⟨⟨6 * p.2, by nlinarith [hp.2]⟩, hl0⟩
    · simp only [Finset.mem_coe, Finset.mem_filter] at hp₁ hp₂
      dsimp only at h_eq
      have hp1_lo : 1 ≤ p₁.1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hp₁.1).1).1
      have hp1_pos : 0 < 6 * p₁.1 := by omega
      have h2 : p₁.2 = p₂.2 := by
        have hmul : (6 * p₁.1) * p₁.2 = (6 * p₁.1) * p₂.2 := by
          calc (6 * p₁.1) * p₁.2 = 6 * p₁.1 * p₁.2 := by ring
            _ = l := hp₁.2
            _ = 6 * p₂.1 * p₂.2 := hp₂.2.symm
            _ = (6 * p₁.1) * p₂.2 := by rw [h_eq]
        exact Nat.eq_of_mul_eq_mul_left hp1_pos hmul
      exact Prod.ext h_eq h2
  exact_mod_cast hcard_le

private lemma one_add_log_le_mul_rpow_self {Z ε : ℝ} (hZ : 1 ≤ Z) (hε : 0 < ε) :
    1 + Real.log Z ≤ (1 + 1 / ε) * Z ^ ε := by
  have hZp : 0 < Z := zero_lt_one.trans_le hZ
  have h1 : 1 ≤ Z ^ ε := Real.one_le_rpow hZ hε.le
  have hlog : Real.log Z ≤ (1 / ε) * Z ^ ε := by
    have hle := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hZp ε)
    rw [Real.log_rpow hZp] at hle
    have hstep : ε * Real.log Z ≤ Z ^ ε := by linarith
    calc Real.log Z = (1 / ε) * (ε * Real.log Z) := by field_simp
      _ ≤ (1 / ε) * Z ^ ε := mul_le_mul_of_nonneg_left hstep (by positivity)
  linarith [show (1 + 1 / ε) * Z ^ ε = Z ^ ε + (1 / ε) * Z ^ ε by ring]

private lemma norm_cubicDiffRawSum_sq_le_sum_expSumCap {X Y α : ℝ} (hY1 : 1 ≤ Y) (hYX : Y ≤ X) :
    ‖cubicDiffRawSum X Y α‖ ^ 2 ≤
      2 * X * Y ^ 2 + 2 * Y * ∑ l ∈ Finset.Icc 1 (6 * ⌊Y⌋₊ * ⌊X⌋₊),
        (l.divisors.card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α) := by
  have hX1 : 1 ≤ X := hY1.trans hYX
  have hYp : 0 < Y := zero_lt_one.trans_le hY1
  set MY : ℕ := ⌊Y⌋₊
  set MX : ℕ := ⌊X⌋₊
  have hMY_le : (MY : ℝ) ≤ Y := Nat.floor_le hYp.le
  have hcs : ‖cubicDiffRawSum X Y α‖ ^ 2 ≤
      Y * ∑ h ∈ Finset.Icc 1 MY,
        ‖∑ x ∈ dyadicNatInterval X,
            stdExp (α * (h : ℝ) *
              (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ ^ 2 := by
    rw [cubicDiffRawSum_def]
    have htri : ‖∑ h ∈ Finset.Icc 1 MY, ∑ x ∈ dyadicNatInterval X,
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ ≤
        ∑ h ∈ Finset.Icc 1 MY, ‖∑ x ∈ dyadicNatInterval X,
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ :=
      norm_sum_le _ _
    have hsq1 : ‖∑ h ∈ Finset.Icc 1 MY, ∑ x ∈ dyadicNatInterval X,
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ ^ 2 ≤
        (∑ h ∈ Finset.Icc 1 MY, ‖∑ x ∈ dyadicNatInterval X,
          stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hsq2 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 MY) (fun _ ↦ (1 : ℝ))
      (fun h ↦ ‖∑ x ∈ dyadicNatInterval X,
        stdExp (α * (h : ℝ) * (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖)
    simp only [one_mul, one_pow, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
      nsmul_eq_mul, mul_one] at hsq2
    exact hsq1.trans (hsq2.trans (mul_le_mul_of_nonneg_right hMY_le (Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _)))
  have hinner :
      (∑ h ∈ Finset.Icc 1 MY,
          ‖∑ x ∈ dyadicNatInterval X,
              stdExp (α * (h : ℝ) *
                (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ ^ 2) ≤
        2 * X * Y + 2 * ∑ l ∈ Finset.Icc 1 (6 * MY * MX),
          (l.divisors.card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α) := by
    calc (∑ h ∈ Finset.Icc 1 MY,
            ‖∑ x ∈ dyadicNatInterval X,
                stdExp (α * (h : ℝ) *
                  (3 * (x : ℝ) ^ 2 + 3 * (x : ℝ) * (h : ℝ) + (h : ℝ) ^ 2))‖ ^ 2)
        ≤ ∑ h ∈ Finset.Icc 1 MY, (2 * X + 2 * ∑ h₁ ∈ Finset.Icc 1 MX,
            Real.expSumCap (2 * X) (6 * α * (h : ℝ) * (h₁ : ℝ))) :=
          Finset.sum_le_sum fun h _ ↦ norm_dyadic_inner_sum_sq_le hX1 α h
      _ = (MY : ℝ) * (2 * X) + 2 * ∑ h ∈ Finset.Icc 1 MY, ∑ h₁ ∈ Finset.Icc 1 MX,
            Real.expSumCap (2 * X) (6 * α * (h : ℝ) * (h₁ : ℝ)) := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
            nsmul_eq_mul, ← Finset.mul_sum]
      _ ≤ 2 * X * Y + 2 * ∑ l ∈ Finset.Icc 1 (6 * MY * MX),
            (l.divisors.card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α) := by
          have h1 : (MY : ℝ) * (2 * X) ≤ 2 * X * Y := by nlinarith
          have h2 := sum_Icc_mul_expSumCap_le (α := α) hX1 hY1
          linarith
  calc ‖cubicDiffRawSum X Y α‖ ^ 2
      ≤ Y * (2 * X * Y + 2 * ∑ l ∈ Finset.Icc 1 (6 * MY * MX),
          (l.divisors.card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α)) :=
        hcs.trans (mul_le_mul_of_nonneg_left hinner hYp.le)
    _ = 2 * X * Y ^ 2 + 2 * Y * ∑ l ∈ Finset.Icc 1 (6 * MY * MX),
          (l.divisors.card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α) := by ring

private lemma sum_Icc_card_divisors_mul_expSumCap_le {X Y α : ℝ} {a : ℤ} {q : ℕ}
    (hY1 : 1 ≤ Y) (hYX : Y ≤ X) (hq1 : 1 ≤ q) (hcop : Nat.Coprime a.natAbs q)
    (hα : |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (q : ℝ)) {ε : ℝ} (hε : 0 < ε) :
    (∑ l ∈ Finset.Icc 1 (6 * ⌊Y⌋₊ * ⌊X⌋₊),
        (l.divisors.card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α)) ≤
      Nat.divisorRpowBoundConst (ε / 2) * (6 : ℝ) ^ (ε / 2) * ((q : ℝ) * X) ^ ε *
        ((18 * X * Y / (q : ℝ) + 1) * (4 * X + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)))) := by
  have hX1 : 1 ≤ X := hY1.trans hYX
  have hXp : 0 < X := zero_lt_one.trans_le hX1
  have hYp : 0 < Y := zero_lt_one.trans_le hY1
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hqR1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  set L : ℕ := 6 * ⌊Y⌋₊ * ⌊X⌋₊
  have hL1 : 1 ≤ L := by
    have : 1 ≤ ⌊Y⌋₊ := Nat.floor_pos.mpr hY1
    have : 1 ≤ ⌊X⌋₊ := Nat.floor_pos.mpr hX1
    dsimp [L]
    nlinarith
  have hL_le : (L : ℝ) ≤ 6 * X * Y := by
    have hMY_le : (⌊Y⌋₊ : ℝ) ≤ Y := Nat.floor_le hYp.le
    have hMX_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hXp.le
    have h1 : (L : ℝ) = 6 * (⌊Y⌋₊ : ℝ) * (⌊X⌋₊ : ℝ) := by dsimp [L]; push_cast; ring
    nlinarith
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε)
  have hdiv_bound :
      (∑ l ∈ Finset.Icc 1 L, (l.divisors.card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α)) ≤
        Nat.divisorRpowBoundConst (ε / 2) * (6 : ℝ) ^ (ε / 2) * ((q : ℝ) * X) ^ ε *
          ∑ l ∈ Finset.Icc 1 L, Real.expSumCap (2 * X) ((l : ℝ) * α) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun l hl ↦ ?_
    rw [Finset.mem_Icc] at hl
    have hl_le : (l : ℝ) ≤ 6 * ((q : ℝ) * X) ^ 2 := by
      have h1 : (l : ℝ) ≤ (L : ℝ) := Nat.cast_le.mpr hl.2
      have hXq : X ≤ (q : ℝ) * X := le_mul_of_one_le_left hXp.le hqR1
      have hYXq : Y ≤ (q : ℝ) * X := hYX.trans hXq
      have h2 : X * Y ≤ ((q : ℝ) * X) ^ 2 := by nlinarith
      linarith
    have hpow_le : (l : ℝ) ^ (ε / 2) ≤ (6 : ℝ) ^ (ε / 2) * ((q : ℝ) * X) ^ ε := by
      calc (l : ℝ) ^ (ε / 2)
          ≤ (6 * ((q : ℝ) * X) ^ 2) ^ (ε / 2) :=
            Real.rpow_le_rpow (Nat.cast_nonneg l) hl_le (by positivity)
        _ = (6 : ℝ) ^ (ε / 2) * (((q : ℝ) * X) ^ 2) ^ (ε / 2) :=
            Real.mul_rpow (by norm_num) (by positivity)
        _ = (6 : ℝ) ^ (ε / 2) * ((q : ℝ) * X) ^ ε := by
            congr 1
            rw [← Real.rpow_natCast ((q : ℝ) * X) 2, ← Real.rpow_mul (by positivity)]
            congr 1
            push_cast
            ring
    have htau := (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (half_pos hε) l).trans
      (mul_le_mul_of_nonneg_left hpow_le hdiv_pos.le)
    exact mul_le_mul_of_nonneg_right (htau.trans_eq (by ring))
      (Real.expSumCap_nonneg (by positivity) _)
  have hrecip :
      (∑ l ∈ Finset.Icc 1 L, Real.expSumCap (2 * X) ((l : ℝ) * α)) ≤
        (18 * X * Y / (q : ℝ) + 1) * (4 * X + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by
    have hcopZ : IsCoprime a (q : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (by simpa using hcop)
    have hα_div : |α - (a : ℝ) / (q : ℝ)| ≤ 1 / (q : ℝ) ^ 2 := by
      have hdiv1 := div_le_div_of_nonneg_right hα hqp.le
      have hsub : |α - (a : ℝ) / (q : ℝ)| = |(q : ℝ) * α - (a : ℝ)| / |(q : ℝ)| := by
        rw [← abs_div, sub_div, mul_div_cancel_left₀ _ hqp.ne']
      rw [hsub, abs_of_pos hqp]
      linarith [show 1 / (q : ℝ) / (q : ℝ) = 1 / (q : ℝ) ^ 2 by field_simp]
    have h2X0 : 0 ≤ 2 * X := by linarith
    have hsum := sum_Icc_expSumCap_const_le (q := q) (M := L) (a := a) (α := α) (Y := 2 * X)
      hq1 hL1 h2X0 hcopZ hα_div
    have hlogq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR1
    have hLdiv : 3 * (L : ℝ) / (q : ℝ) + 1 ≤ 18 * X * Y / (q : ℝ) + 1 := by
      have h1 : 3 * (L : ℝ) / (q : ℝ) ≤ 18 * X * Y / (q : ℝ) :=
        div_le_div_of_nonneg_right (by linarith) hqp.le
      linarith
    exact hsum.trans ((mul_le_mul_of_nonneg_right hLdiv
      (by positivity : 0 ≤ 2 * (2 * X) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)))).trans_eq
      (by ring))
  exact hdiv_bound.trans (mul_le_mul_of_nonneg_left hrecip (by positivity))

private lemma weyl_quadratic_combine {X Y qR ε A₁ A₂ A₃ D R : ℝ}
    (hY1 : 1 ≤ Y) (hYX : Y ≤ X) (hq1 : 1 ≤ qR) (hε : 0 < ε)
    (hA1 : 0 ≤ A₁) (hA2 : 0 ≤ A₂) (hA3 : 0 ≤ A₃) (hD : 0 ≤ D)
    (hA₁_sq : A₁ ^ 2 = X ^ 2 * Y ^ 2 / qR)
    (hA₂_sq : A₂ ^ 2 = X * Y ^ 2)
    (hA₃_sq : A₃ ^ 2 = Y * qR)
    (hR_le : R ≤ D * (qR * X) ^ ε *
      ((18 * X * Y / qR + 1) * (4 * X + 4 * qR * (1 + Real.log qR)))) :
    2 * X * Y ^ 2 + 2 * Y * R ≤
      (2 + (152 + 152 * (1 + 1 / ε)) * D) * (A₁ + A₂ + A₃) ^ 2 * ((qR * X) ^ ε) ^ 2 := by
  have hX1 : 1 ≤ X := hY1.trans hYX
  have hqp : 0 < qR := zero_lt_one.trans_le hq1
  have hqX1 : 1 ≤ qR * X := one_le_mul_of_one_le_of_one_le hq1 hX1
  have hqX_rpow1 : 1 ≤ (qR * X) ^ ε := Real.one_le_rpow hqX1 hε.le
  have hlogq : 0 ≤ Real.log qR := Real.log_nonneg hq1
  have h1log : 1 ≤ 1 + Real.log qR := by linarith
  have hlog_bound : 1 + Real.log qR ≤ (1 + 1 / ε) * (qR * X) ^ ε := by
    have hlog_le : Real.log qR ≤ Real.log (qR * X) := Real.log_le_log hqp (by nlinarith)
    linarith [one_add_log_le_mul_rpow_self hqX1 hε]
  let S₂ : ℝ := A₁ ^ 2 + A₂ ^ 2 + A₃ ^ 2
  have hS₂_nn : 0 ≤ S₂ := by dsimp [S₂]; positivity
  have hS₂_le : S₂ ≤ (A₁ + A₂ + A₃) ^ 2 := by dsimp [S₂]; nlinarith
  have hmain_terms :
      2 * Y * ((18 * X * Y / qR + 1) * (4 * X + 4 * qR * (1 + Real.log qR))) ≤
        (152 + 152 * (1 + 1 / ε)) * S₂ * (qR * X) ^ ε := by
    have hexp :
        2 * Y * ((18 * X * Y / qR + 1) * (4 * X + 4 * qR * (1 + Real.log qR))) =
          144 * (X ^ 2 * Y ^ 2 / qR) + 144 * (X * Y ^ 2) * (1 + Real.log qR) +
            8 * (X * Y) + 8 * (Y * qR) * (1 + Real.log qR) := by
      field_simp
      ring
    rw [hexp, ← hA₁_sq, ← hA₂_sq, ← hA₃_sq]
    have h1 : 144 * A₁ ^ 2 + 8 * (X * Y) ≤ 152 * S₂ * (qR * X) ^ ε := by
      have hA1S : A₁ ^ 2 ≤ S₂ := by dsimp [S₂]; linarith [sq_nonneg A₂, sq_nonneg A₃]
      have hA2S : A₂ ^ 2 ≤ S₂ := by dsimp [S₂]; linarith [sq_nonneg A₁, sq_nonneg A₃]
      have hXY : X * Y ≤ A₂ ^ 2 := by rw [hA₂_sq]; nlinarith
      nlinarith
    have h2 : 144 * A₂ ^ 2 * (1 + Real.log qR) + 8 * A₃ ^ 2 * (1 + Real.log qR) ≤
        152 * (1 + 1 / ε) * S₂ * (qR * X) ^ ε := by
      have hsumA : 144 * A₂ ^ 2 + 8 * A₃ ^ 2 ≤ 152 * S₂ := by
        dsimp [S₂]; linarith [sq_nonneg A₁, sq_nonneg A₂, sq_nonneg A₃]
      calc 144 * A₂ ^ 2 * (1 + Real.log qR) + 8 * A₃ ^ 2 * (1 + Real.log qR)
          = (144 * A₂ ^ 2 + 8 * A₃ ^ 2) * (1 + Real.log qR) := by ring
        _ ≤ (152 * S₂) * ((1 + 1 / ε) * (qR * X) ^ ε) :=
            mul_le_mul hsumA hlog_bound (by positivity) (by positivity)
        _ = 152 * (1 + 1 / ε) * S₂ * (qR * X) ^ ε := by ring
    linarith [show (152 + 152 * (1 + 1 / ε)) * S₂ * (qR * X) ^ ε =
      152 * S₂ * (qR * X) ^ ε + 152 * (1 + 1 / ε) * S₂ * (qR * X) ^ ε by ring]
  have hdiag : 2 * X * Y ^ 2 ≤ 2 * S₂ * ((qR * X) ^ ε) ^ 2 := by
    have hA2S : A₂ ^ 2 ≤ S₂ := by dsimp [S₂]; linarith [sq_nonneg A₁, sq_nonneg A₃]
    have h1 : 1 ≤ ((qR * X) ^ ε) ^ 2 := one_le_pow₀ hqX_rpow1
    rw [show 2 * X * Y ^ 2 = 2 * A₂ ^ 2 by rw [hA₂_sq]; ring]
    nlinarith
  have hoff :
      2 * Y * R ≤ ((152 + 152 * (1 + 1 / ε)) * D) * S₂ * ((qR * X) ^ ε) ^ 2 := by
    have hstep1 :
        2 * Y * R ≤
          (D * (qR * X) ^ ε) *
            (2 * Y * ((18 * X * Y / qR + 1) * (4 * X + 4 * qR * (1 + Real.log qR)))) := by
      have h1 := mul_le_mul_of_nonneg_left hR_le (by positivity : 0 ≤ 2 * Y)
      linarith [show (2 * Y) * (D * (qR * X) ^ ε *
            ((18 * X * Y / qR + 1) * (4 * X + 4 * qR * (1 + Real.log qR)))) =
          (D * (qR * X) ^ ε) *
            (2 * Y * ((18 * X * Y / qR + 1) * (4 * X + 4 * qR * (1 + Real.log qR)))) by ring]
    have hstep2 := mul_le_mul_of_nonneg_left hmain_terms (by positivity : 0 ≤ D * (qR * X) ^ ε)
    linarith [show (D * (qR * X) ^ ε) * ((152 + 152 * (1 + 1 / ε)) * S₂ * (qR * X) ^ ε) =
      ((152 + 152 * (1 + 1 / ε)) * D) * S₂ * ((qR * X) ^ ε) ^ 2 by ring]
  calc 2 * X * Y ^ 2 + 2 * Y * R
      ≤ (2 + (152 + 152 * (1 + 1 / ε)) * D) * S₂ * ((qR * X) ^ ε) ^ 2 := by
        linarith [show (2 + (152 + 152 * (1 + 1 / ε)) * D) * S₂ * ((qR * X) ^ ε) ^ 2 =
          2 * S₂ * ((qR * X) ^ ε) ^ 2 +
            ((152 + 152 * (1 + 1 / ε)) * D) * S₂ * ((qR * X) ^ ε) ^ 2 by ring]
    _ ≤ (2 + (152 + 152 * (1 + 1 / ε)) * D) * (A₁ + A₂ + A₃) ^ 2 * ((qR * X) ^ ε) ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hS₂_le (by positivity)) (sq_nonneg _)

/-- Explicit constant in Weyl's inequality for the differenced cubic exponential sum
$G(\alpha; X, Y)$ (`\label{L71}`). -/
noncomputable def weylCubicDiffConst (ε : ℝ) : ℝ :=
  Real.sqrt (2 + (152 + 152 * (1 + 1 / ε)) * Nat.divisorRpowBoundConst (ε / 2) *
    (6 : ℝ) ^ (ε / 2))

/-- Definitional equality for `weylCubicDiffConst`. -/
theorem weylCubicDiffConst_def (ε : ℝ) :
    weylCubicDiffConst ε =
      Real.sqrt (2 + (152 + 152 * (1 + 1 / ε)) * Nat.divisorRpowBoundConst (ε / 2) *
        (6 : ℝ) ^ (ε / 2)) := rfl

/-- Positivity of `weylCubicDiffConst ε` for $\varepsilon > 0$. -/
theorem weylCubicDiffConst_pos {ε : ℝ} (hε : 0 < ε) : 0 < weylCubicDiffConst ε := by
  rw [weylCubicDiffConst_def]
  have hdiv := Nat.divisorRpowBoundConst_pos (half_pos hε)
  positivity

/-- Weyl's inequality for the differenced cubic exponential sum $G(\alpha; X, Y)$
(`\label{L71}`, lines 804–818): for $1 \le Y \le X$, $\gcd(|a|, q) = 1$ with $q \ge 1$ and
$|q \alpha - a| \le q^{-1}$, and $\varepsilon > 0$, there exists $C > 0$ depending only on
$\varepsilon$ such that
$\|G(\alpha; X, Y)\| \le C (X Y q^{-1/2} + X^{1/2} Y + Y^{1/2} q^{1/2}) (q X)^\varepsilon$. -/
theorem norm_cubicDiffRawSum_le_weyl {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, ∀ (X Y α : ℝ) (a : ℤ) (q : ℕ),
      1 ≤ Y → Y ≤ X → 1 ≤ q → Nat.Coprime a.natAbs q →
      |(q : ℝ) * α - (a : ℝ)| ≤ 1 / (q : ℝ) →
      ‖cubicDiffRawSum X Y α‖ ≤
        C * (X * Y * (q : ℝ) ^ (-(1 / 2 : ℝ)) + X ^ (1 / 2 : ℝ) * Y +
          Y ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)) * ((q : ℝ) * X) ^ ε := by
  refine ⟨weylCubicDiffConst ε, weylCubicDiffConst_pos hε, ?_⟩
  intro X Y α a q hY1 hYX hq1 hcop hα
  have hX1 : 1 ≤ X := hY1.trans hYX
  have hXp : 0 < X := zero_lt_one.trans_le hX1
  have hYp : 0 < Y := zero_lt_one.trans_le hY1
  have hqp : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hqR1 : (1 : ℝ) ≤ q := Nat.one_le_cast.mpr hq1
  set A₁ : ℝ := X * Y * (q : ℝ) ^ (-(1 / 2 : ℝ))
  set A₂ : ℝ := X ^ (1 / 2 : ℝ) * Y
  set A₃ : ℝ := Y ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ)
  have hA1 : 0 ≤ A₁ := by dsimp [A₁]; positivity
  have hA2 : 0 ≤ A₂ := by dsimp [A₂]; positivity
  have hA3 : 0 ≤ A₃ := by dsimp [A₃]; positivity
  have hA₁_sq : A₁ ^ 2 = X ^ 2 * Y ^ 2 / (q : ℝ) := by
    dsimp [A₁]
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (-(1 / 2 : ℝ))) 2,
      ← Real.rpow_mul hqp.le, show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num,
      Real.rpow_neg_one, div_eq_mul_inv]
  have hA₂_sq : A₂ ^ 2 = X * Y ^ 2 := by
    dsimp [A₂]
    rw [mul_pow, ← Real.rpow_natCast (X ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hXp.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one]
  have hA₃_sq : A₃ ^ 2 = Y * (q : ℝ) := by
    dsimp [A₃]
    rw [mul_pow, ← Real.rpow_natCast (Y ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hYp.le,
      ← Real.rpow_natCast ((q : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hqp.le,
      show (1 / 2 : ℝ) * (2 : ℕ) = 1 by norm_num, Real.rpow_one, Real.rpow_one]
  have hdiv_pos := Nat.divisorRpowBoundConst_pos (half_pos hε)
  have hcomb := weyl_quadratic_combine (X := X) (Y := Y) (qR := (q : ℝ)) (ε := ε)
    (A₁ := A₁) (A₂ := A₂) (A₃ := A₃)
    (D := Nat.divisorRpowBoundConst (ε / 2) * (6 : ℝ) ^ (ε / 2))
    (R := ∑ l ∈ Finset.Icc 1 (6 * ⌊Y⌋₊ * ⌊X⌋₊),
      (l.divisors.card : ℝ) * Real.expSumCap (2 * X) ((l : ℝ) * α))
    hY1 hYX hqR1 hε hA1 hA2 hA3 (by positivity) hA₁_sq hA₂_sq hA₃_sq
    (sum_Icc_card_divisors_mul_expSumCap_le hY1 hYX hq1 hcop hα hε)
  have hsq_final :
      ‖cubicDiffRawSum X Y α‖ ^ 2 ≤
        (weylCubicDiffConst ε * (A₁ + A₂ + A₃) * ((q : ℝ) * X) ^ ε) ^ 2 := by
    refine (norm_cubicDiffRawSum_sq_le_sum_expSumCap hY1 hYX).trans (hcomb.trans_eq ?_)
    rw [mul_pow, mul_pow, weylCubicDiffConst_def, Real.sq_sqrt (by positivity)]
    ring
  have hrhs_nn : 0 ≤ weylCubicDiffConst ε * (A₁ + A₂ + A₃) * ((q : ℝ) * X) ^ ε := by
    have hC := weylCubicDiffConst_pos hε
    positivity
  nlinarith [norm_nonneg (cubicDiffRawSum X Y α)]

/-! ### Divisor-gcd reciprocal sum (`\label{L72}`) -/

private lemma filter_dvd_Icc_eq_image_mul {d : ℕ} (hd : 0 < d) (M : ℕ) :
    (Finset.Icc 1 M).filter (d ∣ ·) = (Finset.Icc 1 (M / d)).image (d * ·) := by
  ext h
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  constructor
  · rintro ⟨⟨hh1, hhM⟩, ⟨m, rfl⟩⟩
    have hm1 : 1 ≤ m := by
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hh1
      · omega
    exact ⟨m, ⟨hm1, (Nat.le_div_iff_mul_le hd).mpr (mul_comm d m ▸ hhM)⟩, rfl⟩
  · rintro ⟨m, ⟨hm1, hmM⟩, rfl⟩
    exact ⟨⟨Nat.mul_pos hd hm1, mul_comm d m ▸ (Nat.le_div_iff_mul_le hd).mp hmM⟩,
      dvd_mul_right d m⟩

private lemma gcd_le_sum_divisors {r : ℕ} (hr : 1 ≤ r) (h : ℕ) :
    (Nat.gcd r h : ℝ) ≤ ∑ d ∈ r.divisors, if d ∣ h then (d : ℝ) else 0 := by
  have hr0 : r ≠ 0 := by omega
  have hg_mem : Nat.gcd r h ∈ r.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left r h, hr0⟩
  have hsingle := Finset.single_le_sum
    (f := fun d : ℕ ↦ if d ∣ h then (d : ℝ) else 0)
    (fun d _ ↦ by split_ifs <;> positivity) hg_mem
  simpa [Nat.gcd_dvd_right r h] using hsingle

private lemma sum_Icc_gcd_le_card_divisors_mul {r : ℕ} (hr : 1 ≤ r) (M : ℕ) :
    (∑ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ)) ≤ (r.divisors.card : ℝ) * (M : ℝ) := by
  calc (∑ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ))
      ≤ ∑ h ∈ Finset.Icc 1 M, ∑ d ∈ r.divisors, if d ∣ h then (d : ℝ) else 0 :=
        Finset.sum_le_sum fun h _ ↦ gcd_le_sum_divisors hr h
    _ = ∑ d ∈ r.divisors, ∑ h ∈ Finset.Icc 1 M, if d ∣ h then (d : ℝ) else 0 := Finset.sum_comm
    _ ≤ ∑ _d ∈ r.divisors, (M : ℝ) := by
        refine Finset.sum_le_sum fun d hd ↦ ?_
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        rw [← Finset.sum_filter, filter_dvd_Icc_eq_image_mul hd_pos M,
          Finset.sum_image (fun _ _ _ _ h_eq ↦ mul_right_injective₀ hd_pos.ne' h_eq),
          Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
        have hmul : (M / d : ℕ) * d ≤ M := Nat.div_mul_le_self M d
        exact_mod_cast hmul
    _ = (r.divisors.card : ℝ) * (M : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]

/-- Divisor-gcd reciprocal sum bound (`\label{L72}`, lines 871–886): for $K \ge 0$, $H \ge 1$,
and $r \ge 1$,
$\sum_{1 \le h \le H} \frac{\gcd(r, h)}{1 + K h} \le 3 \tau(r) (1 + \log H) H (1 + K H)^{-1}$. -/
theorem sum_Icc_gcd_div_one_add_le {K H : ℝ} (hK : 0 ≤ K) (hH : 1 ≤ H) {r : ℕ} (hr : 1 ≤ r) :
    ∑ h ∈ Finset.Icc 1 ⌊H⌋₊, (Nat.gcd r h : ℝ) / (1 + K * (h : ℝ)) ≤
      3 * (r.divisors.card : ℝ) * (1 + Real.log H) * H / (1 + K * H) := by
  have hHp : 0 < H := zero_lt_one.trans_le hH
  have hlogH : 0 ≤ Real.log H := Real.log_nonneg hH
  have h1log : 1 ≤ 1 + Real.log H := by linarith
  have hden_pos : 0 < 1 + K * H := by positivity
  set M : ℕ := ⌊H⌋₊
  have hM_le : (M : ℝ) ≤ H := Nat.floor_le hHp.le
  rcases le_or_gt (K * H) 1 with hKH | hKH
  · have hsum_le :
        (∑ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ) / (1 + K * (h : ℝ))) ≤
          (r.divisors.card : ℝ) * H := by
      calc (∑ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ) / (1 + K * (h : ℝ)))
          ≤ ∑ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ) := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            exact div_le_self (Nat.cast_nonneg _)
              (by linarith [mul_nonneg hK (Nat.cast_nonneg (α := ℝ) h)])
        _ ≤ (r.divisors.card : ℝ) * (M : ℝ) := sum_Icc_gcd_le_card_divisors_mul hr M
        _ ≤ (r.divisors.card : ℝ) * H :=
            mul_le_mul_of_nonneg_left hM_le (Nat.cast_nonneg _)
    have hscale : 1 ≤ 3 * (1 + Real.log H) / (1 + K * H) := by
      rw [one_le_div hden_pos]
      linarith
    calc (∑ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ) / (1 + K * (h : ℝ)))
        ≤ ((r.divisors.card : ℝ) * H) * 1 := by linarith
      _ ≤ ((r.divisors.card : ℝ) * H) * (3 * (1 + Real.log H) / (1 + K * H)) :=
          mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = 3 * (r.divisors.card : ℝ) * (1 + Real.log H) * H / (1 + K * H) := by ring
  · have hKp : 0 < K := by
      by_contra! hK0
      have : K = 0 := le_antisymm hK0 hK
      subst this
      linarith
    have hswap :
        (∑ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ) / (1 + K * (h : ℝ))) ≤
          ∑ d ∈ r.divisors, ∑ m ∈ Finset.Icc 1 (M / d),
            (d : ℝ) / (1 + K * (d : ℝ) * (m : ℝ)) := by
      calc (∑ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ) / (1 + K * (h : ℝ)))
          ≤ ∑ h ∈ Finset.Icc 1 M, ∑ d ∈ r.divisors,
              if d ∣ h then (d : ℝ) / (1 + K * (h : ℝ)) else 0 := by
            refine Finset.sum_le_sum fun h _ ↦ ?_
            have h1 := div_le_div_of_nonneg_right (gcd_le_sum_divisors hr h)
              (by positivity : 0 ≤ 1 + K * (h : ℝ))
            rw [Finset.sum_div] at h1
            refine h1.trans_eq (Finset.sum_congr rfl fun d _ ↦ ?_)
            split_ifs <;> simp
        _ = ∑ d ∈ r.divisors, ∑ h ∈ Finset.Icc 1 M,
              if d ∣ h then (d : ℝ) / (1 + K * (h : ℝ)) else 0 := Finset.sum_comm
        _ = ∑ d ∈ r.divisors, ∑ m ∈ Finset.Icc 1 (M / d),
              (d : ℝ) / (1 + K * (d : ℝ) * (m : ℝ)) := by
            refine Finset.sum_congr rfl fun d hd ↦ ?_
            have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
            rw [← Finset.sum_filter, filter_dvd_Icc_eq_image_mul hd_pos M,
              Finset.sum_image (fun _ _ _ _ h_eq ↦ mul_right_injective₀ hd_pos.ne' h_eq)]
            refine Finset.sum_congr rfl fun m _ ↦ ?_
            push_cast
            ring
    have hinner_d : ∀ d ∈ r.divisors,
        (∑ m ∈ Finset.Icc 1 (M / d), (d : ℝ) / (1 + K * (d : ℝ) * (m : ℝ))) ≤
          (1 + Real.log H) / K := by
      intro d hd
      have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
      have hdp : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      rcases Nat.eq_zero_or_pos (M / d) with hMd0 | hMd1
      · rw [hMd0, Finset.Icc_eq_empty (by omega : ¬ 1 ≤ 0), Finset.sum_empty]
        positivity
      · have hsplit : Finset.Icc 1 (M / d) = insert 1 (Finset.Icc 2 (M / d)) := by
          ext m
          simp only [Finset.mem_Icc, Finset.mem_insert]
          omega
        rw [hsplit, Finset.sum_insert (by simp)]
        have hm1 : (d : ℝ) / (1 + K * (d : ℝ) * (1 : ℕ)) ≤ 1 / K := by
          rw [div_le_div_iff₀ (by positivity) hKp]
          push_cast
          nlinarith
        have htail :
            (∑ m ∈ Finset.Icc 2 (M / d), (d : ℝ) / (1 + K * (d : ℝ) * (m : ℝ))) ≤
              Real.log H / K := by
          have h1 :
              (∑ m ∈ Finset.Icc 2 (M / d), (d : ℝ) / (1 + K * (d : ℝ) * (m : ℝ))) ≤
                (1 / K) * ∑ m ∈ Finset.Icc 2 (M / d), (m : ℝ)⁻¹ := by
            rw [Finset.mul_sum]
            refine Finset.sum_le_sum fun m hm ↦ ?_
            have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr (by have := (Finset.mem_Icc.mp hm).1; omega)
            rw [div_le_iff₀ (by positivity)]
            have hmul : (1 / K) * (m : ℝ)⁻¹ * (1 + K * (d : ℝ) * (m : ℝ)) =
                (1 / K) * (m : ℝ)⁻¹ + (d : ℝ) := by
              field_simp [hKp.ne', hmp.ne']
            linarith [show 0 ≤ (1 / K) * (m : ℝ)⁻¹ by positivity]
          have hharm_sub : (∑ m ∈ Finset.Icc 2 (M / d), (m : ℝ)⁻¹) ≤ Real.log H := by
            have hharm := Nat.sum_Icc_inv_le_log_add_one hMd1
            rw [hsplit, Finset.sum_insert (by simp)] at hharm
            simp only [Nat.cast_one, inv_one] at hharm
            have hMd_le_H : ((M / d : ℕ) : ℝ) ≤ H :=
              (Nat.cast_le.mpr (Nat.div_le_self M d)).trans hM_le
            have hlog_le : Real.log ((M / d : ℕ) : ℝ) ≤ Real.log H :=
              Real.log_le_log (Nat.cast_pos.mpr hMd1) hMd_le_H
            linarith
          calc (∑ m ∈ Finset.Icc 2 (M / d), (d : ℝ) / (1 + K * (d : ℝ) * (m : ℝ)))
              ≤ (1 / K) * ∑ m ∈ Finset.Icc 2 (M / d), (m : ℝ)⁻¹ := h1
            _ ≤ (1 / K) * Real.log H := mul_le_mul_of_nonneg_left hharm_sub (by positivity)
            _ = Real.log H / K := by ring
        linarith [show 1 / K + Real.log H / K = (1 + Real.log H) / K by ring]
    have hK_le : 1 / K ≤ 3 * H / (1 + K * H) := by
      rw [div_le_div_iff₀ hKp hden_pos]
      nlinarith
    calc (∑ h ∈ Finset.Icc 1 M, (Nat.gcd r h : ℝ) / (1 + K * (h : ℝ)))
        ≤ ∑ d ∈ r.divisors, ∑ m ∈ Finset.Icc 1 (M / d),
            (d : ℝ) / (1 + K * (d : ℝ) * (m : ℝ)) := hswap
      _ ≤ ∑ _d ∈ r.divisors, (1 + Real.log H) / K := Finset.sum_le_sum hinner_d
      _ = ((r.divisors.card : ℝ) * (1 + Real.log H)) * (1 / K) := by
          rw [Finset.sum_const, nsmul_eq_mul]
          ring
      _ ≤ ((r.divisors.card : ℝ) * (1 + Real.log H)) * (3 * H / (1 + K * H)) :=
          mul_le_mul_of_nonneg_left hK_le (by positivity)
      _ = 3 * (r.divisors.card : ℝ) * (1 + Real.log H) * H / (1 + K * H) := by ring

/-! ### Coprime-divisor reciprocal sum (`\eqref{72}`) -/

/-- Coprime part $d_q = d / \gcd(d, q)$ of a natural number $d$ relative to $q$ (line 823). -/
def coprimePart (d q : ℕ) : ℕ :=
  d / Nat.gcd d q

/-- Definitional equality for `coprimePart`. -/
theorem coprimePart_def (d q : ℕ) : coprimePart d q = d / Nat.gcd d q := rfl

/-- Factoring identity $d_q \cdot \gcd(d, q) = d$ (line 823). -/
theorem coprimePart_mul_gcd (d q : ℕ) : coprimePart d q * Nat.gcd d q = d :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left d q)

/-- Divisor-coprime reciprocal sum bound (`\eqref{72}`, line 830): for $w \ge 1$, $q \ge 1$,
$P \ge 1$, and $\varepsilon > 0$,
$\sum_{\substack{d \mid w \\ \mu^2(d) = 1,\, d \le \sqrt{P}}} \frac{\gcd(d, q)}{d}
  \le C_{\mathrm{div}}(\varepsilon)\, q^\varepsilon (\log P + 1)$. -/
theorem sum_divisors_inv_coprimePart_le {w q : ℕ} (hw : 1 ≤ w) (hq : 1 ≤ q) {P : ℝ}
    (hP : 1 ≤ P) {ε : ℝ} (hε : 0 < ε) :
    ∑ d ∈ w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧ ((d : ℕ) : ℝ) ≤ Real.sqrt P),
      (Nat.gcd d q : ℝ) / (d : ℝ) ≤
        Nat.divisorRpowBoundConst ε * (q : ℝ) ^ ε * (Real.log P + 1) := by
  have hw0 : w ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  have hPp : 0 < P := zero_lt_one.trans_le hP
  set S := w.divisors.filter (fun d : ℕ ↦ Squarefree d ∧ ((d : ℕ) : ℝ) ≤ Real.sqrt P)
  set M : ℕ := ⌊P⌋₊
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr hP
  have hM_le : (M : ℝ) ≤ P := Nat.floor_le hPp.le
  let f : ℕ → ℕ × ℕ := fun d ↦ (Nat.gcd d q, coprimePart d q)
  have hrew :
      (∑ d ∈ S, (Nat.gcd d q : ℝ) / (d : ℝ)) =
        ∑ d ∈ S, ((coprimePart d q : ℝ))⁻¹ := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    dsimp [S] at hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
    have hg_pos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd_pos
    have hm_pos : 0 < coprimePart d q := by
      have hprod := coprimePart_mul_gcd d q
      by_contra! hm0
      have : coprimePart d q = 0 := by omega
      rw [this, zero_mul] at hprod
      omega
    have hd_cast : (d : ℝ) = (coprimePart d q : ℝ) * (Nat.gcd d q : ℝ) := by
      exact_mod_cast (coprimePart_mul_gcd d q).symm
    rw [hd_cast]
    have hg_ne : (Nat.gcd d q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hg_pos).ne'
    have hm_ne : (coprimePart d q : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm_pos).ne'
    field_simp [hg_ne, hm_ne]
  have hinj : Set.InjOn f (S : Set ℕ) := by
    intro d₁ _ d₂ _ h_eq
    have hg_eq : Nat.gcd d₁ q = Nat.gcd d₂ q := congrArg Prod.fst h_eq
    have hm_eq : coprimePart d₁ q = coprimePart d₂ q := congrArg Prod.snd h_eq
    rw [← coprimePart_mul_gcd d₁ q, ← coprimePart_mul_gcd d₂ q, hm_eq, hg_eq]
  have hsub : S.image f ⊆ q.divisors ×ˢ Finset.Icc 1 M := by
    intro p hp
    rcases Finset.mem_image.mp hp with ⟨d, hd, rfl⟩
    dsimp [S] at hd
    rw [Finset.mem_filter] at hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd.1
    have hg_pos : 0 < Nat.gcd d q := Nat.gcd_pos_of_pos_left q hd_pos
    have hm_pos : 0 < coprimePart d q := by
      have hprod := coprimePart_mul_gcd d q
      by_contra! hm0
      have : coprimePart d q = 0 := by omega
      rw [this, zero_mul] at hprod
      omega
    have hm_le_d : coprimePart d q ≤ d := Nat.div_le_self d (Nat.gcd d q)
    have hsqrt_le : Real.sqrt P ≤ P := by
      rw [Real.sqrt_le_iff]
      exact ⟨hPp.le, by nlinarith⟩
    have hm_le_M : coprimePart d q ≤ M :=
      Nat.le_floor ((Nat.cast_le.mpr hm_le_d).trans (hd.2.2.trans hsqrt_le))
    exact Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right d q, hq0⟩,
      Finset.mem_Icc.mpr ⟨hm_pos, hm_le_M⟩⟩
  have hdiv_pos := Nat.divisorRpowBoundConst_pos hε
  have hsum_img : ∑ p ∈ S.image f, (p.2 : ℝ)⁻¹ = ∑ d ∈ S, ((coprimePart d q : ℝ))⁻¹ :=
    Finset.sum_image hinj
  rw [hrew, ← hsum_img]
  calc (∑ p ∈ S.image f, (p.2 : ℝ)⁻¹)
      ≤ ∑ p ∈ q.divisors ×ˢ Finset.Icc 1 M, (p.2 : ℝ)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    _ = (q.divisors.card : ℝ) * ∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹ := by
        rw [Finset.sum_product]
        simp only [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (Nat.divisorRpowBoundConst ε * (q : ℝ) ^ ε) * (Real.log P + 1) := by
        have h1 := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hε q
        have h2 : (∑ m ∈ Finset.Icc 1 M, (m : ℝ)⁻¹) ≤ Real.log P + 1 := by
          have hlog_le : Real.log (M : ℝ) ≤ Real.log P :=
            Real.log_le_log (Nat.cast_pos.mpr hM1) hM_le
          linarith [Nat.sum_Icc_inv_le_log_add_one hM1]
        exact mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = Nat.divisorRpowBoundConst ε * (q : ℝ) ^ ε * (Real.log P + 1) := by ring

end Papers.arxiv_2409_16795
