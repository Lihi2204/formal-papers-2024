module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siki Wang, Helen Wong, "Fast Algorithm for
   Multiplication on the Skein Algebra of One-hole Torus", arXiv:2405.20159v2,
   https://arxiv.org/abs/2405.20159, DOI: https://doi.org/10.1080/10586458.2025.2483946.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_20159.MulticurveBasis

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fast Multicurve Multiplication on the One-Hole Torus (Theorem 1.1)

This module formalizes the polynomial-time multicurve multiplication algorithm `multicurveMulM` on
the Kauffman bracket skein algebra $K_A(\Sigma_{1,1})$ of the one-hole torus and proves Theorem 1.1
of Siki Wang and Helen Wong, *Fast Algorithm for Multiplication on the Skein Algebra of One-hole
Torus* (`arXiv:2405.20159v2`).

For two multicurves $m = \partial^{k_1} \binom{p}{q}$ and $m' = \partial^{k_2} \binom{r}{s}$:
* When $i(m, m') = |p s - r q| = 0$, the slopes are parallel on $\Sigma_{1,1}$ and the product is
  the single multicurve $\partial^{k_1 + k_2} \binom{p + r}{q + s}$, computed in $1$ operation.
* When $I = i(m, m') \ge 1$, `fastPreprocessSL2 p q r s` maps $(p, q)$ and $(r, s)$ to
  $(p_1, q_{1,\mathrm{full}}) = g_1 (D_0, q_1)$ and $(0, \pm g_2)$ in
  $\le 2 \lfloor \log_2(\min(|r|, |s|) + 1) \rfloor + 4$ Euclidean steps (with
  $I = g_1 g_2 D_0$, $0 \le q_1 < D_0$), `posEuclidGCDWithSteps` factors out $g_1$ with its steps
  explicitly charged, a single shared Algorithm 2 DP table up to $P_{\max} = g_1 D_0 \le I$ and
  one shared Algorithm 3 pass per Chebyshev summand compute the reduced product in
  $\mathcal{M}_T$-coordinates, `mtToMCoords` converts to $\mathcal{M}$-coordinates in $O(I^5)$
  operations, and `coordSL2M γ⁻¹` followed by `coordShiftPeripheral (k₁ + k₂)` produces the
  unique $\mathcal{M}$-basis coordinates of $m \cdot m'$ in at most $C \cdot I^6$ total
  operations.

## Main declarations

* `Papers.arxiv_2405_20159.slopeReducedTorusLinkMulMT`,
  `Papers.arxiv_2405_20159.evalSlope_slopeReducedTorusLinkMulMT`,
  `Papers.arxiv_2405_20159.reducedTorusLinkMulMT`,
  `Papers.arxiv_2405_20159.evalMT_reducedTorusLinkMulMT`,
  `Papers.arxiv_2405_20159.boundedMTCoords_reducedTorusLinkMulMT`,
  `Papers.arxiv_2405_20159.reducedTorusLinkMulOps`,
  `Papers.arxiv_2405_20159.reducedTorusLinkMulOps_le`:
  slope-grouped shared-table multiplication of $\binom{g_1 D_0}{g_1 q_1} \cdot \binom{0}{g_2}$
  in `SlopeCoords R` followed by `slopeToMTCoords`, exact correctness, coordinate bound, and
  $O(I^6)$ operation bound.
* `Papers.arxiv_2405_20159.multicurveMulM`,
  `Papers.arxiv_2405_20159.multicurveMulM_correct`,
  `Papers.arxiv_2405_20159.multicurveMulOps`,
  `Papers.arxiv_2405_20159.multicurveMulEuclidSteps`,
  `Papers.arxiv_2405_20159.multicurveMulOps_le_of_pos`,
  `Papers.arxiv_2405_20159.multicurveMulEuclidSteps_le`:
  fast multicurve multiplication algorithm in $\mathcal{M}$-coordinates, exact correctness, and
  explicit complexity bounds.
* `Papers.arxiv_2405_20159.theorem_algthm`,
  `Papers.arxiv_2405_20159.theorem_algthm_pos`:
  Theorem 1.1 and its homogeneous $O(i(m, m')^6)$ corollary for $i(m, m') \ge 1$.
-/

public section

namespace Papers.arxiv_2405_20159

open KnotTheory KnotTheory.PuncturedTorusSkein Matrix
open scoped MatrixGroups

variable {R : Type*} [CommRing R]

/-! ### 1. Shared-Table Reduced Torus-Link Multiplication -/

/-- Slope-grouped shared-table computation of $\binom{g_1 D_0}{g_1 q_1} \cdot \binom{0}{g_2}$
in `SlopeCoords R`, reusing one `slopeAlg2Table` up to $P_{\max} = g_1 D_0$ and one `slopeAlg3Run`
pass per Chebyshev index $j_1$. -/
noncomputable def slopeReducedTorusLinkMulMT (A : Rˣ) (σ : R →+* R) (D₀ q₁ g₁ g₂ : ℕ) :
    SlopeCoords R :=
  let Pmax : ℕ := g₁ * D₀
  let row (c m : ℕ) : SlopeCoords R := if c ≤ Pmax / 2 then slopeAlg2Table A σ c m else 0
  ∑ j₁ ∈ Finset.range (g₁ / 2 + 1),
    let a : ℕ := g₁ - 2 * j₁
    let pa : ℕ := a * D₀
    let qa : ℕ := a * q₁
    let qa2 : ℕ := min qa (pa - qa)
    ∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
      let b : ℕ := g₂ - 2 * j₂
      let coeff : R := (g₁.choose j₁ : R) * (g₂.choose j₂ : R)
      let term : SlopeCoords R :=
        if a = 0 then
          if b = 0 then Finsupp.single HalfPlane.zero (Polynomial.C 1)
          else slopeOfCurve 0 (b : ℤ)
        else if b = 0 then
          slopeOfCurve (pa : ℤ) (qa : ℤ)
        else
          let discHalf := (slopeAlg3Run A σ row pa qa2 b).1
          let disc := if qa2 = qa then discHalf else slopeOpp σ discHalf
          let det : ℤ := ((pa * b : ℕ) : ℤ)
          Polynomial.C (A ^ det : Rˣ).val • slopeOfCurve (pa : ℤ) ((qa : ℤ) + (b : ℤ)) +
            Polynomial.C (A ^ (-det) : Rˣ).val • slopeOfCurve (pa : ℤ) ((qa : ℤ) - (b : ℤ)) +
            slopeMulEta disc
      Polynomial.C coeff • term

/-- Shared-table $\mathcal{M}_T$-computation of $\binom{g_1 D_0}{g_1 q_1} \cdot \binom{0}{g_2}$
for $D_0 \ge 1$, $0 \le q_1 < D_0$, and $g_1, g_2 \in \mathbb{N}$, executing
`slopeReducedTorusLinkMulMT` on `SlopeCoords R` followed by `slopeToMTCoords`. -/
noncomputable def reducedTorusLinkMulMT (A : Rˣ) (σ : R →+* R) (D₀ q₁ g₁ g₂ : ℕ) : MTCoords R :=
  slopeToMTCoords (slopeReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂)

/-- Correctness of `slopeReducedTorusLinkMulMT`: evaluates to
`torusLink A (g₁ * D₀) (g₁ * q₁) * torusLink A 0 g₂` whenever $1 \le D_0$, $q_1 < D_0$, and
$\gcd(D_0, q_1) = 1$. -/
theorem evalSlope_slopeReducedTorusLinkMulMT {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {D₀ q₁ : ℕ} (hD₀ : 1 ≤ D₀) (hq₁ : q₁ < D₀) (htcop : Int.gcd (D₀ : ℤ) (q₁ : ℤ) = 1)
    (g₁ g₂ : ℕ) :
    evalSlope A (slopeReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂) =
      torusLink A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) * torusLink A 0 (g₂ : ℤ) := by
  have hl1 : torusLink (R := R) A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) =
      ∑ j₁ ∈ Finset.range (g₁ / 2 + 1),
        (g₁.choose j₁ : R) •
          torusCurvePrime A ((((g₁ - 2 * j₁) * D₀ : ℕ) : ℤ)) ((((g₁ - 2 * j₁) * q₁ : ℕ) : ℤ)) := by
    rcases eq_or_ne g₁ 0 with rfl | hg₁
    · simp
    · have hgcd : Int.gcd ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) = g₁ := by
        rw [Nat.cast_mul, Nat.cast_mul, Int.gcd_mul_left, htcop, mul_one, Int.natAbs_natCast]
      have hg₁Z : (g₁ : ℤ) ≠ 0 := by exact_mod_cast hg₁
      have h :=
        torusLink_eq_sum_torusCurvePrime (R := R) A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ)
      dsimp only at h
      rw [hgcd, show ((g₁ * D₀ : ℕ) : ℤ) / (g₁ : ℤ) = (D₀ : ℤ) by
            rw [Nat.cast_mul]; exact Int.mul_ediv_cancel_left _ hg₁Z,
          show ((g₁ * q₁ : ℕ) : ℤ) / (g₁ : ℤ) = (q₁ : ℤ) by
            rw [Nat.cast_mul]; exact Int.mul_ediv_cancel_left _ hg₁Z] at h
      refine h.trans (Finset.sum_congr rfl fun j₁ _ ↦ ?_)
      simp [Nat.cast_mul]
  have hl2 : torusLink (R := R) A 0 (g₂ : ℤ) =
      ∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
        (g₂.choose j₂ : R) • torusCurvePrime A 0 ((g₂ - 2 * j₂ : ℕ) : ℤ) := by
    rcases eq_or_ne g₂ 0 with rfl | hg₂
    · simp
    · have hgcd : Int.gcd (0 : ℤ) (g₂ : ℤ) = g₂ := by simp
      have hg₂Z : (g₂ : ℤ) ≠ 0 := by exact_mod_cast hg₂
      have h := torusLink_eq_sum_torusCurvePrime (R := R) A 0 (g₂ : ℤ)
      dsimp only at h
      rw [hgcd, Int.zero_ediv, Int.ediv_self hg₂Z] at h
      refine h.trans (Finset.sum_congr rfl fun j₂ _ ↦ ?_)
      simp
  rw [slopeReducedTorusLinkMulMT, evalSlope_finset_sum, hl1, hl2, Finset.sum_mul]
  set Pmax : ℕ := g₁ * D₀
  set row : ℕ → ℕ → SlopeCoords R := fun c m ↦ if c ≤ Pmax / 2 then slopeAlg2Table A σ c m else 0
  refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
  rw [evalSlope_finset_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  set a : ℕ := g₁ - 2 * j₁
  set b : ℕ := g₂ - 2 * j₂
  set pa : ℕ := a * D₀
  set qa : ℕ := a * q₁
  set qa2 : ℕ := min qa (pa - qa)
  rw [evalSlope_C_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  by_cases ha0 : a = 0
  · rw [ite_eq_left ha0]
    have hpa0 : pa = 0 := by dsimp [pa]; rw [ha0, zero_mul]
    have hqa0 : qa = 0 := by dsimp [qa]; rw [ha0, zero_mul]
    rw [hpa0, hqa0, Nat.cast_zero, torusCurvePrime_zero_zero, one_mul]
    by_cases hb0 : b = 0
    · rw [ite_eq_left hb0, hb0, evalSlope_single_C, mtBasisElem_zero_slope, pow_zero, one_smul,
        Nat.cast_zero, torusCurvePrime_zero_zero]
    · rw [ite_eq_right hb0, evalSlope_slopeOfCurve,
        torusCurvePrime_of_ne (Or.inr (by exact_mod_cast hb0))]
  · rw [ite_eq_right ha0]
    have hpa_pos : 0 < pa := Nat.mul_pos (Nat.pos_of_ne_zero ha0) hD₀
    have hqa_lt : qa < pa := Nat.mul_lt_mul_of_pos_left hq₁ (Nat.pos_of_ne_zero ha0)
    have hpa_le : pa ≤ Pmax := Nat.mul_le_mul_right D₀ (by dsimp [a]; omega)
    rw [torusCurvePrime_of_ne (Or.inl (by exact_mod_cast ne_of_gt hpa_pos))]
    by_cases hb0 : b = 0
    · rw [ite_eq_left hb0, hb0, evalSlope_slopeOfCurve, Nat.cast_zero, torusCurvePrime_zero_zero,
        mul_one]
    · rw [ite_eq_right hb0, torusCurvePrime_of_ne (Or.inr (by exact_mod_cast hb0))]
      have hrow : ∀ m ≤ pa, ∀ c : ℕ, 1 ≤ c → c ≤ m / 2 →
          evalSlope A (row c m) = discrepancy A m c 0 1 := by
        intro m hm c _ hcm
        have hcp : c ≤ Pmax / 2 := by omega
        dsimp only [row]; rw [ite_eq_left hcp]
        exact evalSlope_slopeAlg2Table hσA c m
      have hdiscHalf : evalSlope A (slopeAlg3Run A σ row pa qa2 b).1 =
          discrepancy A pa qa2 0 b :=
        evalSlope_slopeAlg3Run_fst hσA hrow qa2 b
      have hdisc : evalSlope A (if qa2 = qa then (slopeAlg3Run A σ row pa qa2 b).1
          else slopeOpp σ (slopeAlg3Run A σ row pa qa2 b).1) = discrepancy A pa qa 0 b := by
        by_cases hqq : qa2 = qa
        · rw [ite_eq_left hqq, hdiscHalf, hqq]
        · rw [ite_eq_right hqq, evalSlope_slopeOpp σ hσA, hdiscHalf, opp_discrepancy_s σ hσA]
          have hqa2_eq : qa2 = pa - qa := by dsimp [qa2]; omega
          rw [hqa2_eq, show (pa : ℤ) - ((pa - qa : ℕ) : ℤ) = (qa : ℤ) by omega]
      rw [evalSlope_add, evalSlope_add, evalSlope_C_smul, evalSlope_C_smul, evalSlope_slopeOfCurve,
        evalSlope_slopeOfCurve, evalSlope_slopeMulEta, hdisc,
        torusCurve_mul_eq_add_eta_mul_discrepancy A (pa : ℤ) (qa : ℤ) 0 (b : ℤ)]
      simp only [zero_mul, sub_zero, add_zero, Units.smul_def, Nat.cast_mul]

/-- Correctness of `reducedTorusLinkMulMT`: evaluates to
`torusLink A (g₁ * D₀) (g₁ * q₁) * torusLink A 0 g₂` whenever $1 \le D_0$, $q_1 < D_0$, and
$\gcd(D_0, q_1) = 1$. -/
theorem evalMT_reducedTorusLinkMulMT {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {D₀ q₁ : ℕ} (hD₀ : 1 ≤ D₀) (hq₁ : q₁ < D₀) (htcop : Int.gcd (D₀ : ℤ) (q₁ : ℤ) = 1)
    (g₁ g₂ : ℕ) :
    evalMT A (reducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂) =
      torusLink A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) * torusLink A 0 (g₂ : ℤ) := by
  rw [reducedTorusLinkMulMT, evalMT_slopeToMTCoords]
  exact evalSlope_slopeReducedTorusLinkMulMT hσA hD₀ hq₁ htcop g₁ g₂

/-- Tight coordinate bound `BoundedMTCoords (g₁ * D₀) (g₁ * q₁ + g₂)` for
`reducedTorusLinkMulMT`. -/
theorem boundedMTCoords_reducedTorusLinkMulMT {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {D₀ q₁ : ℕ} (hD₀ : 1 ≤ D₀) (hq₁ : q₁ < D₀) (htcop : Int.gcd (D₀ : ℤ) (q₁ : ℤ) = 1)
    (g₁ g₂ : ℕ) :
    BoundedMTCoords (g₁ * D₀) (g₁ * q₁ + g₂) (reducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂) := by
  rw [boundedMTCoords_iff_mem_coordSpan A, evalMT_reducedTorusLinkMulMT hσA hD₀ hq₁ htcop]
  have hm := coordSpan_mul A
    (torusLink_mem_coordSpan A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ))
    (torusLink_mem_coordSpan A 0 (g₂ : ℤ))
  exact coordSpan_mono A (by simp [Int.natAbs_mul]) (by simp [Int.natAbs_mul]) hm

/-- Total slope-term operation count of `reducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂`: one shared
`slopeAlg2Table` DP table, one shared `slopeAlg3Run` loop per `j₁` with `a ≥ 1`, any `slopeOpp`
pass when `qa2 ≠ qa`, assembling the `(j₁, j₂)` linear combinations, and the final `slopeToMTCoords`
expansion. -/
noncomputable def reducedTorusLinkMulOps (A : Rˣ) (σ : R →+* R) (D₀ q₁ g₁ g₂ : ℕ) : ℕ :=
  let Pmax : ℕ := g₁ * D₀
  let Qmax : ℕ := Pmax / 2
  let row (c m : ℕ) : SlopeCoords R := if c ≤ Qmax then slopeAlg2Table A σ c m else 0
  let cRedSlope := slopeReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂
  alg2TableOps A σ (max Pmax (Qmax + 2)) Qmax +
    (∑ j₁ ∈ Finset.range (g₁ / 2 + 1),
      ((if g₁ - 2 * j₁ = 0 then 0
        else alg3LoopOps A σ ((g₁ - 2 * j₁) * D₀)
          (min ((g₁ - 2 * j₁) * q₁) ((g₁ - 2 * j₁) * D₀ - (g₁ - 2 * j₁) * q₁)) g₂) +
        ∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
          let a := g₁ - 2 * j₁; let b := g₂ - 2 * j₂
          let pa := a * D₀; let qa := a * q₁; let qa2 := min qa (pa - qa)
          if a = 0 ∨ b = 0 then 2
          else
            let discHalf := (slopeAlg3Run A σ row pa qa2 b).1
            let oppOps := if qa2 = qa then 0 else discHalf.support.card + 1
            discHalf.support.card + oppOps + 3)) +
    cRedSlope.support.card * (min Pmax (g₁ * q₁ + g₂) + 1) + 1

/-- Explicit $O(I^6)$ bound on `reducedTorusLinkMulOps` whenever $g_1 g_2 D_0 = I \ge 1$. -/
theorem reducedTorusLinkMulOps_le {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    {D₀ q₁ g₁ g₂ I : ℕ} (hD₀ : 1 ≤ D₀) (hq₁ : q₁ < D₀)
    (htcop : Int.gcd (D₀ : ℤ) (q₁ : ℤ) = 1) (hg₁ : 1 ≤ g₁) (hg₂ : 1 ≤ g₂)
    (hI_eq : g₁ * g₂ * D₀ = I) :
    reducedTorusLinkMulOps A σ D₀ q₁ g₁ g₂ ≤ 12500 * I ^ 6 := by
  have hI : 1 ≤ I := by rw [← hI_eq]; exact Nat.mul_pos (Nat.mul_pos hg₁ hg₂) hD₀
  have hg₁D₀_le : g₁ * D₀ ≤ I := by
    rw [← hI_eq, mul_right_comm]; exact Nat.le_mul_of_pos_right _ hg₂
  have hg₁g₂_le : g₁ * g₂ ≤ I := by rw [← hI_eq]; exact Nat.le_mul_of_pos_right _ hD₀
  have hg₂_le : g₂ ≤ I := by
    have : 1 ≤ g₁ * D₀ := Nat.mul_pos hg₁ hD₀
    rw [← hI_eq, mul_right_comm, mul_comm]; exact Nat.le_mul_of_pos_right _ this
  rw [reducedTorusLinkMulOps]
  set Pmax : ℕ := g₁ * D₀
  set Qmax : ℕ := Pmax / 2
  set row : ℕ → ℕ → SlopeCoords R := fun c m ↦ if c ≤ Qmax then slopeAlg2Table A σ c m else 0
  have htab : alg2TableOps A σ (max Pmax (Qmax + 2)) Qmax ≤ 9504 * I ^ 6 := by
    have hP : max Pmax (Qmax + 2) + 1 ≤ 3 * I := by omega
    have hQ : Qmax + 1 ≤ 2 * I := by omega
    have hPQ3 : (max Pmax (Qmax + 2) + 1) ^ 3 * (Qmax + 1) ^ 3 ≤ 216 * I ^ 6 :=
      (Nat.mul_le_mul (Nat.pow_le_pow_left hP 3) (Nat.pow_le_pow_left hQ 3)).trans
        (by ring_nf; rfl)
    calc alg2TableOps A σ (max Pmax (Qmax + 2)) Qmax
        ≤ 44 * ((max Pmax (Qmax + 2) + 1) ^ 3 * (Qmax + 1) ^ 3) := by
          simpa [mul_assoc] using alg2TableOps_le hσA (max Pmax (Qmax + 2)) Qmax
      _ ≤ 44 * (216 * I ^ 6) := Nat.mul_le_mul_left 44 hPQ3
      _ = 9504 * I ^ 6 := by ring
  have hj₁_term : ∀ j₁ ∈ Finset.range (g₁ / 2 + 1),
      ((if g₁ - 2 * j₁ = 0 then 0
        else alg3LoopOps A σ ((g₁ - 2 * j₁) * D₀)
          (min ((g₁ - 2 * j₁) * q₁) ((g₁ - 2 * j₁) * D₀ - (g₁ - 2 * j₁) * q₁)) g₂) +
        ∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
          let a := g₁ - 2 * j₁; let b := g₂ - 2 * j₂
          let pa := a * D₀; let qa := a * q₁; let qa2 := min qa (pa - qa)
          if a = 0 ∨ b = 0 then 2
          else
            let discHalf := (slopeAlg3Run A σ row pa qa2 b).1
            let oppOps := if qa2 = qa then 0 else discHalf.support.card + 1
            discHalf.support.card + oppOps + 3) ≤
      408 * I ^ 4 * (g₂ + 1) := by
    intro j₁ _
    set a : ℕ := g₁ - 2 * j₁
    set pa : ℕ := a * D₀
    set qa : ℕ := a * q₁
    set qa2 : ℕ := min qa (pa - qa)
    have hpa_Pmax : pa ≤ Pmax := Nat.mul_le_mul_right D₀ (by dsimp [a]; omega)
    have hpa_le : pa ≤ I := hpa_Pmax.trans hg₁D₀_le
    have hqa2_le : qa2 ≤ pa := by dsimp [qa2]; omega
    have hloop : (if a = 0 then 0 else alg3LoopOps A σ pa qa2 g₂) ≤
        384 * I ^ 4 * (g₂ + 1) := by
      by_cases ha0 : a = 0
      · rw [ite_eq_left ha0]; exact Nat.zero_le _
      · rw [ite_eq_right ha0]
        have hpa1 : pa + 1 ≤ 2 * I := by omega
        have hpag : pa + g₂ + 1 ≤ 3 * I := by omega
        have hprod : (pa + 1) ^ 3 * (pa + g₂ + 1) ≤ 24 * I ^ 4 :=
          (Nat.mul_le_mul (Nat.pow_le_pow_left hpa1 3) hpag).trans (by ring_nf; rfl)
        calc alg3LoopOps A σ pa qa2 g₂
            ≤ 16 * (pa + 1) ^ 3 * (g₂ + 1) * (pa + g₂ + 1) := alg3LoopOps_le hσA hqa2_le g₂
          _ = 16 * ((pa + 1) ^ 3 * (pa + g₂ + 1)) * (g₂ + 1) := by ring
          _ ≤ 16 * (24 * I ^ 4) * (g₂ + 1) :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 16 hprod)
          _ = 384 * I ^ 4 * (g₂ + 1) := by ring
    have hj₂_term : ∀ j₂ ∈ Finset.range (g₂ / 2 + 1),
        (let b := g₂ - 2 * j₂
         if a = 0 ∨ b = 0 then 2
         else
           let discHalf := (slopeAlg3Run A σ row pa qa2 b).1
           let oppOps := if qa2 = qa then 0 else discHalf.support.card + 1
           discHalf.support.card + oppOps + 3) ≤ 24 * I ^ 2 := by
      intro j₂ _
      dsimp only
      set b : ℕ := g₂ - 2 * j₂
      have hb_le : b ≤ I := (by dsimp [b]; omega : b ≤ g₂).trans hg₂_le
      have hI2_pos : 1 ≤ I ^ 2 := Nat.one_le_pow 2 I hI
      by_cases hab : a = 0 ∨ b = 0
      · rw [ite_eq_left hab]; omega
      · rw [ite_eq_right hab]
        have hrow : ∀ m ≤ pa, ∀ c : ℕ, 1 ≤ c → c ≤ m / 2 →
            evalSlope A (row c m) = discrepancy A m c 0 1 := by
          intro m hm c _ hcm
          have hcp : c ≤ Qmax := by dsimp [Qmax]; omega
          dsimp only [row]; rw [ite_eq_left hcp]
          exact evalSlope_slopeAlg2Table hσA c m
        have hbd0 : BoundedSlopeCoords (pa - 2) (qa2 + b - 1)
            (slopeAlg3Run A σ row pa qa2 b).1 := by
          rw [boundedSlopeCoords_iff_mem_coordSpan A, evalSlope_slopeAlg3Run_fst hσA hrow]
          exact discrepancy_mem_coordSpan_0_s A pa qa2 b
        have hbd : BoundedSlopeCoords I (2 * I) (slopeAlg3Run A σ row pa qa2 b).1 :=
          boundedSlopeCoords_mono (by omega) (by omega) hbd0
        have hcard := card_support_boundedSlopeCoords_le hbd
        have hcard' : (I + 1) * (2 * (2 * I) + 1) ≤ 10 * I ^ 2 := by
          have h1 : I + 1 ≤ 2 * I := by omega
          have h2 : 2 * (2 * I) + 1 ≤ 5 * I := by omega
          exact (Nat.mul_le_mul h1 h2).trans (by ring_nf; rfl)
        set dCard := (slopeAlg3Run A σ row pa qa2 b).1.support.card
        have hopp : (if qa2 = qa then 0 else dCard + 1) ≤ dCard + 1 := by
          split_ifs <;> omega
        omega
    have hj₂_sum : (∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
        (let b := g₂ - 2 * j₂
         if a = 0 ∨ b = 0 then 2
         else
           let discHalf := (slopeAlg3Run A σ row pa qa2 b).1
           let oppOps := if qa2 = qa then 0 else discHalf.support.card + 1
           discHalf.support.card + oppOps + 3)) ≤
        24 * I ^ 4 * (g₂ + 1) := by
      have hg2_div : g₂ / 2 + 1 ≤ g₂ + 1 := by omega
      have hI2_le_I4 : I ^ 2 ≤ I ^ 4 := Nat.pow_le_pow_right hI (by omega)
      calc ∑ j₂ ∈ Finset.range (g₂ / 2 + 1), _
          ≤ ∑ _j₂ ∈ Finset.range (g₂ / 2 + 1), (24 * I ^ 2) := Finset.sum_le_sum hj₂_term
        _ = (g₂ / 2 + 1) * (24 * I ^ 2) := by simp
        _ ≤ (g₂ + 1) * (24 * I ^ 4) :=
            Nat.mul_le_mul hg2_div (Nat.mul_le_mul_left 24 hI2_le_I4)
        _ = 24 * I ^ 4 * (g₂ + 1) := by ring
    exact (add_le_add hloop hj₂_sum).trans (by ring_nf; rfl)
  have hj₁_sum : (∑ j₁ ∈ Finset.range (g₁ / 2 + 1),
      ((if g₁ - 2 * j₁ = 0 then 0
        else alg3LoopOps A σ ((g₁ - 2 * j₁) * D₀)
          (min ((g₁ - 2 * j₁) * q₁) ((g₁ - 2 * j₁) * D₀ - (g₁ - 2 * j₁) * q₁)) g₂) +
        ∑ j₂ ∈ Finset.range (g₂ / 2 + 1),
          let a := g₁ - 2 * j₁; let b := g₂ - 2 * j₂
          let pa := a * D₀; let qa := a * q₁; let qa2 := min qa (pa - qa)
          if a = 0 ∨ b = 0 then 2
          else
            let discHalf := (slopeAlg3Run A σ row pa qa2 b).1
            let oppOps := if qa2 = qa then 0 else discHalf.support.card + 1
            discHalf.support.card + oppOps + 3)) ≤
      1632 * I ^ 6 := by
    have hg12_prod : (g₁ / 2 + 1) * (g₂ + 1) ≤ 4 * I := by
      have h1 : g₁ / 2 + 1 ≤ 2 * g₁ := by omega
      have h2 : g₂ + 1 ≤ 2 * g₂ := by omega
      calc (g₁ / 2 + 1) * (g₂ + 1)
          ≤ (2 * g₁) * (2 * g₂) := Nat.mul_le_mul h1 h2
        _ = 4 * (g₁ * g₂) := by ring
        _ ≤ 4 * I := Nat.mul_le_mul_left 4 hg₁g₂_le
    calc ∑ j₁ ∈ Finset.range (g₁ / 2 + 1), _
        ≤ ∑ _j₁ ∈ Finset.range (g₁ / 2 + 1), (408 * I ^ 4 * (g₂ + 1)) :=
          Finset.sum_le_sum hj₁_term
      _ = 408 * I ^ 4 * ((g₁ / 2 + 1) * (g₂ + 1)) := by simp; ring
      _ ≤ 408 * I ^ 4 * (4 * I) := Nat.mul_le_mul_left _ hg12_prod
      _ = 1632 * I ^ 5 := by ring
      _ ≤ 1632 * I ^ 6 := Nat.mul_le_mul_left 1632 (Nat.pow_le_pow_right hI (by omega))
  have hexpand : (slopeReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂).support.card *
      (min Pmax (g₁ * q₁ + g₂) + 1) + 1 ≤ 30 * I ^ 6 := by
    have hbd0 : BoundedMTCoords (g₁ * D₀) (g₁ * q₁ + g₂)
        (reducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂) :=
      boundedMTCoords_reducedTorusLinkMulMT hσA hD₀ hq₁ htcop g₁ g₂
    rw [reducedTorusLinkMulMT, ← boundedSlopeCoords_iff_boundedMTCoords] at hbd0
    have hbd : BoundedSlopeCoords I (2 * I) (slopeReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂) := by
      have hq₁_le : g₁ * q₁ ≤ I := (Nat.mul_le_mul_left g₁ (le_of_lt hq₁)).trans hg₁D₀_le
      exact boundedSlopeCoords_mono (by omega) (by omega) hbd0
    have hcard := card_support_boundedSlopeCoords_le hbd
    have h1 : I + 1 ≤ 2 * I := by omega
    have h2 : 2 * (2 * I) + 1 ≤ 5 * I := by omega
    have hcard_le : (slopeReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂).support.card ≤ 10 * I ^ 2 :=
      hcard.trans ((Nat.mul_le_mul h1 h2).trans (by ring_nf; rfl))
    have h3 : min Pmax (g₁ * q₁ + g₂) + 1 ≤ 2 * I := by omega
    have hI6 : 1 ≤ I ^ 6 := Nat.one_le_pow 6 I hI
    have hI3_le : I ^ 3 ≤ I ^ 6 := Nat.pow_le_pow_right hI (by omega)
    have hprod : (slopeReducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂).support.card *
        (min Pmax (g₁ * q₁ + g₂) + 1) ≤ 20 * I ^ 3 :=
      (Nat.mul_le_mul hcard_le h3).trans (by ring_nf; rfl)
    have hprod6 : 20 * I ^ 3 ≤ 20 * I ^ 6 := Nat.mul_le_mul_left 20 hI3_le
    omega
  dsimp only
  linarith only [htab, hj₁_sum, hexpand]

/-! ### 2. Fast Multicurve Multiplication and Theorem 1.1 (L133--135) -/

/-- Fast algorithm for multiplying two multicurves $m, m' \in \mathcal{M}$ on the one-hole torus
$\Sigma_{1,1}$, returning the unique coordinate vector of $m \cdot m'$ in the multicurve basis
$\mathcal{M}$ (`MCoords R`). -/
noncomputable def multicurveMulM (A : Rˣ) (σ : R →+* R) (m m' : Multicurve) : MCoords R :=
  if m.intersectionNumber m' = 0 then
    Finsupp.single
      (m.peripheralCount + m'.peripheralCount,
       HalfPlane.toHalfPlane (m.slope.p + m'.slope.p) (m.slope.q + m'.slope.q)) 1
  else
    let p := m.slope.p
    let q := m.slope.q
    let r := m'.slope.p
    let s := m'.slope.q
    let γ := fastPreprocessSL2 p q r s
    let p₁ : ℕ :=
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
    let q₁Full : ℕ :=
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
    let g₂ : ℕ :=
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
    let g₁ : ℕ := (posEuclidGCDWithSteps p₁ q₁Full).1
    let D₀ : ℕ := p₁ / g₁
    let q₁ : ℕ := q₁Full / g₁
    let cRed := reducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂
    let mRed := mtToMCoords A cRed
    coordShiftPeripheral (m.peripheralCount + m'.peripheralCount) (coordSL2M γ⁻¹ mRed)

theorem multicurveMul_pos_invariants (A : Rˣ) {m m' : Multicurve}
    (hI0 : m.intersectionNumber m' ≠ 0) :
    let p := m.slope.p
    let q := m.slope.q
    let r := m'.slope.p
    let s := m'.slope.q
    let γ := fastPreprocessSL2 p q r s
    let p₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
    let q₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
    let s₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
    let p₁ : ℕ := p₁Z.natAbs
    let q₁Full : ℕ := q₁Z.natAbs
    let g₂ : ℕ := s₁Z.natAbs
    let g₁ : ℕ := (posEuclidGCDWithSteps p₁ q₁Full).1
    let D₀ : ℕ := p₁ / g₁
    let q₁ : ℕ := q₁Full / g₁
    1 ≤ g₁ ∧ 1 ≤ g₂ ∧ 1 ≤ D₀ ∧ q₁ < D₀ ∧
      g₁ * g₂ * D₀ = m.intersectionNumber m' ∧
      p₁ ≤ m.intersectionNumber m' ∧
      Int.gcd (D₀ : ℤ) (q₁ : ℤ) = 1 ∧
      sl2Act (R := R) A γ (torusLink A p q) =
        torusLink A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) ∧
      sl2Act (R := R) A γ (torusLink A r s) = torusLink A 0 (g₂ : ℤ) := by
  dsimp only
  set p := m.slope.p
  set q := m.slope.q
  set r := m'.slope.p
  set s := m'.slope.q
  have hspec := fastPreprocessSL2_spec (R := R) A p q r s
  dsimp only at hspec
  rcases hspec with ⟨hr₁, hp₁_nn, hq₁_range, _, hdet_prod, _⟩
  set γ := fastPreprocessSL2 p q r s
  set p₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q
  set q₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q
  set s₁Z := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s
  set p₁ : ℕ := p₁Z.natAbs
  set q₁Full : ℕ := q₁Z.natAbs
  set g₂ : ℕ := s₁Z.natAbs
  have hI_eq_prod : p₁ * g₂ = m.intersectionNumber m' := by
    rw [Multicurve.intersectionNumber_def]; exact hdet_prod
  have hp₁_pos : 1 ≤ p₁ := by
    by_contra h0; have hp0 : p₁ = 0 := by omega
    rw [hp0, zero_mul] at hI_eq_prod; exact hI0 hI_eq_prod.symm
  have hg₂_pos : 1 ≤ g₂ := by
    by_contra h0; have hg0 : g₂ = 0 := by omega
    rw [hg0, mul_zero] at hI_eq_prod; exact hI0 hI_eq_prod.symm
  have hp₁Z_pos : 0 < p₁Z := by omega
  obtain ⟨hq₁Z_nn, hq₁Z_lt⟩ := hq₁_range hp₁Z_pos
  have hp₁_cast : (p₁ : ℤ) = p₁Z := Int.natAbs_of_nonneg hp₁_nn
  have hq₁_cast : (q₁Full : ℤ) = q₁Z := Int.natAbs_of_nonneg hq₁Z_nn
  have hq₁Full_lt : q₁Full < p₁ := by omega
  set g₁ : ℕ := (posEuclidGCDWithSteps p₁ q₁Full).1
  have hg₁_eq : g₁ = Nat.gcd p₁ q₁Full := posEuclidGCDWithSteps_fst p₁ q₁Full
  have hg₁_dvd_p₁ : g₁ ∣ p₁ := hg₁_eq ▸ Nat.gcd_dvd_left p₁ q₁Full
  have hg₁_dvd_q₁ : g₁ ∣ q₁Full := hg₁_eq ▸ Nat.gcd_dvd_right p₁ q₁Full
  have hg₁_pos : 1 ≤ g₁ := Nat.pos_of_ne_zero fun h0 ↦ by
    rw [h0, zero_dvd_iff] at hg₁_dvd_p₁; omega
  set D₀ : ℕ := p₁ / g₁
  set q₁ : ℕ := q₁Full / g₁
  have hp₁_mul : g₁ * D₀ = p₁ := Nat.mul_div_cancel' hg₁_dvd_p₁
  have hq₁_mul : g₁ * q₁ = q₁Full := Nat.mul_div_cancel' hg₁_dvd_q₁
  have hD₀_pos : 1 ≤ D₀ :=
    Nat.div_pos (Nat.le_of_dvd hp₁_pos hg₁_dvd_p₁) hg₁_pos
  have hq₁_lt : q₁ < D₀ := by
    nlinarith [hp₁_mul, hq₁_mul, hq₁Full_lt]
  have hI_eq : g₁ * g₂ * D₀ = m.intersectionNumber m' := by
    rw [mul_right_comm, hp₁_mul]; exact hI_eq_prod
  have hp₁_le : p₁ ≤ m.intersectionNumber m' := by
    rw [← hI_eq_prod]; exact Nat.le_mul_of_pos_right p₁ hg₂_pos
  have htcop : Int.gcd (D₀ : ℤ) (q₁ : ℤ) = 1 := by
    rw [Int.gcd_natCast_natCast]
    have hdiv : Nat.gcd (g₁ * D₀) (g₁ * q₁) = g₁ * Nat.gcd D₀ q₁ := Nat.gcd_mul_left g₁ D₀ q₁
    rw [hp₁_mul, hq₁_mul, ← hg₁_eq] at hdiv
    have hmul1 : g₁ * 1 = g₁ * Nat.gcd D₀ q₁ := by simpa using hdiv
    exact (Nat.mul_left_cancel hg₁_pos hmul1).symm
  have hsl2_pq : sl2Act (R := R) A γ (torusLink A p q) =
      torusLink A ((g₁ * D₀ : ℕ) : ℤ) ((g₁ * q₁ : ℕ) : ℤ) := by
    rw [sl2Act_torusLink]
    have h1 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q =
        ((g₁ * D₀ : ℕ) : ℤ) := by rw [hp₁_mul, hp₁_cast]
    have h2 : (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q =
        ((g₁ * q₁ : ℕ) : ℤ) := by rw [hq₁_mul, hq₁_cast]
    rw [h1, h2]
  have hsl2_rs : sl2Act (R := R) A γ (torusLink A r s) = torusLink A 0 (g₂ : ℤ) := by
    rw [sl2Act_torusLink]
    change torusLink A ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * r +
        (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * s) s₁Z = torusLink A 0 (g₂ : ℤ)
    rw [hr₁]
    rcases Int.natAbs_eq s₁Z with hs1 | hs1
    · rw [← hs1]
    · rw [hs1]
      change torusLink (R := R) A 0 (-(g₂ : ℤ)) = torusLink A 0 (g₂ : ℤ)
      exact torusLink_neg (R := R) A 0 (g₂ : ℤ)
  exact ⟨hg₁_pos, hg₂_pos, hD₀_pos, hq₁_lt, hI_eq, hp₁_le, htcop, hsl2_pq, hsl2_rs⟩

/-- Exact correctness of `multicurveMulM`: evaluates to `m.toSkein A * m'.toSkein A` and computes
the unique `(mBasis A).repr` coordinates of `m * m'` in $\mathcal{M}$. -/
theorem multicurveMulM_correct {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (m m' : Multicurve) :
    evalM A (multicurveMulM A σ m m') = m.toSkein A * m'.toSkein A ∧
    multicurveMulM A σ m m' = (mBasis A).repr (m.toSkein A * m'.toSkein A) := by
  suffices heval : evalM A (multicurveMulM A σ m m') = m.toSkein A * m'.toSkein A by
    exact ⟨heval, by rw [← heval, repr_evalM]⟩
  have hperiph_pull :
      m.toSkein (R := R) A * m'.toSkein A =
        boundaryLoop A ^ (m.peripheralCount + m'.peripheralCount) *
          (torusLink A m.slope.p m.slope.q * torusLink A m'.slope.p m'.slope.q) := by
    rw [Multicurve.toSkein_def, Multicurve.toSkein_def, pow_add, mul_assoc,
      ← mul_assoc (torusLink A m.slope.p m.slope.q),
      ← ((commute_boundaryLoop A (torusLink A m.slope.p m.slope.q)).pow_left
        m'.peripheralCount).eq,
      mul_assoc, mul_assoc]
  rw [multicurveMulM, hperiph_pull]
  by_cases hI0 : m.intersectionNumber m' = 0
  · rw [ite_eq_left hI0, evalM_single, one_smul, mBasisElem_def]
    dsimp only
    have hdet0 : m.slope.p * m'.slope.q - m'.slope.p * m.slope.q = 0 :=
      Int.natAbs_eq_zero.mp ((Multicurve.intersectionNumber_def m m').symm.trans hI0)
    rw [torusLink_mul_of_det_zero A hdet0]
    congr 1
    rcases halfPlane_toHalfPlane_cases_mc (m.slope.p + m'.slope.p) (m.slope.q + m'.slope.q) with
        ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, torusLink_neg]
  · rw [ite_eq_right hI0]
    dsimp only
    rw [evalM_coordShiftPeripheral]
    congr 1
    obtain ⟨_, _, hD₀_pos, hq₁_lt, _, _, htcop, hsl2_pq, hsl2_rs⟩ :=
      multicurveMul_pos_invariants A hI0
    rw [evalM_coordSL2M, evalM_mtToMCoords,
      evalMT_reducedTorusLinkMulMT hσA hD₀_pos hq₁_lt htcop, ← hsl2_pq, ← hsl2_rs,
      ← map_mul, ← AlgEquiv.mul_apply, ← map_mul, inv_mul_cancel, map_one, AlgEquiv.one_apply]

theorem multicurveMulM_eq_of_intersectionNumber_zero (A : Rˣ) (σ : R →+* R) {m m' : Multicurve}
    (h : m.intersectionNumber m' = 0) :
    multicurveMulM A σ m m' =
      Finsupp.single
        (m.peripheralCount + m'.peripheralCount,
         HalfPlane.toHalfPlane (m.slope.p + m'.slope.p) (m.slope.q + m'.slope.q)) 1 := by
  rw [multicurveMulM, ite_eq_left h]

/-- Total coordinate / basis-conversion operation count of `multicurveMulM A σ m m'`,
accounting for the post-preprocessing `posEuclidGCDWithSteps` call for `g₁`,
`reducedTorusLinkMulOps`, `mtToMCoordsOps`, `coordSL2M γ⁻¹ mRed`, and
`coordShiftPeripheral (k₁ + k₂) (coordSL2M γ⁻¹ mRed)`. -/
noncomputable def multicurveMulOps (A : Rˣ) (σ : R →+* R) (m m' : Multicurve) : ℕ :=
  let I : ℕ := m.intersectionNumber m'
  if I = 0 then 1
  else
    let p := m.slope.p
    let q := m.slope.q
    let r := m'.slope.p
    let s := m'.slope.q
    let γ := fastPreprocessSL2 p q r s
    let p₁ : ℕ :=
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
    let q₁Full : ℕ :=
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
    let g₂ : ℕ :=
      ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
    let gcdRes := posEuclidGCDWithSteps p₁ q₁Full
    let g₁ : ℕ := gcdRes.1
    let D₀ : ℕ := p₁ / g₁
    let q₁ : ℕ := q₁Full / g₁
    let cRed := reducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂
    let mRed := mtToMCoords A cRed
    let mRot := coordSL2M γ⁻¹ mRed
    gcdRes.2 +
      reducedTorusLinkMulOps A σ D₀ q₁ g₁ g₂ +
      mtToMCoordsOps (3 * I) cRed +
      (mRed.support.card + 1) +
      (mRot.support.card + 1)

/-- Number of Euclidean division steps in the $\mathrm{SL}(2, \mathbb{Z})$ preprocessing of
`multicurveMulM` (via `fastEuclidSL2` on `(m'.slope.p, m'.slope.q)`, which simultaneously yields
`g₂ = Int.gcd r s`). -/
def multicurveMulEuclidSteps (m m' : Multicurve) : ℕ :=
  if m.intersectionNumber m' = 0 then 0
  else fastEuclidSL2Steps m'.slope.p m'.slope.q

/-- When $i(m, m') = 0$, `multicurveMulM` runs in $1$ operation. -/
theorem multicurveMulOps_eq_one_of_intersectionNumber_zero (A : Rˣ) (σ : R →+* R)
    {m m' : Multicurve} (h : m.intersectionNumber m' = 0) :
    multicurveMulOps A σ m m' = 1 := by
  unfold multicurveMulOps; dsimp only; rw [ite_eq_left h]

/-- Homogeneous $O(i(m, m')^6)$ bound on `multicurveMulOps` whenever $i(m, m') \ge 1$. -/
theorem multicurveMulOps_le_of_pos {A : Rˣ} {σ : R →+* R} (hσA : σ A.val = (↑A⁻¹ : R))
    (m m' : Multicurve) (hI : 1 ≤ m.intersectionNumber m') :
    multicurveMulOps A σ m m' ≤ 13200 * m.intersectionNumber m' ^ 6 := by
  have hI_ne : m.intersectionNumber m' ≠ 0 := by omega
  obtain ⟨hg₁_pos, hg₂_pos, hD₀_pos, hq₁_lt, hI_eq, hp₁_le, htcop, _, _⟩ :=
    multicurveMul_pos_invariants A hI_ne
  rw [multicurveMulOps, ite_eq_right hI_ne]
  dsimp only
  set I : ℕ := m.intersectionNumber m'
  set p := m.slope.p
  set q := m.slope.q
  set r := m'.slope.p
  set s := m'.slope.q
  set γ := fastPreprocessSL2 p q r s
  set p₁ : ℕ :=
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1 * q).natAbs
  set q₁Full : ℕ :=
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * p + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * q).natAbs
  set g₂ : ℕ :=
    ((γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0 * r + (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1 * s).natAbs
  set g₁ : ℕ := (posEuclidGCDWithSteps p₁ q₁Full).1
  set D₀ : ℕ := p₁ / g₁
  set q₁ : ℕ := q₁Full / g₁
  have hgcd_steps : (posEuclidGCDWithSteps p₁ q₁Full).2 ≤ 6 * I ^ 6 := by
    have hlog_le : Nat.log 2 (min p₁ q₁Full + 1) ≤ min p₁ q₁Full + 1 := by
      rcases eq_or_ne (min p₁ q₁Full + 1) 0 with h0 | hne
      · omega
      · exact (Nat.log_lt_self 2 hne).le
    have hmin_le : min p₁ q₁Full ≤ I := le_trans (Nat.min_le_left _ _) hp₁_le
    have hstep := posEuclidGCDWithSteps_snd_le p₁ q₁Full
    have hI_le_I6 : I ≤ I ^ 6 := Nat.le_self_pow (by omega) I
    have h1_le_I6 : 1 ≤ I ^ 6 := Nat.one_le_pow 6 I hI
    omega
  have hred_ops :=
    reducedTorusLinkMulOps_le (A := A) hσA hD₀_pos hq₁_lt htcop hg₁_pos hg₂_pos hI_eq
  set cRed := reducedTorusLinkMulMT A σ D₀ q₁ g₁ g₂
  have hcRed_bd0 := boundedMTCoords_reducedTorusLinkMulMT (A := A) hσA hD₀_pos hq₁_lt htcop g₁ g₂
  have hg₁D₀_le : g₁ * D₀ ≤ I := by
    rw [← hI_eq, mul_right_comm]; exact Nat.le_mul_of_pos_right _ hg₂_pos
  have hg₂_le : g₂ ≤ I := by
    have : 1 ≤ g₁ * D₀ := Nat.mul_pos hg₁_pos hD₀_pos
    rw [← hI_eq, mul_right_comm, mul_comm]; exact Nat.le_mul_of_pos_right _ this
  have hg₁q₁_le : g₁ * q₁ ≤ I :=
    (Nat.mul_le_mul_left g₁ (le_of_lt hq₁_lt)).trans hg₁D₀_le
  have hcRed_bd : BoundedMTCoords I (2 * I) cRed := by
    rw [boundedMTCoords_def] at hcRed_bd0 ⊢
    intro idx hidx
    obtain ⟨h1, h2⟩ := hcRed_bd0 idx hidx
    exact ⟨by omega, by omega⟩
  have hconv_ops : mtToMCoordsOps (3 * I) cRed ≤ 200 * I ^ 6 :=
    (mtToMCoordsOps_le_of_boundedMTCoords hI hcRed_bd).trans
      (Nat.mul_le_mul_left 200 (Nat.pow_le_pow_right hI (by omega)))
  have hcard_m : (mtToMCoords A cRed).support.card ≤ 200 * I ^ 6 :=
    (card_support_mtToMCoords_le A (3 * I) cRed).trans hconv_ops
  have hcard_rot : (coordSL2M γ⁻¹ (mtToMCoords A cRed)).support.card ≤
      (mtToMCoords A cRed).support.card :=
    card_support_coordSL2M_le γ⁻¹ (mtToMCoords A cRed)
  have hI6_pos : 1 ≤ I ^ 6 := Nat.one_le_pow 6 I hI
  omega

/-- Logarithmic bound on the Euclidean preprocessing steps of `multicurveMulM`. -/
theorem multicurveMulEuclidSteps_le (m m' : Multicurve) :
    multicurveMulEuclidSteps m m' ≤
      2 * Nat.log 2 (min m'.slope.p.natAbs m'.slope.q.natAbs + 1) + 4 := by
  rw [multicurveMulEuclidSteps]
  by_cases h0 : m.intersectionNumber m' = 0
  · rw [ite_eq_left h0]; omega
  · rw [ite_eq_right h0]
    exact fastEuclidSL2Steps_le m'.slope.p m'.slope.q

/-- There exists an explicit universal constant $C > 0$ (independent of $R$, $A$, $\sigma$, and
$m, m'$) such that `multicurveMulM` computes the product of any two multicurves
$m, m' \in \mathcal{M}$ in the skein algebra $K_A(\Sigma_{1,1})$ as an explicit linear combination
in the multicurve basis $\mathcal{M}$ in at most $C (i(m, m')^6 + 1)$ operations (after at most
$2 \lfloor \log_2(\min(|r|, |s|) + 1) \rfloor + 4$ Euclidean preprocessing steps). -/
theorem theorem_algthm :
    ∃ C : ℕ, 0 < C ∧
      ∀ {R : Type*} [CommRing R] (A : Rˣ) (σ : R →+* R), σ A.val = (↑A⁻¹ : R) →
        ∀ m m' : Multicurve,
          evalM A (multicurveMulM A σ m m') = m.toSkein A * m'.toSkein A ∧
          multicurveMulM A σ m m' = (mBasis A).repr (m.toSkein A * m'.toSkein A) ∧
          multicurveMulOps A σ m m' ≤ C * (m.intersectionNumber m' ^ 6 + 1) ∧
          multicurveMulEuclidSteps m m' ≤
            2 * Nat.log 2 (min m'.slope.p.natAbs m'.slope.q.natAbs + 1) + 4 := by
  refine ⟨13200, by omega, ?_⟩
  intro R _ A σ hσA m m'
  obtain ⟨heval, hrepr⟩ := multicurveMulM_correct hσA m m'
  refine ⟨heval, hrepr, ?_, multicurveMulEuclidSteps_le m m'⟩
  by_cases hI : 1 ≤ m.intersectionNumber m'
  · have h := multicurveMulOps_le_of_pos hσA m m' hI
    omega
  · have h0 : m.intersectionNumber m' = 0 := by omega
    rw [multicurveMulOps_eq_one_of_intersectionNumber_zero A σ h0]
    omega

/-- Homogeneous $O(i(m, m')^6)$ bound for `multicurveMulM` on intersecting multicurves
$i(m, m') \ge 1$. -/
theorem theorem_algthm_pos :
    ∃ C : ℕ, 0 < C ∧
      ∀ {R : Type*} [CommRing R] (A : Rˣ) (σ : R →+* R), σ A.val = (↑A⁻¹ : R) →
        ∀ m m' : Multicurve, 1 ≤ m.intersectionNumber m' →
          evalM A (multicurveMulM A σ m m') = m.toSkein A * m'.toSkein A ∧
          multicurveMulOps A σ m m' ≤ C * m.intersectionNumber m' ^ 6 :=
  ⟨13200, by omega, fun A σ hσA m m' hI ↦
    ⟨(multicurveMulM_correct hσA m m').1, multicurveMulOps_le_of_pos hσA m m' hI⟩⟩

end Papers.arxiv_2405_20159
