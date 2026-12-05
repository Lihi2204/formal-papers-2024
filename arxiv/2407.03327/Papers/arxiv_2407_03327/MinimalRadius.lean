module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. V. Semenova, S. G. Solodky, "An optimal
   method for high order mixed derivatives of bivariate functions", arXiv:2407.03327,
   https://arxiv.org/abs/2407.03327. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2407_03327/README.md.
-/

public import Papers.arxiv_2407_03327.SpaceBridge

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity

/-!
# Section 4: Lower Bounds for the Minimal Radius of Galerkin Information

Establishes, in Lean with standard axioms, the lower bounds on the minimal radius of Galerkin
information in both the uniform $C(Q)$ metric and the integral $L_2(Q)$ metric, together with
genuine non-vacuity witnesses on `UnitSquare` ($r \ge 1$, $s \ge 1$, $1 \le p \le \infty$) showing
that `InSmoothnessUnitBall s μ`, `IsDeltaPerturbation p δ`, and the mixed derivative separation
bounds are jointly inhabited by non-degenerate bivariate functions.

## Main declarations

* `Papers.arxiv_2407_03327.lowerWitnessF1`,
  `Papers.arxiv_2407_03327.lowerWitnessF2`,
  `Papers.arxiv_2407_03327.lowerWitnessF1_inSmoothnessUnitBall`,
  `Papers.arxiv_2407_03327.lowerWitnessF2_inSmoothnessUnitBall`,
  `Papers.arxiv_2407_03327.isDeltaPerturbation_lowerWitness`.
* `Papers.arxiv_2407_03327.minimalRadiusC_ge_constLine_mul_rpow` (Theorem 4.1),
  `Papers.arxiv_2407_03327.minimalRadiusL2_ge_constDoubleLine_mul_rpow` (Theorem 4.3).
* `Papers.arxiv_2407_03327.witness_inSmoothnessUnitBall_nonempty`,
  `Papers.arxiv_2407_03327.minimalRadiusC_nontrivial_witness`,
  `Papers.arxiv_2407_03327.minimalRadiusL2_nontrivial_witness`.

## Source correspondence

* `Cmam_Ver4_ForArxiv.tex` (`arXiv:2407.03327v1`), Section 4:
  - Theorem 4.1: `minimalRadiusC_ge_constLine_mul_rpow`.
  - Theorem 4.3: `minimalRadiusL2_ge_constDoubleLine_mul_rpow`.
  Both theorems are proved under the explicit asymptotic regime hypothesis `hrN : r ≤ N`
  (needed for the norm bound `k ≤ 3 * N + r ≤ 4 * N`; counterexamples without `r ≤ N` are
  formalized in `Optimality.lean` and documented in `README.md#formalization-notes`).
-/

@[expose] public section

noncomputable section

open MeasureTheory Polynomial
open scoped ENNReal Nat

namespace Papers.arxiv_2407_03327

/-! ### 1. Auxiliary Test Functions $f_1, f_2 \in L^\mu_{s,2}$ -/

/-- The baseline test function
$f_2(t, \tau) = \widetilde{c}\,\varphi_0(t)\varphi_0(\tau) \in L_2(Q)$
used in the two-point IBC lower bounds. -/
def lowerWitnessF2 (s μ : ℝ) : L2Square :=
  constTilde s μ • tensorLegendreHilbertBasis (0, 0)

/-- The localized high-frequency test function
$f_1(t, \tau) = \widetilde{c}\bigl(\varphi_0(t)\varphi_0(\tau) +
  N^{-\mu - 1/s} r^{-\mu} \varphi_r(\tau) \sum_{k \in S} \varphi_k(t)\bigr) \in L_2(Q)$
associated with a chosen $N$-element set $S \subseteq [N + r, 3N + r]$ disjoint from
$\{k : (k, r) \in \Omega\}$. -/
def lowerWitnessF1 (r N : ℕ) (s μ : ℝ) (S : Finset ℕ) : L2Square :=
  constTilde s μ •
    (tensorLegendreHilbertBasis (0, 0) +
      ((N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) •
        ∑ k ∈ S, tensorLegendreHilbertBasis (k, r))

/-- Exact Fourier–Legendre coefficients of `lowerWitnessF2 s μ`. -/
@[simp]
theorem fourierLegendreCoeff_lowerWitnessF2 (s μ : ℝ) (k j : ℕ) :
    fourierLegendreCoeff (lowerWitnessF2 s μ) k j =
      if k = 0 ∧ j = 0 then constTilde s μ else 0 := by
  rw [lowerWitnessF2, fourierLegendreCoeff_smul, fourierLegendreCoeff_basis]
  split_ifs with h1 h2 h2
  · rw [mul_one]
  · exfalso; exact h2 ⟨h1.1.symm, h1.2.symm⟩
  · exfalso; exact h1 ⟨h2.1.symm, h2.2.symm⟩
  · rw [mul_zero]

/-- Exact Fourier–Legendre coefficients of `lowerWitnessF1 r N s μ S`. -/
theorem fourierLegendreCoeff_lowerWitnessF1 {r N : ℕ} (s μ : ℝ) {S : Finset ℕ} (k j : ℕ) :
    fourierLegendreCoeff (lowerWitnessF1 r N s μ S) k j =
      (if k = 0 ∧ j = 0 then constTilde s μ else 0) +
        (if k ∈ S ∧ j = r then
          constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ) else 0) := by
  rw [lowerWitnessF1, fourierLegendreCoeff_smul, fourierLegendreCoeff_add,
    fourierLegendreCoeff_basis, fourierLegendreCoeff_smul]
  have hsum : fourierLegendreCoeff (∑ m ∈ S, tensorLegendreHilbertBasis (m, r)) k j =
      if k ∈ S ∧ j = r then 1 else 0 := by
    rw [fourierLegendreCoeff_def, sum_inner]
    have hterm : ∀ m ∈ S,
        inner ℝ (tensorLegendreHilbertBasis (m, r)) (tensorLegendreHilbertBasis (k, j)) =
          if m = k ∧ r = j then (1 : ℝ) else 0 := by
      intro m _
      rw [← fourierLegendreCoeff_def, fourierLegendreCoeff_basis]
    rw [Finset.sum_congr rfl hterm]
    by_cases hkj : k ∈ S ∧ j = r
    · rw [ite_eq_left hkj, Finset.sum_eq_single k]
      · simp [hkj.2]
      · intro m _ hmk; simp [hmk]
      · intro hnk; exact absurd hkj.1 hnk
    · rw [ite_eq_right hkj]
      exact Finset.sum_eq_zero fun m hm ↦ by
        split_ifs with h
        · exfalso; exact hkj ⟨h.1 ▸ hm, h.2.symm⟩
        · rfl
  rw [hsum]
  have h0_eq : (if 0 = k ∧ 0 = j then (1 : ℝ) else 0) = if k = 0 ∧ j = 0 then 1 else 0 := by
    split_ifs with ha hb hb
    · rfl
    · exfalso; exact hb ⟨ha.1.symm, ha.2.symm⟩
    · exfalso; exact ha ⟨hb.1.symm, hb.2.symm⟩
    · rfl
  rw [h0_eq]
  split_ifs <;> ring

private lemma sum_coeff_sub_lowerWitness {r N : ℕ} (s μ : ℝ) {S : Finset ℕ} (k j : ℕ) :
    fourierLegendreCoeff (lowerWitnessF1 r N s μ S) k j -
        fourierLegendreCoeff (lowerWitnessF2 s μ) k j =
      if k ∈ S ∧ j = r then
        constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ) else 0 := by
  rw [fourierLegendreCoeff_lowerWitnessF1 s μ, fourierLegendreCoeff_lowerWitnessF2]
  ring

private lemma constTilde_le_one {s : ℝ} (hs : 0 < s) (μ : ℝ) : constTilde s μ ≤ 1 := by
  rw [constTilde_def]
  have h4 : (1 : ℝ) ≤ 1 + (4 : ℝ) ^ (s * μ) := by
    linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (s * μ)]
  have hexp : (-1 / s : ℝ) ≤ 0 := by
    rw [neg_div]; exact neg_nonpos.mpr (one_div_nonneg.mpr hs.le)
  exact Real.rpow_le_one_of_one_le_of_nonpos h4 hexp

/-- Every coefficient of `lowerWitnessF2` vanishes outside `{(0, 0)}`, so `lowerWitnessF2` belongs
to `InSmoothnessUnitBall s μ` for `0 < s`. -/
theorem lowerWitnessF2_inSmoothnessUnitBall {s : ℝ} (hs : 0 < s) (μ : ℝ) :
    InSmoothnessUnitBall s μ (lowerWitnessF2 s μ) := by
  have hmem := memSmoothnessSpace_of_support_subset_finset hs μ
    (f := lowerWitnessF2 s μ) {(0, 0)} fun kj hkj ↦ by
      simp only [Finset.mem_singleton, Prod.ext_iff] at hkj
      rw [fourierLegendreCoeff_lowerWitnessF2, ite_eq_right hkj]
  refine ⟨hmem.1, ?_⟩
  have hnorm_s : smoothnessNorm s μ (lowerWitnessF2 s μ) ^ s = constTilde s μ ^ s := by
    rw [hmem.2, Finset.sum_singleton, Nat.mul_zero, barNat_zero, Real.one_rpow, one_mul,
      fourierLegendreCoeff_lowerWitnessF2, ite_eq_left ⟨rfl, rfl⟩,
      abs_of_pos (constTilde_pos s μ)]
  have hnorm_eq : smoothnessNorm s μ (lowerWitnessF2 s μ) = constTilde s μ := by
    calc smoothnessNorm s μ (lowerWitnessF2 s μ)
        = (smoothnessNorm s μ (lowerWitnessF2 s μ) ^ s) ^ (1 / s) := by
          rw [← Real.rpow_mul (smoothnessNorm_nonneg _ _ _), mul_one_div_cancel hs.ne',
            Real.rpow_one]
      _ = (constTilde s μ ^ s) ^ (1 / s) := by rw [hnorm_s]
      _ = constTilde s μ := by
          rw [← Real.rpow_mul (constTilde_pos s μ).le, mul_one_div_cancel hs.ne', Real.rpow_one]
  exact hnorm_eq ▸ constTilde_le_one hs μ

/-- Norm bound showing `lowerWitnessF1 r N s μ S` lies in `InSmoothnessUnitBall s μ` whenever
$1 \le r \le N$, $1 \le s$, $0 \le \mu$, `S.card = N`, and $S \subseteq [N + r, 3N + r]$.
(Note: for $N < r$, $k \le 3N + r$ need not satisfy $k \le 4N$, so the paper's bound
$\|f_1\|_{s,\mu} \le \widetilde{c}(1 + 4^{s\mu})^{1/s} = 1$ requires $r \le N$; see
`README.md#formalization-notes`.) -/
theorem lowerWitnessF1_inSmoothnessUnitBall {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 0 ≤ μ) {S : Finset ℕ} (hcard : S.card = N)
    (hS : ∀ k ∈ S, N + r ≤ k ∧ k ≤ 3 * N + r) :
    InSmoothnessUnitBall s μ (lowerWitnessF1 r N s μ S) := by
  have hN : 1 ≤ N := hr.trans hrN
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hS0 : 0 ∉ S := fun h0 ↦ by have := (hS 0 h0).1; omega
  let supp : Finset (ℕ × ℕ) := insert (0, 0) (S.image (fun k ↦ (k, r)))
  have hmem := memSmoothnessSpace_of_support_subset_finset hs0 μ
    (f := lowerWitnessF1 r N s μ S) supp fun ⟨k, j⟩ hkj ↦ by
      rw [fourierLegendreCoeff_lowerWitnessF1 s μ]
      have h1 : ¬ (k = 0 ∧ j = 0) := fun h ↦ by
        apply hkj; change (k, j) ∈ insert (0, 0) (S.image (fun k ↦ (k, r)))
        rw [Finset.mem_insert]; left; exact Prod.ext h.1 h.2
      have h2 : ¬ (k ∈ S ∧ j = r) := fun ⟨hkS, hjr⟩ ↦ by
        apply hkj; change (k, j) ∈ insert (0, 0) (S.image (fun k ↦ (k, r)))
        rw [Finset.mem_insert]; right
        exact Finset.mem_image.mpr ⟨k, hkS, Prod.ext rfl hjr.symm⟩
      rw [ite_eq_right h1, ite_eq_right h2, add_zero]
  refine ⟨hmem.1, ?_⟩
  have h0_not : (0, 0) ∉ S.image (fun k ↦ (k, r)) := by
    intro hmem0
    obtain ⟨k, _, heq⟩ := Finset.mem_image.mp hmem0
    have hr0 : r = 0 := (Prod.mk.inj heq).2
    omega
  have hnorm_s : smoothnessNorm s μ (lowerWitnessF1 r N s μ S) ^ s ≤ 1 := by
    rw [hmem.2]
    dsimp only [supp]
    rw [Finset.sum_insert h0_not, Finset.sum_image (fun k₁ _ k₂ _ heq ↦ (Prod.mk.inj heq).1)]
    have hterm0 : barNat (0 * 0) ^ (s * μ) *
        |fourierLegendreCoeff (lowerWitnessF1 r N s μ S) 0 0| ^ s = constTilde s μ ^ s := by
      rw [Nat.mul_zero, barNat_zero, Real.one_rpow, one_mul,
        fourierLegendreCoeff_lowerWitnessF1 s μ 0 0, ite_eq_left ⟨rfl, rfl⟩,
        ite_eq_right (fun h ↦ hS0 h.1), add_zero, abs_of_pos (constTilde_pos s μ)]
    have hsum_tail : ∑ k ∈ S, barNat (k * r) ^ (s * μ) *
        |fourierLegendreCoeff (lowerWitnessF1 r N s μ S) k r| ^ s ≤
        constTilde s μ ^ s * (4 : ℝ) ^ (s * μ) := by
      have hterm_le : ∀ k ∈ S, barNat (k * r) ^ (s * μ) *
          |fourierLegendreCoeff (lowerWitnessF1 r N s μ S) k r| ^ s ≤
          constTilde s μ ^ s * (4 : ℝ) ^ (s * μ) / (N : ℝ) := by
        intro k hk
        obtain ⟨hk_lo, hk_hi⟩ := hS k hk
        have hk1 : 1 ≤ k := by omega
        have hkr1 : 1 ≤ k * r := Nat.mul_pos hk1 hr
        have hk0 : k ≠ 0 := Nat.ne_of_gt hk1
        have hc_eq : fourierLegendreCoeff (lowerWitnessF1 r N s μ S) k r =
            constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ) := by
          rw [fourierLegendreCoeff_lowerWitnessF1 s μ k r,
            ite_eq_right (fun h ↦ hk0 h.1), zero_add, ite_eq_left ⟨hk, rfl⟩]
        rw [hc_eq, barNat_of_one_le hkr1]
        have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
        have htilde_pos := constTilde_pos s μ
        have hpos_c : 0 < constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ) := by
          positivity
        rw [abs_of_pos hpos_c]
        have hk_le_4N : ((k * r : ℕ) : ℝ) ≤ 4 * (N : ℝ) * (r : ℝ) := by
          have hk4 : k ≤ 4 * N := by omega
          have hk4R : (k : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hk4
          rw [Nat.cast_mul]
          exact mul_le_mul_of_nonneg_right hk4R (Nat.cast_nonneg r)
        have hsmu : 0 ≤ s * μ := mul_nonneg hs0.le hμ
        have hpow_k : ((k * r : ℕ) : ℝ) ^ (s * μ) ≤ (4 * (N : ℝ) * (r : ℝ)) ^ (s * μ) :=
          Real.rpow_le_rpow (by positivity) hk_le_4N hsmu
        have hr_cancel : (r : ℝ) ^ (s * μ) * ((r : ℝ) ^ (-μ)) ^ s = 1 := by
          rw [← Real.rpow_mul hrpos.le, neg_mul, mul_comm μ s, ← Real.rpow_add hrpos,
            add_neg_cancel, Real.rpow_zero]
        have hN_cancel : (N : ℝ) ^ (s * μ) * ((N : ℝ) ^ (-μ - 1 / s)) ^ s = (N : ℝ)⁻¹ := by
          rw [← Real.rpow_mul hNpos.le, show (-μ - 1 / s) * s = -(s * μ) - 1 by
            field_simp [hs0.ne'], ← Real.rpow_add hNpos,
            show s * μ + (-(s * μ) - 1) = (-1 : ℝ) by ring, Real.rpow_neg_one]
        calc ((k * r : ℕ) : ℝ) ^ (s * μ) *
              (constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) ^ s
            ≤ (4 * (N : ℝ) * (r : ℝ)) ^ (s * μ) *
                (constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) ^ s :=
              mul_le_mul_of_nonneg_right hpow_k (by positivity)
          _ = constTilde s μ ^ s * (4 : ℝ) ^ (s * μ) *
                ((N : ℝ) ^ (s * μ) * ((N : ℝ) ^ (-μ - 1 / s)) ^ s) *
                ((r : ℝ) ^ (s * μ) * ((r : ℝ) ^ (-μ)) ^ s) := by
              rw [Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity),
                Real.mul_rpow (by positivity) (by positivity)]
              ring
          _ = constTilde s μ ^ s * (4 : ℝ) ^ (s * μ) / (N : ℝ) := by
              rw [hr_cancel, hN_cancel, mul_one, div_eq_mul_inv]
      refine (Finset.sum_le_sum hterm_le).trans ?_
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'
      field_simp [hNne]; exact le_rfl
    rw [hterm0]
    have htilde_eq : constTilde s μ ^ s * (1 + (4 : ℝ) ^ (s * μ)) = 1 := by
      rw [constTilde_def, ← Real.rpow_mul (by positivity), neg_div, one_div, neg_mul,
        inv_mul_cancel₀ hs0.ne', Real.rpow_neg_one]
      have hne : 1 + (4 : ℝ) ^ (s * μ) ≠ 0 := by
        linarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 4) (s * μ)]
      exact inv_mul_cancel₀ hne
    linarith [htilde_eq]
  have hnorm_nn := smoothnessNorm_nonneg s μ (lowerWitnessF1 r N s μ S)
  have hsum_nn : 0 ≤ smoothnessNorm s μ (lowerWitnessF1 r N s μ S) ^ s :=
    Real.rpow_nonneg hnorm_nn s
  calc smoothnessNorm s μ (lowerWitnessF1 r N s μ S)
      = (smoothnessNorm s μ (lowerWitnessF1 r N s μ S) ^ s) ^ (1 / s) := by
        rw [← Real.rpow_mul hnorm_nn, mul_one_div_cancel hs0.ne', Real.rpow_one]
    _ ≤ (1 : ℝ) ^ (1 / s) := Real.rpow_le_rpow hsum_nn hnorm_s (by positivity)
    _ = 1 := Real.one_rpow _

/-- Exact $\ell_p$ difference and $\delta$-perturbation check for the swapped test data
$f_1^\delta = \overline{f_2}$, $f_2^\delta = \overline{f_1}$ whenever
$N^{-\mu - 1/s + 1/p} \le r^\mu \delta / \widetilde{c}$ (encoded cleanly via $p$-dependent
exponents for $1 \le p < \infty$ and $p = \infty$). -/
theorem isDeltaPerturbation_lowerWitness {r N : ℕ} (hr : 1 ≤ r) (hN : 1 ≤ N)
    {s μ : ℝ} {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hcond : constTilde s μ * (r : ℝ) ^ (-μ) *
      (N : ℝ) ^ (-μ - 1 / s + (if p = ⊤ then 0 else 1 / p.toReal)) ≤ δ)
    {S : Finset ℕ} (hcard : S.card = N) :
    IsDeltaPerturbation p δ (lowerWitnessF1 r N s μ S) (coeffSeq (lowerWitnessF2 s μ)) ∧
      IsDeltaPerturbation p δ (lowerWitnessF2 s μ) (coeffSeq (lowerWitnessF1 r N s μ S)) := by
  let ξ : ℕ × ℕ → ℝ := fun kj ↦
    fourierLegendreCoeff (lowerWitnessF1 r N s μ S) kj.1 kj.2 -
      fourierLegendreCoeff (lowerWitnessF2 s μ) kj.1 kj.2
  have hξ_eq : ∀ k j : ℕ, ξ (k, j) =
      if k ∈ S ∧ j = r then constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ) else 0 :=
    fun k j ↦ sum_coeff_sub_lowerWitness s μ k j
  have hξ_supp : ∀ kj : ℕ × ℕ, kj ∉ S.image (fun k ↦ (k, r)) → ξ kj = 0 := by
    rintro ⟨k, j⟩ hmem
    rw [hξ_eq, ite_eq_right]
    rintro ⟨hkS, hjr⟩
    exact hmem (Finset.mem_image.mpr ⟨k, hkS, Prod.ext rfl hjr.symm⟩)
  let c : ℝ := constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)
  have hc_pos : 0 < c := by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have htp := constTilde_pos s μ
    positivity
  have hmem_ξ : Memℓp ξ p := by
    rcases eq_or_ne p ⊤ with rfl | hpinf
    · rw [memℓp_infty_iff]
      exact ⟨c, Set.forall_mem_range.mpr fun ⟨k, j⟩ ↦ by
        rw [hξ_eq, Real.norm_eq_abs]
        split_ifs <;> [exact le_of_eq (abs_of_pos hc_pos); simp [hc_pos.le]]⟩
    · have hppos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hpinf
      rw [memℓp_gen_iff hppos]
      refine summable_of_ne_finset_zero (s := S.image (fun k ↦ (k, r))) fun kj hkj ↦ ?_
      rw [hξ_supp kj hkj, Real.norm_eq_abs, abs_zero, Real.zero_rpow hppos.ne']
  have hnorm_le : ellPNorm p ξ ≤ δ := by
    rcases eq_or_ne p ⊤ with rfl | hpinf
    · rw [ellPNorm_infty_eq_ciSup hmem_ξ]
      refine ciSup_le fun ⟨k, j⟩ ↦ ?_
      rw [hξ_eq]; split_ifs
      · rw [abs_of_pos hc_pos]
        simp only [↓reduceIte, add_zero] at hcond
        have heq_c : c = constTilde s μ * (r : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ - 1 / s) := by
          dsimp [c]; ring
        exact heq_c ▸ hcond
      · simpa [abs_zero] using hδ
    · have hppos : 0 < p.toReal := ENNReal.toReal_pos (lt_of_lt_of_le zero_lt_one hp).ne' hpinf
      rw [ellPNorm_toReal_eq_rpow_tsum hppos hmem_ξ]
      have htsum : ∑' kj : ℕ × ℕ, |ξ kj| ^ p.toReal = (N : ℝ) * c ^ p.toReal := by
        rw [tsum_eq_sum (s := S.image (fun k ↦ (k, r))) fun kj hkj ↦ by
          rw [hξ_supp kj hkj, abs_zero, Real.zero_rpow hppos.ne']]
        rw [Finset.sum_image (fun k₁ _ k₂ _ heq ↦ (Prod.mk.inj heq).1)]
        have hterm : ∀ k ∈ S, |ξ (k, r)| ^ p.toReal = c ^ p.toReal := by
          intro k hk; rw [hξ_eq, ite_eq_left ⟨hk, rfl⟩, abs_of_pos hc_pos]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, hcard, nsmul_eq_mul]
      rw [htsum, Real.mul_rpow (Nat.cast_nonneg N) (by positivity),
        ← Real.rpow_mul hc_pos.le, mul_one_div_cancel hppos.ne', Real.rpow_one]
      have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have hpow_eq : (N : ℝ) ^ (1 / p.toReal) * c =
          constTilde s μ * (r : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ - 1 / s + 1 / p.toReal) := by
        dsimp only [c]
        rw [show constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ) =
            constTilde s μ * (r : ℝ) ^ (-μ) * (N : ℝ) ^ (-μ - 1 / s) by ring]
        rw [mul_left_comm, ← Real.rpow_add hNpos, add_comm (1 / p.toReal)]
      rw [hpow_eq]
      simpa [hpinf] using hcond
  have h1 : IsDeltaPerturbation p δ (lowerWitnessF1 r N s μ S) (coeffSeq (lowerWitnessF2 s μ)) :=
    ⟨hmem_ξ, hnorm_le⟩
  have hneg : (fun kj : ℕ × ℕ ↦
      fourierLegendreCoeff (lowerWitnessF2 s μ) kj.1 kj.2 -
        coeffSeq (lowerWitnessF1 r N s μ S) kj) = -ξ := by
    ext ⟨k, j⟩; simp [ξ]
  have h2 : IsDeltaPerturbation p δ (lowerWitnessF2 s μ) (coeffSeq (lowerWitnessF1 r N s μ S)) := by
    rw [isDeltaPerturbation_iff, hneg]
    exact ⟨hmem_ξ.neg, by rwa [ellPNorm_neg]⟩
  exact ⟨h1, h2⟩

/-! ### 2. Mixed Derivative Identities for `lowerWitnessF1` and `lowerWitnessF2` -/

/-- The mixed derivative `mixedDerivC r (lowerWitnessF2 s μ)` vanishes identically for `1 ≤ r`. -/
theorem mixedDerivC_lowerWitnessF2 {r : ℕ} (hr : 1 ≤ r) (s μ : ℝ) :
    mixedDerivC r (lowerWitnessF2 s μ) = 0 := by
  rw [mixedDerivC_def]
  have h0 : (fun kj : ℕ × ℕ ↦
      fourierLegendreCoeff (lowerWitnessF2 s μ) kj.1 kj.2 •
        tensorLegendreDerivC r kj.1 kj.2) = 0 := by
    ext ⟨k, j⟩ q
    rw [Pi.zero_apply, ContinuousMap.zero_apply, ContinuousMap.coe_smul, Pi.smul_apply,
      smul_eq_mul, fourierLegendreCoeff_lowerWitnessF2]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rw [tensorLegendreDerivC_eq_zero_of_lt_left hr, ContinuousMap.zero_apply, mul_zero]
    · rw [zero_mul]
  rw [h0]; exact tsum_zero

/-- The mixed derivative `mixedDerivL2 r (lowerWitnessF2 s μ)` vanishes identically for `1 ≤ r`. -/
theorem mixedDerivL2_lowerWitnessF2 {r : ℕ} (hr : 1 ≤ r) (s μ : ℝ) :
    mixedDerivL2 r (lowerWitnessF2 s μ) = 0 := by
  rw [mixedDerivL2_def]
  have h0 : (fun kj : ℕ × ℕ ↦
      fourierLegendreCoeff (lowerWitnessF2 s μ) kj.1 kj.2 •
        tensorLegendreDerivL2 r kj.1 kj.2) = 0 := by
    ext ⟨k, j⟩
    simp only [Pi.zero_apply]
    rw [fourierLegendreCoeff_lowerWitnessF2]
    split_ifs with h
    · rcases h with ⟨rfl, rfl⟩
      rw [tensorLegendreDerivL2_eq_zero_of_lt_left hr, smul_zero]
    · rw [zero_smul]
  rw [h0]; exact tsum_zero

/-- Exact finite-sum representation of `mixedDerivC r (lowerWitnessF1 r N s μ S)` for `1 ≤ r`
and `0 ∉ S`. -/
theorem mixedDerivC_lowerWitnessF1 {r N : ℕ} (hr : 1 ≤ r) (s μ : ℝ) {S : Finset ℕ}
    (hS0 : 0 ∉ S) :
    mixedDerivC r (lowerWitnessF1 r N s μ S) =
      (constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) •
        ∑ k ∈ S, tensorLegendreDerivC r k r := by
  rw [mixedDerivC_def]
  have htsum : (∑' kj : ℕ × ℕ,
      fourierLegendreCoeff (lowerWitnessF1 r N s μ S) kj.1 kj.2 •
        tensorLegendreDerivC r kj.1 kj.2) =
      ∑ kj ∈ S.image (fun k ↦ (k, r)),
        fourierLegendreCoeff (lowerWitnessF1 r N s μ S) kj.1 kj.2 •
          tensorLegendreDerivC r kj.1 kj.2 := by
    refine tsum_eq_sum fun ⟨k, j⟩ hmem ↦ ?_
    rw [fourierLegendreCoeff_lowerWitnessF1 s μ]
    by_cases h0 : k = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      rw [tensorLegendreDerivC_eq_zero_of_lt_left hr, smul_zero]
    · have hnot : ¬ (k ∈ S ∧ j = r) := fun ⟨hkS, hjr⟩ ↦
        hmem (Finset.mem_image.mpr ⟨k, hkS, Prod.ext rfl hjr.symm⟩)
      rw [ite_eq_right h0, ite_eq_right hnot, zero_add, zero_smul]
  rw [htsum, Finset.sum_image (fun k₁ _ k₂ _ heq ↦ (Prod.mk.inj heq).1), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := fun h ↦ hS0 (h ▸ hk)
  rw [fourierLegendreCoeff_lowerWitnessF1 s μ k r,
    ite_eq_right (fun h ↦ hk0 h.1), zero_add, ite_eq_left ⟨hk, rfl⟩]

/-- Exact finite-sum representation of `mixedDerivL2 r (lowerWitnessF1 r N s μ S)` for `1 ≤ r`
and `0 ∉ S`. -/
theorem mixedDerivL2_lowerWitnessF1 {r N : ℕ} (hr : 1 ≤ r) (s μ : ℝ) {S : Finset ℕ}
    (hS0 : 0 ∉ S) :
    mixedDerivL2 r (lowerWitnessF1 r N s μ S) =
      (constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) •
        ∑ k ∈ S, tensorLegendreDerivL2 r k r := by
  rw [mixedDerivL2_def]
  have htsum : (∑' kj : ℕ × ℕ,
      fourierLegendreCoeff (lowerWitnessF1 r N s μ S) kj.1 kj.2 •
        tensorLegendreDerivL2 r kj.1 kj.2) =
      ∑ kj ∈ S.image (fun k ↦ (k, r)),
        fourierLegendreCoeff (lowerWitnessF1 r N s μ S) kj.1 kj.2 •
          tensorLegendreDerivL2 r kj.1 kj.2 := by
    refine tsum_eq_sum fun ⟨k, j⟩ hmem ↦ ?_
    rw [fourierLegendreCoeff_lowerWitnessF1 s μ]
    by_cases h0 : k = 0 ∧ j = 0
    · rcases h0 with ⟨rfl, rfl⟩
      rw [tensorLegendreDerivL2_eq_zero_of_lt_left hr, smul_zero]
    · have hnot : ¬ (k ∈ S ∧ j = r) := fun ⟨hkS, hjr⟩ ↦
        hmem (Finset.mem_image.mpr ⟨k, hkS, Prod.ext rfl hjr.symm⟩)
      rw [ite_eq_right h0, ite_eq_right hnot, zero_add, zero_smul]
  rw [htsum, Finset.sum_image (fun k₁ _ k₂ _ heq ↦ (Prod.mk.inj heq).1), Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk0 : k ≠ 0 := fun h ↦ hS0 (h ▸ hk)
  rw [fourierLegendreCoeff_lowerWitnessF1 s μ k r,
    ite_eq_right (fun h ↦ hk0 h.1), zero_add, ite_eq_left ⟨hk, rfl⟩]

/-! ### 3. Main Minimal-Radius Lower Bounds (Theorems 4.1 and 4.3) -/

/-- **Theorem 4.1**: Lower bound for the minimal radius of Galerkin information
in the uniform metric $C(Q)$:
for $1 \le r \le N$, $1 \le s < \infty$, $\mu > 2r - 1/s + 3/2$, $1 \le p \le \infty$, and
$N \ge (r^\mu \delta / \widetilde{c})^{-1 / (\mu + 1/s - 1/p)}$ (written in direct algebraic form
$\widetilde{c} r^{-\mu} N^{-\mu - 1/s + 1/p} \le \delta$),
$$R_{N,\delta}^{(r,r)}(L^\mu_{s,2}, C, \ell_p) \ge
  \frac{\overline{c}}{2}\, N^{-\mu + 2r - 1/s + 3/2}.$$
(Includes the natural asymptotic regime $r \le N$ so that $k \le 3N + r \le 4N$.) -/
theorem minimalRadiusC_ge_constLine_mul_rpow {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 3 / 2 < μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hNcond : constTilde s μ * (r : ℝ) ^ (-μ) *
      (N : ℝ) ^ (-μ - 1 / s + (if p = ⊤ then 0 else 1 / p.toReal)) ≤ δ) :
    ENNReal.ofReal ((constLine r s μ / 2) * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2)) ≤
      minimalRadiusC r N s μ p δ := by
  have hN : 1 ≤ N := hr.trans hrN
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hμ0 : 0 ≤ μ := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hs_inv : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
    linarith
  rw [show (constLine r s μ / 2) * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) =
      (constLine r s μ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2)) / 2 by ring]
  refine minimalRadiusC_ge_of_two_point fun Ω _ hΩcard ↦ ?_
  obtain ⟨S, hSsub, hScard, hSdisj⟩ := exists_finset_card_eq_disjoint_of_card_le r N Ω hΩcard
  have hSbounds : ∀ k ∈ S, N + r ≤ k ∧ k ≤ 3 * N + r := fun k hk ↦
    ⟨(Finset.mem_Icc.mp (hSsub hk)).1, (Finset.mem_Icc.mp (hSsub hk)).2⟩
  have hS0 : 0 ∉ S := fun h0 ↦ by have := (hSbounds 0 h0).1; omega
  refine ⟨lowerWitnessF1 r N s μ S, lowerWitnessF2 s μ,
    coeffSeq (lowerWitnessF2 s μ), coeffSeq (lowerWitnessF1 r N s μ S),
    lowerWitnessF1_inSmoothnessUnitBall hr hrN hs hμ0 hScard hSbounds,
    lowerWitnessF2_inSmoothnessUnitBall hs0 μ,
    (isDeltaPerturbation_lowerWitness hr hN hp hδ hNcond hScard).1,
    (isDeltaPerturbation_lowerWitness hr hN hp hδ hNcond hScard).2,
    ?_, ?_⟩
  · ext ⟨⟨k, j⟩, hkjΩ⟩
    simp only [galerkinInfo_apply, coeffSeq_apply]
    have hneq : ¬ (k ∈ S ∧ j = r) := fun ⟨hkS, hjr⟩ ↦ hSdisj k hkS (hjr ▸ hkjΩ)
    rw [fourierLegendreCoeff_lowerWitnessF2, fourierLegendreCoeff_lowerWitnessF1 s μ,
      ite_eq_right hneq, add_zero]
  · rw [mixedDerivC_lowerWitnessF2 hr s μ, sub_zero, mixedDerivC_lowerWitnessF1 hr s μ hS0]
    let q1 : UnitSquare := (⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩)
    have hpt : |(constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) *
        ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 *
          (derivative^[r] (orthonormalLegendrePoly r)).eval 1| ≤
        ‖(constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) •
          ∑ k ∈ S, tensorLegendreDerivC r k r‖ := by
      have heval : ((constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) •
          ∑ k ∈ S, tensorLegendreDerivC r k r) q1 =
          (constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) *
            ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 *
              (derivative^[r] (orthonormalLegendrePoly r)).eval 1 := by
        simp only [ContinuousMap.coe_smul, ContinuousMap.coe_sum, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, tensorLegendreDerivC_apply_eq]
        rfl
      rw [← heval]
      exact (ContinuousMap.norm_coe_le_norm _ q1).trans_eq' (Real.norm_eq_abs _).symm
    refine le_trans ?_ hpt
    have hprod := uniform_lower_bound_product r N hScard (fun k hk ↦ (hSbounds k hk).1)
    have hsum_eq : ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 *
        (derivative^[r] (orthonormalLegendrePoly r)).eval 1 =
        (derivative^[r] (orthonormalLegendrePoly r)).eval 1 *
          ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [hsum_eq, abs_mul]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hc_pos : 0 < constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ) := by
      have := constTilde_pos s μ; positivity
    have hprod_nn : 0 ≤ (derivative^[r] (orthonormalLegendrePoly r)).eval 1 *
        ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 := by
      refine le_trans (by positivity) hprod
    rw [abs_of_pos hc_pos, abs_of_nonneg hprod_nn]
    have hmul := mul_le_mul_of_nonneg_left hprod hc_pos.le
    refine le_trans ?_ hmul
    apply le_of_eq
    rw [constLine_def]
    have hsqrt_N : Real.sqrt (N : ℝ) = (N : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (N : ℝ)
    have hrpow_N1 : (N : ℝ) ^ (-μ - 1 / s) *
        ((N : ℝ) ^ (2 * r + 1) * (N : ℝ) ^ (1 / 2 : ℝ)) =
        (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2) := by
      rw [← Real.rpow_natCast (N : ℝ) (2 * r + 1), ← Real.rpow_add hNpos,
        ← Real.rpow_add hNpos]
      congr 1; push_cast; ring
    have hr_pow : (r : ℝ) ^ (-μ) = ((r : ℝ) ^ μ)⁻¹ := Real.rpow_neg hrpos.le μ
    have h4pow : ((4 : ℝ) ^ r) = (2 : ℝ) ^ r * (2 : ℝ) ^ r := by
      rw [← mul_pow]; norm_num
    have h2r_ne : (2 : ℝ) ^ r ≠ 0 := by positivity
    have hrf_ne : (r ! : ℝ) ≠ 0 := by positivity
    have hrμ_ne : (r : ℝ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hrpos μ).ne'
    rw [hsqrt_N]
    calc (constTilde s μ * Real.sqrt ((r : ℝ) + 1 / 2) / ((4 : ℝ) ^ r * (r : ℝ) ^ μ)) *
          (((2 * r)! : ℝ) / ((r ! : ℝ) ^ 2)) *
          (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 3 / 2)
        = (constTilde s μ * (r : ℝ) ^ (-μ)) *
            (Real.sqrt ((r : ℝ) + 1 / 2) * (((2 * r)! : ℝ) / ((r ! : ℝ) ^ 2)) *
              ((N : ℝ) ^ (2 * r + 1) * (N : ℝ) ^ (1 / 2 : ℝ)) / (4 : ℝ) ^ r) *
            (N : ℝ) ^ (-μ - 1 / s) := by
          rw [← hrpow_N1, hr_pow, h4pow]; field_simp [h2r_ne, hrf_ne, hrμ_ne]
      _ = (constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) *
            (Real.sqrt ((r : ℝ) + 1 / 2) / (4 : ℝ) ^ r * (((2 * r)! : ℝ) / ((r ! : ℝ) ^ 2)) *
              ((N : ℝ) ^ (2 * r + 1) * (N : ℝ) ^ (1 / 2 : ℝ))) := by ring

/-- **Theorem 4.3**: Lower bound for the minimal radius of Galerkin information
in the integral metric $L_2(Q)$:
for $1 \le r \le N$, $1 \le s < \infty$, $\mu > 2r - 1/s + 1/2$, $1 \le p \le \infty$, and
$N \ge (r^\mu \delta / \widetilde{c})^{-1 / (\mu + 1/s - 1/p)}$,
$$R_{N,\delta}^{(r,r)}(L^\mu_{s,2}, L_2, \ell_p) \ge
  \overline{\overline{c}}\, N^{-\mu + 2r - 1/s + 1/2}.$$
(Includes the natural asymptotic regime $r \le N$ so that $k \le 3N + r \le 4N$.) -/
theorem minimalRadiusL2_ge_constDoubleLine_mul_rpow {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 2 * (r : ℝ) - 1 / s + 1 / 2 < μ)
    {p : ℝ≥0∞} (hp : 1 ≤ p) {δ : ℝ} (hδ : 0 ≤ δ)
    (hNcond : constTilde s μ * (r : ℝ) ^ (-μ) *
      (N : ℝ) ^ (-μ - 1 / s + (if p = ⊤ then 0 else 1 / p.toReal)) ≤ δ) :
    ENNReal.ofReal (constDoubleLine r s μ *
        (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ≤
      minimalRadiusL2 r N s μ p δ := by
  have hN : 1 ≤ N := hr.trans hrN
  have hs0 : 0 < s := zero_lt_one.trans_le hs
  have hμ0 : 0 ≤ μ := by
    have hr1 : (1 : ℝ) ≤ (r : ℝ) := Nat.one_le_cast.mpr hr
    have hs_inv : 1 / s ≤ 1 := div_le_one_of_le₀ hs hs0.le
    linarith
  rw [show constDoubleLine r s μ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2) =
      (2 * constDoubleLine r s μ * (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2)) / 2 by ring]
  refine minimalRadiusL2_ge_of_two_point fun Ω _ hΩcard ↦ ?_
  obtain ⟨S, hSsub, hScard, hSdisj⟩ := exists_finset_card_eq_disjoint_of_card_le r N Ω hΩcard
  have hSbounds : ∀ k ∈ S, N + r ≤ k ∧ k ≤ 3 * N + r := fun k hk ↦
    ⟨(Finset.mem_Icc.mp (hSsub hk)).1, (Finset.mem_Icc.mp (hSsub hk)).2⟩
  have hS0 : 0 ∉ S := fun h0 ↦ by have := (hSbounds 0 h0).1; omega
  refine ⟨lowerWitnessF1 r N s μ S, lowerWitnessF2 s μ,
    coeffSeq (lowerWitnessF2 s μ), coeffSeq (lowerWitnessF1 r N s μ S),
    lowerWitnessF1_inSmoothnessUnitBall hr hrN hs hμ0 hScard hSbounds,
    lowerWitnessF2_inSmoothnessUnitBall hs0 μ,
    (isDeltaPerturbation_lowerWitness hr hN hp hδ hNcond hScard).1,
    (isDeltaPerturbation_lowerWitness hr hN hp hδ hNcond hScard).2,
    ?_, ?_⟩
  · ext ⟨⟨k, j⟩, hkjΩ⟩
    simp only [galerkinInfo_apply, coeffSeq_apply]
    have hneq : ¬ (k ∈ S ∧ j = r) := fun ⟨hkS, hjr⟩ ↦ hSdisj k hkS (hjr ▸ hkjΩ)
    rw [fourierLegendreCoeff_lowerWitnessF2, fourierLegendreCoeff_lowerWitnessF1 s μ,
      ite_eq_right hneq, add_zero]
  · rw [mixedDerivL2_lowerWitnessF2 hr s μ, sub_zero, mixedDerivL2_lowerWitnessF1 hr s μ hS0]
    have hnorm_sq : ‖(constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) •
        ∑ k ∈ S, tensorLegendreDerivL2 r k r‖ ^ 2 =
        (constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) ^ 2 *
          ((∫ τ in (-1 : ℝ)..1, ((derivative^[r] (orthonormalLegendrePoly r)).eval τ) ^ 2) *
            (∫ t in (-1 : ℝ)..1,
              (∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t) ^ 2)) := by
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      congr 1
      let g : ContSquare := ∑ k ∈ S, tensorLegendreDerivC r k r
      have hgL2 : ∑ k ∈ S, tensorLegendreDerivL2 r k r = contToL2 g := by
        simp only [g, map_sum, tensorLegendreDerivL2_def]
      rw [hgL2, ← real_inner_self_eq_norm_sq, L2.inner_def]
      have hint_eq : ∫ q : UnitSquare,
          inner ℝ ((contToL2 g) q) ((contToL2 g) q) ∂squareMeasure =
          ∫ q : UnitSquare, (g q) ^ 2 ∂squareMeasure := by
        refine integral_congr_ae ?_
        filter_upwards [coeFn_contToL2 g] with q hq
        rw [hq, RCLike.inner_apply, RCLike.conj_to_real, sq]
      rw [hint_eq]
      have hg_sq : (fun q : UnitSquare ↦ (g q) ^ 2) = fun q : UnitSquare ↦
          ((∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval q.1.1) ^ 2) *
            (((derivative^[r] (orthonormalLegendrePoly r)).eval q.2.1) ^ 2) := by
        ext q
        simp only [g, Finset.sum_apply, ContinuousMap.coe_sum, tensorLegendreDerivC_apply_eq]
        rw [← Finset.sum_mul, mul_pow]
      rw [hg_sq, squareMeasure_def]
      have hsum_cont : Continuous (fun t : IntervalIcc ↦
          ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t.1) := by
        rw [show (fun t : IntervalIcc ↦
            ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t.1) =
            fun t : IntervalIcc ↦
              (∑ k ∈ S, derivative^[r] (orthonormalLegendrePoly k)).eval t.1 by
          ext t; exact (map_sum (evalRingHom t.1) _ _).symm]
        exact (∑ k ∈ S, derivative^[r] (orthonormalLegendrePoly k)).continuous.comp
          continuous_subtype_val
      have h1int : Integrable (fun t : IntervalIcc ↦
          (∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t.1) ^ 2)
          intervalMeasure :=
        (hsum_cont.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      have h2int : Integrable (fun τ : IntervalIcc ↦
          ((derivative^[r] (orthonormalLegendrePoly r)).eval τ.1) ^ 2) intervalMeasure :=
        (((derivative^[r] (orthonormalLegendrePoly r)).continuous.comp
          continuous_subtype_val).pow 2).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      rw [integral_prod_mul (μ := intervalMeasure) (ν := intervalMeasure)
          (f := fun t : IntervalIcc ↦
            (∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t.1) ^ 2)
          (g := fun τ : IntervalIcc ↦
            ((derivative^[r] (orthonormalLegendrePoly r)).eval τ.1) ^ 2)]
      rw [integral_comp_subtypeVal_intervalMeasure (fun t ↦
          (∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval t) ^ 2),
        integral_comp_subtypeVal_intervalMeasure (fun τ ↦
          ((derivative^[r] (orthonormalLegendrePoly r)).eval τ) ^ 2),
        mul_comm]
    have hlow := l2_lower_bound_product hr hN hScard (fun k hk ↦ (hSbounds k hk).1)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrpos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
    have hsq_ge : (2 * constDoubleLine r s μ *
          (N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ^ 2 ≤
        ‖(constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) •
          ∑ k ∈ S, tensorLegendreDerivL2 r k r‖ ^ 2 := by
      rw [hnorm_sq]
      have hc_sq : 0 ≤ (constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) ^ 2 := sq_nonneg _
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hc_sq)
      rw [constDoubleLine_def]
      have h4_eq : (4 : ℝ) ^ (4 * r - 2) = (2 : ℝ) ^ (8 * (r : ℝ) - 4) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, ← pow_mul, ← Real.rpow_natCast]
        congr 1
        have h4r : 2 ≤ 4 * r := by omega
        rw [Nat.cast_mul, Nat.cast_sub h4r]; push_cast; ring
      have h2_sq : ((2 : ℝ) ^ (4 * (r : ℝ) - 3 / 2)) ^ 2 = 2 * (2 : ℝ) ^ (8 * (r : ℝ) - 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two,
          show (4 * (r : ℝ) - 3 / 2) * (2 : ℕ) = 1 + (8 * (r : ℝ) - 4) by push_cast; ring,
          Real.rpow_add two_pos, Real.rpow_one]
      have hr1_eq : (r : ℝ) * (((r - 1).factorial : ℝ)) = (r.factorial : ℝ) := by
        exact_mod_cast Nat.mul_factorial_pred (Nat.ne_of_gt hr)
      have hr1_sq : (r : ℝ) ^ 2 * (((r - 1).factorial : ℝ) ^ 2) = (r.factorial : ℝ) ^ 2 := by
        rw [← mul_pow, hr1_eq]
      have hN_sq : (N : ℝ) ^ ((-μ - 1 / s) * 2) * (N : ℝ) ^ (4 * r + 1) =
          ((N : ℝ) ^ (-μ + 2 * (r : ℝ) - 1 / s + 1 / 2)) ^ 2 := by
        rw [← Real.rpow_natCast (N : ℝ) (4 * r + 1), ← Real.rpow_natCast,
          ← Real.rpow_mul hNpos.le, ← Real.rpow_add hNpos]
        congr 1; push_cast; ring
      have hN_sq_lhs : ((N : ℝ) ^ (-μ - 1 / s)) ^ 2 = (N : ℝ) ^ ((-μ - 1 / s) * 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]; norm_num
      have hr_ne : (r : ℝ) ≠ 0 := hrpos.ne'
      have h2_ne : (2 : ℝ) ^ (8 * (r : ℝ) - 4) ≠ 0 := (Real.rpow_pos_of_pos two_pos _).ne'
      have hrf_ne : (r.factorial : ℝ) ≠ 0 := by positivity
      have hr1f_ne : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
      have hsqrt_sq : Real.sqrt ((r : ℝ) + 1 / 2) ^ 2 = (r : ℝ) + 1 / 2 :=
        Real.sq_sqrt (by positivity)
      rw [mul_pow, mul_pow, mul_pow, div_pow, mul_pow, div_pow, hsqrt_sq, mul_pow (2 ^ _),
        h2_sq, h4_eq]
      have hr_mu_sq : ((r : ℝ) ^ (μ - 1)) ^ 2 = ((r : ℝ) ^ μ) ^ 2 * (r : ℝ)⁻¹ ^ 2 := by
        rw [Real.rpow_sub hrpos, Real.rpow_one, div_pow]
        ring
      have hr_neg_mu_sq : ((r : ℝ) ^ (-μ)) ^ 2 = ((r : ℝ) ^ μ)⁻¹ ^ 2 := by
        rw [Real.rpow_neg hrpos.le]
      rw [hr_mu_sq, ← hN_sq, ← hN_sq_lhs]
      have hru_ne : (r : ℝ) ^ μ ≠ 0 := (Real.rpow_pos_of_pos hrpos _).ne'
      apply le_of_eq
      rw [mul_pow, mul_pow, hr_neg_mu_sq, ← hr1_sq]
      field_simp [hru_ne, hr_ne, h2_ne, hrf_ne, hr1f_ne]
    have hsqrt_le := Real.sqrt_le_sqrt hsq_ge
    rw [Real.sqrt_sq (mul_nonneg (mul_nonneg zero_le_two (constDoubleLine_pos hr s μ).le)
      (by positivity)), Real.sqrt_sq (norm_nonneg _)] at hsqrt_le
    exact hsqrt_le

/-! ### 4. Concrete Intended-Domain Non-Vacuity Witnesses -/

/-- Non-vacuity witness on the actual domain: for any $r \ge 1$, $N \ge r$, $s \ge 1$, and
$\mu \ge 0$, there exists a nontrivial function `f ∈ InSmoothnessUnitBall s μ` with
`mixedDerivC r f ≠ 0`. -/
theorem witness_inSmoothnessUnitBall_nonempty {r N : ℕ} (hr : 1 ≤ r) (hrN : r ≤ N)
    {s μ : ℝ} (hs : 1 ≤ s) (hμ : 0 ≤ μ) :
    ∃ f : L2Square, f ≠ 0 ∧ InSmoothnessUnitBall s μ f ∧ mixedDerivC r f ≠ 0 := by
  have hN : 1 ≤ N := hr.trans hrN
  let S : Finset ℕ := (Finset.Icc (N + r) (3 * N + r)).filter (fun k ↦ k < 2 * N + r)
  have hScard : S.card = N := by
    have heq : S = Finset.Ico (N + r) (2 * N + r) := by
      ext k; simp only [S, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ico]; omega
    rw [heq, Nat.card_Ico]; omega
  have hSbounds : ∀ k ∈ S, N + r ≤ k ∧ k ≤ 3 * N + r := by
    intro k hk; exact ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1,
      (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2⟩
  have hS0 : 0 ∉ S := fun h0 ↦ by have := (hSbounds 0 h0).1; omega
  refine ⟨lowerWitnessF1 r N s μ S, ?_,
    lowerWitnessF1_inSmoothnessUnitBall hr hrN hs hμ hScard hSbounds, ?_⟩
  · intro hzero
    have hc := congrArg (fun g ↦ fourierLegendreCoeff g 0 0) hzero
    rw [fourierLegendreCoeff_zero, fourierLegendreCoeff_lowerWitnessF1 s μ 0 0,
      ite_eq_left ⟨rfl, rfl⟩, ite_eq_right (fun h ↦ hS0 h.1), add_zero] at hc
    exact (constTilde_pos s μ).ne' hc
  · intro hzero
    have hc : ‖mixedDerivC r (lowerWitnessF1 r N s μ S)‖ = 0 := by rw [hzero, norm_zero]
    rw [mixedDerivC_lowerWitnessF1 hr s μ hS0] at hc
    let q1 : UnitSquare := (⟨1, by norm_num, by norm_num⟩, ⟨1, by norm_num, by norm_num⟩)
    have hpt : |(constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) *
        ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 *
          (derivative^[r] (orthonormalLegendrePoly r)).eval 1| ≤ 0 := by
      have heval : ((constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) •
          ∑ k ∈ S, tensorLegendreDerivC r k r) q1 =
          (constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ)) *
            ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 *
              (derivative^[r] (orthonormalLegendrePoly r)).eval 1 := by
        simp only [ContinuousMap.coe_smul, ContinuousMap.coe_sum, Pi.smul_apply,
          Finset.sum_apply, smul_eq_mul, tensorLegendreDerivC_apply_eq]
        rfl
      rw [← heval, ← hc]
      exact (ContinuousMap.norm_coe_le_norm _ q1).trans_eq' (Real.norm_eq_abs _).symm
    have hprod := uniform_lower_bound_product r N hScard (fun k hk ↦ (hSbounds k hk).1)
    have hsum_eq : ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 *
        (derivative^[r] (orthonormalLegendrePoly r)).eval 1 =
        (derivative^[r] (orthonormalLegendrePoly r)).eval 1 *
          ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    have hpos1 : 0 < constTilde s μ * (N : ℝ) ^ (-μ - 1 / s) * (r : ℝ) ^ (-μ) := by
      have := constTilde_pos s μ; have : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      have : (0 : ℝ) < r := Nat.cast_pos.mpr hr; positivity
    have hpos2 : 0 < (derivative^[r] (orthonormalLegendrePoly r)).eval 1 *
        ∑ k ∈ S, (derivative^[r] (orthonormalLegendrePoly k)).eval 1 := by
      refine lt_of_lt_of_le ?_ hprod
      have : (0 : ℝ) < N := Nat.cast_pos.mpr hN; positivity
    rw [hsum_eq] at hpt
    linarith [abs_pos.mpr (mul_pos hpos1 hpos2).ne']

/-- Concrete non-vacuity check for `minimalRadiusC_ge_constLine_mul_rpow` at benchmark parameters
`r = 2, N = 4, s = 2, μ = 6, p = 2, δ = 1/2`. -/
theorem minimalRadiusC_nontrivial_witness :
    0 < (constLine 2 2 6 / 2) * ((4 : ℝ) ^ (-(6 : ℝ) + 2 * 2 - 1 / 2 + 3 / 2)) ∧
      ENNReal.ofReal ((constLine 2 2 6 / 2) * ((4 : ℝ) ^ (-(6 : ℝ) + 2 * 2 - 1 / 2 + 3 / 2))) ≤
        minimalRadiusC 2 4 2 6 2 (1 / 2) := by
  have hpos : 0 < (constLine 2 2 6 / 2) * ((4 : ℝ) ^ (-(6 : ℝ) + 2 * 2 - 1 / 2 + 3 / 2)) :=
    mul_pos (half_pos (constLine_pos (by norm_num) 2 6)) (by positivity)
  refine ⟨hpos, ?_⟩
  apply minimalRadiusC_ge_constLine_mul_rpow (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [ite_eq_right h2, ENNReal.toReal_ofNat]
  have htilde_le : constTilde 2 6 ≤ 1 := constTilde_le_one (by norm_num) 6
  have hr_le : ((2 : ℕ) : ℝ) ^ (-(6 : ℝ)) ≤ 1 / 2 := by
    rw [Nat.cast_ofNat, show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]
    norm_num
  have hN_le : ((4 : ℕ) : ℝ) ^ (-(6 : ℝ) - 1 / 2 + 1 / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  calc constTilde 2 6 * ((2 : ℕ) : ℝ) ^ (-(6 : ℝ)) *
        ((4 : ℕ) : ℝ) ^ (-(6 : ℝ) - 1 / 2 + 1 / 2)
      ≤ (1 * (1 / 2)) * 1 := mul_le_mul (mul_le_mul htilde_le hr_le (by positivity) zero_le_one)
          hN_le (by positivity) (by positivity)
    _ = 1 / 2 := by ring

/-- Concrete non-vacuity check for `minimalRadiusL2_ge_constDoubleLine_mul_rpow` at benchmark
parameters `r = 2, N = 4, s = 2, μ = 6, p = 2, δ = 1/2`. -/
theorem minimalRadiusL2_nontrivial_witness :
    0 < constDoubleLine 2 2 6 * ((4 : ℝ) ^ (-(6 : ℝ) + 2 * 2 - 1 / 2 + 1 / 2)) ∧
      ENNReal.ofReal (constDoubleLine 2 2 6 *
          ((4 : ℝ) ^ (-(6 : ℝ) + 2 * 2 - 1 / 2 + 1 / 2))) ≤
        minimalRadiusL2 2 4 2 6 2 (1 / 2) := by
  have hpos : 0 < constDoubleLine 2 2 6 *
      ((4 : ℝ) ^ (-(6 : ℝ) + 2 * 2 - 1 / 2 + 1 / 2)) :=
    mul_pos (constDoubleLine_pos (by norm_num) 2 6) (by positivity)
  refine ⟨hpos, ?_⟩
  apply minimalRadiusL2_ge_constDoubleLine_mul_rpow (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have h2 : (2 : ℝ≥0∞) ≠ ⊤ := ENNReal.ofNat_ne_top
  rw [ite_eq_right h2, ENNReal.toReal_ofNat]
  have htilde_le : constTilde 2 6 ≤ 1 := constTilde_le_one (by norm_num) 6
  have hr_le : ((2 : ℕ) : ℝ) ^ (-(6 : ℝ)) ≤ 1 / 2 := by
    rw [Nat.cast_ofNat, show (-(6 : ℝ)) = -((6 : ℕ) : ℝ) by norm_num, Real.rpow_neg zero_le_two,
      Real.rpow_natCast]
    norm_num
  have hN_le : ((4 : ℕ) : ℝ) ^ (-(6 : ℝ) - 1 / 2 + 1 / 2) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by norm_num)
  calc constTilde 2 6 * ((2 : ℕ) : ℝ) ^ (-(6 : ℝ)) *
        ((4 : ℕ) : ℝ) ^ (-(6 : ℝ) - 1 / 2 + 1 / 2)
      ≤ (1 * (1 / 2)) * 1 := mul_le_mul (mul_le_mul htilde_le hr_le (by positivity) zero_le_one)
          hN_le (by positivity) (by positivity)
    _ = 1 / 2 := by ring

end Papers.arxiv_2407_03327
