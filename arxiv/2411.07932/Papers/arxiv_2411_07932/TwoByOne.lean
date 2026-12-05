module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongmin Kim, "Inhomogeneous
   Khintchine–Groshev theorem without monotonicity", arXiv:2411.07932,
   https://arxiv.org/abs/2411.07932, DOI: https://doi.org/10.1112/blms.70114. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2411_07932.Preliminaries

import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.NumberTheory.DiophantineApproximation.Basic

/-!
# Quasi-Independence on Average for the $(2, 1)$ Inhomogeneous Khintchine–Groshev Theorem

This module formalizes Section 3.1 of Seongmin Kim, *Inhomogeneous Khintchine–Groshev theorem
without monotonicity* (`KG.tex`, lines 81–92 and 208–308):

1. **Dirichlet approximation sequence (`\label{a,b}`, `\label{a,b,q}`)**: coprime rational
   approximations `(dirichletNum y d, dirichletDen y d)` to an arbitrary real parameter `y` at
   each scale `d ≥ 1` (with totalized default `(0, 1)` at `d = 0`), together with the resulting
   $(2, 1)$ coprime target sets `dirichletTargetSet`.
2. **One-dimensional disjointness lemma (`\label{mainlemma}`)**: strong emptiness of
   `coprimeTargetSet 1 1 (finOneVec a) b (fun _ ↦ y) (finOneVec d) (ψ q) ∩`
   `DiophantineApproximation.inhomLinearFormSet 1 1 (fun _ ↦ y) (finOneVec e) (ψ r)` under
   `1 ≤ r < q`, `1 ≤ |e| < |d|`, `3 ≤ gcd(|d|, |e|)`, `2 * |d|^2 ≤ r`, `ψ q ≤ q⁻¹`, `ψ r ≤ r⁻¹`,
   and Dirichlet approximation bounds on `(a, b)`, yielding measure-zero corollaries for
   Dirichlet-chosen coprime target sets.
3. **Quasi-independence on average (`\label{thm3}`) and divergence companion**: divergence of
   `ProbabilityTheory.shellMeasureSum` for `dirichletTargetSet` whenever
   `∑_{q ≥ 1} q * ψ(q) = ∞`, and `ProbabilityTheory.IsShellQuasiIndepOnAverage` when additionally
   `ψ q ≤ q⁻¹` for all `q ≥ 1`, proved via reduction to one dimension (Step 1), the divisor-power
   bound `τ(q) ≤ C_{1/6} q^{1/6}` on the `gcd ≥ 3` regime (Step 2), and the totient-sigma bound
   `φ(q) σ₁(q) ≤ q²` on the `gcd ≤ 2` regime (Step 3).
4. **Non-vacuity witnesses**: positive and negative membership witnesses for `dirichletTargetSet`
   on `Fin 2 × Fin 1 → ℝ`.

## Main declarations

- `Papers.«arxiv-2411.07932».exists_dirichlet_coprime_approx`,
  `Papers.«arxiv-2411.07932».dirichletNum`,
  `Papers.«arxiv-2411.07932».dirichletDen`,
  `Papers.«arxiv-2411.07932».one_le_dirichletDen`,
  `Papers.«arxiv-2411.07932».dirichletDen_le`,
  `Papers.«arxiv-2411.07932».gcd_dirichletNum_dirichletDen`,
  `Papers.«arxiv-2411.07932».gcd_vecGcd_finOneVec_dirichletNum_dirichletDen`,
  `Papers.«arxiv-2411.07932».abs_dirichletDen_mul_sub_dirichletNum_lt`,
  `Papers.«arxiv-2411.07932».dirichletTargetSet`,
  `Papers.«arxiv-2411.07932».measurableSet_dirichletTargetSet`,
  `Papers.«arxiv-2411.07932».dirichletTargetSet_subset_unitCube`,
  `Papers.«arxiv-2411.07932».dirichletTargetSet_subset_inhomLinearFormSet`
- `Papers.«arxiv-2411.07932».coprimeTargetSet_one_one_inter_inhomLinearFormSet_eq_empty`,
  `Papers.«arxiv-2411.07932».volume_coprimeTargetSet_one_one_inter_eq_zero`,
  `Papers.«arxiv-2411.07932».volume_real_coprimeTargetSet_one_one_inter_eq_zero`
- `Papers.«arxiv-2411.07932».tendsto_shellMeasureSum_dirichletTargetSet`,
  `Papers.«arxiv-2411.07932».isShellQuasiIndepOnAverage_dirichletTargetSet`
- `Papers.«arxiv-2411.07932».zero_mem_dirichletTargetSet_fin_two_one`,
  `Papers.«arxiv-2411.07932».zero_notMem_dirichletTargetSet_fin_two_one`

## Source correspondence

Corresponds to lines 81–92 and Section 3.1 (lines 208–308) of
`KG.tex`:
- `\label{a,b}`, `\label{a,b,q}`: `exists_dirichlet_coprime_approx`, `dirichletNum`,
  `dirichletDen`, `dirichletTargetSet`, and their specification lemmas.
- `\label{mainlemma}`: `coprimeTargetSet_one_one_inter_inhomLinearFormSet_eq_empty`,
  `volume_coprimeTargetSet_one_one_inter_eq_zero`,
  `volume_real_coprimeTargetSet_one_one_inter_eq_zero`.
- `\label{thm3}`: `tendsto_shellMeasureSum_dirichletTargetSet`,
  `isShellQuasiIndepOnAverage_dirichletTargetSet`.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Measure Set
open scoped ENNReal

namespace Papers.arxiv_2411_07932

open DiophantineApproximation

/-! ### Section 1: Dirichlet Approximation Sequence and Coprime Target Sets -/

section DirichletSequence

/-- By Dirichlet's approximation theorem, for every real number `y` and positive integer `d`, there
exist coprime integers `a : ℤ` and `b : ℕ` with `1 ≤ b ≤ d` and `|b * y - a| < 1 / d`. -/
theorem exists_dirichlet_coprime_approx (y : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ (a : ℤ) (b : ℕ), 1 ≤ b ∧ b ≤ d ∧ Nat.gcd a.natAbs b = 1 ∧
      |(b : ℝ) * y - (a : ℝ)| < 1 / (d : ℝ) := by
  obtain ⟨q, hq_dist, hq_den⟩ := Real.exists_rat_abs_sub_le_and_den_le y hd
  refine ⟨q.num, q.den, q.den_pos, hq_den, q.reduced, ?_⟩
  have hb_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.den_pos
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hmul : (q.den : ℝ) * y - (q.num : ℝ) = (q.den : ℝ) * (y - (q : ℝ)) := by
    rw [Rat.cast_def]; field_simp [hb_pos.ne']
  rw [hmul, abs_mul, abs_of_pos hb_pos]
  calc (q.den : ℝ) * |y - (q : ℝ)|
      ≤ (q.den : ℝ) * (1 / (((d : ℝ) + 1) * (q.den : ℝ))) :=
        mul_le_mul_of_nonneg_left hq_dist hb_pos.le
    _ = 1 / ((d : ℝ) + 1) := by field_simp [hb_pos.ne']
    _ < 1 / (d : ℝ) := one_div_lt_one_div_of_lt hd_pos (lt_add_one (d : ℝ))

/-- Chosen Dirichlet approximation numerator `a_d ∈ ℤ` for `y : ℝ` at scale `d : ℕ` (defaulting to
`0` when `d = 0`). -/
noncomputable def dirichletNum (y : ℝ) (d : ℕ) : ℤ :=
  if hd : 1 ≤ d then (exists_dirichlet_coprime_approx y hd).choose else 0

/-- Chosen Dirichlet approximation denominator `b_d ∈ ℕ` for `y : ℝ` at scale `d : ℕ` (defaulting
to `1` when `d = 0`). -/
noncomputable def dirichletDen (y : ℝ) (d : ℕ) : ℕ :=
  if hd : 1 ≤ d then (exists_dirichlet_coprime_approx y hd).choose_spec.choose else 1

lemma dirichletNum_def (y : ℝ) (d : ℕ) :
    dirichletNum y d =
      if hd : 1 ≤ d then (exists_dirichlet_coprime_approx y hd).choose else 0 := rfl

lemma dirichletDen_def (y : ℝ) (d : ℕ) :
    dirichletDen y d =
      if hd : 1 ≤ d then (exists_dirichlet_coprime_approx y hd).choose_spec.choose else 1 := rfl

/-- The chosen Dirichlet denominator `dirichletDen y d` is always at least `1`. -/
theorem one_le_dirichletDen (y : ℝ) (d : ℕ) : 1 ≤ dirichletDen y d := by
  rw [dirichletDen_def]; split_ifs with hd
  · exact (exists_dirichlet_coprime_approx y hd).choose_spec.choose_spec.1
  · exact le_rfl

/-- For every `d ≥ 1`, the chosen Dirichlet denominator satisfies `dirichletDen y d ≤ d`. -/
theorem dirichletDen_le (y : ℝ) {d : ℕ} (hd : 1 ≤ d) : dirichletDen y d ≤ d := by
  rw [dirichletDen_def]; simp only [hd, ↓reduceDIte]
  exact (exists_dirichlet_coprime_approx y hd).choose_spec.choose_spec.2.1

/-- For every `d : ℕ`, the chosen Dirichlet pair satisfies `gcd(|a_d|, b_d) = 1`. -/
theorem gcd_dirichletNum_dirichletDen (y : ℝ) (d : ℕ) :
    Nat.gcd (dirichletNum y d).natAbs (dirichletDen y d) = 1 := by
  rw [dirichletNum_def, dirichletDen_def]; split_ifs with hd
  · exact (exists_dirichlet_coprime_approx y hd).choose_spec.choose_spec.2.2.1
  · simp

/-- For every `d : ℕ`, `Int.vecGcd (finOneVec (dirichletNum y d))` is coprime to
`dirichletDen y d`. -/
theorem gcd_vecGcd_finOneVec_dirichletNum_dirichletDen (y : ℝ) (d : ℕ) :
    Nat.gcd (Int.vecGcd (finOneVec (dirichletNum y d))) (dirichletDen y d) = 1 := by
  rw [vecGcd_finOneVec]; exact gcd_dirichletNum_dirichletDen y d

/-- For every `d ≥ 1`, the chosen Dirichlet pair satisfies `|b_d * y - a_d| < 1 / d`. -/
theorem abs_dirichletDen_mul_sub_dirichletNum_lt (y : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    |(dirichletDen y d : ℝ) * y - (dirichletNum y d : ℝ)| < 1 / (d : ℝ) := by
  rw [dirichletNum_def, dirichletDen_def]; simp only [hd, ↓reduceDIte]
  exact (exists_dirichlet_coprime_approx y hd).choose_spec.choose_spec.2.2.2

/-- The Dirichlet-specialized $(2, 1)$ coprime target set attached to `y : ℝ`, `q : Fin 2 → ℤ`,
and tolerance `δ : ℝ`, obtained by choosing `(a_q, b_q) = (dirichletNum y d, dirichletDen y d)`
at `d = Int.vecGcd q`. -/
noncomputable def dirichletTargetSet (y : ℝ) (q : Fin 2 → ℤ) (δ : ℝ) : Set (Fin 2 × Fin 1 → ℝ) :=
  coprimeTargetSet 2 1 (finOneVec (dirichletNum y (Int.vecGcd q)))
    (dirichletDen y (Int.vecGcd q)) (fun _ ↦ y) q δ

lemma dirichletTargetSet_def (y : ℝ) (q : Fin 2 → ℤ) (δ : ℝ) :
    dirichletTargetSet y q δ =
      coprimeTargetSet 2 1 (finOneVec (dirichletNum y (Int.vecGcd q)))
        (dirichletDen y (Int.vecGcd q)) (fun _ ↦ y) q δ := rfl

@[simp, grind =]
lemma mem_dirichletTargetSet {y : ℝ} {q : Fin 2 → ℤ} {δ : ℝ} {x : Fin 2 × Fin 1 → ℝ} :
    x ∈ dirichletTargetSet y q δ ↔
      x ∈ coprimeTargetSet 2 1 (finOneVec (dirichletNum y (Int.vecGcd q)))
        (dirichletDen y (Int.vecGcd q)) (fun _ ↦ y) q δ := Iff.rfl

/-- Every `dirichletTargetSet` is measurable. -/
theorem measurableSet_dirichletTargetSet (y : ℝ) (q : Fin 2 → ℤ) (δ : ℝ) :
    MeasurableSet (dirichletTargetSet y q δ) :=
  measurableSet_coprimeTargetSet 2 1 _ _ _ q δ

/-- Every `dirichletTargetSet` lies inside `DiophantineApproximation.unitCube (Fin 2 × Fin 1)`. -/
theorem dirichletTargetSet_subset_unitCube (y : ℝ) (q : Fin 2 → ℤ) (δ : ℝ) :
    dirichletTargetSet y q δ ⊆ unitCube (Fin 2 × Fin 1) :=
  coprimeTargetSet_subset_unitCube 2 1 _ _ _ q δ

/-- Every `dirichletTargetSet` is a subset of
`DiophantineApproximation.inhomLinearFormSet 2 1 (fun _ ↦ y) q δ`. -/
theorem dirichletTargetSet_subset_inhomLinearFormSet (y : ℝ) (q : Fin 2 → ℤ) (δ : ℝ) :
    dirichletTargetSet y q δ ⊆ inhomLinearFormSet 2 1 (fun _ ↦ y) q δ :=
  coprimeTargetSet_subset_inhomLinearFormSet 2 1 _ _ _ q δ

end DirichletSequence

/-! ### Section 2: One-Dimensional Disjointness Lemma -/

section MainDisjointnessLemma

/-- Strong one-dimensional disjointness: under `1 ≤ r < q`, `1 ≤ |e| < |d|`, `3 ≤ gcd(|d|, |e|)`,
`2 * |d|^2 ≤ r`, `1 ≤ b ≤ |d|`, `|b * y - a| < 1 / |d|`, `ψ q ≤ q⁻¹`, and `ψ r ≤ r⁻¹`, the
one-dimensional coprime target set at `(d, ψ q)` is disjoint from the unrestricted inhomogeneous
target set at `(e, ψ r)`. -/
theorem coprimeTargetSet_one_one_inter_inhomLinearFormSet_eq_empty
    {y : ℝ} {ψ : ℕ → ℝ} {q r : ℕ} {d e : ℤ} {a : ℤ} {b : ℕ}
    (hr : 1 ≤ r) (hrq : r < q) (he : 1 ≤ e.natAbs) (hed : e.natAbs < d.natAbs)
    (hgcd : 3 ≤ Nat.gcd d.natAbs e.natAbs) (hr_ge : 2 * d.natAbs ^ 2 ≤ r)
    (hb_pos : 1 ≤ b) (hb_le : b ≤ d.natAbs)
    (hy : |(b : ℝ) * y - (a : ℝ)| < 1 / (d.natAbs : ℝ))
    (hψq : ψ q ≤ (q : ℝ)⁻¹) (hψr : ψ r ≤ (r : ℝ)⁻¹) :
    coprimeTargetSet 1 1 (finOneVec a) b (fun _ ↦ y) (finOneVec d) (ψ q) ∩
      inhomLinearFormSet 1 1 (fun _ ↦ y) (finOneVec e) (ψ r) = ∅ := by
  ext x; simp only [mem_inter_iff, mem_empty_iff_false, iff_false]
  rintro ⟨hx_cop, hx_inhom⟩
  rw [mem_coprimeTargetSet] at hx_cop; rw [mem_inhomLinearFormSet] at hx_inhom
  obtain ⟨_, p, hp_lt, hp_cop⟩ := hx_cop; obtain ⟨_, s, hs_lt⟩ := hx_inhom
  set u : ℝ := x (0, 0)
  have hd_pos : (0 : ℝ) < (d.natAbs : ℝ) := Nat.cast_pos.mpr (lt_of_le_of_lt he hed).le
  have he_pos : (0 : ℝ) < (e.natAbs : ℝ) := Nat.cast_pos.mpr he
  have hb_pos_r : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb_pos
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hd_ne : (d : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (by omega))
  have he_ne : (e : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (Int.natAbs_ne_zero.mp (by omega))
  have hd_abs : |(d : ℝ)| = (d.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have he_abs : |(e : ℝ)| = (e.natAbs : ℝ) := by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
  have hdist_u_p : |u - ((p 0 : ℝ) + y) / (d : ℝ)| < ψ q / (d.natAbs : ℝ) := by
    have hpu : |(d : ℝ) * u - (p 0 : ℝ) - y| < ψ q := by
      simpa [u, realLinearForm_apply, finOneVec_apply] using hp_lt 0
    have heq : u - ((p 0 : ℝ) + y) / (d : ℝ) = ((d : ℝ) * u - (p 0 : ℝ) - y) / (d : ℝ) := by
      field_simp [hd_ne]; ring
    rw [heq, abs_div, hd_abs]; exact div_lt_div_of_pos_right hpu hd_pos
  have hdist_u_s : |u - ((s 0 : ℝ) + y) / (e : ℝ)| < ψ r / (e.natAbs : ℝ) := by
    have hsu : |(e : ℝ) * u - (s 0 : ℝ) - y| < ψ r := by
      simpa [u, realLinearForm_apply, finOneVec_apply] using hs_lt 0
    have heq : u - ((s 0 : ℝ) + y) / (e : ℝ) = ((e : ℝ) * u - (s 0 : ℝ) - y) / (e : ℝ) := by
      field_simp [he_ne]; ring
    rw [heq, abs_div, he_abs]; exact div_lt_div_of_pos_right hsu he_pos
  have hcenter_lt : |((p 0 : ℝ) + y) / (d : ℝ) - ((s 0 : ℝ) + y) / (e : ℝ)| <
      ψ q / (d.natAbs : ℝ) + ψ r / (e.natAbs : ℝ) := by
    have htri : |((p 0 : ℝ) + y) / (d : ℝ) - ((s 0 : ℝ) + y) / (e : ℝ)| ≤
        |u - ((p 0 : ℝ) + y) / (d : ℝ)| + |u - ((s 0 : ℝ) + y) / (e : ℝ)| := by
      rw [show ((p 0 : ℝ) + y) / (d : ℝ) - ((s 0 : ℝ) + y) / (e : ℝ) =
        (u - ((s 0 : ℝ) + y) / (e : ℝ)) - (u - ((p 0 : ℝ) + y) / (d : ℝ)) by ring]
      exact (abs_sub _ _).trans_eq (add_comm _ _)
    linarith
  have hcop_bp : Nat.Coprime d.natAbs ((b : ℤ) * p 0 + a).natAbs := by
    rw [coprimeCoordCond_iff, vecGcd_finOneVec] at hp_cop
    have hfun : (fun j : Fin 1 ↦ (b : ℤ) * p j + finOneVec a j) =
        finOneVec ((b : ℤ) * p 0 + a) := by ext j; fin_cases j; rfl
    rwa [hfun, vecGcd_finOneVec] at hp_cop
  set N : ℤ := ((b : ℤ) * p 0 + a) * e - ((b : ℤ) * s 0 + a) * d
  have hN_ne : N ≠ 0 := fun hN0 ↦ by
    have heq : ((b : ℤ) * p 0 + a) * e = ((b : ℤ) * s 0 + a) * d := sub_eq_zero.mp hN0
    have hdvd_mul : d.natAbs ∣ ((b : ℤ) * p 0 + a).natAbs * e.natAbs := by
      rw [← Int.natAbs_mul, heq, Int.natAbs_mul]; exact dvd_mul_left _ _
    exact (Nat.le_of_dvd he (hcop_bp.dvd_of_dvd_mul_left hdvd_mul)).not_gt hed
  have hN_ge : (3 : ℝ) ≤ |(N : ℝ)| := by
    have hgcd_dvd : Nat.gcd d.natAbs e.natAbs ∣ N.natAbs := by
      rw [← Int.natCast_dvd]
      exact dvd_sub ((Int.natCast_dvd.mpr (Nat.gcd_dvd_right d.natAbs e.natAbs)).mul_left _)
        ((Int.natCast_dvd.mpr (Nat.gcd_dvd_left d.natAbs e.natAbs)).mul_left _)
    have hle : 3 ≤ N.natAbs := hgcd.trans (Nat.le_of_dvd (Int.natAbs_pos.mpr hN_ne) hgcd_dvd)
    rw [show |(N : ℝ)| = (N.natAbs : ℝ) by rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp]
    exact_mod_cast hle
  have herr_lt : |((b : ℝ) * y - (a : ℝ)) * ((e : ℝ) - (d : ℝ))| < 2 := by
    have hed_diff : |(e : ℝ) - (d : ℝ)| < 2 * (d.natAbs : ℝ) := by
      have htri : |(e : ℝ) - (d : ℝ)| ≤ |(e : ℝ)| + |(d : ℝ)| := abs_sub (e : ℝ) (d : ℝ)
      rw [he_abs, hd_abs] at htri
      have hed_r : (e.natAbs : ℝ) < (d.natAbs : ℝ) := by exact_mod_cast hed
      linarith
    rw [abs_mul]
    calc |(b : ℝ) * y - (a : ℝ)| * |(e : ℝ) - (d : ℝ)|
        ≤ (1 / (d.natAbs : ℝ)) * |(e : ℝ) - (d : ℝ)| :=
          mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)
      _ < (1 / (d.natAbs : ℝ)) * (2 * (d.natAbs : ℝ)) :=
          mul_lt_mul_of_pos_left hed_diff (one_div_pos.mpr hd_pos)
      _ = 2 := by field_simp [hd_pos.ne']
  have hcenter_gt : 1 / ((b : ℝ) * (d.natAbs : ℝ) * (e.natAbs : ℝ)) <
      |((p 0 : ℝ) + y) / (d : ℝ) - ((s 0 : ℝ) + y) / (e : ℝ)| := by
    have hcenter_id : ((p 0 : ℝ) + y) / (d : ℝ) - ((s 0 : ℝ) + y) / (e : ℝ) =
        ((N : ℝ) + ((b : ℝ) * y - (a : ℝ)) * ((e : ℝ) - (d : ℝ))) /
          ((b : ℝ) * (d : ℝ) * (e : ℝ)) := by
      dsimp only [N]; push_cast; field_simp [hb_pos_r.ne', hd_ne, he_ne]; ring
    have hnum_gt : (1 : ℝ) < |(N : ℝ) + ((b : ℝ) * y - (a : ℝ)) * ((e : ℝ) - (d : ℝ))| := by
      linarith [abs_sub_abs_le_abs_add (N : ℝ) (((b : ℝ) * y - (a : ℝ)) * ((e : ℝ) - (d : ℝ)))]
    rw [hcenter_id, abs_div, abs_mul, abs_mul, abs_of_pos hb_pos_r, hd_abs, he_abs]
    exact div_lt_div_of_pos_right hnum_gt (by positivity)
  have hradii_lt : ψ q / (d.natAbs : ℝ) + ψ r / (e.natAbs : ℝ) <
      1 / ((b : ℝ) * (d.natAbs : ℝ) * (e.natAbs : ℝ)) := by
    have h1 : ψ q / (d.natAbs : ℝ) ≤ 1 / ((q : ℝ) * (d.natAbs : ℝ)) :=
      (div_le_div_of_nonneg_right hψq hd_pos.le).trans_eq (by rw [div_eq_mul_inv, one_div, mul_inv])
    have h2 : 1 / ((q : ℝ) * (d.natAbs : ℝ)) < 1 / ((r : ℝ) * (e.natAbs : ℝ)) :=
      one_div_lt_one_div_of_lt (by positivity) (mul_lt_mul'' (by exact_mod_cast hrq)
        (by exact_mod_cast hed) hr_pos.le he_pos.le)
    have h3 : ψ r / (e.natAbs : ℝ) ≤ 1 / ((r : ℝ) * (e.natAbs : ℝ)) :=
      (div_le_div_of_nonneg_right hψr he_pos.le).trans_eq (by rw [div_eq_mul_inv, one_div, mul_inv])
    have h4 : 2 / ((r : ℝ) * (e.natAbs : ℝ)) ≤ 1 / ((d.natAbs : ℝ) ^ 2 * (e.natAbs : ℝ)) := by
      have hr_ge_r : 2 * (d.natAbs : ℝ) ^ 2 ≤ (r : ℝ) := by exact_mod_cast hr_ge
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
    have h5 : 1 / ((d.natAbs : ℝ) ^ 2 * (e.natAbs : ℝ)) ≤
        1 / ((b : ℝ) * (d.natAbs : ℝ) * (e.natAbs : ℝ)) := by
      refine one_div_le_one_div_of_le (by positivity) ?_
      have hb_le_r : (b : ℝ) ≤ (d.natAbs : ℝ) := by exact_mod_cast hb_le
      calc (b : ℝ) * (d.natAbs : ℝ) * (e.natAbs : ℝ)
          = (b : ℝ) * ((d.natAbs : ℝ) * (e.natAbs : ℝ)) := by ring
        _ ≤ (d.natAbs : ℝ) * ((d.natAbs : ℝ) * (e.natAbs : ℝ)) :=
            mul_le_mul_of_nonneg_right hb_le_r (by positivity)
        _ = (d.natAbs : ℝ) ^ 2 * (e.natAbs : ℝ) := by ring
    have hsum : 1 / ((r : ℝ) * (e.natAbs : ℝ)) + 1 / ((r : ℝ) * (e.natAbs : ℝ)) =
        2 / ((r : ℝ) * (e.natAbs : ℝ)) := by ring
    linarith
  linarith

/-- Measure-zero corollary of one-dimensional disjointness for Dirichlet-chosen coprime target
sets (`ENNReal` volume). -/
theorem volume_coprimeTargetSet_one_one_inter_eq_zero {y : ℝ} {ψ : ℕ → ℝ} {q r : ℕ} {d e : ℤ}
    (hr : 1 ≤ r) (hrq : r < q) (he : 1 ≤ e.natAbs) (hed : e.natAbs < d.natAbs)
    (hgcd : 3 ≤ Nat.gcd d.natAbs e.natAbs) (hr_ge : 2 * d.natAbs ^ 2 ≤ r)
    (hψq : ψ q ≤ (q : ℝ)⁻¹) (hψr : ψ r ≤ (r : ℝ)⁻¹) :
    volume (coprimeTargetSet 1 1 (finOneVec (dirichletNum y d.natAbs))
        (dirichletDen y d.natAbs) (fun _ ↦ y) (finOneVec d) (ψ q) ∩
      coprimeTargetSet 1 1 (finOneVec (dirichletNum y e.natAbs))
        (dirichletDen y e.natAbs) (fun _ ↦ y) (finOneVec e) (ψ r)) = 0 := by
  have hd_pos : 1 ≤ d.natAbs := (lt_of_le_of_lt he hed).le
  have hemp := coprimeTargetSet_one_one_inter_inhomLinearFormSet_eq_empty hr hrq he hed hgcd hr_ge
    (one_le_dirichletDen y d.natAbs) (dirichletDen_le y hd_pos)
    (abs_dirichletDen_mul_sub_dirichletNum_lt y hd_pos) hψq hψr
  have hsub : coprimeTargetSet 1 1 (finOneVec (dirichletNum y d.natAbs))
        (dirichletDen y d.natAbs) (fun _ ↦ y) (finOneVec d) (ψ q) ∩
      coprimeTargetSet 1 1 (finOneVec (dirichletNum y e.natAbs))
        (dirichletDen y e.natAbs) (fun _ ↦ y) (finOneVec e) (ψ r) ⊆ ∅ := by
    rw [← hemp]
    exact Set.inter_subset_inter_right _ (coprimeTargetSet_subset_inhomLinearFormSet _ _ _ _ _ _ _)
  rw [Set.subset_empty_iff.mp hsub, measure_empty]

/-- Real-valued measure-zero corollary of one-dimensional disjointness for Dirichlet-chosen coprime
target sets. -/
theorem volume_real_coprimeTargetSet_one_one_inter_eq_zero {y : ℝ} {ψ : ℕ → ℝ} {q r : ℕ}
    {d e : ℤ} (hr : 1 ≤ r) (hrq : r < q) (he : 1 ≤ e.natAbs) (hed : e.natAbs < d.natAbs)
    (hgcd : 3 ≤ Nat.gcd d.natAbs e.natAbs) (hr_ge : 2 * d.natAbs ^ 2 ≤ r)
    (hψq : ψ q ≤ (q : ℝ)⁻¹) (hψr : ψ r ≤ (r : ℝ)⁻¹) :
    volume.real (coprimeTargetSet 1 1 (finOneVec (dirichletNum y d.natAbs))
        (dirichletDen y d.natAbs) (fun _ ↦ y) (finOneVec d) (ψ q) ∩
      coprimeTargetSet 1 1 (finOneVec (dirichletNum y e.natAbs))
        (dirichletDen y e.natAbs) (fun _ ↦ y) (finOneVec e) (ψ r)) = 0 := by
  rw [Measure.real,
    volume_coprimeTargetSet_one_one_inter_eq_zero hr hrq he hed hgcd hr_ge hψq hψr,
    ENNReal.toReal_zero]

end MainDisjointnessLemma

/-! ### Section 3: Quasi-Independence on Average for $(n, m) = (2, 1)$ -/

section QuasiIndependenceTwoByOne

private lemma restrict_unitCube_real_eq {n m : ℕ} {S : Set (Fin n × Fin m → ℝ)}
    (hS : MeasurableSet S) (hsub : S ⊆ unitCube (Fin n × Fin m)) :
    ((volume : Measure (Fin n × Fin m → ℝ)).restrict (unitCube (Fin n × Fin m))).real S =
      volume.real S := by
  rw [Measure.real, Measure.real, Measure.restrict_apply hS, Set.inter_eq_left.mpr hsub]

private lemma sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (Q : ℕ) :
    ∑ q ∈ Finset.Icc 1 Q, f q = ∑ k ∈ Finset.range Q, f (k + 1) := by
  refine Finset.sum_nbij (fun q ↦ q - 1) ?_ ?_ ?_ ?_
  · intro q hq; rw [Finset.mem_Icc] at hq; exact Finset.mem_range.mpr (by omega)
  · intro q₁ hq₁ q₂ hq₂ h
    rw [Finset.mem_coe, Finset.mem_Icc] at hq₁ hq₂; dsimp only at h; omega
  · intro k hk; rw [Finset.mem_coe, Finset.mem_range] at hk
    exact ⟨k + 1, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by simp⟩
  · intro q hq; rw [Finset.mem_Icc] at hq; rw [Nat.sub_add_cancel hq.1]

private lemma tendsto_sum_Icc_mul_atTop {ψ : ℕ → ℝ} (hψ0 : ∀ q, 1 ≤ q → 0 ≤ ψ q)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ψ (q + 1)) :
    Filter.Tendsto (fun Q : ℕ ↦ ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * ψ q)
      Filter.atTop Filter.atTop := by
  have hnn : ∀ k : ℕ, 0 ≤ ((k + 1 : ℕ) : ℝ) * ψ (k + 1) := fun k ↦
    mul_nonneg (Nat.cast_nonneg _) (hψ0 (k + 1) (Nat.succ_pos k))
  have hmono : Monotone fun Q : ℕ ↦ ∑ k ∈ Finset.range Q, ((k + 1 : ℕ) : ℝ) * ψ (k + 1) :=
    fun _ _ h ↦ Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono h) fun k _ _ ↦ hnn k
  have hrng : Filter.Tendsto (fun Q : ℕ ↦ ∑ k ∈ Finset.range Q, ((k + 1 : ℕ) : ℝ) * ψ (k + 1))
      Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
    by_contra hnot; push Not at hnot
    refine hdiv (summable_of_sum_range_le hnn (c := M) fun N ↦ ?_)
    obtain ⟨Q, hNQ, hQM⟩ := hnot N; exact (hmono hNQ).trans hQM.le
  exact hrng.congr fun Q ↦ (sum_Icc_one_eq_sum_range (fun q ↦ (q : ℝ) * ψ q) Q).symm

local instance instIsProbabilityMeasureVolumeRestrictUnitCubeTwoOne : IsProbabilityMeasure
    ((volume : Measure (Fin 2 × Fin 1 → ℝ)).restrict (unitCube (Fin 2 × Fin 1))) :=
  isProbabilityMeasure_volume_restrict_unitCube (Fin 2 × Fin 1)

/-- Divergence of the cumulative shell volume sum `shellMeasureSum` for `dirichletTargetSet`
whenever `∑_{q ≥ 1} q * ψ(q) = ∞` and `0 ≤ ψ(q) < 1 / 2` for all `q ≥ 1`. -/
theorem tendsto_shellMeasureSum_dirichletTargetSet (y : ℝ) {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q ∧ ψ q < 1 / 2)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ψ (q + 1)) :
    Filter.Tendsto
      (ProbabilityTheory.shellMeasureSum (volume.restrict (unitCube (Fin 2 × Fin 1)))
        (Int.shellFinset (Fin 2)) (fun q ↦ dirichletTargetSet y q (ψ (Int.supNorm q))))
      Filter.atTop Filter.atTop := by
  have hcomp : ∀ Q : ℕ, (1 / 2 : ℝ) * ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * ψ q ≤
      ProbabilityTheory.shellMeasureSum (volume.restrict (unitCube (Fin 2 × Fin 1)))
        (Int.shellFinset (Fin 2)) (fun q ↦ dirichletTargetSet y q (ψ (Int.supNorm q))) Q := by
    intro Q; rw [ProbabilityTheory.shellMeasureSum_def]
    rw [Finset.sum_congr rfl fun q _ ↦
      restrict_unitCube_real_eq (measurableSet_dirichletTargetSet y q _)
        (dirichletTargetSet_subset_unitCube y q _)]
    have hlow := (sum_volume_coprimeTargetSet_comparable (n := 2) (m := 1) (by decide) (by decide)
      (by decide) hψ (fun q ↦ finOneVec (dirichletNum y (Int.vecGcd q)))
      (fun q ↦ dirichletDen y (Int.vecGcd q)) (fun _ _ ↦ y)
      (fun q _ ↦ gcd_vecGcd_finOneVec_dirichletNum_dirichletDen y (Int.vecGcd q)) Q).1
    simpa only [dirichletTargetSet_def, Nat.reduceSub, pow_one,
      show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] using hlow
  exact tendsto_atTop_mono hcomp
    ((tendsto_sum_Icc_mul_atTop (fun q hq ↦ (hψ q hq).1) hdiv).const_mul_atTop
      (by norm_num : (0 : ℝ) < 1 / 2))

private lemma eq_or_eq_neg_of_areParallel_of_supNorm_eq {v w : Fin 2 → ℤ} (hv : v ≠ 0)
    (hpar : Int.AreParallel v w) (hsup : Int.supNorm w = Int.supNorm v) : w = v ∨ w = -v := by
  have hw : w ≠ 0 := fun h0 ↦ hv (Int.supNorm_eq_zero_iff.mp (by rw [← hsup, h0, Int.supNorm_zero]))
  have hprim := (Int.areParallel_iff_primVec_eq_or_neg hv hw).mp hpar
  have hpk_pos : 0 < Int.supNorm (Int.primVec v) :=
    Int.supNorm_pos_of_ne_zero fun h0 ↦ hv (by rw [← Int.vecGcd_smul_primVec v, h0, smul_zero])
  have hpk_eq : Int.supNorm (Int.primVec w) = Int.supNorm (Int.primVec v) :=
    hprim.elim (fun h ↦ by rw [h]) (fun h ↦ by rw [← Int.supNorm_neg, ← h])
  have hgcd_eq : Int.vecGcd w = Int.vecGcd v := Nat.eq_of_mul_eq_mul_right hpk_pos (by
    rw [← Int.supNorm_eq_vecGcd_mul_supNorm_primVec v, ← hpk_eq,
      ← Int.supNorm_eq_vecGcd_mul_supNorm_primVec w, hsup])
  rcases hprim with hpos | hneg
  · left; rw [← Int.vecGcd_smul_primVec w, ← Int.vecGcd_smul_primVec v, hgcd_eq, hpos]
  · right; have hneg' : Int.primVec w = -Int.primVec v := by rw [hneg, neg_neg]
    rw [← Int.vecGcd_smul_primVec w, ← Int.vecGcd_smul_primVec v, hgcd_eq, hneg', smul_neg]

private lemma exists_smul_primVec_of_areParallel_lt {v w : Fin 2 → ℤ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hpar : Int.AreParallel v w) (hsup : Int.supNorm w < Int.supNorm v) :
    ∃ e : ℤ, w = e • Int.primVec v ∧ 1 ≤ e.natAbs ∧ e.natAbs < Int.vecGcd v ∧
      e.natAbs = Int.vecGcd w ∧ Int.supNorm w = e.natAbs * (Int.supNorm v / Int.vecGcd v) := by
  have hd_pos : 0 < Int.vecGcd v := Int.vecGcd_pos_iff.mpr hv
  have hpk_eq : Int.supNorm (Int.primVec v) = Int.supNorm v / Int.vecGcd v :=
    Nat.eq_of_mul_eq_mul_left hd_pos (by
      rw [← Int.supNorm_eq_vecGcd_mul_supNorm_primVec v,
        Nat.mul_div_cancel' (Int.vecGcd_dvd_supNorm v)])
  have h_common (e : ℤ) (he_eq : w = e • Int.primVec v) (he_abs : e.natAbs = Int.vecGcd w) :
      1 ≤ e.natAbs ∧ e.natAbs < Int.vecGcd v ∧ e.natAbs = Int.vecGcd w ∧
        Int.supNorm w = e.natAbs * (Int.supNorm v / Int.vecGcd v) := by
    have hsup_w : Int.supNorm w = e.natAbs * Int.supNorm (Int.primVec v) := by
      rw [he_eq, Int.supNorm_smul]
    have hlt_d : e.natAbs < Int.vecGcd v := Nat.lt_of_mul_lt_mul_right (by
      rw [← hsup_w, ← Int.supNorm_eq_vecGcd_mul_supNorm_primVec v]; exact hsup)
    exact ⟨he_abs ▸ Int.vecGcd_pos_iff.mpr hw, hlt_d, he_abs, hpk_eq ▸ hsup_w⟩
  rcases (Int.areParallel_iff_primVec_eq_or_neg hv hw).mp hpar with hpos | hneg
  · have heq : w = (Int.vecGcd w : ℤ) • Int.primVec v := by rw [hpos, Int.vecGcd_smul_primVec]
    exact ⟨(Int.vecGcd w : ℤ), heq, h_common _ heq (Int.natAbs_natCast _)⟩
  · have hneg' : Int.primVec w = -Int.primVec v := by rw [hneg, neg_neg]
    have heq : w = (-(Int.vecGcd w : ℤ)) • Int.primVec v := by
      rw [neg_smul, ← smul_neg, ← hneg', Int.vecGcd_smul_primVec]
    exact ⟨-(Int.vecGcd w : ℤ), heq, h_common _ heq (by simp)⟩

/-- Helper encoding the `gcd ≥ 3` (`q < 2 * d^3`) error term for a parallel pair `(v, w)`. -/
private noncomputable def errHigh (ψ : ℕ → ℝ) (q d m : ℕ) : ℝ :=
  if q < 2 * d ^ 3 ∧ 3 ≤ Nat.gcd d m then 2 * ψ q * (Nat.gcd d m : ℝ) / (d : ℝ) else 0

/-- Helper encoding the `gcd ≤ 2` error term for a parallel pair `(v, w)`. -/
private noncomputable def errLow (ψ : ℕ → ℝ) (q d m : ℕ) : ℝ :=
  if Nat.gcd d m ≤ 2 then 2 * ψ q * (Nat.gcd d m : ℝ) / (d : ℝ) else 0

/-- Vectors in the `Q`-ball parallel to `v` with strictly smaller supremum norm. -/
private noncomputable def parallelLtBall (Q : ℕ) (v : Fin 2 → ℤ) : Finset (Fin 2 → ℤ) :=
  let _ := Classical.decPred fun w ↦ Int.AreParallel v w ∧ Int.supNorm w < Int.supNorm v
  (ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q).filter
    fun w ↦ Int.AreParallel v w ∧ Int.supNorm w < Int.supNorm v

private lemma mem_parallelLtBall {Q : ℕ} {v w : Fin 2 → ℤ} :
    w ∈ parallelLtBall Q v ↔
      w ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q ∧
        Int.AreParallel v w ∧ Int.supNorm w < Int.supNorm v := by
  classical simp [parallelLtBall]

private lemma parallel_lt_inter_bound (y : ℝ) {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q ∧ ψ q < 1 / 2) (hψ_inv : ∀ q, 1 ≤ q → ψ q ≤ (q : ℝ)⁻¹)
    {v w : Fin 2 → ℤ} (hv : v ≠ 0) (hw : w ≠ 0)
    (hpar : Int.AreParallel v w) (hsup : Int.supNorm w < Int.supNorm v) :
    volume.real (dirichletTargetSet y v (ψ (Int.supNorm v)) ∩
        dirichletTargetSet y w (ψ (Int.supNorm w))) ≤
      volume.real (inhomLinearFormSet 2 1 (fun _ ↦ y) v (ψ (Int.supNorm v))) *
        volume.real (inhomLinearFormSet 2 1 (fun _ ↦ y) w (ψ (Int.supNorm w))) +
      errHigh ψ (Int.supNorm v) (Int.vecGcd v) (Int.vecGcd w) +
      errLow ψ (Int.supNorm v) (Int.vecGcd v) (Int.vecGcd w) := by
  set q := Int.supNorm v; set r := Int.supNorm w; set d := Int.vecGcd v; set m := Int.vecGcd w
  have hq1 : 1 ≤ q := Int.supNorm_pos_of_ne_zero hv
  have hr1 : 1 ≤ r := Int.supNorm_pos_of_ne_zero hw
  have hd1 : 1 ≤ d := Int.vecGcd_pos_iff.mpr hv
  have hψq := hψ q hq1; have hψr := hψ r hr1
  obtain ⟨e, hw_eq, he1, hed, he_abs, hr_eq⟩ :=
    exists_smul_primVec_of_areParallel_lt hv hw hpar hsup
  have hk : Int.vecGcd (Int.primVec v) = 1 :=
    (Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp (Int.isUnimodular_primVec_of_ne_zero hv)
  have h1d : volume.real (dirichletTargetSet y v (ψ q) ∩ dirichletTargetSet y w (ψ r)) =
      volume.real (coprimeTargetSet 1 1 (finOneVec (dirichletNum y (d : ℤ).natAbs))
          (dirichletDen y (d : ℤ).natAbs) (fun _ ↦ y) (finOneVec (d : ℤ)) (ψ q) ∩
        coprimeTargetSet 1 1 (finOneVec (dirichletNum y e.natAbs))
          (dirichletDen y e.natAbs) (fun _ ↦ y) (finOneVec e) (ψ r)) := by
    have hset_eq : dirichletTargetSet y v (ψ q) ∩ dirichletTargetSet y w (ψ r) =
        coprimeTargetSet 2 1 (finOneVec (dirichletNum y d)) (dirichletDen y d)
            (fun _ ↦ y) ((d : ℤ) • Int.primVec v) (ψ q) ∩
          coprimeTargetSet 2 1 (finOneVec (dirichletNum y e.natAbs)) (dirichletDen y e.natAbs)
            (fun _ ↦ y) (e • Int.primVec v) (ψ r) := by
      rw [dirichletTargetSet_def, dirichletTargetSet_def, ← he_abs]
      congr 1 <;> [exact congrArg (fun u ↦ coprimeTargetSet 2 1 _ _ _ u _)
        (Int.vecGcd_smul_primVec v).symm;
        exact congrArg (fun u ↦ coprimeTargetSet 2 1 _ _ _ u _) hw_eq]
    rw [hset_eq]
    simpa only [Int.natAbs_natCast] using volume_real_coprimeTargetSet_inter_eq_one_dim hk (d : ℤ) e
      (finOneVec (dirichletNum y d)) (finOneVec (dirichletNum y e.natAbs))
      (dirichletDen y d) (dirichletDen y e.natAbs) (fun _ ↦ y) (fun _ ↦ y) (ψ q) (ψ r)
  have hA_prod : volume.real (inhomLinearFormSet 2 1 (fun _ ↦ y) v (ψ q)) *
      volume.real (inhomLinearFormSet 2 1 (fun _ ↦ y) w (ψ r)) = 4 * ψ q * ψ r := by
    rw [volume_real_inhomLinearFormSet _ hv hψq.1 hψq.2.le,
      volume_real_inhomLinearFormSet _ hw hψr.1 hψr.2.le, pow_one, pow_one]; ring
  have hbasic : volume.real (coprimeTargetSet 1 1 (finOneVec (dirichletNum y (d : ℤ).natAbs))
        (dirichletDen y (d : ℤ).natAbs) (fun _ ↦ y) (finOneVec (d : ℤ)) (ψ q) ∩
      coprimeTargetSet 1 1 (finOneVec (dirichletNum y e.natAbs))
        (dirichletDen y e.natAbs) (fun _ ↦ y) (finOneVec e) (ψ r)) ≤
      4 * ψ q * ψ r + 2 * ψ q * (Nat.gcd d m : ℝ) / (d : ℝ) := by
    have he_ne : e ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
    have h := volume_coprimeTargetSet_one_one_inter_le
      (Int.natCast_ne_zero.mpr (by omega : d ≠ 0)) he_ne
      (finOneVec (dirichletNum y (d : ℤ).natAbs)) (finOneVec (dirichletNum y e.natAbs))
      (dirichletDen y (d : ℤ).natAbs) (dirichletDen y e.natAbs) (fun _ ↦ y) (fun _ ↦ y)
      hψq.1 hψq.2 hψr.1
    simpa only [Int.natAbs_natCast, he_abs] using h
  have hnn_err : 0 ≤ 2 * ψ q * (Nat.gcd d m : ℝ) / (d : ℝ) := by positivity [hψq.1]
  have hnn_A : 0 ≤ 4 * ψ q * ψ r := by positivity [hψq.1, hψr.1]
  rw [h1d, hA_prod, errHigh, errLow]
  by_cases hgcd : 3 ≤ Nat.gcd d m
  · by_cases hr_ge : 2 * d ^ 2 ≤ r
    · rw [volume_real_coprimeTargetSet_one_one_inter_eq_zero (y := y) (ψ := ψ) (d := (d : ℤ))
        (e := e) hr1 hsup he1 (by simpa using hed) (by simpa [he_abs] using hgcd)
        (by simpa using hr_ge) (hψ_inv q hq1) (hψ_inv r hr1)]
      have h1 : 0 ≤ if q < 2 * d ^ 3 ∧ 3 ≤ Nat.gcd d m then
          2 * ψ q * (Nat.gcd d m : ℝ) / (d : ℝ) else 0 := by split_ifs <;> linarith
      have h2 : 0 ≤ if Nat.gcd d m ≤ 2 then
          2 * ψ q * (Nat.gcd d m : ℝ) / (d : ℝ) else 0 := by split_ifs <;> linarith
      linarith
    · have hq_lt : q < 2 * d ^ 3 := by
        have hq_le : q ≤ d * r := by
          have hr_eq' : r = e.natAbs * (q / d) := hr_eq
          rw [hr_eq', ← mul_assoc, mul_comm d e.natAbs, mul_assoc,
            Nat.mul_div_cancel' (Int.vecGcd_dvd_supNorm v)]
          exact Nat.le_mul_of_pos_left q he1
        calc q ≤ d * r := hq_le
          _ < d * (2 * d ^ 2) := Nat.mul_lt_mul_of_pos_left (by omega) hd1
          _ = 2 * d ^ 3 := by ring
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hq_lt, hgcd⟩ h),
        ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), add_zero]
      exact hbasic
  · have hle2 : Nat.gcd d m ≤ 2 := by omega
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h.2 hgcd), add_zero,
      ite_eq_left_iff.mpr (fun h ↦ absurd hle2 h)]
    exact hbasic

private lemma sum_parallelLtBall_vecGcd_le {v : Fin 2 → ℤ} (hv : v ≠ 0) (Q : ℕ)
    {f : ℕ → ℝ} (hf : ∀ m, 0 ≤ f m) :
    ∑ w ∈ parallelLtBall Q v, f (Int.vecGcd w) ≤ 2 * ∑ m ∈ Finset.Ico 1 (Int.vecGcd v), f m := by
  set k := Int.primVec v
  have hk : Int.vecGcd k = 1 :=
    (Module.isUnimodular_int_pi_iff_vecGcd_eq_one _).mp (Int.isUnimodular_primVec_of_ne_zero hv)
  have hk0 : k ≠ 0 := Int.vecGcd_pos_iff.mp (hk ▸ Nat.zero_lt_one)
  let S_pos : Finset (Fin 2 → ℤ) := (Finset.Ico 1 (Int.vecGcd v)).image (fun m : ℕ ↦ (m : ℤ) • k)
  let S_neg : Finset (Fin 2 → ℤ) := (Finset.Ico 1 (Int.vecGcd v)).image (fun m : ℕ ↦ -(m : ℤ) • k)
  have hsub : parallelLtBall Q v ⊆ S_pos ∪ S_neg := by
    intro w hw; rcases mem_parallelLtBall.mp hw with ⟨hwI, hpar, hsup⟩
    obtain ⟨r, hr, hwr⟩ := ProbabilityTheory.mem_shellIndexBall.mp hwI
    have hr1 : 1 ≤ r := (Finset.mem_Icc.mp hr).1
    have hw0 : w ≠ 0 := fun h0 ↦ by
      have := Int.mem_shellFinset.mp hwr; rw [h0, Int.supNorm_zero] at this; omega
    obtain ⟨e, hwe, he1, hed, _, _⟩ := exists_smul_primVec_of_areParallel_lt hv hw0 hpar hsup
    rcases Int.natAbs_eq e with he_pos | he_neg
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨e.natAbs, Finset.mem_Ico.mpr ⟨he1, hed⟩, by rw [← he_pos, hwe]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨e.natAbs, Finset.mem_Ico.mpr ⟨he1, hed⟩, by rw [← he_neg, hwe]⟩)
  have hinj_pos : Set.InjOn (fun m : ℕ ↦ (m : ℤ) • k) (Finset.Ico 1 (Int.vecGcd v)) := by
    intro m₁ _ m₂ _ h
    obtain ⟨i, hi⟩ : ∃ i : Fin 2, k i ≠ 0 := by
      by_contra hall; push Not at hall; exact hk0 (funext hall)
    have hci := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul] at hci
    exact_mod_cast mul_right_cancel₀ hi hci
  have hinj_neg : Set.InjOn (fun m : ℕ ↦ -(m : ℤ) • k) (Finset.Ico 1 (Int.vecGcd v)) :=
    fun m₁ hm₁ m₂ hm₂ h ↦ hinj_pos hm₁ hm₂ (by simpa [neg_smul] using congrArg Neg.neg h)
  have hsum_pos : ∑ w ∈ S_pos, f (Int.vecGcd w) = ∑ m ∈ Finset.Ico 1 (Int.vecGcd v), f m := by
    rw [Finset.sum_image hinj_pos]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Int.vecGcd_smul_int, hk, mul_one, Int.natAbs_natCast]
  have hsum_neg : ∑ w ∈ S_neg, f (Int.vecGcd w) = ∑ m ∈ Finset.Ico 1 (Int.vecGcd v), f m := by
    rw [Finset.sum_image hinj_neg]
    exact Finset.sum_congr rfl fun m _ ↦ by
      rw [Int.vecGcd_smul_int, hk, mul_one, Int.natAbs_neg, Int.natAbs_natCast]
  have hunion_le : ∑ w ∈ S_pos ∪ S_neg, f (Int.vecGcd w) ≤
      ∑ w ∈ S_pos, f (Int.vecGcd w) + ∑ w ∈ S_neg, f (Int.vecGcd w) := by
    have h := Finset.sum_union_inter (s₁ := S_pos) (s₂ := S_neg) (f := fun w ↦ f (Int.vecGcd w))
    have hinter_nn : 0 ≤ ∑ w ∈ S_pos ∩ S_neg, f (Int.vecGcd w) := Finset.sum_nonneg fun _ _ ↦ hf _
    linarith
  calc ∑ w ∈ parallelLtBall Q v, f (Int.vecGcd w)
      ≤ ∑ w ∈ S_pos ∪ S_neg, f (Int.vecGcd w) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ hf _
    _ ≤ ∑ w ∈ S_pos, f (Int.vecGcd w) + ∑ w ∈ S_neg, f (Int.vecGcd w) := hunion_le
    _ = 2 * ∑ m ∈ Finset.Ico 1 (Int.vecGcd v), f m := by rw [hsum_pos, hsum_neg]; ring

private lemma step2_shell_bound {ψ : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) (hψq : 0 ≤ ψ q) (Q : ℕ) :
    ∑ v ∈ Int.shellFinset (Fin 2) q,
      ∑ w ∈ parallelLtBall Q v, errHigh ψ q (Int.vecGcd v) (Int.vecGcd w) ≤
      64 * Nat.divisorRpowBoundConst (1 / 6) ^ 2 * ((q : ℝ) * ψ q) := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [← Finset.sum_fiberwise_of_maps_to (g := Int.vecGcd) (t := q.divisors) (fun v hv ↦
    Nat.mem_divisors.mpr ⟨Int.mem_shellFinset.mp hv ▸ Int.vecGcd_dvd_supNorm v, hq0⟩)]
  have hd_bound : ∀ d ∈ q.divisors,
      ∑ v ∈ (Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d),
        ∑ w ∈ parallelLtBall Q v, errHigh ψ q (Int.vecGcd v) (Int.vecGcd w) ≤
        64 * (q : ℝ) * ψ q * (q.divisors.card : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd1
    by_cases hcube : q < 2 * d ^ 3
    · have hv_bound : ∀ v ∈ (Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d),
          ∑ w ∈ parallelLtBall Q v, errHigh ψ q (Int.vecGcd v) (Int.vecGcd w) ≤
            4 * ψ q * (d.divisors.card : ℝ) := by
        intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvSh, hvd⟩
        have hv0 : v ≠ 0 := fun h0 ↦ by
          have := Int.mem_shellFinset.mp hvSh; rw [h0, Int.supNorm_zero] at this; omega
        have hstep1 : ∑ w ∈ parallelLtBall Q v, errHigh ψ q (Int.vecGcd v) (Int.vecGcd w) ≤
            ∑ w ∈ parallelLtBall Q v, (2 * ψ q * (Nat.gcd d (Int.vecGcd w) : ℝ) / (d : ℝ)) :=
          Finset.sum_le_sum fun w _ ↦ by
            rw [hvd, errHigh]; split_ifs
            · exact le_rfl
            · positivity [hψq]
        have hstep2 := sum_parallelLtBall_vecGcd_le hv0 Q
          (f := fun m ↦ 2 * ψ q * (Nat.gcd d m : ℝ) / (d : ℝ)) (fun _ ↦ by positivity [hψq])
        rw [hvd] at hstep2
        have hgcd_sum : ∑ m ∈ Finset.Ico 1 d, (Nat.gcd d m : ℝ) ≤
            (d : ℝ) * (d.divisors.card : ℝ) :=
          (Finset.sum_le_sum_of_subset_of_nonneg Finset.Ico_subset_Icc_self
            fun _ _ _ ↦ Nat.cast_nonneg _).trans
            (by exact_mod_cast Nat.sum_gcd_le_mul_card_divisors d)
        calc _ ≤ 2 * ∑ m ∈ Finset.Ico 1 d, (2 * ψ q * (Nat.gcd d m : ℝ) / (d : ℝ)) :=
              hstep1.trans hstep2
          _ = 4 * ψ q / (d : ℝ) * ∑ m ∈ Finset.Ico 1 d, (Nat.gcd d m : ℝ) := by
              rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
          _ ≤ 4 * ψ q / (d : ℝ) * ((d : ℝ) * (d.divisors.card : ℝ)) :=
              mul_le_mul_of_nonneg_left hgcd_sum (by positivity [hψq])
          _ = 4 * ψ q * (d.divisors.card : ℝ) := by field_simp [hd_pos.ne']
      have hcard : (((Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d)).card : ℝ) ≤
          8 * ((q : ℝ) / (d : ℝ)) := by
        have h1 : ((Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d)).card ≤
            8 * (q / d) := (Int.card_shellFinset_fin_two_vecGcd_eq_le hq hdq hd1).trans
          (Nat.mul_le_mul_left 8 (Nat.totient_le (q / d)))
        rw [← Nat.cast_div hdq (Nat.cast_ne_zero.mpr (by omega))]; exact_mod_cast h1
      have htau_le : (d.divisors.card : ℝ) ≤ (q.divisors.card : ℝ) := by
        exact_mod_cast Finset.card_le_card (Nat.divisors_subset_of_dvd hq0 hdq)
      have hinv_d : 1 / (d : ℝ) ≤ 2 / (q : ℝ) ^ ((1 : ℝ) / 3) := by
        have hq13_le : (q : ℝ) ^ ((1 : ℝ) / 3) ≤ 2 * (d : ℝ) := by
          refine le_of_pow_le_pow_left₀ (by decide : 3 ≠ 0) (by positivity) ?_
          rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le]; norm_num
          have hcube_r : (q : ℝ) < 2 * (d : ℝ) ^ 3 := by exact_mod_cast hcube
          nlinarith [pow_nonneg hd_pos.le 3]
        rw [div_le_div_iff₀ hd_pos (Real.rpow_pos_of_pos hq_pos _)]; linarith
      calc ∑ v ∈ (Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d), _
          ≤ (((Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d)).card : ℝ) *
              (4 * ψ q * (d.divisors.card : ℝ)) :=
            (Finset.sum_le_sum hv_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
        _ ≤ 8 * ((q : ℝ) / (d : ℝ)) * (4 * ψ q * (q.divisors.card : ℝ)) := by gcongr
        _ = 32 * (q : ℝ) * ψ q * (q.divisors.card : ℝ) * (1 / (d : ℝ)) := by ring
        _ ≤ 32 * (q : ℝ) * ψ q * (q.divisors.card : ℝ) * (2 / (q : ℝ) ^ ((1 : ℝ) / 3)) := by
            gcongr
        _ = 64 * (q : ℝ) * ψ q * (q.divisors.card : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3) := by ring
    · have hzero : ∑ v ∈ (Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d),
          ∑ w ∈ parallelLtBall Q v, errHigh ψ q (Int.vecGcd v) (Int.vecGcd w) = 0 :=
        Finset.sum_eq_zero fun v hv ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [(Finset.mem_filter.mp hv).2, errHigh, ite_eq_right_iff.mpr (fun h ↦ absurd h.1 hcube)]
      rw [hzero]; positivity [hψq]
  have htau_sq : (q.divisors.card : ℝ) ^ 2 ≤
      Nat.divisorRpowBoundConst (1 / 6) ^ 2 * (q : ℝ) ^ ((1 : ℝ) / 3) := by
    have htau :=
      Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow (by norm_num : (0 : ℝ) < 1 / 6) q
    have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) htau 2
    rw [mul_pow, ← Real.rpow_mul_natCast hq_pos.le] at hsq
    simpa only [show (1 / 6 : ℝ) * (2 : ℕ) = 1 / 3 by norm_num] using hsq
  calc ∑ d ∈ q.divisors, _
      ≤ ∑ _d ∈ q.divisors,
          64 * (q : ℝ) * ψ q * (q.divisors.card : ℝ) / (q : ℝ) ^ ((1 : ℝ) / 3) :=
        Finset.sum_le_sum hd_bound
    _ = 64 * ((q : ℝ) * ψ q) * ((q.divisors.card : ℝ) ^ 2 / (q : ℝ) ^ ((1 : ℝ) / 3)) := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring
    _ ≤ 64 * ((q : ℝ) * ψ q) * (Nat.divisorRpowBoundConst (1 / 6) ^ 2) := by
        gcongr; exact (div_le_iff₀ (Real.rpow_pos_of_pos hq_pos _)).mpr htau_sq
    _ = 64 * Nat.divisorRpowBoundConst (1 / 6) ^ 2 * ((q : ℝ) * ψ q) := by ring

private lemma sum_Ico_gcd_le_two_bound (d : ℕ) :
    ∑ m ∈ Finset.Ico 1 d, (if Nat.gcd d m ≤ 2 then (Nat.gcd d m : ℝ) else 0) ≤
      3 * (d.totient : ℝ) := by
  have hcard1 : ((Finset.Ico 1 d).filter (fun m ↦ Nat.gcd d m = 1)).card ≤ d.totient := by
    rw [Nat.totient]
    exact Finset.card_le_card fun m hm ↦ by
      rcases Finset.mem_filter.mp hm with ⟨hmI, hgcd⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Finset.mem_Ico.mp hmI).2, hgcd⟩
  have hcard2 : ((Finset.Ico 1 d).filter (fun m ↦ Nat.gcd d m = 2)).card ≤ d.totient := by
    by_cases h2d : 2 ∣ d
    · have hinj : ((Finset.Ico 1 d).filter (fun m ↦ Nat.gcd d m = 2)).card ≤ (d / 2).totient := by
        rw [Nat.totient]
        refine Finset.card_le_card_of_injOn (fun m ↦ m / 2) ?_ ?_
        · intro m hm; rcases Finset.mem_filter.mp hm with ⟨hmI, hgcd⟩
          have h2m : 2 ∣ m := hgcd ▸ Nat.gcd_dvd_right d m
          refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, ?_⟩
          · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2), Nat.div_mul_cancel h2d]
            exact (Finset.mem_Ico.mp hmI).2
          · exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) (by
              rw [← Nat.gcd_mul_left, Nat.mul_div_cancel' h2d, Nat.mul_div_cancel' h2m,
                hgcd, mul_one])
        · intro m₁ hm₁ m₂ hm₂ hdiv; dsimp only at hdiv
          have h2m₁ : 2 ∣ m₁ := (Finset.mem_filter.mp hm₁).2 ▸ Nat.gcd_dvd_right d m₁
          have h2m₂ : 2 ∣ m₂ := (Finset.mem_filter.mp hm₂).2 ▸ Nat.gcd_dvd_right d m₂
          calc m₁ = 2 * (m₁ / 2) := (Nat.mul_div_cancel' h2m₁).symm
            _ = 2 * (m₂ / 2) := by rw [hdiv]
            _ = m₂ := Nat.mul_div_cancel' h2m₂
      have htot_le : (d / 2).totient ≤ d.totient := by
        have hsup := Nat.totient_super_multiplicative 2 (d / 2)
        rw [show (2 : ℕ).totient = 1 by decide, one_mul, Nat.mul_div_cancel' h2d] at hsup
        exact hsup
      exact hinj.trans htot_le
    · have hemp : (Finset.Ico 1 d).filter (fun m ↦ Nat.gcd d m = 2) = ∅ :=
        Finset.filter_eq_empty_iff.mpr fun m _ hgcd ↦ h2d (hgcd ▸ Nat.gcd_dvd_left d m)
      rw [hemp]; simp
  have hpt : ∀ m ∈ Finset.Ico 1 d,
      (if Nat.gcd d m ≤ 2 then (Nat.gcd d m : ℝ) else 0) ≤
        (if Nat.gcd d m = 1 then (1 : ℝ) else 0) + (if Nat.gcd d m = 2 then (2 : ℝ) else 0) := by
    intro m hm
    have hgcd_pos : 1 ≤ Nat.gcd d m := Nat.gcd_pos_of_pos_right d (Finset.mem_Ico.mp hm).1
    by_cases hle : Nat.gcd d m ≤ 2
    · rcases show Nat.gcd d m = 1 ∨ Nat.gcd d m = 2 by omega with h1 | h2
      · simp [h1]
      · simp [h2]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hle),
        ite_eq_right_iff.mpr (fun h ↦ absurd (by omega) hle)]; norm_num
  calc ∑ m ∈ Finset.Ico 1 d, (if Nat.gcd d m ≤ 2 then (Nat.gcd d m : ℝ) else 0)
      ≤ ∑ m ∈ Finset.Ico 1 d, ((if Nat.gcd d m = 1 then (1 : ℝ) else 0) +
          (if Nat.gcd d m = 2 then (2 : ℝ) else 0)) := Finset.sum_le_sum hpt
    _ = (((Finset.Ico 1 d).filter (fun m ↦ Nat.gcd d m = 1)).card : ℝ) +
          2 * (((Finset.Ico 1 d).filter (fun m ↦ Nat.gcd d m = 2)).card : ℝ) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
    _ ≤ (d.totient : ℝ) + 2 * (d.totient : ℝ) := by
        have h1 : (((Finset.Ico 1 d).filter (fun m ↦ Nat.gcd d m = 1)).card : ℝ) ≤
            (d.totient : ℝ) := by exact_mod_cast hcard1
        have h2 : (((Finset.Ico 1 d).filter (fun m ↦ Nat.gcd d m = 2)).card : ℝ) ≤
            (d.totient : ℝ) := by exact_mod_cast hcard2
        linarith
    _ = 3 * (d.totient : ℝ) := by ring

private lemma step3_shell_bound {ψ : ℕ → ℝ} {q : ℕ} (hq : 1 ≤ q) (hψq : 0 ≤ ψ q) (Q : ℕ) :
    ∑ v ∈ Int.shellFinset (Fin 2) q,
      ∑ w ∈ parallelLtBall Q v, errLow ψ q (Int.vecGcd v) (Int.vecGcd w) ≤
      96 * ((q : ℝ) * ψ q) := by
  have hq0 : q ≠ 0 := by omega
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  rw [← Finset.sum_fiberwise_of_maps_to (g := Int.vecGcd) (t := q.divisors) (fun v hv ↦
    Nat.mem_divisors.mpr ⟨Int.mem_shellFinset.mp hv ▸ Int.vecGcd_dvd_supNorm v, hq0⟩)]
  have hd_bound : ∀ d ∈ q.divisors,
      ∑ v ∈ (Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d),
        ∑ w ∈ parallelLtBall Q v, errLow ψ q (Int.vecGcd v) (Int.vecGcd w) ≤
        96 * ψ q * (q.totient : ℝ) * (1 / (d : ℝ)) := by
    intro d hd
    have hdq : d ∣ q := Nat.dvd_of_mem_divisors hd
    have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hv_bound : ∀ v ∈ (Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d),
        ∑ w ∈ parallelLtBall Q v, errLow ψ q (Int.vecGcd v) (Int.vecGcd w) ≤
          12 * ψ q * (d.totient : ℝ) / (d : ℝ) := by
      intro v hv; rcases Finset.mem_filter.mp hv with ⟨hvSh, hvd⟩
      have hv0 : v ≠ 0 := fun h0 ↦ by
        have := Int.mem_shellFinset.mp hvSh; rw [h0, Int.supNorm_zero] at this; omega
      have h1 := sum_parallelLtBall_vecGcd_le hv0 Q (f := fun m ↦ errLow ψ q d m)
        (fun _ ↦ by dsimp only [errLow]; split_ifs <;> positivity [hψq])
      rw [hvd] at h1
      calc ∑ w ∈ parallelLtBall Q v, errLow ψ q (Int.vecGcd v) (Int.vecGcd w)
          = ∑ w ∈ parallelLtBall Q v, errLow ψ q d (Int.vecGcd w) :=
            Finset.sum_congr rfl fun _ _ ↦ by rw [hvd]
        _ ≤ 2 * ∑ m ∈ Finset.Ico 1 d, errLow ψ q d m := h1
        _ = 4 * ψ q / (d : ℝ) *
              ∑ m ∈ Finset.Ico 1 d, (if Nat.gcd d m ≤ 2 then (Nat.gcd d m : ℝ) else 0) := by
            rw [Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun _ _ ↦ by dsimp only [errLow]; split_ifs <;> ring
        _ ≤ 4 * ψ q / (d : ℝ) * (3 * (d.totient : ℝ)) :=
            mul_le_mul_of_nonneg_left (sum_Ico_gcd_le_two_bound d) (by positivity [hψq])
        _ = 12 * ψ q * (d.totient : ℝ) / (d : ℝ) := by ring
    have hcard : (((Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d)).card : ℝ) ≤
        8 * ((q / d).totient : ℝ) := by
      exact_mod_cast Int.card_shellFinset_fin_two_vecGcd_eq_le hq hdq hd1
    have hsuper : ((q / d).totient : ℝ) * (d.totient : ℝ) ≤ (q.totient : ℝ) := by
      have h := Nat.totient_super_multiplicative (q / d) d
      rw [Nat.div_mul_cancel hdq] at h; exact_mod_cast h
    calc ∑ v ∈ (Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d), _
        ≤ (((Int.shellFinset (Fin 2) q).filter (fun v ↦ Int.vecGcd v = d)).card : ℝ) *
            (12 * ψ q * (d.totient : ℝ) / (d : ℝ)) :=
          (Finset.sum_le_sum hv_bound).trans_eq (by rw [Finset.sum_const, nsmul_eq_mul])
      _ ≤ 8 * ((q / d).totient : ℝ) * (12 * ψ q * (d.totient : ℝ) / (d : ℝ)) := by gcongr
      _ = 96 * ψ q * (((q / d).totient : ℝ) * (d.totient : ℝ)) * (1 / (d : ℝ)) := by ring
      _ ≤ 96 * ψ q * (q.totient : ℝ) * (1 / (d : ℝ)) := by gcongr
  have hsum_inv : ∑ d ∈ q.divisors, (1 / (d : ℝ)) =
      (ArithmeticFunction.sigma 1 q : ℝ) / (q : ℝ) := by
    have hbij : ∑ d ∈ q.divisors, (1 / (d : ℝ)) =
        ∑ d ∈ q.divisors, ((q / d : ℕ) : ℝ) / (q : ℝ) :=
      Finset.sum_congr rfl fun d hd ↦ by
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_mem_divisors hd).ne'
        rw [Nat.cast_div (Nat.dvd_of_mem_divisors hd) hd_ne]; field_simp [hq_pos.ne', hd_ne]
    rw [hbij, ← Finset.sum_div, ArithmeticFunction.sigma_one_apply, Nat.cast_sum]
    congr 1
    exact Finset.sum_nbij (fun d ↦ q / d)
      (fun d hd ↦ Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hq0⟩)
      (fun d₁ hd₁ d₂ hd₂ h ↦ by
        dsimp only at h
        have hpos : 0 < q / d₁ :=
          Nat.div_pos (Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors hd₁)) (Nat.pos_of_mem_divisors hd₁)
        exact Nat.eq_of_mul_eq_mul_right hpos (by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁), h,
            Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)]))
      (fun d hd ↦ ⟨q / d, Finset.mem_coe.mpr (Nat.mem_divisors.mpr
          ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hq0⟩),
        Nat.div_div_self (Nat.dvd_of_mem_divisors hd) hq0⟩)
      (fun _ _ ↦ rfl)
  have htot_sig : (q.totient : ℝ) * ((ArithmeticFunction.sigma 1 q : ℝ) / (q : ℝ)) ≤ (q : ℝ) := by
    rw [← mul_div_assoc, div_le_iff₀ hq_pos]
    have hr : (q.totient : ℝ) * (ArithmeticFunction.sigma 1 q : ℝ) ≤ (q : ℝ) ^ 2 := by
      exact_mod_cast Nat.totient_mul_sigma_le_sq q
    linarith [sq (q : ℝ)]
  calc ∑ d ∈ q.divisors, _
      ≤ ∑ d ∈ q.divisors, 96 * ψ q * (q.totient : ℝ) * (1 / (d : ℝ)) :=
        Finset.sum_le_sum hd_bound
    _ = 96 * ψ q * ((q.totient : ℝ) * ((ArithmeticFunction.sigma 1 q : ℝ) / (q : ℝ))) := by
        rw [← Finset.mul_sum, ← hsum_inv]; ring
    _ ≤ 96 * ψ q * (q : ℝ) := mul_le_mul_of_nonneg_left htot_sig (by positivity [hψq])
    _ = 96 * ((q : ℝ) * ψ q) := by ring

private lemma parallel_lt_pairSum_bound (y : ℝ) {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q ∧ ψ q < 1 / 2) (hψ_inv : ∀ q, 1 ≤ q → ψ q ≤ (q : ℝ)⁻¹) (Q : ℕ) :
    ∑ v ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q,
      ∑ w ∈ parallelLtBall Q v,
        volume.real (dirichletTargetSet y v (ψ (Int.supNorm v)) ∩
          dirichletTargetSet y w (ψ (Int.supNorm w))) ≤
      (∑ v ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q,
        volume.real (inhomLinearFormSet 2 1 (fun _ ↦ y) v (ψ (Int.supNorm v)))) ^ 2 +
      (64 * Nat.divisorRpowBoundConst (1 / 6) ^ 2 + 96) *
        ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * ψ q := by
  set I := ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q
  set A : (Fin 2 → ℤ) → Set (Fin 2 × Fin 1 → ℝ) :=
    fun v ↦ inhomLinearFormSet 2 1 (fun _ ↦ y) v (ψ (Int.supNorm v))
  have hne0 : ∀ v ∈ I, v ≠ 0 := fun v hv h0 ↦ by
    obtain ⟨k, hk, hvk⟩ := ProbabilityTheory.mem_shellIndexBall.mp hv
    have h1 := (Finset.mem_Icc.mp hk).1; have h2 := Int.mem_shellFinset.mp hvk
    rw [h0, Int.supNorm_zero] at h2; omega
  have hpt : ∀ v ∈ I,
      ∑ w ∈ parallelLtBall Q v, volume.real (dirichletTargetSet y v (ψ (Int.supNorm v)) ∩
          dirichletTargetSet y w (ψ (Int.supNorm w))) ≤
        (∑ w ∈ I, volume.real (A v) * volume.real (A w)) +
        (∑ w ∈ parallelLtBall Q v, errHigh ψ (Int.supNorm v) (Int.vecGcd v) (Int.vecGcd w)) +
        (∑ w ∈ parallelLtBall Q v, errLow ψ (Int.supNorm v) (Int.vecGcd v) (Int.vecGcd w)) := by
    intro v hv
    have h1 := Finset.sum_le_sum (s := parallelLtBall Q v) fun w hw ↦ by
      rcases mem_parallelLtBall.mp hw with ⟨hwI, hpar, hsup⟩
      exact parallel_lt_inter_bound y hψ hψ_inv (hne0 v hv) (hne0 w hwI) hpar hsup
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h1
    have hA_sub : ∑ w ∈ parallelLtBall Q v, volume.real (A v) * volume.real (A w) ≤
        ∑ w ∈ I, volume.real (A v) * volume.real (A w) :=
      Finset.sum_le_sum_of_subset_of_nonneg (fun w hw ↦ (mem_parallelLtBall.mp hw).1)
        fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg
    linarith
  have hsum_I_eq (g : (Fin 2 → ℤ) → ℝ) :
      ∑ v ∈ I, g v = ∑ q ∈ Finset.Icc 1 Q, ∑ v ∈ Int.shellFinset (Fin 2) q, g v := by
    dsimp only [I]; rw [ProbabilityTheory.shellIndexBall_def]
    exact Finset.sum_biUnion fun i _ j _ hij ↦ Int.pairwise_disjoint_shellFinset (Fin 2) hij
  have hA_sq : ∑ v ∈ I, ∑ w ∈ I, volume.real (A v) * volume.real (A w) =
      (∑ v ∈ I, volume.real (A v)) ^ 2 := by simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
  have hstep2 : ∑ v ∈ I, ∑ w ∈ parallelLtBall Q v,
        errHigh ψ (Int.supNorm v) (Int.vecGcd v) (Int.vecGcd w) ≤
      64 * Nat.divisorRpowBoundConst (1 / 6) ^ 2 * ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * ψ q := by
    rw [hsum_I_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    refine (Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Int.mem_shellFinset.mp hv]).trans_le (step2_shell_bound hq1 (hψ q hq1).1 Q)
  have hstep3 : ∑ v ∈ I, ∑ w ∈ parallelLtBall Q v,
        errLow ψ (Int.supNorm v) (Int.vecGcd v) (Int.vecGcd w) ≤
      96 * ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * ψ q := by
    rw [hsum_I_eq, Finset.mul_sum]
    refine Finset.sum_le_sum fun q hq ↦ ?_
    have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
    refine (Finset.sum_congr rfl fun v hv ↦ Finset.sum_congr rfl fun _ _ ↦ by
      rw [Int.mem_shellFinset.mp hv]).trans_le (step3_shell_bound hq1 (hψ q hq1).1 Q)
  have htot := Finset.sum_le_sum hpt
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA_sq] at htot
  linarith

private lemma shellPairMeasureSum_split_bound (y : ℝ) {ψ : ℕ → ℝ} (Q : ℕ) :
    ProbabilityTheory.shellPairMeasureSum
        ((volume : Measure (Fin 2 × Fin 1 → ℝ)).restrict (unitCube (Fin 2 × Fin 1)))
        (Int.shellFinset (Fin 2)) (fun v ↦ dirichletTargetSet y v (ψ (Int.supNorm v))) Q ≤
      (∑ v ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q,
        volume.real (inhomLinearFormSet 2 1 (fun _ ↦ y) v (ψ (Int.supNorm v)))) ^ 2 +
      2 * (∑ v ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q,
        volume.real (inhomLinearFormSet 2 1 (fun _ ↦ y) v (ψ (Int.supNorm v)))) +
      2 * ∑ v ∈ ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q,
        ∑ w ∈ parallelLtBall Q v,
          volume.real (dirichletTargetSet y v (ψ (Int.supNorm v)) ∩
            dirichletTargetSet y w (ψ (Int.supNorm w))) := by
  classical
  set I := ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q
  set B : (Fin 2 → ℤ) → Set (Fin 2 × Fin 1 → ℝ) :=
    fun v ↦ dirichletTargetSet y v (ψ (Int.supNorm v))
  set A : (Fin 2 → ℤ) → Set (Fin 2 × Fin 1 → ℝ) :=
    fun v ↦ inhomLinearFormSet 2 1 (fun _ ↦ y) v (ψ (Int.supNorm v))
  set AQ : ℝ := ∑ v ∈ I, volume.real (A v)
  have hVQ_eq : ProbabilityTheory.shellPairMeasureSum
      (volume.restrict (unitCube (Fin 2 × Fin 1))) (Int.shellFinset (Fin 2)) B Q =
      ∑ v ∈ I, ∑ w ∈ I, volume.real (B v ∩ B w) := by
    rw [ProbabilityTheory.shellPairMeasureSum_def]
    exact Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ restrict_unitCube_real_eq
      ((measurableSet_dirichletTargetSet y v _).inter (measurableSet_dirichletTargetSet y w _))
      (Set.inter_subset_left.trans (dirichletTargetSet_subset_unitCube y v _))
  have hsplit_pt : ∀ v ∈ I, ∀ w ∈ I, volume.real (B v ∩ B w) ≤
      (if ¬ Int.AreParallel v w then volume.real (B v ∩ B w) else 0) +
      (if Int.AreParallel v w ∧ Int.supNorm w = Int.supNorm v then volume.real (B v ∩ B w) else 0) +
      (if Int.AreParallel v w ∧ Int.supNorm w < Int.supNorm v then volume.real (B v ∩ B w) else 0) +
      (if Int.AreParallel v w ∧ Int.supNorm v < Int.supNorm w then
        volume.real (B v ∩ B w) else 0) := fun v _ w _ ↦ by
    by_cases hpar : Int.AreParallel v w
    · rcases lt_trichotomy (Int.supNorm w) (Int.supNorm v) with hlt | heq | hgt
      · simp only [hpar, not_true_eq_false, ↓reduceIte, hlt, ne_of_lt hlt, not_lt.mpr hlt.le,
          and_false, and_true, zero_add, add_zero, le_rfl]
      · simp only [hpar, not_true_eq_false, ↓reduceIte, heq, lt_irrefl, and_false, and_true,
          zero_add, add_zero, le_rfl]
      · simp only [hpar, not_true_eq_false, ↓reduceIte, hgt, ne_of_gt hgt, not_lt.mpr hgt.le,
          and_false, and_true, zero_add, add_zero, le_rfl]
    · simp only [hpar, not_false_eq_true, ↓reduceIte, false_and, add_zero, le_rfl]
  have hnonpar : ∑ v ∈ I, ∑ w ∈ I,
      (if ¬ Int.AreParallel v w then volume.real (B v ∩ B w) else 0) ≤ AQ ^ 2 := by
    have h1 : ∑ v ∈ I, ∑ w ∈ I, (if ¬ Int.AreParallel v w then volume.real (B v ∩ B w) else 0) ≤
        ∑ v ∈ I, ∑ w ∈ I, volume.real (A v) * volume.real (A w) :=
      Finset.sum_le_sum fun v _ ↦ Finset.sum_le_sum fun w _ ↦ by
        by_cases hpar : Int.AreParallel v w
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd hpar h)]
          exact mul_nonneg measureReal_nonneg measureReal_nonneg
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hpar h)]
          exact volume_real_coprimeTargetSet_inter_le_of_not_areParallel _ _ _ _ _ _ hpar _ _
    refine h1.trans_eq ?_; simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]; rfl
  have hsame : ∑ v ∈ I, ∑ w ∈ I, (if Int.AreParallel v w ∧ Int.supNorm w = Int.supNorm v then
      volume.real (B v ∩ B w) else 0) ≤ 2 * AQ := by
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun v hv ↦ ?_
    have hv0 : v ≠ 0 := fun h0 ↦ by
      obtain ⟨k, hk, hvk⟩ := ProbabilityTheory.mem_shellIndexBall.mp hv
      have h1 := (Finset.mem_Icc.mp hk).1; have h2 := Int.mem_shellFinset.mp hvk
      rw [h0, Int.supNorm_zero] at h2; omega
    have hsub : I.filter (fun w ↦ Int.AreParallel v w ∧ Int.supNorm w = Int.supNorm v) ⊆
        ({v, -v} : Finset (Fin 2 → ℤ)) := fun w hw ↦ by
      rcases Finset.mem_filter.mp hw with ⟨_, hpar, hsup⟩
      simpa using eq_or_eq_neg_of_areParallel_of_supNorm_eq hv0 hpar hsup
    have hle_A (w : Fin 2 → ℤ) : volume.real (B v ∩ B w) ≤ volume.real (A v) :=
      measureReal_mono (Set.inter_subset_left.trans
        (dirichletTargetSet_subset_inhomLinearFormSet y v _))
        (ne_top_of_le_ne_top (by rw [volume_unitCube]; exact ENNReal.one_ne_top)
          (measure_mono (inhomLinearFormSet_subset_unitCube 2 1 _ v _)))
    calc ∑ w ∈ I, (if Int.AreParallel v w ∧ Int.supNorm w = Int.supNorm v then
              volume.real (B v ∩ B w) else 0)
        = ∑ w ∈ I.filter (fun w ↦ Int.AreParallel v w ∧ Int.supNorm w = Int.supNorm v),
            volume.real (B v ∩ B w) := (Finset.sum_filter _ _).symm
      _ ≤ ∑ w ∈ ({v, -v} : Finset (Fin 2 → ℤ)), volume.real (B v ∩ B w) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ measureReal_nonneg
      _ ≤ ∑ _w ∈ ({v, -v} : Finset (Fin 2 → ℤ)), volume.real (A v) :=
            Finset.sum_le_sum fun w _ ↦ hle_A w
      _ ≤ 2 * volume.real (A v) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_two)
              measureReal_nonneg
  have hsym : ∑ v ∈ I, ∑ w ∈ I, (if Int.AreParallel v w ∧ Int.supNorm v < Int.supNorm w then
        volume.real (B v ∩ B w) else 0) =
      ∑ v ∈ I, ∑ w ∈ I, (if Int.AreParallel v w ∧ Int.supNorm w < Int.supNorm v then
        volume.real (B v ∩ B w) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
    have hiff : (Int.AreParallel w v ∧ Int.supNorm w < Int.supNorm v) ↔
        (Int.AreParallel v w ∧ Int.supNorm w < Int.supNorm v) :=
      ⟨fun ⟨h, hlt⟩ ↦ ⟨Int.areParallel_symm h, hlt⟩, fun ⟨h, hlt⟩ ↦ ⟨Int.areParallel_symm h, hlt⟩⟩
    rw [Set.inter_comm]; exact if_congr hiff rfl rfl
  have hlt_eq : ∑ v ∈ I, ∑ w ∈ I, (if Int.AreParallel v w ∧ Int.supNorm w < Int.supNorm v then
        volume.real (B v ∩ B w) else 0) =
      ∑ v ∈ I, ∑ w ∈ parallelLtBall Q v, volume.real (B v ∩ B w) :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [← Finset.sum_filter]
      exact Finset.sum_congr (by ext w; simp [mem_parallelLtBall, I]) fun _ _ ↦ rfl
  have hsum_split : ∑ v ∈ I, ∑ w ∈ I, volume.real (B v ∩ B w) ≤
      (∑ v ∈ I, ∑ w ∈ I, (if ¬ Int.AreParallel v w then volume.real (B v ∩ B w) else 0)) +
      (∑ v ∈ I, ∑ w ∈ I, (if Int.AreParallel v w ∧ Int.supNorm w = Int.supNorm v then
        volume.real (B v ∩ B w) else 0)) +
      (∑ v ∈ I, ∑ w ∈ I, (if Int.AreParallel v w ∧ Int.supNorm w < Int.supNorm v then
        volume.real (B v ∩ B w) else 0)) +
      (∑ v ∈ I, ∑ w ∈ I, (if Int.AreParallel v w ∧ Int.supNorm v < Int.supNorm w then
        volume.real (B v ∩ B w) else 0)) := by
    simpa only [Finset.sum_add_distrib] using
      Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun w hw ↦ hsplit_pt v hv w hw
  rw [hVQ_eq]; linarith

/-- Quasi-independence on average for the Dirichlet-chosen $(2, 1)$ coprime target sets: for every
real parameter `y` and every `ψ : ℕ → ℝ` satisfying `0 ≤ ψ q < 1 / 2` and `ψ q ≤ q⁻¹` for all
`q ≥ 1` together with `∑_{q ≥ 1} q * ψ(q) = ∞`, the shell-indexed family `dirichletTargetSet` is
quasi-independent on average for
`volume.restrict (DiophantineApproximation.unitCube (Fin 2 × Fin 1))`. -/
theorem isShellQuasiIndepOnAverage_dirichletTargetSet (y : ℝ) {ψ : ℕ → ℝ}
    (hψ : ∀ q, 1 ≤ q → 0 ≤ ψ q ∧ ψ q < 1 / 2)
    (hψ_inv : ∀ q, 1 ≤ q → ψ q ≤ (q : ℝ)⁻¹)
    (hdiv : ¬ Summable fun q : ℕ ↦ ((q + 1 : ℕ) : ℝ) * ψ (q + 1)) :
    ProbabilityTheory.IsShellQuasiIndepOnAverage
      (volume.restrict (unitCube (Fin 2 × Fin 1)))
      (Int.shellFinset (Fin 2)) (fun q ↦ dirichletTargetSet y q (ψ (Int.supNorm q))) := by
  set ν := (volume : Measure (Fin 2 × Fin 1 → ℝ)).restrict (unitCube (Fin 2 × Fin 1))
  set B : (Fin 2 → ℤ) → Set (Fin 2 × Fin 1 → ℝ) :=
    fun v ↦ dirichletTargetSet y v (ψ (Int.supNorm v))
  set A : (Fin 2 → ℤ) → Set (Fin 2 × Fin 1 → ℝ) :=
    fun v ↦ inhomLinearFormSet 2 1 (fun _ ↦ y) v (ψ (Int.supNorm v))
  set K : ℝ := 64 * Nat.divisorRpowBoundConst (1 / 6) ^ 2 + 96
  set C₀ : ℝ := 3 * (24 : ℝ) ^ 2 + 2 * 24 + 2 * K
  set C : ℝ := 4 * C₀
  have hK_nn : 0 ≤ K := by positivity
  have hC0_nn : 0 ≤ C₀ := by positivity
  have hC_pos : 0 < C := by
    have hpos := Nat.divisorRpowBoundConst_pos (by norm_num : (0 : ℝ) < 1 / 6); positivity
  refine ProbabilityTheory.isShellQuasiIndepOnAverage_of_eventually_pairSum_le
    (fun _ _ q _ ↦ measurableSet_dirichletTargetSet y q _)
    (tendsto_shellMeasureSum_dirichletTargetSet y hψ hdiv) hC_pos ?_
  filter_upwards [(tendsto_sum_Icc_mul_atTop (fun q hq ↦ (hψ q hq).1) hdiv).eventually_ge_atTop 1]
    with Q hSQ1
  set I := ProbabilityTheory.shellIndexBall (Int.shellFinset (Fin 2)) Q
  set SQ : ℝ := ∑ q ∈ Finset.Icc 1 Q, (q : ℝ) * ψ q
  set AQ : ℝ := ∑ v ∈ I, volume.real (A v)
  set MQ : ℝ := ProbabilityTheory.shellMeasureSum ν (Int.shellFinset (Fin 2)) B Q
  have hVQ_le : ProbabilityTheory.shellPairMeasureSum ν (Int.shellFinset (Fin 2)) B Q ≤
      3 * AQ ^ 2 + 2 * AQ + 2 * K * SQ := by
    have hsplit := shellPairMeasureSum_split_bound (ψ := ψ) y Q
    have hlt := parallel_lt_pairSum_bound y hψ hψ_inv Q
    linarith
  have hAQ_le : AQ ≤ 24 * SQ := by
    have h := (sum_volume_inhomLinearFormSet_comparable (n := 2) (m := 1) (by decide)
      (fun q hq ↦ ⟨(hψ q hq).1, (hψ q hq).2.le⟩) (fun _ _ ↦ y) Q).2
    simpa only [AQ, SQ, I, A, Nat.reduceSub, pow_one,
      show ((2 * 2 * 3 * 2 : ℕ) : ℝ) = 24 by norm_num] using h
  have hSQ_le : SQ ≤ 2 * MQ := by
    have hMQ_eq : MQ = ∑ v ∈ I, volume.real (B v) := by
      dsimp only [MQ]; rw [ProbabilityTheory.shellMeasureSum_def]
      exact Finset.sum_congr rfl fun v _ ↦ restrict_unitCube_real_eq
        (measurableSet_dirichletTargetSet y v _) (dirichletTargetSet_subset_unitCube y v _)
    have h := (sum_volume_coprimeTargetSet_comparable (n := 2) (m := 1) (by decide) (by decide)
      (by decide) hψ (fun q ↦ finOneVec (dirichletNum y (Int.vecGcd q)))
      (fun q ↦ dirichletDen y (Int.vecGcd q)) (fun _ _ ↦ y)
      (fun q _ ↦ gcd_vecGcd_finOneVec_dirichletNum_dirichletDen y (Int.vecGcd q)) Q).1
    have h' : (1 / 2 : ℝ) * SQ ≤ MQ := by
      rw [hMQ_eq]
      simpa only [SQ, I, B, dirichletTargetSet_def, Nat.reduceSub, pow_one,
        show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num] using h
    linarith
  have hAQ_nn : 0 ≤ AQ := Finset.sum_nonneg fun _ _ ↦ measureReal_nonneg
  have hSQ_sq : SQ ≤ SQ ^ 2 := by nlinarith
  have hAQ_sq : AQ ^ 2 ≤ (24 : ℝ) ^ 2 * SQ ^ 2 := by nlinarith
  have hSQ_sq_le_MQ : SQ ^ 2 ≤ 4 * MQ ^ 2 := by nlinarith
  calc ProbabilityTheory.shellPairMeasureSum ν (Int.shellFinset (Fin 2)) B Q
      ≤ 3 * AQ ^ 2 + 2 * AQ + 2 * K * SQ := hVQ_le
    _ ≤ 3 * ((24 : ℝ) ^ 2 * SQ ^ 2) + 2 * (24 * SQ ^ 2) + 2 * K * SQ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left hSQ_sq (by positivity : 0 ≤ 2 * K)]
    _ = C₀ * SQ ^ 2 := by dsimp only [C₀]; ring
    _ ≤ C₀ * (4 * MQ ^ 2) := mul_le_mul_of_nonneg_left hSQ_sq_le_MQ hC0_nn
    _ = C * MQ ^ 2 := by dsimp only [C]; ring

end QuasiIndependenceTwoByOne

/-! ### Section 4: Non-Vacuity Witnesses -/

section Witnesses

/-- Positive membership witness for `dirichletTargetSet` on `Fin 2 × Fin 1 → ℝ`: at `y = 0`,
`q = ![1, 0]`, and `δ = 1 / 4`, the origin belongs to `dirichletTargetSet 0 ![1, 0] (1 / 4)`
since `Int.vecGcd ![1, 0] = 1`. -/
theorem zero_mem_dirichletTargetSet_fin_two_one :
    (0 : Fin 2 × Fin 1 → ℝ) ∈ dirichletTargetSet 0 ![1, 0] (1 / 4) := by
  rw [mem_dirichletTargetSet, mem_coprimeTargetSet]
  refine ⟨by simp, 0, fun _ ↦ ?_, ?_⟩
  · simp only [realLinearForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      Int.cast_zero, sub_zero, abs_zero]
    norm_num
  · rw [coprimeCoordCond_iff]
    have hq : Int.vecGcd (![1, 0] : Fin 2 → ℤ) = 1 := Nat.dvd_antisymm
      (by simpa using Int.vecGcd_dvd_natAbs (![1, 0] : Fin 2 → ℤ) 0) (Nat.one_dvd _)
    rw [hq, Nat.gcd_one_left]

/-- Negative membership witness for `dirichletTargetSet` on `Fin 2 × Fin 1 → ℝ`: at `y = 0`,
`q = ![2, 0]`, and `δ = 1 / 4`, the Dirichlet approximation bound forces `dirichletNum 0 2 = 0`, so
the unique integer `p 0 = 0` within `1 / 4` of `0` fails coprimality with
`Int.vecGcd ![2, 0] = 2`. -/
theorem zero_notMem_dirichletTargetSet_fin_two_one :
    (0 : Fin 2 × Fin 1 → ℝ) ∉ dirichletTargetSet 0 ![2, 0] (1 / 4) := by
  rw [mem_dirichletTargetSet, mem_coprimeTargetSet]
  rintro ⟨_, p, hp, hcop⟩
  have h0 := hp 0
  simp only [realLinearForm_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
    zero_sub, sub_zero, abs_neg] at h0
  have hp0 : p 0 = 0 := by
    rcases abs_lt.mp (by exact_mod_cast (h0.trans (by norm_num : (1 / 4 : ℝ) < 1)) : |p 0| < 1)
      with ⟨_, _⟩
    omega
  have hq : Int.vecGcd (![2, 0] : Fin 2 → ℤ) = 2 := Nat.dvd_antisymm
    (by simpa using Int.vecGcd_dvd_natAbs (![2, 0] : Fin 2 → ℤ) 0)
    (Int.dvd_vecGcd_iff.mpr fun i ↦ by fin_cases i <;> decide)
  have ha0 : dirichletNum 0 2 = 0 := by
    have hlt := abs_dirichletDen_mul_sub_dirichletNum_lt 0 (by decide : 1 ≤ 2)
    simp only [mul_zero, zero_sub, abs_neg, Nat.cast_ofNat] at hlt
    rcases abs_lt.mp (by exact_mod_cast (hlt.trans (by norm_num : (1 / 2 : ℝ) < 1)) :
        |dirichletNum 0 2| < 1) with ⟨_, _⟩
    omega
  rw [coprimeCoordCond_iff, hq, ha0] at hcop
  have hbp : (fun j : Fin 1 ↦ (dirichletDen 0 2 : ℤ) * p j + finOneVec 0 j) = 0 := by
    ext j; fin_cases j; simp [hp0]
  rw [hbp, Int.vecGcd_zero, Nat.gcd_zero_right] at hcop
  omega

end Witnesses

end Papers.arxiv_2411_07932
