module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Frank Redig and Berend van Tol,
"Non-equilibrium steady states with a spatial Markov structure", arXiv:2411.11425 (v1),
https://arxiv.org/abs/2411.11425. Original paper copyright (c) 2025 Frank Redig and
Berend van Tol, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2411_11425/README.md.
-/

public import Papers.arxiv_2411_11425.SliceFubini
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Probability.Distributions.Beta

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.SpecialFunctions.Beta.Basic

/-!
# Ordered Dirichlet Spatial Markov Family

Boundary coordinate extensions, Euler Beta integration on `Set.uIoo`, and Example 4.10
(ordered Dirichlet $n$-site density family `orderedDirichletFamily s` with recursive factors
$f_n, g_n, h_n$) from Section 4 of Frank Redig and Berend van Tol, *"Non-equilibrium steady
states with a spatial Markov structure"* (`arXiv:2411.11425v1`), formalized under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2411_11425.boundaryCoord`: extend a tuple `θ : Fin n → ℝ` with endpoints
  `θ_0 = a` and `θ_{n+1} = b`.
* `Papers.arxiv_2411_11425.setIntegral_uIoo_abs_sub_rpow_mul_abs_sub_rpow`: real Euler Beta
  integral on `Set.uIoo a b`.
* `Papers.arxiv_2411_11425.orderedDirichletFamily`: the ordered Dirichlet $n$-site probability
  density family with shape parameter `s > 0`, together with its site marginals, two-sided
  Markov property, and reversal symmetry.
* `Papers.arxiv_2411_11425.dirichletFactorF`, `Papers.arxiv_2411_11425.dirichletFactorG`,
  `Papers.arxiv_2411_11425.dirichletFactorH`: the recursive generating factors $f_n, g_n, h_n$
  and integral recursion identities.

## Source correspondence

* Section 4, Example 4.10 (`\label{ex:Dirichlet_distribution}`, `main.tex`, lines 1118–1133):
  `Papers.arxiv_2411_11425.orderedDirichletFamily`,
  `Papers.arxiv_2411_11425.siteMarginal_orderedDirichletFamily`,
  `Papers.arxiv_2411_11425.isTwoSidedMarkov_orderedDirichletFamily`,
  `Papers.arxiv_2411_11425.isSymmetricFamily_orderedDirichletFamily`,
  `Papers.arxiv_2411_11425.dirichletFactorF`,
  `Papers.arxiv_2411_11425.dirichletFactorG`,
  `Papers.arxiv_2411_11425.dirichletFactorH`,
  `Papers.arxiv_2411_11425.dirichletFactorF_succ`.
-/

public section

namespace Papers.arxiv_2411_11425

open MeasureTheory

/-! ### Boundary-extended coordinates and Beta integral on `Set.uIoo` -/

/-- Extend `θ : Fin n → ℝ` by `θ_0 = a` at `0` and `θ_{n+1} = b` at `Fin.last (n + 1)`. -/
def boundaryCoord {n : ℕ} (a b : ℝ) (θ : Fin n → ℝ) (i : Fin (n + 2)) : ℝ :=
  if _ : i.val = 0 then a else if _ : i.val = n + 1 then b else θ ⟨i.val - 1, by omega⟩

theorem boundaryCoord_def {n : ℕ} (a b : ℝ) (θ : Fin n → ℝ) : boundaryCoord a b θ = fun i ↦
    if _ : i.val = 0 then a else if _ : i.val = n + 1 then b
    else θ ⟨i.val - 1, by omega⟩ := by rfl

@[simp, grind =] theorem boundaryCoord_zero {n : ℕ} (a b : ℝ) (θ : Fin n → ℝ) :
    boundaryCoord a b θ 0 = a := by simp [boundaryCoord]

@[simp, grind =] theorem boundaryCoord_last {n : ℕ} (a b : ℝ) (θ : Fin n → ℝ) :
    boundaryCoord a b θ (Fin.last (n + 1)) = b := by simp [boundaryCoord]

@[simp, grind =] theorem boundaryCoord_succ_castSucc {n : ℕ} (a b : ℝ) (θ : Fin n → ℝ) (i : Fin n) :
    boundaryCoord a b θ i.castSucc.succ = θ i := by
  simp [boundaryCoord, i.isLt.ne]

/-- Reversing boundary coordinates swaps the boundary values `a` and `b`. -/
theorem boundaryCoord_rev {n : ℕ} (a b : ℝ) (θ : Fin n → ℝ) (i : Fin (n + 2)) :
    boundaryCoord b a (θ ∘ Fin.rev) i = boundaryCoord a b θ i.rev := by
  by_cases h0 : i.val = 0
  · simp [boundaryCoord, h0, show i.rev = Fin.last (n + 1) by ext; simp [Fin.rev, h0]]
  · by_cases hn : i.val = n + 1
    · simp [boundaryCoord, hn, show i.rev = 0 by ext; simp [Fin.rev, hn]]
    · simp only [boundaryCoord, h0, hn, show i.rev.val ≠ 0 by simp [Fin.rev]; omega,
        show i.rev.val ≠ n + 1 by simp [Fin.rev]; omega, ↓reduceDIte, Function.comp_apply]
      apply congrArg θ; ext; simp [Fin.rev]; omega

private lemma boundaryCoord_prefixTuple {n : ℕ} (j : Fin n) (a b : ℝ) (θ : Fin n → ℝ)
    (k : Fin (j.val + 2)) :
    boundaryCoord a (θ j) (prefixTuple j θ) k = boundaryCoord a b θ ⟨k.val, by omega⟩ := by
  have hj := j.isLt; by_cases hk0 : k.val = 0; · simp [boundaryCoord, hk0]
  by_cases hkj : k.val = j.val + 1
  · simp only [boundaryCoord, hkj, Nat.add_one_ne_zero, show j.val + 1 ≠ n + 1 by omega,
      ↓reduceDIte]; congr 1
  · simp [boundaryCoord, hk0, hkj, show k.val ≠ n + 1 by omega]

private lemma boundaryCoord_suffixTuple {n : ℕ} (j : Fin n) (a b : ℝ) (θ : Fin n → ℝ)
    (k : Fin (n - 1 - j.val + 2)) : boundaryCoord (θ j) b (suffixTuple j θ) k =
      boundaryCoord a b θ ⟨j.val + 1 + k.val, by omega⟩ := by
  have hj := j.isLt; have hk := k.isLt; by_cases hk0 : k.val = 0
  · simp only [boundaryCoord, hk0, Nat.add_zero, Nat.add_one_ne_zero,
      show j.val + 1 ≠ n + 1 by omega, ↓reduceDIte]; congr 1
  · by_cases hkn : k.val = n - 1 - j.val + 1
    · simp [boundaryCoord, hkn, show j.val + 1 + (n - 1 - j.val + 1) = n + 1 by omega]
    · simp only [boundaryCoord, hk0, hkn, show j.val + 1 + k.val ≠ 0 by omega,
        show j.val + 1 + k.val ≠ n + 1 by omega, ↓reduceDIte, suffixTuple_apply]
      apply congrArg θ; ext; dsimp; omega

private lemma mem_orderedSimplex_iff_prefix_suffix_of_lt {n : ℕ} (j : Fin n) {a b : ℝ}
    (hab : a < b) {θ : Fin n → ℝ} : θ ∈ orderedSimplex n a b ↔ θ j ∈ Set.Ioo a b ∧
      prefixTuple j θ ∈ orderedSimplex j.val a (θ j) ∧
      suffixTuple j θ ∈ orderedSimplex (n - 1 - j.val) (θ j) b := by
  rw [mem_orderedSimplex_of_lt hab]; constructor
  · rintro ⟨hmem, hmono⟩
    rw [mem_orderedSimplex_of_lt (hmem j).1, mem_orderedSimplex_of_lt (hmem j).2]
    refine ⟨hmem j, ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩, ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩⟩
    · simp only [Set.mem_Ioo, prefixTuple_apply]
      exact ⟨(hmem _).1, hmono (Fin.mk_lt_mk.mpr i.isLt)⟩
    · simpa only [prefixTuple_apply] using hmono (Fin.mk_lt_mk.mpr huv)
    · simp only [Set.mem_Ioo, suffixTuple_apply]
      exact ⟨hmono (Fin.mk_lt_mk.mpr (by omega)), (hmem _).2⟩
    · simpa only [suffixTuple_apply] using hmono (Fin.mk_lt_mk.mpr (by omega))
  · rintro ⟨⟨haj, hjb⟩, hpre, hsuf⟩
    rw [mem_orderedSimplex_of_lt haj] at hpre; rw [mem_orderedSimplex_of_lt hjb] at hsuf
    have hside (i : Fin n) :
        (i.val < j.val → a < θ i ∧ θ i < θ j) ∧ (j.val < i.val → θ j < θ i ∧ θ i < b) := by
      refine ⟨fun hi ↦ by simpa [prefixTuple_apply] using hpre.1 ⟨i.val, hi⟩, fun hi ↦ ?_⟩
      have h := hsuf.1 ⟨i.val - (j.val + 1), by omega⟩
      rwa [suffixTuple_apply, show (⟨j.val + 1 + (i.val - (j.val + 1)), _⟩ : Fin n) = i
        by ext; dsimp; omega] at h
    refine ⟨fun i ↦ ?_, fun u v huv ↦ ?_⟩
    · rcases lt_trichotomy i.val j.val with hi | hij | hi
      · exact ⟨(hside i).1 hi |>.1, ((hside i).1 hi |>.2).trans hjb⟩
      · exact Fin.ext hij ▸ ⟨haj, hjb⟩
      · exact ⟨haj.trans ((hside i).2 hi |>.1), (hside i).2 hi |>.2⟩
    · rcases lt_trichotomy u.val j.val with hu | huj | hu
      · rcases lt_trichotomy v.val j.val with hv | hvj | hv
        · simpa [prefixTuple_apply] using
            hpre.2 (show (⟨u.val, hu⟩ : Fin j.val) < ⟨v.val, hv⟩ from Fin.mk_lt_mk.mpr huv)
        · exact Fin.ext hvj ▸ (hside u).1 hu |>.2
        · exact ((hside u).1 hu |>.2).trans ((hside v).2 hv |>.1)
      · exact (Fin.ext huj).symm ▸ (hside v).2 (huj ▸ huv) |>.1
      · have hlt := hsuf.2 (show (⟨u.val - (j.val + 1), by omega⟩ : Fin (n - 1 - j.val)) <
          ⟨v.val - (j.val + 1), by omega⟩ from Fin.mk_lt_mk.mpr (by omega))
        simp only [suffixTuple_apply] at hlt; convert hlt using 2 <;> (ext; dsimp; omega)

private lemma neg_mem_orderedSimplex {n : ℕ} {a b : ℝ} {θ : Fin n → ℝ} :
    (-θ) ∈ orderedSimplex n (-a) (-b) ↔ θ ∈ orderedSimplex n a b := by
  have hu (x : ℝ) : -x ∈ Set.uIoo (-a) (-b) ↔ x ∈ Set.uIoo a b := by
    simp [Set.uIoo, min_neg_neg, max_neg_neg, neg_lt_neg_iff, and_comm]
  simp only [mem_orderedSimplex, Pi.neg_apply, hu, neg_lt_neg_iff, StrictMono, StrictAnti]; tauto

/-- A tuple lies in `orderedSimplex n a b` iff its `j`-th coordinate lies in `Set.uIoo a b` and
its prefix and suffix tuples lie in the corresponding split simplices. -/
theorem mem_orderedSimplex_iff_prefix_suffix {n : ℕ} (j : Fin n) {a b : ℝ} {θ : Fin n → ℝ} :
    θ ∈ orderedSimplex n a b ↔ θ j ∈ Set.uIoo a b ∧
      prefixTuple j θ ∈ orderedSimplex j.val a (θ j) ∧
      suffixTuple j θ ∈ orderedSimplex (n - 1 - j.val) (θ j) b := by
  rcases lt_trichotomy a b with hab | rfl | hba
  · rw [Set.uIoo_of_lt hab]; exact mem_orderedSimplex_iff_prefix_suffix_of_lt j hab
  · simp
  · rw [← neg_mem_orderedSimplex, mem_orderedSimplex_iff_prefix_suffix_of_lt j (neg_lt_neg hba),
      Pi.neg_apply, show prefixTuple j (-θ) = -prefixTuple j θ by ext; simp,
      show suffixTuple j (-θ) = -suffixTuple j θ by ext; simp,
      neg_mem_orderedSimplex, neg_mem_orderedSimplex, Set.uIoo_of_gt hba]; simp [and_comm]

private lemma integrableOn_uIoo_abs_sub_rpow_mul_abs_sub_rpow {a b α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) :
    IntegrableOn (fun x ↦ |b - x| ^ (β - 1) * |x - a| ^ (α - 1)) (Set.uIoo a b) volume := by
  have hI : IntervalIntegrable (fun x : ℝ ↦ |x - a| ^ (α - 1) * |x - b| ^ (β - 1)) volume
      (min a b) (max a b) := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      exact TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow (by linarith) (by linarith)
    · rw [min_eq_right hba, max_eq_left hba]; simpa only [mul_comm] using
        TauCeti.intervalIntegrable_abs_sub_rpow_mul_abs_sub_rpow
          (p := b) (q := a) (α := β - 1) (β := α - 1) (by linarith) (by linarith)
  exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le (min_le_max (a := a) (b := b))).mp
    hI).congr_fun (fun x _ ↦ by rw [abs_sub_comm b x, mul_comm]) measurableSet_Ioo

private lemma setIntegral_Ioo_abs_sub_rpow_mul_abs_sub_rpow_of_lt {a b α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hab : a < b) :
    ∫ x in Set.Ioo a b, |b - x| ^ (β - 1) * |x - a| ^ (α - 1) =
      |b - a| ^ (α + β - 1) * (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) := by
  set L := b - a with hL_def; have hL : 0 < L := sub_pos.mpr hab
  let φ : ℝ → ℝ := fun t ↦ t ^ (α - 1) * (1 - t) ^ (β - 1)
  have hscale : ∫ x in Set.Ioo a b, φ ((x - a) * L⁻¹) = L * ProbabilityTheory.beta α β := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab.le,
      intervalIntegral.integral_comp_sub_right (fun u ↦ φ (u * L⁻¹)) a, sub_self, ← hL_def,
      intervalIntegral.integral_comp_mul_right φ (inv_ne_zero hL.ne')]
    simp [hL.ne', show ∫ t in (0 : ℝ)..1, φ t = _ from TauCeti.integral_rpow_mul_one_sub_rpow hα hβ]
  have hcongr : Set.EqOn (fun x ↦ |b - x| ^ (β - 1) * |x - a| ^ (α - 1))
      (fun x ↦ L ^ (α + β - 2) * φ ((x - a) * L⁻¹)) (Set.Ioo a b) := fun x hx ↦ by
    have hxa : 0 < (x - a) * L⁻¹ := mul_pos (sub_pos.mpr hx.1) (inv_pos.mpr hL)
    have hbx : 0 < (b - x) * L⁻¹ := mul_pos (sub_pos.mpr hx.2) (inv_pos.mpr hL)
    dsimp only [φ]
    rw [show |x - a| = L * ((x - a) * L⁻¹) by
        rw [abs_of_pos (sub_pos.mpr hx.1)]; field_simp [hL.ne'],
      show |b - x| = L * ((b - x) * L⁻¹) by
        rw [abs_of_pos (sub_pos.mpr hx.2)]; field_simp [hL.ne'],
      show 1 - (x - a) * L⁻¹ = (b - x) * L⁻¹ by field_simp [hL.ne']; linarith [hL_def],
      Real.mul_rpow hL.le hbx.le, Real.mul_rpow hL.le hxa.le]
    have hexp : L ^ (β - 1) * L ^ (α - 1) = L ^ (α + β - 2) := by
      rw [← Real.rpow_add hL]; congr 1; ring
    linear_combination (((x - a) * L⁻¹) ^ (α - 1) * ((b - x) * L⁻¹) ^ (β - 1)) * hexp
  rw [setIntegral_congr_fun measurableSet_Ioo hcongr, integral_const_mul, hscale, ← mul_assoc,
    abs_of_pos hL, ← Real.rpow_add_one hL.ne']
  exact congrArg (· * _) (congrArg (L ^ ·) (by ring))

/-- Real Euler Beta integral on `Set.uIoo a b` for `α > 0`, `β > 0`, and `a ≠ b`. -/
theorem setIntegral_uIoo_abs_sub_rpow_mul_abs_sub_rpow {a b α β : ℝ}
    (hα : 0 < α) (hβ : 0 < β) (hab : a ≠ b) :
    ∫ x in Set.uIoo a b, |b - x| ^ (β - 1) * |x - a| ^ (α - 1) =
      |b - a| ^ (α + β - 1) * (Real.Gamma α * Real.Gamma β / Real.Gamma (α + β)) := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · rw [Set.uIoo_of_lt hlt]; exact setIntegral_Ioo_abs_sub_rpow_mul_abs_sub_rpow_of_lt hα hβ hlt
  · rw [Set.uIoo_of_gt hgt, setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by
      rw [abs_sub_comm b x, abs_sub_comm x a, mul_comm],
      setIntegral_Ioo_abs_sub_rpow_mul_abs_sub_rpow_of_lt hβ hα hgt, abs_sub_comm a b,
      add_comm β α, mul_comm (Real.Gamma β) (Real.Gamma α)]

/-! ### Ordered Dirichlet family (Example 4.10) -/

/-- The ordered Dirichlet $n$-site probability density family with shape parameter `s > 0`. -/
noncomputable def orderedDirichletFamily (s : ℝ) (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) : ℝ :=
  if n = 0 then 1
  else (orderedSimplex n a b).indicator (fun φ ↦
    (Real.Gamma (s * (n + 1)) / (Real.Gamma s) ^ (n + 1)) * |b - a| ^ (-(s * (n + 1) - 1)) *
      ∏ i : Fin (n + 1), |boundaryCoord a b φ i.succ - boundaryCoord a b φ i.castSucc| ^ (s - 1)) θ

theorem orderedDirichletFamily_def (s : ℝ) (n : ℕ) (a b : ℝ) (θ : Fin n → ℝ) :
    orderedDirichletFamily s n a b θ = if n = 0 then 1
    else (orderedSimplex n a b).indicator (fun φ ↦
      (Real.Gamma (s * (n + 1)) / (Real.Gamma s) ^ (n + 1)) * |b - a| ^ (-(s * (n + 1) - 1)) *
        ∏ i : Fin (n + 1),
          |boundaryCoord a b φ i.succ - boundaryCoord a b φ i.castSucc| ^ (s - 1)) θ := by
  rfl

@[simp, grind =] theorem orderedDirichletFamily_zero (s a b : ℝ) (θ : Fin 0 → ℝ) :
    orderedDirichletFamily s 0 a b θ = 1 := by simp [orderedDirichletFamily]

/-- Evaluation of `orderedDirichletFamily` inside `orderedSimplex n a b` for `1 ≤ n`. -/
theorem orderedDirichletFamily_of_mem {s : ℝ} {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {θ : Fin n → ℝ}
    (hθ : θ ∈ orderedSimplex n a b) : orderedDirichletFamily s n a b θ =
      (Real.Gamma (s * (n + 1)) / (Real.Gamma s) ^ (n + 1)) * |b - a| ^ (-(s * (n + 1) - 1)) *
        ∏ i : Fin (n + 1),
          |boundaryCoord a b θ i.succ - boundaryCoord a b θ i.castSucc| ^ (s - 1) := by
  simp [orderedDirichletFamily, Nat.ne_of_gt hn, hθ]

/-- Vanishing of `orderedDirichletFamily` outside `orderedSimplex n a b` for `1 ≤ n`. -/
theorem orderedDirichletFamily_of_notMem {s : ℝ} {n : ℕ} (hn : 1 ≤ n) {a b : ℝ} {θ : Fin n → ℝ}
    (hθ : θ ∉ orderedSimplex n a b) : orderedDirichletFamily s n a b θ = 0 := by
  simp [orderedDirichletFamily, Nat.ne_of_gt hn, hθ]

private lemma orderedDirichletFamily_eq_unified {s : ℝ} (hs : 0 < s) (n : ℕ) {a b : ℝ}
    (hab : a ≠ b) (θ : Fin n → ℝ) : orderedDirichletFamily s n a b θ =
      (orderedSimplex n a b).indicator (fun φ ↦
        (Real.Gamma (s * (n + 1)) / (Real.Gamma s) ^ (n + 1)) * |b - a| ^ (-(s * (n + 1) - 1)) *
          ∏ i : Fin (n + 1),
            |boundaryCoord a b φ i.succ - boundaryCoord a b φ i.castSucc| ^ (s - 1)) θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hmem : θ ∈ orderedSimplex 0 a b := mem_orderedSimplex.mpr ⟨fun i ↦ i.elim0,
      (lt_or_gt_of_ne hab).imp (fun h ↦ ⟨h, fun i ↦ i.elim0⟩) (fun h ↦ ⟨h, fun i ↦ i.elim0⟩)⟩
    have hprod := (Fin.prod_univ_one (fun i : Fin 1 ↦
      |boundaryCoord a b θ i.succ - boundaryCoord a b θ i.castSucc| ^ (s - 1))).trans
      (congrArg (fun z : ℝ ↦ |z - a| ^ (s - 1)) (boundaryCoord_last a b θ))
    simp only [orderedDirichletFamily_zero, Set.indicator_of_mem hmem, Nat.cast_zero, zero_add,
      mul_one, pow_one, div_self (Real.Gamma_pos_of_pos hs).ne', one_mul, hprod]
    rw [← Real.rpow_add (abs_sub_pos.mpr hab.symm), neg_add_cancel, Real.rpow_zero]
  · simp [orderedDirichletFamily, hn.ne']

private noncomputable def dirichletBetaKernel (s : ℝ) (n : ℕ) (j : Fin n) (a b x : ℝ) : ℝ :=
  (Set.uIoo a b).indicator (fun t ↦
    (Real.Gamma (s * (n + 1)) / (Real.Gamma (s * (j.val + 1)) * Real.Gamma (s * (n - j.val)))) *
      |b - a| ^ (-(s * (n + 1) - 1)) * |b - t| ^ (s * (n - j.val) - 1) *
      |t - a| ^ (s * (j.val + 1) - 1)) x

private def splitStepEquiv {n : ℕ} (j : Fin n) :
    Fin (j.val + 1) ⊕ Fin (n - 1 - j.val + 1) ≃ Fin (n + 1) where
  toFun | Sum.inl i => ⟨i.val, by omega⟩ | Sum.inr i => ⟨j.val + 1 + i.val, by omega⟩
  invFun k := if h : k.val < j.val + 1 then Sum.inl ⟨k.val, h⟩
    else Sum.inr ⟨k.val - (j.val + 1), by omega⟩
  left_inv u := by
    rcases u with i | i
    · simp [i.isLt]
    · simp [show ¬ j.val + 1 + i.val < j.val + 1 by omega]
  right_inv k := by by_cases h : k.val < j.val + 1 <;> simp [h, Fin.ext_iff]; omega

private lemma orderedDirichletFamily_factor_at_site {s : ℝ} (hs : 0 < s) {n : ℕ} (j : Fin n)
    {a b : ℝ} (hab : a ≠ b) (θ : Fin n → ℝ) :
    orderedDirichletFamily s n a b θ = dirichletBetaKernel s n j a b (θ j) *
      orderedDirichletFamily s j.val a (θ j) (prefixTuple j θ) *
      orderedDirichletFamily s (n - 1 - j.val) (θ j) b (suffixTuple j θ) := by
  rw [orderedDirichletFamily_eq_unified hs n hab θ]
  by_cases hθj : θ j ∈ Set.uIoo a b
  · have hane : a ≠ θ j := fun h ↦ Set.left_notMem_uIoo (h ▸ hθj)
    have hbne : θ j ≠ b := fun h ↦ Set.right_notMem_uIoo (h ▸ hθj)
    rw [orderedDirichletFamily_eq_unified hs j.val hane (prefixTuple j θ),
      orderedDirichletFamily_eq_unified hs (n - 1 - j.val) hbne (suffixTuple j θ)]
    by_cases hpre : prefixTuple j θ ∈ orderedSimplex j.val a (θ j)
    · by_cases hsuf : suffixTuple j θ ∈ orderedSimplex (n - 1 - j.val) (θ j) b
      · have hθ : θ ∈ orderedSimplex n a b :=
          (mem_orderedSimplex_iff_prefix_suffix j).mpr ⟨hθj, hpre, hsuf⟩
        simp only [Set.indicator_of_mem hθ, Set.indicator_of_mem hθj, Set.indicator_of_mem hpre,
          Set.indicator_of_mem hsuf, dirichletBetaKernel]
        have hjlt := j.isLt
        have hn_sub : ((n - 1 - j.val : ℕ) : ℝ) + 1 = (n : ℝ) - (j.val : ℝ) := by
          have h1 : n - 1 - j.val + 1 + j.val = n := by omega
          linarith [show ((n - 1 - j.val : ℕ) : ℝ) + 1 + (j.val : ℝ) = (n : ℝ) by exact_mod_cast h1]
        have hprod : (∏ k : Fin (n + 1),
            |boundaryCoord a b θ k.succ - boundaryCoord a b θ k.castSucc| ^ (s - 1)) =
            (∏ i : Fin (j.val + 1), |boundaryCoord a (θ j) (prefixTuple j θ) i.succ -
              boundaryCoord a (θ j) (prefixTuple j θ) i.castSucc| ^ (s - 1)) *
            (∏ i : Fin (n - 1 - j.val + 1), |boundaryCoord (θ j) b (suffixTuple j θ) i.succ -
              boundaryCoord (θ j) b (suffixTuple j θ) i.castSucc| ^ (s - 1)) := by
          rw [← Equiv.prod_comp (splitStepEquiv j), Fintype.prod_sum_type]; congr 1
          · exact Finset.prod_congr rfl fun i _ ↦ by
              rw [boundaryCoord_prefixTuple, boundaryCoord_prefixTuple]; rfl
          · exact Finset.prod_congr rfl fun i _ ↦ by
              rw [boundaryCoord_suffixTuple, boundaryCoord_suffixTuple]; congr 3
        rw [hprod, hn_sub, show (Real.Gamma s) ^ (n + 1) = (Real.Gamma s) ^ (j.val + 1) *
            (Real.Gamma s) ^ (n - 1 - j.val + 1) by rw [← pow_add]; congr 1; omega,
          Real.rpow_neg (abs_nonneg (θ j - a)), Real.rpow_neg (abs_nonneg (b - θ j))]
        have hGj := (Real.Gamma_pos_of_pos (mul_pos hs (by positivity : (0 : ℝ) < j.val + 1))).ne'
        have hGsuf := (Real.Gamma_pos_of_pos (mul_pos hs (sub_pos.mpr (Nat.cast_lt.mpr hjlt)))).ne'
        have hGs := (Real.Gamma_pos_of_pos hs).ne'
        have hxa := (Real.rpow_pos_of_pos (abs_sub_pos.mpr hane.symm) (s * (j.val + 1) - 1)).ne'
        have hbx := (Real.rpow_pos_of_pos (abs_sub_pos.mpr hbne.symm) (s * (n - j.val) - 1)).ne'
        field_simp [hGj, hGsuf, hGs, hxa, hbx]
      · have hθ : θ ∉ orderedSimplex n a b := fun h ↦
          hsuf ((mem_orderedSimplex_iff_prefix_suffix j).mp h).2.2
        simp [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hsuf]
    · have hθ : θ ∉ orderedSimplex n a b := fun h ↦
        hpre ((mem_orderedSimplex_iff_prefix_suffix j).mp h).2.1
      simp [Set.indicator_of_notMem hθ, Set.indicator_of_notMem hpre]
  · have hθ : θ ∉ orderedSimplex n a b := fun h ↦
      hθj ((mem_orderedSimplex_iff_prefix_suffix j).mp h).1
    simp [Set.indicator_of_notMem hθ, dirichletBetaKernel, Set.indicator_of_notMem hθj]

private lemma isOpen_orderedSimplex_uncurried (n : ℕ) :
    IsOpen {p : ℝ × ℝ × (Fin n → ℝ) | p.2.2 ∈ orderedSimplex n p.1 p.2.1} := by
  have hc (i : Fin n) : Continuous (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ p.2.2 i) :=
    (continuous_apply i).comp continuous_snd.snd
  simp only [mem_orderedSimplex, Set.uIoo, Set.mem_Ioo, StrictMono, StrictAnti, Set.ofPred_and,
    Set.ofPred_or, Set.ofPred_forall]
  exact (isOpen_iInter_of_finite fun i ↦
      (isOpen_lt (continuous_fst.inf continuous_snd.fst) (hc i)).inter
      (isOpen_lt (hc i) (continuous_fst.sup continuous_snd.fst))).inter
    (((isOpen_lt continuous_fst continuous_snd.fst).inter <| isOpen_iInter_of_finite fun i ↦
        isOpen_iInter_of_finite fun j ↦
          isOpen_iInter_of_finite fun _ ↦ isOpen_lt (hc i) (hc j)).union
      ((isOpen_lt continuous_snd.fst continuous_fst).inter <| isOpen_iInter_of_finite fun i ↦
        isOpen_iInter_of_finite fun j ↦ isOpen_iInter_of_finite fun _ ↦ isOpen_lt (hc j) (hc i)))

private lemma continuous_boundaryCoord (n : ℕ) (i : Fin (n + 2)) :
    Continuous (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ boundaryCoord p.1 p.2.1 p.2.2 i) := by
  by_cases h0 : i.val = 0; · simpa [boundaryCoord, h0] using continuous_fst
  by_cases hn : i.val = n + 1; · simpa [boundaryCoord, h0, hn] using continuous_snd.fst
  simp only [boundaryCoord, h0, hn, ↓reduceDIte]
  exact (continuous_apply (⟨i.val - 1, by omega⟩ : Fin n)).comp continuous_snd.snd

private lemma measurable_orderedDirichletFamily (s : ℝ) (n : ℕ) :
    Measurable (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ orderedDirichletFamily s n p.1 p.2.1 p.2.2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [orderedDirichletFamily_zero]; exact measurable_const
  · simp only [orderedDirichletFamily, hn.ne', ↓reduceIte]
    have heq : (fun p : ℝ × ℝ × (Fin n → ℝ) ↦ (orderedSimplex n p.1 p.2.1).indicator (fun φ ↦
        (Real.Gamma (s * (n + 1)) / (Real.Gamma s) ^ (n + 1)) * |p.2.1 - p.1| ^
          (-(s * (n + 1) - 1)) * ∏ i : Fin (n + 1),
          |boundaryCoord p.1 p.2.1 φ i.succ - boundaryCoord p.1 p.2.1 φ i.castSucc| ^ (s - 1))
        p.2.2) = {p : ℝ × ℝ × (Fin n → ℝ) | p.2.2 ∈ orderedSimplex n p.1 p.2.1}.indicator
        (fun p ↦ (Real.Gamma (s * (n + 1)) / (Real.Gamma s) ^ (n + 1)) *
          |p.2.1 - p.1| ^ (-(s * (n + 1) - 1)) * ∏ i : Fin (n + 1),
          |boundaryCoord p.1 p.2.1 p.2.2 i.succ -
            boundaryCoord p.1 p.2.1 p.2.2 i.castSucc| ^ (s - 1)) := by
      ext p; by_cases hp : p.2.2 ∈ orderedSimplex n p.1 p.2.1
      · have hp' : p ∈ {q : ℝ × ℝ × (Fin n → ℝ) | q.2.2 ∈ orderedSimplex n q.1 q.2.1} := hp
        rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp']
      · have hp' : p ∉ {q : ℝ × ℝ × (Fin n → ℝ) | q.2.2 ∈ orderedSimplex n q.1 q.2.1} := hp
        rw [Set.indicator_of_notMem hp, Set.indicator_of_notMem hp']
    rw [heq]
    exact (((measurable_const.mul ((continuous_snd.fst.sub
        continuous_fst).abs.measurable.pow_const _)).mul
      (Finset.measurable_prod _ fun i _ ↦ ((continuous_boundaryCoord n i.succ).sub
        (continuous_boundaryCoord n i.castSucc)).abs.measurable.pow_const _))).indicator
      (isOpen_orderedSimplex_uncurried n).measurableSet

private lemma measurable_orderedDirichletFamily_apply (s : ℝ) (n : ℕ) (a b : ℝ) :
    Measurable (orderedDirichletFamily s n a b) :=
  (measurable_orderedDirichletFamily s n).comp
    (measurable_const.prodMk (measurable_const.prodMk measurable_id))

private lemma orderedDirichletFamily_nonneg {s : ℝ} (hs : 0 < s) (n : ℕ) (a b : ℝ)
    (θ : Fin n → ℝ) : 0 ≤ orderedDirichletFamily s n a b θ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn; · simp
  by_cases hθ : θ ∈ orderedSimplex n a b
  · rw [orderedDirichletFamily_of_mem hn hθ]
    have := Real.Gamma_pos_of_pos hs
    have := Real.Gamma_pos_of_pos (mul_pos hs (by positivity : (0 : ℝ) < n + 1))
    exact mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ ↦ by positivity)
  · rw [orderedDirichletFamily_of_notMem hn hθ]

private lemma dirichletBetaKernel_nonneg {s : ℝ} (hs : 0 < s) {n : ℕ} (j : Fin n)
    (a b x : ℝ) : 0 ≤ dirichletBetaKernel s n j a b x := by
  dsimp only [dirichletBetaKernel]
  refine Set.indicator_apply_nonneg fun _ ↦ ?_
  have := Real.Gamma_pos_of_pos (mul_pos hs (by positivity : (0 : ℝ) < n + 1))
  have := Real.Gamma_pos_of_pos (mul_pos hs (by positivity : (0 : ℝ) < j.val + 1))
  have := Real.Gamma_pos_of_pos (mul_pos hs (sub_pos.mpr (Nat.cast_lt.mpr j.isLt)))
  positivity

private lemma integrable_and_integral_dirichletBetaKernel {s : ℝ} (hs : 0 < s) {n : ℕ}
    (j : Fin n) {a b : ℝ} (hab : a ≠ b) : Integrable (dirichletBetaKernel s n j a b) volume ∧
      ∫ x, dirichletBetaKernel s n j a b x = 1 := by
  set α := s * (j.val + 1); set β := s * (n - j.val)
  have hα : 0 < α := mul_pos hs (by positivity)
  have hβ : 0 < β := mul_pos hs (sub_pos.mpr (Nat.cast_lt.mpr j.isLt))
  have hαβ : α + β = s * (n + 1) := by dsimp [α, β]; ring
  set C := (Real.Gamma (s * (n + 1)) / (Real.Gamma α * Real.Gamma β)) *
    |b - a| ^ (-(s * (n + 1) - 1))
  have hms : MeasurableSet (Set.uIoo a b) := measurableSet_Ioo
  have hfun : dirichletBetaKernel s n j a b =
      (Set.uIoo a b).indicator (fun x ↦ C * (|b - x| ^ (β - 1) * |x - a| ^ (α - 1))) := by
    ext x; by_cases hx : x ∈ Set.uIoo a b
    · simp only [dirichletBetaKernel, Set.indicator_of_mem hx, α, β, C, mul_assoc]
    · simp [dirichletBetaKernel, Set.indicator_of_notMem hx]
  rw [hfun]; refine ⟨(integrable_indicator_iff hms).mpr
    ((integrableOn_uIoo_abs_sub_rpow_mul_abs_sub_rpow hα hβ).const_mul C), ?_⟩
  rw [integral_indicator hms, integral_const_mul,
    setIntegral_uIoo_abs_sub_rpow_mul_abs_sub_rpow hα hβ hab, hαβ]
  have hGα := (Real.Gamma_pos_of_pos hα).ne'; have hGβ := (Real.Gamma_pos_of_pos hβ).ne'
  have hGαβ : Real.Gamma (s * (n + 1)) ≠ 0 := hαβ ▸ (Real.Gamma_pos_of_pos (add_pos hα hβ)).ne'
  have hba := (Real.rpow_pos_of_pos (abs_sub_pos.mpr hab.symm) (s * (n + 1) - 1)).ne'
  dsimp [C]; rw [Real.rpow_neg (abs_nonneg (b - a))]; field_simp [hGα, hGβ, hGαβ, hba]

private lemma lintegral_orderedDirichletFamily_eq_one {s : ℝ} (hs : 0 < s) :
    ∀ (n : ℕ) {a b : ℝ}, a ≠ b → ∫⁻ θ, ENNReal.ofReal (orderedDirichletFamily s n a b θ) = 1
  | 0, _, _, _ => by simp [volume_pi, Measure.pi_empty_univ]
  | k + 1, a, b, hab => by
    let j0 : Fin (k + 1) := ⟨0, k.succ_pos⟩
    let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j0).symm
    have hmp : MeasurePreserving e (volume.prod volume) volume :=
      (volume_preserving_piFinSuccAbove (fun _ : Fin (k + 1) ↦ ℝ) j0).symm
    have hFeq (x : ℝ) (w : Fin k → ℝ) : orderedDirichletFamily s (k + 1) a b (e (x, w)) =
        dirichletBetaKernel s (k + 1) j0 a b x * orderedDirichletFamily s k x b w := by
      have he0 : e (x, w) j0 = x := by dsimp [e, j0]; simp
      have hsuf : suffixTuple j0 (e (x, w)) = w := by
        ext i; rw [suffixTuple_apply, show (⟨j0.val + 1 + i.val, _⟩ : Fin (k + 1)) = i.succ
          by ext; dsimp [j0]; omega]; dsimp [e, j0]; simp
      have hfac := orderedDirichletFamily_factor_at_site hs j0 hab (e (x, w))
      dsimp only [j0, Nat.add_sub_cancel, Nat.sub_zero] at hfac hsuf he0 ⊢
      rw [hfac, he0, hsuf, orderedDirichletFamily_zero, mul_one]; rfl
    have hgm := (measurable_orderedDirichletFamily_apply s (k + 1) a b).ennreal_ofReal
    have hB := integrable_and_integral_dirichletBetaKernel hs j0 hab
    rw [← hmp.lintegral_comp hgm, lintegral_prod (fun p ↦
      ENNReal.ofReal (orderedDirichletFamily s (k + 1) a b (e p)))
      (hgm.comp e.measurable).aemeasurable]
    have hinner (x : ℝ) : (∫⁻ w, ENNReal.ofReal (orderedDirichletFamily s (k + 1) a b (e (x, w)))) =
        ENNReal.ofReal (dirichletBetaKernel s (k + 1) j0 a b x) := by
      simp_rw [hFeq x, ENNReal.ofReal_mul (dirichletBetaKernel_nonneg hs j0 a b x)]
      rw [lintegral_const_mul _ (measurable_orderedDirichletFamily_apply s k x b).ennreal_ofReal]
      by_cases hx : x ∈ Set.uIoo a b
      · rw [lintegral_orderedDirichletFamily_eq_one hs k
          (show x ≠ b by rintro rfl; exact Set.right_notMem_uIoo hx), mul_one]
      · simp [dirichletBetaKernel, Set.indicator_of_notMem hx]
    simp_rw [hinner]
    rw [← ofReal_integral_eq_lintegral_ofReal hB.1
      (Filter.Eventually.of_forall (dirichletBetaKernel_nonneg hs j0 a b)),
      hB.2, ENNReal.ofReal_one]

private lemma integrable_and_integral_orderedDirichletFamily {s : ℝ} (hs : 0 < s) (n : ℕ)
    {a b : ℝ} (hab : a ≠ b) : Integrable (orderedDirichletFamily s n a b) volume ∧
      ∫ θ, orderedDirichletFamily s n a b θ = 1 := by
  have hl := lintegral_orderedDirichletFamily_eq_one hs n hab
  have hm := (measurable_orderedDirichletFamily_apply s n a b).aestronglyMeasurable (μ := volume)
  have hnn : 0 ≤ᵐ[volume] orderedDirichletFamily s n a b :=
    Filter.Eventually.of_forall (orderedDirichletFamily_nonneg hs n a b)
  exact ⟨⟨hm, (hasFiniteIntegral_iff_ofReal hnn).mpr (hl ▸ ENNReal.one_lt_top)⟩,
    by rw [integral_eq_lintegral_of_nonneg_ae hnn hm, hl, ENNReal.toReal_one]⟩

/-- Exact Beta marginal formula for the $j$-th site of `orderedDirichletFamily s`. -/
theorem siteMarginal_orderedDirichletFamily {s : ℝ} (hs : 0 < s) {n : ℕ} (j : Fin n)
    {a b : ℝ} (hab : a ≠ b) (x : ℝ) : siteMarginal (orderedDirichletFamily s) n j a b x =
      (Set.uIoo a b).indicator (fun t ↦
        (Real.Gamma (s * (n + 1)) / (Real.Gamma (s * (j.val + 1)) * Real.Gamma (s * (n - j.val)))) *
          |b - a| ^ (-(s * (n + 1) - 1)) * |b - t| ^ (s * (n - j.val) - 1) *
          |t - a| ^ (s * (j.val + 1) - 1)) x := by
  rw [siteMarginal_def]
  have hfun (rest : {k : Fin n // k ≠ j} → ℝ) :
      orderedDirichletFamily s n a b (updateCoord j x rest) = dirichletBetaKernel s n j a b x *
        (orderedDirichletFamily s j.val a x (prefixTuple j (updateCoord j x rest)) *
          orderedDirichletFamily s (n - 1 - j.val) x b (suffixTuple j (updateCoord j x rest))) := by
    simpa [mul_assoc] using orderedDirichletFamily_factor_at_site hs j hab (updateCoord j x rest)
  simp_rw [hfun]; rw [integral_const_mul]; by_cases hx : x ∈ Set.uIoo a b
  · rw [integral_prefixTuple_mul_suffixTuple_updateCoord,
      (integrable_and_integral_orderedDirichletFamily hs j.val
        (fun h ↦ Set.left_notMem_uIoo (h ▸ hx))).2,
      (integrable_and_integral_orderedDirichletFamily hs (n - 1 - j.val)
        (fun h ↦ Set.right_notMem_uIoo (h ▸ hx))).2, mul_one, mul_one]
    simp [dirichletBetaKernel, Set.indicator_of_mem hx]
  · simp [dirichletBetaKernel, Set.indicator_of_notMem hx]

/-- For `s > 0`, `orderedDirichletFamily s` is a valid site density family. -/
theorem isSiteDensityFamily_orderedDirichletFamily {s : ℝ} (hs : 0 < s) :
    IsSiteDensityFamily (orderedDirichletFamily s) :=
  isSiteDensityFamily_iff.mpr ⟨orderedDirichletFamily_zero s, measurable_orderedDirichletFamily s,
    fun n hn a b _ _ hab ↦ ⟨orderedDirichletFamily_nonneg hs n a b, fun _ ⟨i, hi⟩ ↦
      orderedDirichletFamily_of_notMem hn fun hm ↦ hi ((mem_orderedSimplex.mp hm).1 i),
      (integrable_and_integral_orderedDirichletFamily hs n hab).1,
      (integrable_and_integral_orderedDirichletFamily hs n hab).2⟩⟩

/-- For `s > 0`, `orderedDirichletFamily s` satisfies the multiplicative Markov equation. -/
theorem hasTwoSidedMarkovEq_orderedDirichletFamily {s : ℝ} (hs : 0 < s) :
    HasTwoSidedMarkovEq (orderedDirichletFamily s) := by
  rw [hasTwoSidedMarkovEq_iff]; intro n j _ _ _ _ hab θ _
  rw [orderedDirichletFamily_factor_at_site hs j hab θ,
    siteMarginal_orderedDirichletFamily hs j hab (θ j)]; rfl

/-- For `s > 0`, `orderedDirichletFamily s` is a two-sided spatial Markov family. -/
theorem isTwoSidedMarkov_orderedDirichletFamily {s : ℝ} (hs : 0 < s) :
    IsTwoSidedMarkov (orderedDirichletFamily s) := by
  rw [isTwoSidedMarkov_iff]; refine ⟨isSiteDensityFamily_orderedDirichletFamily hs,
    hasTwoSidedMarkovEq_orderedDirichletFamily hs, ?_⟩; intro a b _ _ hab; ext x
  rw [Function.mem_support, ← siteMarginal_one (orderedDirichletFamily s) a b x,
    siteMarginal_orderedDirichletFamily hs 0 hab x]; by_cases hx : x ∈ Set.uIoo a b
  · rw [Set.indicator_of_mem hx]; simp only [hx, Nat.cast_one, Fin.val_zero, Nat.cast_zero,
      zero_add, sub_zero, mul_one, iff_true]
    have hGs := Real.Gamma_pos_of_pos hs
    have hG2s : 0 < Real.Gamma (s * (1 + 1)) := Real.Gamma_pos_of_pos (by positivity)
    exact (mul_pos (mul_pos (mul_pos (div_pos hG2s (mul_pos hGs hGs))
      (Real.rpow_pos_of_pos (abs_sub_pos.mpr hab.symm) _))
      (Real.rpow_pos_of_pos (abs_sub_pos.mpr fun h ↦ Set.right_notMem_uIoo (h.symm ▸ hx)) _))
      (Real.rpow_pos_of_pos (abs_sub_pos.mpr fun h ↦ Set.left_notMem_uIoo (h.symm ▸ hx)) _)).ne'
  · rw [Set.indicator_of_notMem hx]; simp [hx]

/-- Reversal symmetry of `orderedDirichletFamily s`. -/
theorem isSymmetricFamily_orderedDirichletFamily (s : ℝ) :
    IsSymmetricFamily (orderedDirichletFamily s) := by
  rw [isSymmetricFamily_iff]; intro n hn a b _ _ _ θ _; by_cases hθ : θ ∈ orderedSimplex n a b
  · rw [orderedDirichletFamily_of_mem hn hθ,
      orderedDirichletFamily_of_mem hn (orderedSimplex_comm_rev.mpr hθ), abs_sub_comm a b]
    congr 1; conv_rhs => rw [← Equiv.prod_comp Fin.revPerm]
    refine Finset.prod_congr rfl fun i _ ↦ ?_; simp only [Fin.revPerm_apply, boundaryCoord_rev]
    rw [show i.rev.succ.rev = i.castSucc by ext; simp [Fin.rev]; omega,
      show i.rev.castSucc.rev = i.succ by ext; simp [Fin.rev]; omega, abs_sub_comm]
  · rw [orderedDirichletFamily_of_notMem hn hθ,
      orderedDirichletFamily_of_notMem hn (fun h ↦ hθ (orderedSimplex_comm_rev.mp h))]

/-- Normalization factor $f_n(a, b) = \Gamma(s(n+1)) / |b - a|^{s(n+1)-1}$. -/
noncomputable def dirichletFactorF (s : ℝ) (n : ℕ) (a b : ℝ) : ℝ :=
  Real.Gamma (s * (n + 1)) / |b - a| ^ (s * (n + 1) - 1)

theorem dirichletFactorF_def (s : ℝ) (n : ℕ) (a b : ℝ) :
    dirichletFactorF s n a b = Real.Gamma (s * (n + 1)) / |b - a| ^ (s * (n + 1) - 1) := by rfl

/-- Right-boundary factor $g_n(b, \theta) = |b - \theta|^{sn - 1} / \Gamma(sn)$. -/
noncomputable def dirichletFactorG (s : ℝ) (n : ℕ) (b θ : ℝ) : ℝ :=
  |b - θ| ^ (s * n - 1) / Real.Gamma (s * n)

theorem dirichletFactorG_def (s : ℝ) (n : ℕ) (b θ : ℝ) :
    dirichletFactorG s n b θ = |b - θ| ^ (s * n - 1) / Real.Gamma (s * n) := by rfl

/-- Left-boundary factor $h(\theta, a) = |\theta - a|^{s - 1} / \Gamma(s)$. -/
noncomputable def dirichletFactorH (s θ a : ℝ) : ℝ := |θ - a| ^ (s - 1) / Real.Gamma s

theorem dirichletFactorH_def (s θ a : ℝ) :
    dirichletFactorH s θ a = |θ - a| ^ (s - 1) / Real.Gamma s := by rfl

/-- Boundary symmetry $f_n(a, b) = f_n(b, a)$. -/
theorem dirichletFactorF_symm (s : ℝ) (n : ℕ) (a b : ℝ) :
    dirichletFactorF s n a b = dirichletFactorF s n b a := by simp [dirichletFactorF, abs_sub_comm]

/-- Argument symmetry $g_n(b, \theta) = g_n(\theta, b)$. -/
theorem dirichletFactorG_symm (s : ℝ) (n : ℕ) (b θ : ℝ) :
    dirichletFactorG s n b θ = dirichletFactorG s n θ b := by simp [dirichletFactorG, abs_sub_comm]

/-- Coincidence $g_1(a, \theta) = h(\theta, a)$ at order $n = 1$. -/
theorem dirichletFactorG_one_eq_dirichletFactorH (s θ a : ℝ) :
    dirichletFactorG s 1 a θ = dirichletFactorH s θ a := by
  simp [dirichletFactorG, dirichletFactorH, abs_sub_comm]

/-- Factorized first-site marginal $\Lambda^{n,0}_{a,b}(\theta) = f_n(a, b) g_n(b, \theta)
h(\theta, a)$ on `Set.uIoo a b`. -/
theorem siteMarginal_zero_orderedDirichletFamily {s : ℝ} (hs : 0 < s) {n : ℕ} [NeZero n]
    {a b : ℝ} (hab : a ≠ b) (θ : ℝ) : siteMarginal (orderedDirichletFamily s) n 0 a b θ =
      (Set.uIoo a b).indicator (fun t ↦
        dirichletFactorF s n a b * dirichletFactorG s n b t * dirichletFactorH s t a) θ := by
  rw [siteMarginal_orderedDirichletFamily hs 0 hab θ]; by_cases hθ : θ ∈ Set.uIoo a b
  · rw [Set.indicator_of_mem hθ, Set.indicator_of_mem hθ]
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, sub_zero, mul_one,
      dirichletFactorF, dirichletFactorG, dirichletFactorH]
    rw [Real.rpow_neg (abs_nonneg (b - a)), div_eq_mul_inv]; ring
  · simp [Set.indicator_of_notMem hθ]

/-- Recursion relation $g_{n+1}(b, x) = f_n(b, x)^{-1}$. -/
theorem dirichletFactorG_succ (s : ℝ) (n : ℕ) (b x : ℝ) :
    dirichletFactorG s (n + 1) b x = (dirichletFactorF s n b x)⁻¹ := by
  simp [dirichletFactorG, dirichletFactorF, abs_sub_comm, inv_div]

/-- Integral recursion `(∫ x in Set.uIoo a b, (f_n(b, x))⁻¹ * h(x, a))⁻¹ = f_{n+1}(a, b)`. -/
theorem dirichletFactorF_succ {s : ℝ} (hs : 0 < s) (n : ℕ) {a b : ℝ} (hab : a ≠ b) :
    (∫ x in Set.uIoo a b, (dirichletFactorF s n b x)⁻¹ * dirichletFactorH s x a)⁻¹ =
      dirichletFactorF s (n + 1) a b := by
  have hβ : 0 < s * (n + 1) := mul_pos hs (by positivity)
  have hcongr : (fun x ↦ (dirichletFactorF s n b x)⁻¹ * dirichletFactorH s x a) =
      fun x ↦ (Real.Gamma (s * (n + 1)) * Real.Gamma s)⁻¹ *
        (|b - x| ^ (s * (n + 1) - 1) * |x - a| ^ (s - 1)) := by
    ext x; simp only [dirichletFactorF, dirichletFactorH, abs_sub_comm x b, inv_div]; ring
  rw [hcongr, integral_const_mul, setIntegral_uIoo_abs_sub_rpow_mul_abs_sub_rpow hs hβ hab,
    show s + s * ((n : ℝ) + 1) = s * (((n + 1 : ℕ) : ℝ) + 1) by push_cast; ring]
  have hGs := (Real.Gamma_pos_of_pos hs).ne'; have hGn := (Real.Gamma_pos_of_pos hβ).ne'
  have hGsn := (Real.Gamma_pos_of_pos (mul_pos hs (by positivity : (0 : ℝ) < (n + 1 : ℕ) + 1))).ne'
  have hba := (Real.rpow_pos_of_pos (abs_sub_pos.mpr hab.symm)
    (s * (((n + 1 : ℕ) : ℝ) + 1) - 1)).ne'
  rw [dirichletFactorF]; field_simp [hGs, hGn, hGsn, hba]

end Papers.arxiv_2411_11425

end
