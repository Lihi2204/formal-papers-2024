module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Matthias Beck, Mitsuki Hanada, Max Hlavacek,
John Lentfer, Andrés R. Vindas-Meléndez, and Katie Waddle, "Polyhedral geometry of refined
q,t-Catalan numbers", arXiv:2407.21226 (v1), https://arxiv.org/abs/2407.21226 (Journal of
Combinatorics 17 (2026), no. 2, 179-221). Original paper copyright (c) 2024 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See Papers/arxiv-2407.21226/README.md.
-/

public import PaperLib.Geometry.Convex.IntegerPointTransform.Tiling
public import Papers.arxiv_2407_21226.HookBounce

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Polyhedral Cone Triangulations for `(k, k + m, k + m, k + m)`-Dyck Paths

This module formalizes the 12 ray generators $v_1, \dots, v_{12} \in \mathbb{Z}^5$, the 12 bounce
subcase domains across Parts 1–5, and the 17 apex-$0$ half-open simplicial cones whose integer
lattice points (and even/odd-$b$ parity slices in Parts 3 and 4) partition `hookFourValidSet`,
proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2407.21226».hookV1`–`Papers.«arxiv-2407.21226».hookV12`: ray generators in
  `Fin 5 → ℤ`.
* `Papers.«arxiv-2407.21226».hookPart11Set`–`Papers.«arxiv-2407.21226».hookPart52Set`,
  `Papers.«arxiv-2407.21226».hookSubcaseSet`,
  `Papers.«arxiv-2407.21226».pairwiseDisjoint_hookSubcaseSet`,
  `Papers.«arxiv-2407.21226».iUnion_hookSubcaseSet`: the 12 bounce subcase domains and their
  disjoint partition of `hookFourValidSet`.
* `Papers.«arxiv-2407.21226».hookCone11`–`Papers.«arxiv-2407.21226».hookCone52E`: the 17
  half-open simplicial cones, together with `mem_latticePoints_hookCone*`,
  `parLatticePoints_hookCone*`, and `isUnimodular_hookCone52*`.

## Source correspondence

Corresponds to Section 5 (`\label{sec:kaaa}`, `arXiv:2407.21226v1`, lines 1756–1946 of
`paper_v1.tex`): cone generators $v_1, \dots, v_{12}$, Parts 1–5 subcase inequalities
`\label{ineq: part 1}`–`\label{ineq: km p5 c2}`, and triangulations of $C_{1.1}$–$C_{5.2}$.
-/

public section

namespace Papers.arxiv_2407_21226

open Combinatorics Convex

/-! ### 1. Twelve ray generators $v_1, \dots, v_{12}$ in $(k, m, a, b, c)$ coordinates -/

/-- Ray generator $v_1 = (1, 0, 0, 2, 0)$. -/
def hookV1 : Fin 5 → ℤ := ![1, 0, 0, 2, 0]
/-- Ray generator $v_2 = (1, 0, 1, 0, 0)$. -/
def hookV2 : Fin 5 → ℤ := ![1, 0, 1, 0, 0]
/-- Ray generator $v_3 = (1, 0, 0, 0, 0)$. -/
def hookV3 : Fin 5 → ℤ := ![1, 0, 0, 0, 0]
/-- Ray generator $v_4 = (0, 1, 0, 0, 0)$. -/
def hookV4 : Fin 5 → ℤ := ![0, 1, 0, 0, 0]
/-- Ray generator $v_5 = (0, 1, 0, 1, 0)$. -/
def hookV5 : Fin 5 → ℤ := ![0, 1, 0, 1, 0]
/-- Ray generator $v_6 = (1, 0, 1, 1, 0)$. -/
def hookV6 : Fin 5 → ℤ := ![1, 0, 1, 1, 0]
/-- Ray generator $v_7 = (1, 0, 1, 1, 1)$. -/
def hookV7 : Fin 5 → ℤ := ![1, 0, 1, 1, 1]
/-- Ray generator $v_8 = (1, 0, 0, 2, 1)$. -/
def hookV8 : Fin 5 → ℤ := ![1, 0, 0, 2, 1]
/-- Ray generator $v_9 = (1, 0, 1, 0, 2)$. -/
def hookV9 : Fin 5 → ℤ := ![1, 0, 1, 0, 2]
/-- Ray generator $v_{10} = (1, 0, 0, 0, 3)$. -/
def hookV10 : Fin 5 → ℤ := ![1, 0, 0, 0, 3]
/-- Ray generator $v_{11} = (0, 1, 0, 0, 2)$. -/
def hookV11 : Fin 5 → ℤ := ![0, 1, 0, 0, 2]
/-- Ray generator $v_{12} = (0, 1, 0, 1, 1)$. -/
def hookV12 : Fin 5 → ℤ := ![0, 1, 0, 1, 1]

theorem hookV1_def : hookV1 = ![1, 0, 0, 2, 0] := by rfl
theorem hookV2_def : hookV2 = ![1, 0, 1, 0, 0] := by rfl
theorem hookV3_def : hookV3 = ![1, 0, 0, 0, 0] := by rfl
theorem hookV4_def : hookV4 = ![0, 1, 0, 0, 0] := by rfl
theorem hookV5_def : hookV5 = ![0, 1, 0, 1, 0] := by rfl
theorem hookV6_def : hookV6 = ![1, 0, 1, 1, 0] := by rfl
theorem hookV7_def : hookV7 = ![1, 0, 1, 1, 1] := by rfl
theorem hookV8_def : hookV8 = ![1, 0, 0, 2, 1] := by rfl
theorem hookV9_def : hookV9 = ![1, 0, 1, 0, 2] := by rfl
theorem hookV10_def : hookV10 = ![1, 0, 0, 0, 3] := by rfl
theorem hookV11_def : hookV11 = ![0, 1, 0, 0, 2] := by rfl
theorem hookV12_def : hookV12 = ![0, 1, 0, 1, 1] := by rfl

/-! ### 2. Left-inverse coordinate helpers for apex-`0` half-open simplicial cones -/

private def dot5 (c p : Fin 5 → ℤ) : ℤ :=
  c 0 * p 0 + c 1 * p 1 + c 2 * p 2 + c 3 * p 3 + c 4 * p 4

private lemma sum_mul_eq_dot5 (c p : Fin 5 → ℤ) : (∑ i : Fin 5, c i * p i) = dot5 c p := by
  rw [Fin.sum_univ_five]; rfl

private lemma forall_fin3 {P : Fin 3 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ j ↦ by fin_cases j <;> assumption⟩
private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ j ↦ by fin_cases j <;> assumption⟩
private lemma forall_fin5 {P : Fin 5 → Prop} : (∀ j, P j) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 ∧ P 4 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3, h 4⟩, fun ⟨h0, h1, h2, h3, h4⟩ j ↦ by fin_cases j <;> assumption⟩

private lemma vec5_eq_iff (p : Fin 5 → ℤ) (a₀ a₁ a₂ a₃ a₄ : ℤ) :
    p = ![a₀, a₁, a₂, a₃, a₄] ↔ p 0 = a₀ ∧ p 1 = a₁ ∧ p 2 = a₂ ∧ p 3 = a₃ ∧ p 4 = a₄ := by
  rw [funext_iff, forall_fin5]; rfl

private lemma ceil_div_two_int (n : ℤ) : ⌈(n : ℚ) / 2⌉ = (n + 1) / 2 := by
  have h := Rat.ceil_intCast_div_natCast n 2; norm_num at h; omega

private lemma coord_mul_eq_of_leftInv {r : ℕ} (gens : Fin r → Fin 5 → ℤ) (D : ℤ)
    (L : Fin r → Fin 5 → ℤ) (hL : ∀ j j', dot5 (L j) (gens j') = if j = j' then D else 0)
    {x : Fin 5 → ℝ} {lam : Fin r → ℝ}
    (hx : x = (0 : Fin 5 → ℝ) + ∑ j' : Fin r, lam j' • fun i : Fin 5 ↦ (gens j' i : ℝ))
    (j : Fin r) : (∑ i : Fin 5, (L j i : ℝ) * x i) = lam j * (D : ℝ) := by
  have hxi : ∀ i, x i = ∑ j', lam j' * (gens j' i : ℝ) := fun i ↦ by
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hx i
  calc (∑ i : Fin 5, (L j i : ℝ) * x i)
      = ∑ i, ∑ j', lam j' * ((L j i : ℝ) * (gens j' i : ℝ)) := Finset.sum_congr rfl fun i _ ↦ by
          rw [hxi i, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ j', lam j' * ∑ i, (L j i : ℝ) * (gens j' i : ℝ) := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.mul_sum ..).symm
    _ = ∑ j', if j' = j then lam j * (D : ℝ) else 0 := Finset.sum_congr rfl fun j' _ ↦ by
          have hLj : (∑ i, (L j i : ℝ) * (gens j' i : ℝ)) =
              ((if j = j' then D else 0 : ℤ) : ℝ) := by
            exact_mod_cast (sum_mul_eq_dot5 (L j) (gens j')).trans (hL j j')
          rw [hLj]; by_cases hjj : j = j' <;> simp [hjj, eq_comm]
    _ = lam j * (D : ℝ) := Fintype.sum_ite_eq' j _

private lemma linIndep_of_leftInv {r : ℕ} (gens : Fin r → Fin 5 → ℤ) (D : ℤ) (hD : 0 < D)
    (L : Fin r → Fin 5 → ℤ) (hL : ∀ j j', dot5 (L j) (gens j') = if j = j' then D else 0) :
    LinearIndependent ℝ (fun j : Fin r ↦ fun i : Fin 5 ↦ (gens j i : ℝ)) := by
  refine Fintype.linearIndependent_iff.mpr fun g hg j ↦ ?_
  have hx : (0 : Fin 5 → ℝ) = 0 + ∑ j', g j' • fun i : Fin 5 ↦ (gens j' i : ℝ) := by
    rw [zero_add, hg]
  have hmul := coord_mul_eq_of_leftInv gens D L hL hx j
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero] at hmul
  exact (mul_eq_zero.mp hmul.symm).resolve_right (Int.cast_ne_zero.mpr (ne_of_gt hD))

private def mkCone {r : ℕ} (gens : Fin r → Fin 5 → ℤ) (isOpen : Fin r → Bool) (D : ℤ)
    (L : Fin r → Fin 5 → ℤ) (hD : 0 < D := by decide)
    (hL : ∀ j j', dot5 (L j) (gens j') = if j = j' then D else 0 := by decide) :
    HalfOpenSimplicialCone 5 r := ⟨0, gens, isOpen, linIndep_of_leftInv gens D hD L hL⟩

private lemma exists_lam_iff_of_leftInv {r : ℕ} (C : HalfOpenSimplicialCone 5 r)
    (hapex : C.apex = 0) (D : ℤ) (hD : 0 < D) (L : Fin r → Fin 5 → ℤ)
    (hL : ∀ j j', dot5 (L j) (C.gens j') = if j = j' then D else 0)
    (P : Fin r → ℝ → Prop) (Q : Fin r → ℤ → Prop)
    (hPQ : ∀ j (u : ℤ), P j ((u : ℝ) / (D : ℝ)) ↔ Q j u) (p : Fin 5 → ℤ) :
    (∃ lam : Fin r → ℝ, (∀ j, P j (lam j)) ∧ intToReal p = C.apex + ∑ j, lam j • C.genReal j) ↔
      (∀ i₀ : Fin 5, (∑ j : Fin r, dot5 (L j) p * C.gens j i₀) = D * p i₀) ∧
      (∀ j : Fin r, Q j (dot5 (L j) p)) := by
  have hDne : (D : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (ne_of_gt hD)
  rw [hapex]; constructor
  · rintro ⟨lam, hlam, hp⟩
    have hcoord : ∀ j, lam j = (dot5 (L j) p : ℝ) / (D : ℝ) := fun j ↦ by
      have hc := coord_mul_eq_of_leftInv C.gens D L hL hp j
      have hcast : (∑ i, (L j i : ℝ) * intToReal p i) = (dot5 (L j) p : ℝ) := by
        simp only [intToReal_apply]; exact_mod_cast sum_mul_eq_dot5 (L j) p
      rw [hcast] at hc; exact eq_div_of_mul_eq hDne hc.symm
    refine ⟨fun i₀ ↦ ?_, fun j ↦ (hPQ j _).mp (hcoord j ▸ hlam j)⟩
    have hi := congrFun hp i₀
    simp only [intToReal_apply, zero_add, Finset.sum_apply, Pi.smul_apply, C.genReal_apply,
      smul_eq_mul, hcoord] at hi
    have hm : (∑ j, (dot5 (L j) p : ℝ) * (C.gens j i₀ : ℝ)) = (D : ℝ) * (p i₀ : ℝ) := by
      rw [hi, Finset.mul_sum]; exact (Finset.sum_congr rfl fun _ _ ↦ by field_simp [hDne]).symm
    exact_mod_cast hm
  · rintro ⟨hrec, hineq⟩
    refine ⟨fun j ↦ (dot5 (L j) p : ℝ) / (D : ℝ), fun j ↦ (hPQ j _).mpr (hineq j), ?_⟩
    ext i₀; simp only [intToReal_apply, zero_add, Finset.sum_apply, Pi.smul_apply,
      C.genReal_apply, smul_eq_mul]
    have hcast : (∑ j, (dot5 (L j) p : ℝ) * (C.gens j i₀ : ℝ)) = (D : ℝ) * (p i₀ : ℝ) := by
      exact_mod_cast hrec i₀
    calc (p i₀ : ℝ) = ((D : ℝ) * (p i₀ : ℝ)) * (D : ℝ)⁻¹ := by field_simp [hDne]
      _ = (∑ j, (dot5 (L j) p : ℝ) * (C.gens j i₀ : ℝ)) * (D : ℝ)⁻¹ := by rw [hcast]
      _ = ∑ j, ((dot5 (L j) p : ℝ) / (D : ℝ)) * (C.gens j i₀ : ℝ) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma nonneg_div_int_iff {D : ℤ} (hD : 0 < D) (u : ℤ) :
    (0 : ℝ) ≤ (u : ℝ) / (D : ℝ) ↔ 0 ≤ u := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  refine ⟨fun h ↦ ?_, fun h ↦ div_nonneg (by exact_mod_cast h) (le_of_lt hDr)⟩
  have := mul_nonneg h (le_of_lt hDr); rw [div_mul_cancel₀ _ (ne_of_gt hDr)] at this
  exact_mod_cast this

private lemma cone_ray_iff (b : Bool) (D : ℤ) (hD : 0 < D) (u : ℤ) :
    (if b then (0 : ℝ) < (u : ℝ) / (D : ℝ) else (0 : ℝ) ≤ (u : ℝ) / (D : ℝ)) ↔
      (if b then 0 < u else 0 ≤ u) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, div_pos_iff_of_pos_right hDr,
    nonneg_div_int_iff hD, Int.cast_pos]

private lemma par_ray_iff (b : Bool) (D : ℤ) (hD : 0 < D) (u : ℤ) :
    (if b then (0 : ℝ) < (u : ℝ) / (D : ℝ) ∧ (u : ℝ) / (D : ℝ) ≤ 1
      else (0 : ℝ) ≤ (u : ℝ) / (D : ℝ) ∧ (u : ℝ) / (D : ℝ) < 1) ↔
      (if b then 0 < u ∧ u ≤ D else 0 ≤ u ∧ u < D) := by
  have hDr : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  cases b <;> simp only [Bool.false_eq_true, ↓reduceIte, div_pos_iff_of_pos_right hDr,
    div_le_one hDr, div_lt_one hDr, nonneg_div_int_iff hD, Int.cast_pos, Int.cast_le, Int.cast_lt]

private lemma mem_cone_leftInv {r : ℕ} (C : HalfOpenSimplicialCone 5 r) (D : ℤ)
    (L : Fin r → Fin 5 → ℤ) {p : Fin 5 → ℤ} (hapex : C.apex = 0 := by rfl)
    (hD : 0 < D := by decide)
    (hL : ∀ j j', dot5 (L j) (C.gens j') = if j = j' then D else 0 := by decide) :
    p ∈ C.latticePoints ↔
      (∀ i₀ : Fin 5, (∑ j : Fin r, dot5 (L j) p * C.gens j i₀) = D * p i₀) ∧
      (∀ j : Fin r, if C.isOpen j then 0 < dot5 (L j) p else 0 ≤ dot5 (L j) p) := by
  rw [C.mem_latticePoints_iff, C.mem_toSet_iff]
  exact exists_lam_iff_of_leftInv C hapex D hD L hL
    (fun j x ↦ if C.isOpen j then 0 < x else 0 ≤ x)
    (fun j u ↦ if C.isOpen j then 0 < u else 0 ≤ u)
    (fun j u ↦ cone_ray_iff (C.isOpen j) D hD u) p

private lemma mem_par_leftInv {r : ℕ} (C : HalfOpenSimplicialCone 5 r) (D : ℤ)
    (L : Fin r → Fin 5 → ℤ) {p : Fin 5 → ℤ} (hapex : C.apex = 0 := by rfl)
    (hD : 0 < D := by decide)
    (hL : ∀ j j', dot5 (L j) (C.gens j') = if j = j' then D else 0 := by decide) :
    p ∈ C.parLatticePoints ↔
      (∀ i₀ : Fin 5, (∑ j : Fin r, dot5 (L j) p * C.gens j i₀) = D * p i₀) ∧
      (∀ j : Fin r, if C.isOpen j then 0 < dot5 (L j) p ∧ dot5 (L j) p ≤ D
        else 0 ≤ dot5 (L j) p ∧ dot5 (L j) p < D) := by
  rw [C.mem_parLatticePoints_iff, C.mem_fundamentalParallelepiped_iff]
  exact exists_lam_iff_of_leftInv C hapex D hD L hL
    (fun j x ↦ if C.isOpen j then 0 < x ∧ x ≤ 1 else 0 ≤ x ∧ x < 1)
    (fun j u ↦ if C.isOpen j then 0 < u ∧ u ≤ D else 0 ≤ u ∧ u < D)
    (fun j u ↦ par_ray_iff (C.isOpen j) D hD u) p

private lemma rec_of_rightInv5 (gens L : Fin 5 → Fin 5 → ℤ) (D : ℤ)
    (hR : ∀ i₀ i : Fin 5, (∑ j : Fin 5, gens j i₀ * L j i) = if i₀ = i then D else 0)
    (p : Fin 5 → ℤ) (i₀ : Fin 5) :
    (∑ j : Fin 5, dot5 (L j) p * gens j i₀) = D * p i₀ := by
  simp_rw [← sum_mul_eq_dot5]
  calc (∑ j, (∑ i, L j i * p i) * gens j i₀)
      = ∑ j, ∑ i, gens j i₀ * L j i * p i := Finset.sum_congr rfl fun _ _ ↦ by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    _ = ∑ i, (∑ j, gens j i₀ * L j i) * p i := by
          rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_mul ..).symm
    _ = ∑ i, if i = i₀ then D * p i₀ else 0 := Finset.sum_congr rfl fun i _ ↦ by
          rw [hR i₀ i]; by_cases hii : i₀ = i <;> simp [hii, eq_comm]
    _ = D * p i₀ := Fintype.sum_ite_eq' i₀ _

private lemma cone5_mem (C : HalfOpenSimplicialCone 5 5) (D : ℤ) (L : Fin 5 → Fin 5 → ℤ)
    {p : Fin 5 → ℤ} (hapex : C.apex = 0 := by rfl) (hD : 0 < D := by decide)
    (hL : ∀ j j', dot5 (L j) (C.gens j') = if j = j' then D else 0 := by decide)
    (hR : ∀ i₀ i, (∑ j, C.gens j i₀ * L j i) = if i₀ = i then D else 0 := by decide) :
    p ∈ C.latticePoints ↔
      (if C.isOpen 0 then 0 < dot5 (L 0) p else 0 ≤ dot5 (L 0) p) ∧
      (if C.isOpen 1 then 0 < dot5 (L 1) p else 0 ≤ dot5 (L 1) p) ∧
      (if C.isOpen 2 then 0 < dot5 (L 2) p else 0 ≤ dot5 (L 2) p) ∧
      (if C.isOpen 3 then 0 < dot5 (L 3) p else 0 ≤ dot5 (L 3) p) ∧
      (if C.isOpen 4 then 0 < dot5 (L 4) p else 0 ≤ dot5 (L 4) p) := by
  rw [mem_cone_leftInv C D L hapex hD hL, and_iff_right (rec_of_rightInv5 C.gens L D hR p),
    forall_fin5]

private lemma cone5_par (C : HalfOpenSimplicialCone 5 5) (D : ℤ) (L : Fin 5 → Fin 5 → ℤ)
    {p : Fin 5 → ℤ} (hapex : C.apex = 0 := by rfl) (hD : 0 < D := by decide)
    (hL : ∀ j j', dot5 (L j) (C.gens j') = if j = j' then D else 0 := by decide)
    (hR : ∀ i₀ i, (∑ j, C.gens j i₀ * L j i) = if i₀ = i then D else 0 := by decide) :
    p ∈ C.parLatticePoints ↔
      ∀ j : Fin 5, if C.isOpen j then 0 < dot5 (L j) p ∧ dot5 (L j) p ≤ D
        else 0 ≤ dot5 (L j) p ∧ dot5 (L j) p < D := by
  rw [mem_par_leftInv C D L hapex hD hL, and_iff_right (rec_of_rightInv5 C.gens L D hR p)]

private lemma isUnimodular_of_leftInv1 (C : HalfOpenSimplicialCone 5 5) (L : Fin 5 → Fin 5 → ℤ)
    (hL : ∀ j j', dot5 (L j) (C.gens j') = if j = j' then 1 else 0 := by decide) :
    C.IsUnimodular := by
  have hmul : Matrix.of L * C.genMatrix = 1 := by
    ext j j'; simp only [Matrix.mul_apply, Matrix.of_apply, C.genMatrix_apply, sum_mul_eq_dot5,
      hL j j', Matrix.one_apply]
  have hdet : (Matrix.of L).det * C.genMatrix.det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have ha : 0 < |(Matrix.of L).det| := abs_pos.mpr fun h ↦ by simp [h] at hdet
  have hb : 0 < |C.genMatrix.det| := abs_pos.mpr fun h ↦ by simp [h] at hdet
  have h1 : |(Matrix.of L).det| * |C.genMatrix.det| = 1 := by rw [← abs_mul, hdet, abs_one]
  rw [C.isUnimodular_iff]
  by_cases h2 : 2 ≤ |C.genMatrix.det|
  · exfalso; have : 2 ≤ |(Matrix.of L).det| * |C.genMatrix.det| := by nlinarith
    omega
  · omega

private lemma par_of_unimodular (C : HalfOpenSimplicialCone 5 5) (huni : C.IsUnimodular)
    (q : Fin 5 → ℤ) (hapex : C.apex = 0 := by rfl)
    (hq : (∑ j : Fin 5, if C.isOpen j then C.gens j else 0) = q := by
      ext i; fin_cases i <;> decide) :
    C.parLatticePoints = ({q} : Finset (Fin 5 → ℤ)) := by
  rw [C.parLatticePoints_eq_singleton_of_isUnimodular huni hapex, hq, Finset.coe_singleton]

private lemma filter_parity_eq {P : (Fin 5 → ℤ) → Prop} [DecidablePred P]
    {X : Set (Fin 5 → ℤ)} {S T : Finset (Fin 5 → ℤ)}
    (hX : X = (S : Set (Fin 5 → ℤ))) (hT : S.filter P = T) :
    {p ∈ X | P p} = (T : Set (Fin 5 → ℤ)) := by ext p; rw [hX, ← hT]; simp

private lemma pairwiseDisjoint_of_classifier {m : ℕ} (S : Fin m → Set (Fin 5 → ℤ))
    (cl : (Fin 5 → ℤ) → Fin m) (hcl : ∀ i p, p ∈ S i → cl p = i) :
    (Set.univ : Set (Fin m)).PairwiseDisjoint S := by
  intro i _ j _ hij; change Disjoint (S i) (S j); rw [Set.disjoint_left]
  exact fun p hi hj ↦ hij ((hcl i p hi).symm.trans (hcl j p hj))

/-! ### 3. Twelve bounce subcase domains across Parts 1–5 and partition of `hookFourValidSet` -/

/-- Part 1, Case 1 domain ($b = 0, c = 0$). -/
def hookPart11Set : Set (Fin 5 → ℤ) := {p ∈ hookFourValidSet | p 3 = 0 ∧ p 4 = 0}
/-- Part 1, Case 2 domain ($b = 0, 0 < c \le 3(k - a)$). -/
def hookPart12Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | p 3 = 0 ∧ 0 < p 4 ∧ p 4 ≤ 3 * (p 0 - p 2)}
/-- Part 1, Case 3 domain ($b = 0, 3(k - a) < c$). -/
def hookPart13Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | p 3 = 0 ∧ 3 * (p 0 - p 2) < p 4}
/-- Part 2 domain ($0 < b \le 2(k - a), c = 0$). -/
def hookPart2Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ p 4 = 0}
/-- Part 3, Case 1 domain ($0 < b \le 2(k - a)$, $b$ even,
$0 < c \le 3(k - a - \lceil b/2 \rceil)$). -/
def hookPart31Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Even (p 3) ∧
    0 < p 4 ∧ p 4 ≤ 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉)}
/-- Part 3, Case 2 domain ($0 < b \le 2(k - a)$, $b$ even,
$3(k - a - \lceil b/2 \rceil) < c \le 3(k - \lceil b/2 \rceil) - a + 2m$). -/
def hookPart32Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Even (p 3) ∧
    3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) < p 4 ∧
    p 4 ≤ 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1}
/-- Part 3, Case 3 domain ($0 < b \le 2(k - a)$, $b$ even,
$3(k - \lceil b/2 \rceil) - a + 2m < c$). -/
def hookPart33Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Even (p 3) ∧
    3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 < p 4}
/-- Part 4, Case 1 domain ($0 < b \le 2(k - a)$, $b$ odd,
$0 \le c - 1 \le 3(k - a - \lceil b/2 \rceil)$). -/
def hookPart41Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Odd (p 3) ∧
    0 ≤ p 4 - 1 ∧ p 4 - 1 ≤ 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉)}
/-- Part 4, Case 2 domain ($0 < b \le 2(k - a)$, $b$ odd,
$3(k - a - \lceil b/2 \rceil) < c - 1 \le 3(k - \lceil b/2 \rceil) - a + 2m$). -/
def hookPart42Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Odd (p 3) ∧
    3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) < p 4 - 1 ∧
    p 4 - 1 ≤ 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1}
/-- Part 4, Case 3 domain ($0 < b \le 2(k - a)$, $b$ odd,
$3(k - \lceil b/2 \rceil) - a + 2m < c - 1$). -/
def hookPart43Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Odd (p 3) ∧
    3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 < p 4 - 1}
/-- Part 5, Case 1 domain ($2(k - a) < b, c \le 2(2k - a + m - b)$). -/
def hookPart51Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | 2 * (p 0 - p 2) < p 3 ∧ p 4 ≤ 2 * (2 * p 0 - p 2 + p 1 - p 3)}
/-- Part 5, Case 2 domain ($2(k - a) < b, 2(2k - a + m - b) < c$). -/
def hookPart52Set : Set (Fin 5 → ℤ) :=
  {p ∈ hookFourValidSet | 2 * (p 0 - p 2) < p 3 ∧ 2 * (2 * p 0 - p 2 + p 1 - p 3) < p 4}

@[simp, grind =] theorem mem_hookPart11Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart11Set ↔ p ∈ hookFourValidSet ∧ p 3 = 0 ∧ p 4 = 0 := Iff.rfl
@[simp, grind =] theorem mem_hookPart12Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart12Set ↔
      p ∈ hookFourValidSet ∧ p 3 = 0 ∧ 0 < p 4 ∧ p 4 ≤ 3 * (p 0 - p 2) := Iff.rfl
@[simp, grind =] theorem mem_hookPart13Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart13Set ↔ p ∈ hookFourValidSet ∧ p 3 = 0 ∧ 3 * (p 0 - p 2) < p 4 := Iff.rfl
@[simp, grind =] theorem mem_hookPart2Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart2Set ↔ p ∈ hookFourValidSet ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ p 4 = 0 := Iff.rfl
@[simp, grind =] theorem mem_hookPart31Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart31Set ↔ p ∈ hookFourValidSet ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Even (p 3) ∧
      0 < p 4 ∧ p 4 ≤ 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) := Iff.rfl
@[simp, grind =] theorem mem_hookPart32Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart32Set ↔ p ∈ hookFourValidSet ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Even (p 3) ∧
      3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) < p 4 ∧
      p 4 ≤ 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 := Iff.rfl
@[simp, grind =] theorem mem_hookPart33Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart33Set ↔ p ∈ hookFourValidSet ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Even (p 3) ∧
      3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 < p 4 := Iff.rfl
@[simp, grind =] theorem mem_hookPart41Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart41Set ↔ p ∈ hookFourValidSet ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Odd (p 3) ∧
      0 ≤ p 4 - 1 ∧ p 4 - 1 ≤ 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) := Iff.rfl
@[simp, grind =] theorem mem_hookPart42Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart42Set ↔ p ∈ hookFourValidSet ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Odd (p 3) ∧
      3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) < p 4 - 1 ∧
      p 4 - 1 ≤ 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 := Iff.rfl
@[simp, grind =] theorem mem_hookPart43Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart43Set ↔ p ∈ hookFourValidSet ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ Odd (p 3) ∧
      3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 < p 4 - 1 := Iff.rfl
@[simp, grind =] theorem mem_hookPart51Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart51Set ↔ p ∈ hookFourValidSet ∧ 2 * (p 0 - p 2) < p 3 ∧
      p 4 ≤ 2 * (2 * p 0 - p 2 + p 1 - p 3) := Iff.rfl
@[simp, grind =] theorem mem_hookPart52Set_iff {p : Fin 5 → ℤ} :
    p ∈ hookPart52Set ↔ p ∈ hookFourValidSet ∧ 2 * (p 0 - p 2) < p 3 ∧
      2 * (2 * p 0 - p 2 + p 1 - p 3) < p 4 := Iff.rfl

/-- Indexed family of all 12 bounce subcase domains across Parts 1–5. -/
def hookSubcaseSet : Fin 12 → Set (Fin 5 → ℤ) :=
  ![hookPart11Set, hookPart12Set, hookPart13Set, hookPart2Set,
    hookPart31Set, hookPart32Set, hookPart33Set,
    hookPart41Set, hookPart42Set, hookPart43Set, hookPart51Set, hookPart52Set]

theorem hookSubcaseSet_def :
    hookSubcaseSet = ![hookPart11Set, hookPart12Set, hookPart13Set, hookPart2Set,
      hookPart31Set, hookPart32Set, hookPart33Set,
      hookPart41Set, hookPart42Set, hookPart43Set, hookPart51Set, hookPart52Set] := by rfl

private def classifySubcase (p : Fin 5 → ℤ) : Fin 12 :=
  let hb : ℤ := ⌈(p 3 : ℚ) / 2⌉
  if p 3 ≤ 0 then if p 4 ≤ 0 then 0 else if p 4 ≤ 3 * (p 0 - p 2) then 1 else 2
  else if p 3 ≤ 2 * (p 0 - p 2) then
    if p 4 ≤ 0 then 3
    else if Even (p 3) then
      if p 4 ≤ 3 * (p 0 - p 2 - hb) then 4
      else if p 4 ≤ 3 * (p 0 - hb) - p 2 + 2 * p 1 then 5 else 6
    else
      if p 4 - 1 ≤ 3 * (p 0 - p 2 - hb) then 7
      else if p 4 - 1 ≤ 3 * (p 0 - hb) - p 2 + 2 * p 1 then 8 else 9
  else if p 4 ≤ 2 * (2 * p 0 - p 2 + p 1 - p 3) then 10 else 11

private lemma classifySubcase_of_mem (i : Fin 12) (p : Fin 5 → ℤ) (hp : p ∈ hookSubcaseSet i) :
    classifySubcase p = i := by
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hookSubcaseSet, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mem_hookPart11Set_iff, mem_hookPart12Set_iff,
      mem_hookPart13Set_iff, mem_hookPart2Set_iff, mem_hookPart31Set_iff, mem_hookPart32Set_iff,
      mem_hookPart33Set_iff, mem_hookPart41Set_iff, mem_hookPart42Set_iff, mem_hookPart43Set_iff,
      mem_hookPart51Set_iff, mem_hookPart52Set_iff, mem_hookFourValidSet_iff,
      ceil_div_two_int] at hp ⊢ <;>
    dsimp only [classifySubcase] <;> simp only [ceil_div_two_int]
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · have hev := hp.2.2.2.1; obtain ⟨r, hr⟩ := hp.2.2.2.1; split_ifs <;> first | rfl | omega
  · have hev := hp.2.2.2.1; obtain ⟨r, hr⟩ := hp.2.2.2.1; split_ifs <;> first | rfl | omega
  · have hev := hp.2.2.2.1; obtain ⟨r, hr⟩ := hp.2.2.2.1; split_ifs <;> first | rfl | omega
  · have hne := Int.not_even_iff_odd.mpr hp.2.2.2.1; obtain ⟨r, hr⟩ := hp.2.2.2.1
    split_ifs <;> first | rfl | omega
  · have hne := Int.not_even_iff_odd.mpr hp.2.2.2.1; obtain ⟨r, hr⟩ := hp.2.2.2.1
    split_ifs <;> first | rfl | omega
  · have hne := Int.not_even_iff_odd.mpr hp.2.2.2.1; obtain ⟨r, hr⟩ := hp.2.2.2.1
    split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega
  · split_ifs <;> first | rfl | omega

/-- The 12 bounce subcase domains are pairwise disjoint. -/
theorem pairwiseDisjoint_hookSubcaseSet :
    (Set.univ : Set (Fin 12)).PairwiseDisjoint hookSubcaseSet :=
  pairwiseDisjoint_of_classifier hookSubcaseSet classifySubcase classifySubcase_of_mem

/-- The 12 bounce subcase domains partition `hookFourValidSet`. -/
theorem iUnion_hookSubcaseSet : (⋃ i : Fin 12, hookSubcaseSet i) = hookFourValidSet := by
  ext p; simp only [Set.mem_iUnion]
  refine ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> exact hi.1, fun hp ↦ ?_⟩
  have hvp := hp; rw [mem_hookFourValidSet_iff] at hvp; have := ceil_div_two_int (p 3)
  by_cases hb0 : p 3 = 0
  · exact if hc0 : p 4 = 0 then ⟨0, hp, hb0, hc0⟩
      else if hc1 : p 4 ≤ 3 * (p 0 - p 2) then ⟨1, hp, hb0, by omega, hc1⟩
      else ⟨2, hp, hb0, by omega⟩
  · by_cases hble : p 3 ≤ 2 * (p 0 - p 2)
    · by_cases hc0 : p 4 = 0
      · exact ⟨3, hp, by omega, hble, hc0⟩
      · rcases Int.even_or_odd (p 3) with hbeven | hbodd
        · exact if hc1 : p 4 ≤ 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) then
            ⟨4, hp, by omega, hble, hbeven, by omega, hc1⟩
          else if hc2 : p 4 ≤ 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 then
            ⟨5, hp, by omega, hble, hbeven, by omega, hc2⟩
          else ⟨6, hp, by omega, hble, hbeven, by omega⟩
        · exact if hc1 : p 4 - 1 ≤ 3 * (p 0 - p 2 - ⌈(p 3 : ℚ) / 2⌉) then
            ⟨7, hp, by omega, hble, hbodd, by omega, hc1⟩
          else if hc2 : p 4 - 1 ≤ 3 * (p 0 - ⌈(p 3 : ℚ) / 2⌉) - p 2 + 2 * p 1 then
            ⟨8, hp, by omega, hble, hbodd, by omega, hc2⟩
          else ⟨9, hp, by omega, hble, hbodd, by omega⟩
    · exact if hc1 : p 4 ≤ 2 * (2 * p 0 - p 2 + p 1 - p 3) then ⟨10, hp, by omega, hc1⟩
        else ⟨11, hp, by omega, by omega⟩

/-! ### 4. Part 1 and Part 2 cones (`hookCone11`–`hookCone2`) -/

private def inv11 : Fin 3 → Fin 5 → ℤ := ![![0, 0, 1, 0, 0], ![0, 1, 0, 0, 0], ![1, 0, -1, 0, 0]]
/-- Closed 3-ray simplicial cone $C_{1.1}$ generated by $v_2, v_4, v_3$. -/
def hookCone11 : HalfOpenSimplicialCone 5 3 :=
  mkCone ![hookV2, hookV4, hookV3] ![false, false, false] 1 inv11
theorem hookCone11_gens : hookCone11.gens = ![hookV2, hookV4, hookV3] := by rfl
theorem mem_latticePoints_hookCone11 {p : Fin 5 → ℤ} :
    p ∈ hookCone11.latticePoints ↔ 0 ≤ p 2 ∧ 0 ≤ p 1 ∧ p 2 ≤ p 0 ∧ p 3 = 0 ∧ p 4 = 0 := by
  rw [mem_cone_leftInv hookCone11 1 inv11, forall_fin5, forall_fin3]
  simp [Fin.sum_univ_three, hookCone11, mkCone, inv11, dot5, hookV2, hookV4, hookV3]; omega
theorem parLatticePoints_hookCone11 :
    hookCone11.parLatticePoints = ({![0, 0, 0, 0, 0]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [mem_par_leftInv hookCone11 1 inv11, forall_fin5, forall_fin3, Finset.mem_coe,
    Finset.mem_singleton, vec5_eq_iff]
  simp [Fin.sum_univ_three, hookCone11, mkCone, inv11, dot5, hookV2, hookV4, hookV3]; omega
theorem latticePoints_hookCone11 : hookCone11.latticePoints = hookPart11Set := by
  ext p; simp only [mem_latticePoints_hookCone11, mem_hookPart11Set_iff, mem_hookFourValidSet_iff]
  omega

private def inv12 : Fin 4 → Fin 5 → ℤ :=
  ![![0, 0, 0, 0, 1], ![3, 0, -3, 0, -1], ![0, 0, 3, 0, 0], ![0, 3, 0, 0, 0]]
/-- Half-open 4-ray simplicial cone $C_{1.2}$ generated by $v_{10}$ (open) and $v_3, v_2, v_4$. -/
def hookCone12 : HalfOpenSimplicialCone 5 4 :=
  mkCone ![hookV10, hookV3, hookV2, hookV4] ![true, false, false, false] 3 inv12
theorem hookCone12_gens : hookCone12.gens = ![hookV10, hookV3, hookV2, hookV4] := by rfl
theorem mem_latticePoints_hookCone12 {p : Fin 5 → ℤ} :
    p ∈ hookCone12.latticePoints ↔
      0 ≤ p 2 ∧ p 2 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 3 = 0 ∧ 0 < p 4 ∧ p 4 ≤ 3 * (p 0 - p 2) := by
  rw [mem_cone_leftInv hookCone12 3 inv12, forall_fin5, forall_fin4]
  simp [Fin.sum_univ_four, hookCone12, mkCone, inv12, dot5, hookV10, hookV3, hookV2, hookV4]
  omega
theorem parLatticePoints_hookCone12 : hookCone12.parLatticePoints =
    ({![1, 0, 0, 0, 1], ![1, 0, 0, 0, 2], ![1, 0, 0, 0, 3]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [mem_par_leftInv hookCone12 3 inv12, forall_fin5, forall_fin4, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton, vec5_eq_iff, vec5_eq_iff,
    vec5_eq_iff]
  simp [Fin.sum_univ_four, hookCone12, mkCone, inv12, dot5, hookV10, hookV3, hookV2, hookV4]
  omega
theorem latticePoints_hookCone12 : hookCone12.latticePoints = hookPart12Set := by
  ext p; simp only [mem_latticePoints_hookCone12, mem_hookPart12Set_iff, mem_hookFourValidSet_iff]
  omega

private def inv13A : Fin 4 → Fin 5 → ℤ :=
  ![![2, 0, -2, 0, 0], ![3, 2, -3, 0, -1], ![0, 0, 2, 0, 0], ![-3, 0, 3, 0, 1]]
/-- First triangulating cone $C_{1.3A}$ of Part 1, Case 3. -/
def hookCone13A : HalfOpenSimplicialCone 5 4 :=
  mkCone ![hookV10, hookV4, hookV2, hookV11] ![false, false, false, true] 2 inv13A
theorem hookCone13A_gens : hookCone13A.gens = ![hookV10, hookV4, hookV2, hookV11] := by rfl
theorem mem_latticePoints_hookCone13A {p : Fin 5 → ℤ} :
    p ∈ hookCone13A.latticePoints ↔ 0 ≤ p 2 ∧ p 2 ≤ p 0 ∧ p 3 = 0 ∧
      3 * (p 0 - p 2) < p 4 ∧ p 4 ≤ 3 * p 0 + 2 * p 1 - 3 * p 2 := by
  rw [mem_cone_leftInv hookCone13A 2 inv13A, forall_fin5, forall_fin4]
  simp [Fin.sum_univ_four, hookCone13A, mkCone, inv13A, dot5, hookV10, hookV4, hookV2, hookV11]
  omega
theorem parLatticePoints_hookCone13A : hookCone13A.parLatticePoints =
    ({![0, 1, 0, 0, 1], ![0, 1, 0, 0, 2]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [mem_par_leftInv hookCone13A 2 inv13A, forall_fin5, forall_fin4, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton, vec5_eq_iff, vec5_eq_iff]
  simp [Fin.sum_univ_four, hookCone13A, mkCone, inv13A, dot5, hookV10, hookV4, hookV2, hookV11]
  omega

private def inv13B : Fin 4 → Fin 5 → ℤ :=
  ![![2, 0, -2, 0, 0], ![3, 2, -1, 0, -1], ![-3, -2, 3, 0, 1], ![0, 2, 0, 0, 0]]
/-- Second triangulating cone $C_{1.3B}$ of Part 1, Case 3. -/
def hookCone13B : HalfOpenSimplicialCone 5 4 :=
  mkCone ![hookV10, hookV2, hookV9, hookV11] ![false, false, true, false] 2 inv13B
theorem hookCone13B_gens : hookCone13B.gens = ![hookV10, hookV2, hookV9, hookV11] := by rfl
theorem mem_latticePoints_hookCone13B {p : Fin 5 → ℤ} :
    p ∈ hookCone13B.latticePoints ↔ 0 ≤ p 1 ∧ p 2 ≤ p 0 ∧ p 3 = 0 ∧
      3 * p 0 + 2 * p 1 - 3 * p 2 < p 4 ∧ p 4 ≤ 3 * p 0 + 2 * p 1 - p 2 := by
  rw [mem_cone_leftInv hookCone13B 2 inv13B, forall_fin5, forall_fin4]
  simp [Fin.sum_univ_four, hookCone13B, mkCone, inv13B, dot5, hookV10, hookV2, hookV9, hookV11]
  omega
theorem parLatticePoints_hookCone13B : hookCone13B.parLatticePoints =
    ({![1, 0, 1, 0, 1], ![1, 0, 1, 0, 2]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [mem_par_leftInv hookCone13B 2 inv13B, forall_fin5, forall_fin4, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton, vec5_eq_iff, vec5_eq_iff]
  simp [Fin.sum_univ_four, hookCone13B, mkCone, inv13B, dot5, hookV10, hookV2, hookV9, hookV11]
  omega
theorem disjoint_hookCone13A_13B :
    Disjoint hookCone13A.latticePoints hookCone13B.latticePoints := by
  rw [Set.disjoint_left]; intro p hA hB
  rw [mem_latticePoints_hookCone13A] at hA; rw [mem_latticePoints_hookCone13B] at hB; omega
theorem union_hookCone13 :
    hookCone13A.latticePoints ∪ hookCone13B.latticePoints = hookPart13Set := by
  ext p; simp only [Set.mem_union, mem_latticePoints_hookCone13A, mem_latticePoints_hookCone13B,
    mem_hookPart13Set_iff, mem_hookFourValidSet_iff]; omega

private def inv2 : Fin 4 → Fin 5 → ℤ :=
  ![![0, 0, 2, 0, 0], ![0, 2, 0, 0, 0], ![0, 0, 0, 1, 0], ![2, 0, -2, -1, 0]]
/-- Half-open 4-ray simplicial cone $C_2$ for Part 2. -/
def hookCone2 : HalfOpenSimplicialCone 5 4 :=
  mkCone ![hookV2, hookV4, hookV1, hookV3] ![false, false, true, false] 2 inv2
theorem hookCone2_gens : hookCone2.gens = ![hookV2, hookV4, hookV1, hookV3] := by rfl
theorem mem_latticePoints_hookCone2 {p : Fin 5 → ℤ} :
    p ∈ hookCone2.latticePoints ↔
      0 ≤ p 2 ∧ 0 ≤ p 1 ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧ p 4 = 0 := by
  rw [mem_cone_leftInv hookCone2 2 inv2, forall_fin5, forall_fin4]
  simp [Fin.sum_univ_four, hookCone2, mkCone, inv2, dot5, hookV2, hookV4, hookV1, hookV3]; omega
theorem parLatticePoints_hookCone2 :
    hookCone2.parLatticePoints = ({![1, 0, 0, 1, 0], ![1, 0, 0, 2, 0]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [mem_par_leftInv hookCone2 2 inv2, forall_fin5, forall_fin4, Finset.mem_coe,
    Finset.mem_insert, Finset.mem_singleton, vec5_eq_iff, vec5_eq_iff]
  simp [Fin.sum_univ_four, hookCone2, mkCone, inv2, dot5, hookV2, hookV4, hookV1, hookV3]; omega
theorem latticePoints_hookCone2 : hookCone2.latticePoints = hookPart2Set := by
  ext p; simp only [mem_latticePoints_hookCone2, mem_hookPart2Set_iff, mem_hookFourValidSet_iff]
  omega

/-! ### 5. Shared Parts 3 & 4 cones (`hookCone34_1`–`hookCone34_3`) -/

private def inv34_1 : Fin 5 → Fin 5 → ℤ :=
  ![![0, 6, 0, 0, 0], ![0, 0, 0, 3, 0], ![0, 0, 6, 0, 0], ![0, 0, 0, 0, 2], ![6, 0, -6, -3, -2]]
/-- Shared 5-ray cone for Part 3, Case 1 (`Even b`) and Part 4, Case 1 (`Odd b`). -/
def hookCone34_1 : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV4, hookV1, hookV2, hookV10, hookV3] ![false, true, false, true, false] 6 inv34_1
theorem hookCone34_1_gens :
    hookCone34_1.gens = ![hookV4, hookV1, hookV2, hookV10, hookV3] := by rfl
theorem even_gens_hookCone34_1 (j : Fin 5) : Even (hookCone34_1.gens j 3) := by
  fin_cases j <;> decide
theorem mem_latticePoints_hookCone34_1 {p : Fin 5 → ℤ} :
    p ∈ hookCone34_1.latticePoints ↔
      0 ≤ p 1 ∧ 0 ≤ p 2 ∧ 0 < p 3 ∧ 0 < p 4 ∧ 3 * p 3 + 2 * p 4 ≤ 6 * (p 0 - p 2) := by
  rw [cone5_mem hookCone34_1 6 inv34_1]; dsimp only [hookCone34_1, mkCone, inv34_1, dot5]
  simp; omega
theorem parLatticePoints_hookCone34_1 : hookCone34_1.parLatticePoints =
    ({![2, 0, 0, 2, 1], ![2, 0, 0, 2, 2], ![2, 0, 0, 2, 3],
      ![1, 0, 0, 1, 1], ![2, 0, 0, 1, 2], ![2, 0, 0, 1, 3]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [cone5_par hookCone34_1 6 inv34_1, forall_fin5]
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, vec5_eq_iff]
  dsimp only [hookCone34_1, mkCone, inv34_1, dot5]; simp; omega
theorem even_parLatticePoints_hookCone34_1 :
    {p ∈ hookCone34_1.parLatticePoints | Even (p 3)} =
      ({![2, 0, 0, 2, 1], ![2, 0, 0, 2, 2], ![2, 0, 0, 2, 3]} : Finset (Fin 5 → ℤ)) :=
  filter_parity_eq parLatticePoints_hookCone34_1 (by decide)
theorem odd_parLatticePoints_hookCone34_1 :
    {p ∈ hookCone34_1.parLatticePoints | Odd (p 3)} =
      ({![1, 0, 0, 1, 1], ![2, 0, 0, 1, 2], ![2, 0, 0, 1, 3]} : Finset (Fin 5 → ℤ)) :=
  filter_parity_eq parLatticePoints_hookCone34_1 (by decide)
theorem even_latticePoints_hookCone34_1 :
    {p ∈ hookCone34_1.latticePoints | Even (p 3)} = hookPart31Set := by
  ext p; have := ceil_div_two_int (p 3)
  simp only [Set.mem_ofPred, mem_latticePoints_hookCone34_1, mem_hookPart31Set_iff,
    mem_hookFourValidSet_iff]
  exact ⟨fun ⟨_, ⟨r, hr⟩⟩ ↦ ⟨by omega, by omega, by omega, ⟨r, hr⟩, by omega, by omega⟩,
    fun ⟨_, _, _, ⟨r, hr⟩, _, _⟩ ↦ ⟨by omega, ⟨r, hr⟩⟩⟩
theorem odd_latticePoints_hookCone34_1 :
    {p ∈ hookCone34_1.latticePoints | Odd (p 3)} = hookPart41Set := by
  ext p; have := ceil_div_two_int (p 3)
  simp only [Set.mem_ofPred, mem_latticePoints_hookCone34_1, mem_hookPart41Set_iff,
    mem_hookFourValidSet_iff]
  exact ⟨fun ⟨_, ⟨r, hr⟩⟩ ↦ ⟨by omega, by omega, by omega, ⟨r, hr⟩, by omega, by omega⟩,
    fun ⟨_, _, _, ⟨r, hr⟩, _, _⟩ ↦ ⟨by omega, ⟨r, hr⟩⟩⟩

private def inv34_2A : Fin 5 → Fin 5 → ℤ :=
  ![![6, 4, -6, -3, -2], ![-6, 0, 6, 3, 2], ![4, 0, -4, -2, 0],
    ![0, 0, 0, 2, 0], ![0, 0, 4, 0, 0]]
/-- First triangulating cone for Part 3, Case 2 (`Even b`) and Part 4, Case 2 (`Odd b`). -/
def hookCone34_2A : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV4, hookV11, hookV10, hookV1, hookV2] ![false, true, false, true, false] 4 inv34_2A
theorem hookCone34_2A_gens :
    hookCone34_2A.gens = ![hookV4, hookV11, hookV10, hookV1, hookV2] := by rfl
theorem even_gens_hookCone34_2A (j : Fin 5) : Even (hookCone34_2A.gens j 3) := by
  fin_cases j <;> decide
theorem mem_latticePoints_hookCone34_2A {p : Fin 5 → ℤ} :
    p ∈ hookCone34_2A.latticePoints ↔ 0 ≤ p 2 ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧
      6 * (p 0 - p 2) < 3 * p 3 + 2 * p 4 ∧ 3 * p 3 + 2 * p 4 ≤ 6 * p 0 + 4 * p 1 - 6 * p 2 := by
  rw [cone5_mem hookCone34_2A 4 inv34_2A]; dsimp only [hookCone34_2A, mkCone, inv34_2A, dot5]
  simp; omega
theorem parLatticePoints_hookCone34_2A : hookCone34_2A.parLatticePoints =
    ({![1, 1, 0, 2, 1], ![1, 1, 0, 2, 2], ![1, 1, 0, 1, 2], ![1, 1, 0, 1, 3]} :
      Finset (Fin 5 → ℤ)) := by
  ext p; rw [cone5_par hookCone34_2A 4 inv34_2A, forall_fin5]
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, vec5_eq_iff]
  dsimp only [hookCone34_2A, mkCone, inv34_2A, dot5]; simp; omega
theorem even_parLatticePoints_hookCone34_2A :
    {p ∈ hookCone34_2A.parLatticePoints | Even (p 3)} =
      ({![1, 1, 0, 2, 1], ![1, 1, 0, 2, 2]} : Finset (Fin 5 → ℤ)) :=
  filter_parity_eq parLatticePoints_hookCone34_2A (by decide)
theorem odd_parLatticePoints_hookCone34_2A :
    {p ∈ hookCone34_2A.parLatticePoints | Odd (p 3)} =
      ({![1, 1, 0, 1, 2], ![1, 1, 0, 1, 3]} : Finset (Fin 5 → ℤ)) :=
  filter_parity_eq parLatticePoints_hookCone34_2A (by decide)

private def inv34_2B : Fin 5 → Fin 5 → ℤ :=
  ![![0, 4, 0, 0, 0], ![4, 0, -4, -2, 0], ![0, 0, 0, 2, 0],
    ![6, 4, -2, -3, -2], ![-6, -4, 6, 3, 2]]
/-- Second triangulating cone for Part 3, Case 2 (`Even b`) and Part 4, Case 2 (`Odd b`). -/
def hookCone34_2B : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV11, hookV10, hookV1, hookV2, hookV9] ![false, false, true, false, true] 4 inv34_2B
theorem hookCone34_2B_gens :
    hookCone34_2B.gens = ![hookV11, hookV10, hookV1, hookV2, hookV9] := by rfl
theorem even_gens_hookCone34_2B (j : Fin 5) : Even (hookCone34_2B.gens j 3) := by
  fin_cases j <;> decide
theorem mem_latticePoints_hookCone34_2B {p : Fin 5 → ℤ} :
    p ∈ hookCone34_2B.latticePoints ↔ 0 ≤ p 1 ∧ 0 < p 3 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧
      6 * p 0 + 4 * p 1 - 6 * p 2 < 3 * p 3 + 2 * p 4 ∧
      3 * p 3 + 2 * p 4 ≤ 6 * p 0 + 4 * p 1 - 2 * p 2 := by
  rw [cone5_mem hookCone34_2B 4 inv34_2B]; dsimp only [hookCone34_2B, mkCone, inv34_2B, dot5]
  simp; omega
theorem parLatticePoints_hookCone34_2B : hookCone34_2B.parLatticePoints =
    ({![2, 0, 1, 2, 1], ![2, 0, 1, 2, 2], ![2, 0, 1, 1, 2], ![2, 0, 1, 1, 3]} :
      Finset (Fin 5 → ℤ)) := by
  ext p; rw [cone5_par hookCone34_2B 4 inv34_2B, forall_fin5]
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, vec5_eq_iff]
  dsimp only [hookCone34_2B, mkCone, inv34_2B, dot5]; simp; omega
theorem even_parLatticePoints_hookCone34_2B :
    {p ∈ hookCone34_2B.parLatticePoints | Even (p 3)} =
      ({![2, 0, 1, 2, 1], ![2, 0, 1, 2, 2]} : Finset (Fin 5 → ℤ)) :=
  filter_parity_eq parLatticePoints_hookCone34_2B (by decide)
theorem odd_parLatticePoints_hookCone34_2B :
    {p ∈ hookCone34_2B.parLatticePoints | Odd (p 3)} =
      ({![2, 0, 1, 1, 2], ![2, 0, 1, 1, 3]} : Finset (Fin 5 → ℤ)) :=
  filter_parity_eq parLatticePoints_hookCone34_2B (by decide)
theorem disjoint_hookCone34_2A_2B :
    Disjoint hookCone34_2A.latticePoints hookCone34_2B.latticePoints := by
  rw [Set.disjoint_left]; intro p hA hB
  rw [mem_latticePoints_hookCone34_2A] at hA; rw [mem_latticePoints_hookCone34_2B] at hB; omega
theorem even_union_hookCone34_2 :
    {p ∈ hookCone34_2A.latticePoints | Even (p 3)} ∪
        {p ∈ hookCone34_2B.latticePoints | Even (p 3)} = hookPart32Set := by
  ext p; have := ceil_div_two_int (p 3)
  simp only [Set.mem_union, Set.mem_ofPred, mem_latticePoints_hookCone34_2A,
    mem_latticePoints_hookCone34_2B, mem_hookPart32Set_iff, mem_hookFourValidSet_iff]
  refine ⟨fun h ↦ by rcases h with (⟨_, r, hr⟩ | ⟨_, r, hr⟩) <;>
    exact ⟨by omega, by omega, by omega, ⟨r, hr⟩, by omega, by omega⟩,
    fun ⟨_, _, _, ⟨r, hr⟩, _, _⟩ ↦
      if hcut : 3 * p 3 + 2 * p 4 ≤ 6 * p 0 + 4 * p 1 - 6 * p 2 then
        Or.inl ⟨by omega, ⟨r, hr⟩⟩ else Or.inr ⟨by omega, ⟨r, hr⟩⟩⟩
theorem odd_union_hookCone34_2 :
    {p ∈ hookCone34_2A.latticePoints | Odd (p 3)} ∪
        {p ∈ hookCone34_2B.latticePoints | Odd (p 3)} = hookPart42Set := by
  ext p; have := ceil_div_two_int (p 3)
  simp only [Set.mem_union, Set.mem_ofPred, mem_latticePoints_hookCone34_2A,
    mem_latticePoints_hookCone34_2B, mem_hookPart42Set_iff, mem_hookFourValidSet_iff]
  refine ⟨fun h ↦ by rcases h with (⟨_, r, hr⟩ | ⟨_, r, hr⟩) <;>
    exact ⟨by omega, by omega, by omega, ⟨r, hr⟩, by omega, by omega⟩,
    fun ⟨_, _, _, ⟨r, hr⟩, _, _⟩ ↦
      if hcut : 3 * p 3 + 2 * p 4 ≤ 6 * p 0 + 4 * p 1 - 6 * p 2 then
        Or.inl ⟨by omega, ⟨r, hr⟩⟩ else Or.inr ⟨by omega, ⟨r, hr⟩⟩⟩

private def inv34_3 : Fin 5 → Fin 5 → ℤ :=
  ![![2, 0, -2, -1, 0], ![0, 2, 0, 0, 0], ![0, 0, 2, 0, 0],
    ![6, 4, -2, -2, -2], ![-6, -4, 2, 3, 2]]
/-- Shared 5-ray cone for Part 3, Case 3 (`Even b`) and Part 4, Case 3 (`Odd b`). -/
def hookCone34_3 : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV10, hookV11, hookV9, hookV1, hookV8] ![false, false, false, false, true] 2 inv34_3
theorem hookCone34_3_gens :
    hookCone34_3.gens = ![hookV10, hookV11, hookV9, hookV1, hookV8] := by rfl
theorem even_gens_hookCone34_3 (j : Fin 5) : Even (hookCone34_3.gens j 3) := by
  fin_cases j <;> decide
theorem mem_latticePoints_hookCone34_3 {p : Fin 5 → ℤ} :
    p ∈ hookCone34_3.latticePoints ↔ 0 ≤ p 1 ∧ 0 ≤ p 2 ∧ p 3 ≤ 2 * (p 0 - p 2) ∧
      6 * p 0 + 4 * p 1 - 2 * p 2 < 3 * p 3 + 2 * p 4 ∧ p 4 ≤ 3 * p 0 + 2 * p 1 - p 2 - p 3 := by
  rw [cone5_mem hookCone34_3 2 inv34_3]; dsimp only [hookCone34_3, mkCone, inv34_3, dot5]
  simp; omega
theorem parLatticePoints_hookCone34_3 : hookCone34_3.parLatticePoints =
    ({![1, 0, 0, 2, 1], ![1, 0, 0, 1, 2]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [cone5_par hookCone34_3 2 inv34_3, forall_fin5]
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, vec5_eq_iff]
  dsimp only [hookCone34_3, mkCone, inv34_3, dot5]; simp; omega
theorem even_parLatticePoints_hookCone34_3 :
    {p ∈ hookCone34_3.parLatticePoints | Even (p 3)} =
      ({![1, 0, 0, 2, 1]} : Finset (Fin 5 → ℤ)) :=
  filter_parity_eq parLatticePoints_hookCone34_3 (by decide)
theorem odd_parLatticePoints_hookCone34_3 :
    {p ∈ hookCone34_3.parLatticePoints | Odd (p 3)} =
      ({![1, 0, 0, 1, 2]} : Finset (Fin 5 → ℤ)) :=
  filter_parity_eq parLatticePoints_hookCone34_3 (by decide)
theorem even_latticePoints_hookCone34_3 :
    {p ∈ hookCone34_3.latticePoints | Even (p 3)} = hookPart33Set := by
  ext p; have := ceil_div_two_int (p 3)
  simp only [Set.mem_ofPred, mem_latticePoints_hookCone34_3, mem_hookPart33Set_iff,
    mem_hookFourValidSet_iff]
  exact ⟨fun ⟨_, ⟨r, hr⟩⟩ ↦ ⟨by omega, by omega, by omega, ⟨r, hr⟩, by omega⟩,
    fun ⟨_, _, _, ⟨r, hr⟩, _⟩ ↦ ⟨by omega, ⟨r, hr⟩⟩⟩
theorem odd_latticePoints_hookCone34_3 :
    {p ∈ hookCone34_3.latticePoints | Odd (p 3)} = hookPart43Set := by
  ext p; have := ceil_div_two_int (p 3)
  simp only [Set.mem_ofPred, mem_latticePoints_hookCone34_3, mem_hookPart43Set_iff,
    mem_hookFourValidSet_iff]
  exact ⟨fun ⟨_, ⟨r, hr⟩⟩ ↦ ⟨by omega, by omega, by omega, ⟨r, hr⟩, by omega⟩,
    fun ⟨_, _, _, ⟨r, hr⟩, _⟩ ↦ ⟨by omega, ⟨r, hr⟩⟩⟩

/-! ### 6. Part 5, Case 1 cones (`hookCone51A`–`hookCone51C`) -/

private def inv51A : Fin 5 → Fin 5 → ℤ :=
  ![![4, 2, -4, -2, -1], ![0, 0, 0, 0, 1], ![-4, 0, 4, 2, 0],
    ![2, 0, -2, 0, 0], ![0, 0, 2, 0, 0]]
/-- First triangulating cone $C_{5.1A}$ of Part 5, Case 1. -/
def hookCone51A : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV4, hookV11, hookV5, hookV1, hookV2] ![false, false, true, false, false] 2 inv51A
theorem hookCone51A_gens :
    hookCone51A.gens = ![hookV4, hookV11, hookV5, hookV1, hookV2] := by rfl
theorem mem_latticePoints_hookCone51A {p : Fin 5 → ℤ} :
    p ∈ hookCone51A.latticePoints ↔ 0 ≤ p 2 ∧ p 2 ≤ p 0 ∧ 2 * (p 0 - p 2) < p 3 ∧ 0 ≤ p 4 ∧
      p 4 ≤ 4 * p 0 + 2 * p 1 - 4 * p 2 - 2 * p 3 := by
  rw [cone5_mem hookCone51A 2 inv51A]; dsimp only [hookCone51A, mkCone, inv51A, dot5]; simp; omega
theorem parLatticePoints_hookCone51A : hookCone51A.parLatticePoints =
    ({![0, 1, 0, 1, 0], ![0, 2, 0, 1, 1]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [cone5_par hookCone51A 2 inv51A, forall_fin5, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, vec5_eq_iff, vec5_eq_iff]
  dsimp only [hookCone51A, mkCone, inv51A, dot5]; simp; omega

private def inv51B : Fin 5 → Fin 5 → ℤ :=
  ![![4, 2, -4, -2, 0], ![-4, 0, 4, 2, 0], ![2, 0, -2, 0, 0],
    ![4, 2, -2, -2, -1], ![-4, -2, 4, 2, 1]]
/-- Second triangulating cone $C_{5.1B}$ of Part 5, Case 1. -/
def hookCone51B : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV11, hookV5, hookV1, hookV2, hookV9] ![false, true, false, false, true] 2 inv51B
theorem hookCone51B_gens :
    hookCone51B.gens = ![hookV11, hookV5, hookV1, hookV2, hookV9] := by rfl
theorem mem_latticePoints_hookCone51B {p : Fin 5 → ℤ} :
    p ∈ hookCone51B.latticePoints ↔ p 2 ≤ p 0 ∧ 2 * (p 0 - p 2) < p 3 ∧
      p 3 ≤ 2 * p 0 + p 1 - 2 * p 2 ∧ 4 * p 0 + 2 * p 1 - 4 * p 2 - 2 * p 3 < p 4 ∧
      p 4 ≤ 4 * p 0 + 2 * p 1 - 2 * p 2 - 2 * p 3 := by
  rw [cone5_mem hookCone51B 2 inv51B]; dsimp only [hookCone51B, mkCone, inv51B, dot5]; simp; omega
theorem parLatticePoints_hookCone51B : hookCone51B.parLatticePoints =
    ({![1, 1, 1, 1, 1], ![1, 1, 1, 1, 2]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [cone5_par hookCone51B 2 inv51B, forall_fin5, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, vec5_eq_iff, vec5_eq_iff]
  dsimp only [hookCone51B, mkCone, inv51B, dot5]; simp; omega

private def inv51C : Fin 5 → Fin 5 → ℤ :=
  ![![0, 2, 0, 0, 0], ![2, 0, -2, 0, 0], ![4, 2, -2, -2, -1],
    ![0, 0, 0, 0, 1], ![-4, -2, 4, 2, 0]]
/-- Third triangulating cone $C_{5.1C}$ of Part 5, Case 1. -/
def hookCone51C : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV5, hookV1, hookV2, hookV9, hookV6] ![false, false, false, false, true] 2 inv51C
theorem hookCone51C_gens :
    hookCone51C.gens = ![hookV5, hookV1, hookV2, hookV9, hookV6] := by rfl
theorem mem_latticePoints_hookCone51C {p : Fin 5 → ℤ} :
    p ∈ hookCone51C.latticePoints ↔ 0 ≤ p 1 ∧ p 2 ≤ p 0 ∧ 2 * p 0 + p 1 - 2 * p 2 < p 3 ∧
      0 ≤ p 4 ∧ p 4 ≤ 4 * p 0 + 2 * p 1 - 2 * p 2 - 2 * p 3 := by
  rw [cone5_mem hookCone51C 2 inv51C]; dsimp only [hookCone51C, mkCone, inv51C, dot5]; simp; omega
theorem parLatticePoints_hookCone51C : hookCone51C.parLatticePoints =
    ({![1, 0, 1, 1, 0], ![2, 0, 2, 1, 1]} : Finset (Fin 5 → ℤ)) := by
  ext p; rw [cone5_par hookCone51C 2 inv51C, forall_fin5, Finset.mem_coe, Finset.mem_insert,
    Finset.mem_singleton, vec5_eq_iff, vec5_eq_iff]
  dsimp only [hookCone51C, mkCone, inv51C, dot5]; simp; omega

/-- Pairwise disjointness of `hookCone51A`, `hookCone51B`, and `hookCone51C`. -/
theorem pairwiseDisjoint_hookCone51 :
    (Set.univ : Set (Fin 3)).PairwiseDisjoint
      ![hookCone51A.latticePoints, hookCone51B.latticePoints, hookCone51C.latticePoints] := by
  refine pairwiseDisjoint_of_classifier _ (fun p ↦
    if p 3 > 2 * p 0 + p 1 - 2 * p 2 then 2
    else if p 4 ≤ 4 * p 0 + 2 * p 1 - 4 * p 2 - 2 * p 3 then 0 else 1) fun i p hp ↦ ?_
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mem_latticePoints_hookCone51A,
      mem_latticePoints_hookCone51B, mem_latticePoints_hookCone51C] at hp ⊢ <;>
    split_ifs <;> omega

/-- `hookCone51A`, `hookCone51B`, and `hookCone51C` partition `hookPart51Set`. -/
theorem union_hookCone51 :
    hookCone51A.latticePoints ∪ hookCone51B.latticePoints ∪ hookCone51C.latticePoints =
      hookPart51Set := by
  ext p; simp only [Set.mem_union, mem_latticePoints_hookCone51A, mem_latticePoints_hookCone51B,
    mem_latticePoints_hookCone51C, mem_hookPart51Set_iff, mem_hookFourValidSet_iff]; omega

/-! ### 7. Part 5, Case 2 unimodular cones (`hookCone52A`–`hookCone52E`) -/

private def inv52A : Fin 5 → Fin 5 → ℤ :=
  ![![2, 1, -2, -1, 0], ![2, 2, 0, -1, -1], ![-4, -2, 2, 2, 1],
    ![1, 0, -1, 0, 0], ![0, 0, 1, 0, 0]]
/-- First unimodular triangulating cone $C_{5.2A}$ of Part 5, Case 2. -/
def hookCone52A : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV11, hookV5, hookV12, hookV1, hookV9] ![false, false, true, false, false] 1 inv52A
theorem hookCone52A_gens :
    hookCone52A.gens = ![hookV11, hookV5, hookV12, hookV1, hookV9] := by rfl
theorem isUnimodular_hookCone52A : hookCone52A.IsUnimodular :=
  isUnimodular_of_leftInv1 hookCone52A inv52A
theorem mem_latticePoints_hookCone52A {p : Fin 5 → ℤ} :
    p ∈ hookCone52A.latticePoints ↔ 0 ≤ p 2 ∧ p 2 ≤ p 0 ∧ p 3 ≤ 2 * p 0 + p 1 - 2 * p 2 ∧
      4 * p 0 + 2 * p 1 - 2 * p 2 - 2 * p 3 < p 4 ∧ p 4 ≤ 2 * p 0 + 2 * p 1 - p 3 := by
  rw [cone5_mem hookCone52A 1 inv52A]; dsimp only [hookCone52A, mkCone, inv52A, dot5]; simp; omega
theorem parLatticePoints_hookCone52A :
    hookCone52A.parLatticePoints = ({![0, 1, 0, 1, 1]} : Finset (Fin 5 → ℤ)) :=
  par_of_unimodular hookCone52A isUnimodular_hookCone52A ![0, 1, 0, 1, 1]

private def inv52B : Fin 5 → Fin 5 → ℤ :=
  ![![2, 1, -2, -1, 0], ![-2, 0, 2, 1, 0], ![3, 2, -1, -1, -1],
    ![-2, -2, 0, 1, 1], ![0, 0, 1, 0, 0]]
/-- Second unimodular triangulating cone $C_{5.2B}$ of Part 5, Case 2. -/
def hookCone52B : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV11, hookV12, hookV1, hookV8, hookV9] ![false, true, false, true, false] 1 inv52B
theorem hookCone52B_gens :
    hookCone52B.gens = ![hookV11, hookV12, hookV1, hookV8, hookV9] := by rfl
theorem isUnimodular_hookCone52B : hookCone52B.IsUnimodular :=
  isUnimodular_of_leftInv1 hookCone52B inv52B
theorem mem_latticePoints_hookCone52B {p : Fin 5 → ℤ} :
    p ∈ hookCone52B.latticePoints ↔ 0 ≤ p 2 ∧ 2 * (p 0 - p 2) < p 3 ∧
      p 3 ≤ 2 * p 0 + p 1 - 2 * p 2 ∧ 2 * p 0 + 2 * p 1 - p 3 < p 4 ∧
      p 4 ≤ 3 * p 0 + 2 * p 1 - p 2 - p 3 := by
  rw [cone5_mem hookCone52B 1 inv52B]; dsimp only [hookCone52B, mkCone, inv52B, dot5]; simp; omega
theorem parLatticePoints_hookCone52B :
    hookCone52B.parLatticePoints = ({![1, 1, 0, 3, 2]} : Finset (Fin 5 → ℤ)) :=
  par_of_unimodular hookCone52B isUnimodular_hookCone52B ![1, 1, 0, 3, 2]

private def inv52C : Fin 5 → Fin 5 → ℤ :=
  ![![4, 3, -2, -2, -1], ![-4, -2, 2, 2, 1], ![1, 0, -1, 0, 0],
    ![2, 1, -1, -1, 0], ![-2, -1, 2, 1, 0]]
/-- Third unimodular triangulating cone $C_{5.2C}$ of Part 5, Case 2. -/
def hookCone52C : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV5, hookV12, hookV1, hookV9, hookV6] ![false, true, false, false, true] 1 inv52C
theorem hookCone52C_gens :
    hookCone52C.gens = ![hookV5, hookV12, hookV1, hookV9, hookV6] := by rfl
theorem isUnimodular_hookCone52C : hookCone52C.IsUnimodular :=
  isUnimodular_of_leftInv1 hookCone52C inv52C
theorem mem_latticePoints_hookCone52C {p : Fin 5 → ℤ} :
    p ∈ hookCone52C.latticePoints ↔ p 2 ≤ p 0 ∧ 2 * p 0 + p 1 - 2 * p 2 < p 3 ∧
      p 3 ≤ 2 * p 0 + p 1 - p 2 ∧ 4 * p 0 + 2 * p 1 - 2 * p 2 - 2 * p 3 < p 4 ∧
      p 4 ≤ 4 * p 0 + 3 * p 1 - 2 * p 2 - 2 * p 3 := by
  rw [cone5_mem hookCone52C 1 inv52C]; dsimp only [hookCone52C, mkCone, inv52C, dot5]; simp; omega
theorem parLatticePoints_hookCone52C :
    hookCone52C.parLatticePoints = ({![1, 1, 1, 2, 1]} : Finset (Fin 5 → ℤ)) :=
  par_of_unimodular hookCone52C isUnimodular_hookCone52C ![1, 1, 1, 2, 1]

private def inv52D : Fin 5 → Fin 5 → ℤ :=
  ![![0, 1, 0, 0, 0], ![5, 3, -3, -2, -1], ![-4, -3, 2, 2, 1],
    ![2, 1, -1, -1, 0], ![-2, -1, 2, 1, 0]]
/-- Fourth unimodular triangulating cone $C_{5.2D}$ of Part 5, Case 2. -/
def hookCone52D : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV12, hookV1, hookV8, hookV9, hookV6] ![false, false, true, false, true] 1 inv52D
theorem hookCone52D_gens :
    hookCone52D.gens = ![hookV12, hookV1, hookV8, hookV9, hookV6] := by rfl
theorem isUnimodular_hookCone52D : hookCone52D.IsUnimodular :=
  isUnimodular_of_leftInv1 hookCone52D inv52D
theorem mem_latticePoints_hookCone52D {p : Fin 5 → ℤ} :
    p ∈ hookCone52D.latticePoints ↔ 0 ≤ p 1 ∧ 2 * p 0 + p 1 - 2 * p 2 < p 3 ∧
      p 3 ≤ 2 * p 0 + p 1 - p 2 ∧ 4 * p 0 + 3 * p 1 - 2 * p 2 - 2 * p 3 < p 4 ∧
      p 4 ≤ 5 * p 0 + 3 * p 1 - 3 * p 2 - 2 * p 3 := by
  rw [cone5_mem hookCone52D 1 inv52D]; dsimp only [hookCone52D, mkCone, inv52D, dot5]; simp; omega
theorem parLatticePoints_hookCone52D :
    hookCone52D.parLatticePoints = ({![2, 0, 1, 3, 1]} : Finset (Fin 5 → ℤ)) :=
  par_of_unimodular hookCone52D isUnimodular_hookCone52D ![2, 0, 1, 3, 1]

private def inv52E : Fin 5 → Fin 5 → ℤ :=
  ![![0, 1, 0, 0, 0], ![1, 0, -1, 0, 0], ![2, 1, -1, -1, 0],
    ![3, 2, -1, -1, -1], ![-5, -3, 3, 2, 1]]
/-- Fifth unimodular triangulating cone $C_{5.2E}$ of Part 5, Case 2. -/
def hookCone52E : HalfOpenSimplicialCone 5 5 :=
  mkCone ![hookV12, hookV8, hookV9, hookV6, hookV7] ![false, false, false, false, true] 1 inv52E
theorem hookCone52E_gens :
    hookCone52E.gens = ![hookV12, hookV8, hookV9, hookV6, hookV7] := by rfl
theorem isUnimodular_hookCone52E : hookCone52E.IsUnimodular :=
  isUnimodular_of_leftInv1 hookCone52E inv52E
theorem mem_latticePoints_hookCone52E {p : Fin 5 → ℤ} :
    p ∈ hookCone52E.latticePoints ↔ 0 ≤ p 1 ∧ p 2 ≤ p 0 ∧ p 3 ≤ 2 * p 0 + p 1 - p 2 ∧
      5 * p 0 + 3 * p 1 - 3 * p 2 - 2 * p 3 < p 4 ∧ p 4 ≤ 3 * p 0 + 2 * p 1 - p 2 - p 3 := by
  rw [cone5_mem hookCone52E 1 inv52E]; dsimp only [hookCone52E, mkCone, inv52E, dot5]; simp; omega
theorem parLatticePoints_hookCone52E :
    hookCone52E.parLatticePoints = ({![1, 0, 1, 1, 1]} : Finset (Fin 5 → ℤ)) :=
  par_of_unimodular hookCone52E isUnimodular_hookCone52E ![1, 0, 1, 1, 1]

/-- Pairwise disjointness of the five unimodular cones `hookCone52A`–`hookCone52E`. -/
theorem pairwiseDisjoint_hookCone52 :
    (Set.univ : Set (Fin 5)).PairwiseDisjoint
      ![hookCone52A.latticePoints, hookCone52B.latticePoints, hookCone52C.latticePoints,
        hookCone52D.latticePoints, hookCone52E.latticePoints] := by
  refine pairwiseDisjoint_of_classifier _ (fun p ↦
    if p 3 ≤ 2 * p 0 + p 1 - 2 * p 2 then
      if p 4 ≤ 2 * p 0 + 2 * p 1 - p 3 then 0 else 1
    else if p 4 ≤ 4 * p 0 + 3 * p 1 - 2 * p 2 - 2 * p 3 then 2
    else if p 4 ≤ 5 * p 0 + 3 * p 1 - 3 * p 2 - 2 * p 3 then 3 else 4) fun i p hp ↦ ?_
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val, mem_latticePoints_hookCone52A,
      mem_latticePoints_hookCone52B, mem_latticePoints_hookCone52C,
      mem_latticePoints_hookCone52D, mem_latticePoints_hookCone52E] at hp ⊢ <;>
    split_ifs <;> omega

/-- `hookCone52A`–`hookCone52E` partition `hookPart52Set`. -/
theorem union_hookCone52 :
    hookCone52A.latticePoints ∪ hookCone52B.latticePoints ∪ hookCone52C.latticePoints ∪
        hookCone52D.latticePoints ∪ hookCone52E.latticePoints = hookPart52Set := by
  ext p; simp only [Set.mem_union, mem_latticePoints_hookCone52A, mem_latticePoints_hookCone52B,
    mem_latticePoints_hookCone52C, mem_latticePoints_hookCone52D, mem_latticePoints_hookCone52E,
    mem_hookPart52Set_iff, mem_hookFourValidSet_iff]; omega

end Papers.arxiv_2407_21226
