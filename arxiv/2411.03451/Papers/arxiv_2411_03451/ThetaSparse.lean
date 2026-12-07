module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joshua Brakensiek, Venkatesan Guruswami,
   "Redundancy Is All You Need (for CSP Sparsification)", arXiv:2411.03451 (v2),
   https://arxiv.org/abs/2411.03451. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2411_03451.SawinEntropy

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_03451.SawinSubmod

/-!
# Gilmer–Sawin Entropy Method and Improved Entropy Bound for `θ`-Sparse Distributions (§4.2–§4.3)

Formalization of §4.2 (`subsec:gilmer`: Gilmer's theorem, Sawin's two-sample OR entropy theorem, and
its iterated power-of-two amplification) and §4.3 (`subsec:theta-sparse`: improved entropy bound for
`θ`-sparse distributions over OR-closed and general codes) of `arXiv:2411.03451v2` (*Redundancy Is
All You Need (for CSP Sparsification)* by Joshua Brakensiek and Venkatesan Guruswami), proved under
standard Lean axioms.

## Main results

- `orConvPMF`, `orIterPMF`, `iidPMF`: independent bitwise-OR convolution and `2^k`-fold i.i.d. OR
  distributions on `{0, 1}^ι`.
- `IsThetaSparse`: `θ`-sparsity predicate `∀ i, E[D]_i ≤ θ⁻¹`.
- `sawin_orConvPMF_entropy_ge` (§4.2, Theorem 4.8 / `thm:sawin`): Sawin's binary-OR entropy
  inequality `H(A ∨ B) ≥ H(A) * h(1 - (1 - p)^2) / h(p)` when `max_i E[D]_i ≤ p ≤ (3 - √5) / 2`.
- `exists_coordExpect_ge_one_div_hundred` (§4.2, Theorem 4.7 / `thm:gilmer`): Gilmer's `1/100`
  coordinate-expectation lower bound for OR-closed codes with `2 ≤ #C`, alongside
  `exists_orClosed_card_one_coordExpect_zero` witnessing necessity of `2 ≤ #C`.
- `entropy_orIterPMF_ge`, `entropy_bitwiseOrFin_iidPMF_ge` (§4.2, Corollary 4.9 /
  `cor:entropy-power`): iterated power-of-two OR entropy amplification.
- `entropy2PMF_le_of_isOrClosed_of_isThetaSparse` (§4.3, Lemma 4.12 / `lem:or-closed-sparse-bound`):
  `H(D) ≤ (3 log_2(3θ) / θ) log_2 |C|` for `θ`-sparse `D` over an OR-closed code `C`.
- `thetaEntropyBound`, `entropy2PMF_le_thetaEntropyBound` (§4.3, Corollary 4.13 /
  `cor:entropy-Karger`): `H(D) ≤ (3 log_2(3θ) / θ) NRD(C) log_2(m + 1)`.
-/

public section

namespace Papers.arxiv_2411_03451

open Finset MeasureTheory ProbabilityTheory Real
open scoped BigOperators ENNReal NNReal

/-! ### Section 1: Bitwise-OR Convolutions, i.i.d. Samples, and `θ`-Sparsity -/

section OrConvolutions

variable {ι ι' : Type*}

/-- Bitwise-OR convolution `A ∨ B` of two independent samples `A ~ D₁`, `B ~ D₂`. -/
@[expose] noncomputable def orConvPMF (D₁ D₂ : PMF (ι → Bool)) : PMF (ι → Bool) :=
  D₁.bind fun a ↦ D₂.map fun b ↦ bitwiseOr a b

theorem orConvPMF_def (D₁ D₂ : PMF (ι → Bool)) :
    orConvPMF D₁ D₂ = D₁.bind fun a ↦ D₂.map fun b ↦ bitwiseOr a b := rfl

@[simp] theorem orConvPMF_apply [Fintype ι] [DecidableEq ι] (D₁ D₂ : PMF (ι → Bool))
    (c : ι → Bool) :
    orConvPMF D₁ D₂ c =
      ∑ a : ι → Bool, ∑ b : ι → Bool, if bitwiseOr a b = c then D₁ a * D₂ b else 0 := by
  classical
  rw [orConvPMF_def, PMF.bind_apply, tsum_fintype]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [PMF.map_apply, tsum_fintype, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  by_cases h : bitwiseOr a b = c
  · simp [h]
  · simp [h, Ne.symm h]

theorem support_orConvPMF (D₁ D₂ : PMF (ι → Bool)) :
    (orConvPMF D₁ D₂).support =
      {c | ∃ a ∈ D₁.support, ∃ b ∈ D₂.support, bitwiseOr a b = c} := by
  ext c; simp [orConvPMF_def]

theorem orConvPMF_support_subset_of_isOrClosed {C : Finset (ι → Bool)} (hC : IsOrClosed C)
    {D₁ D₂ : PMF (ι → Bool)} (h₁ : D₁.support ⊆ (C : Set (ι → Bool)))
    (h₂ : D₂.support ⊆ (C : Set (ι → Bool))) :
    (orConvPMF D₁ D₂).support ⊆ (C : Set (ι → Bool)) := by
  intro c hc; rw [support_orConvPMF] at hc
  rcases hc with ⟨a, ha, b, hb, rfl⟩
  exact hC.bitwiseOr_mem (h₁ ha) (h₂ hb)

theorem one_sub_coordExpect_orConvPMF [Fintype ι] [DecidableEq ι] (D₁ D₂ : PMF (ι → Bool))
    (i : ι) :
    1 - coordExpect (orConvPMF D₁ D₂) i = (1 - coordExpect D₁ i) * (1 - coordExpect D₂ i) := by
  classical
  rw [one_sub_coordExpect_eq, one_sub_coordExpect_eq, one_sub_coordExpect_eq]
  have hterm : ∀ c : ι → Bool, (orConvPMF D₁ D₂ c).toReal =
      ∑ a : ι → Bool, ∑ b : ι → Bool,
        if bitwiseOr a b = c then (D₁ a).toReal * (D₂ b).toReal else 0 := fun c ↦ by
    rw [orConvPMF_apply, ENNReal.toReal_sum (fun a _ ↦ ENNReal.sum_ne_top.mpr fun b _ ↦ by
      split_ifs <;>
        [exact ENNReal.mul_ne_top (D₁.apply_ne_top a) (D₂.apply_ne_top b);
          exact ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_sum (fun b _ ↦ by
      split_ifs <;>
        [exact ENNReal.mul_ne_top (D₁.apply_ne_top a) (D₂.apply_ne_top b);
          exact ENNReal.zero_ne_top])]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    split_ifs <;> simp [ENNReal.toReal_mul]
  calc ∑ c : ι → Bool, (if c i = false then (orConvPMF D₁ D₂ c).toReal else 0)
      = ∑ c : ι → Bool, ∑ a : ι → Bool, ∑ b : ι → Bool,
          if c i = false ∧ bitwiseOr a b = c then (D₁ a).toReal * (D₂ b).toReal else 0 := by
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [hterm c]; by_cases hc : c i = false <;> simp [hc, Finset.sum_ite]
    _ = ∑ a : ι → Bool, ∑ b : ι → Bool, ∑ c : ι → Bool,
          if c = bitwiseOr a b ∧ (bitwiseOr a b) i = false then
            (D₁ a).toReal * (D₂ b).toReal else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun c _ ↦ by
          by_cases hbc : bitwiseOr a b = c
          · subst hbc; simp
          · simp [hbc, Ne.symm hbc]
    _ = ∑ a : ι → Bool, ∑ b : ι → Bool,
          if a i = false ∧ b i = false then (D₁ a).toReal * (D₂ b).toReal else 0 := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases hbi : (bitwiseOr a b) i = false
        · have hab : a i = false ∧ b i = false := by
            simpa [bitwiseOr_apply, Bool.or_eq_false_iff] using hbi
          simp [hab]
        · have hab : ¬ (a i = false ∧ b i = false) := by
            simpa [bitwiseOr_apply, Bool.or_eq_false_iff] using hbi
          simp [hab]
    _ = (∑ a : ι → Bool, if a i = false then (D₁ a).toReal else 0) *
          (∑ b : ι → Bool, if b i = false then (D₂ b).toReal else 0) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases ha : a i = false <;> by_cases hb : b i = false <;> simp [ha, hb]

theorem coordExpect_orConvPMF [Fintype ι] [DecidableEq ι] (D₁ D₂ : PMF (ι → Bool)) (i : ι) :
    coordExpect (orConvPMF D₁ D₂) i = 1 - (1 - coordExpect D₁ i) * (1 - coordExpect D₂ i) := by
  linarith [one_sub_coordExpect_orConvPMF D₁ D₂ i]

/-- Recursive `2^k`-fold i.i.d. bitwise-OR distribution `orIterPMF D k`. -/
@[expose] noncomputable def orIterPMF (D : PMF (ι → Bool)) : ℕ → PMF (ι → Bool)
  | 0 => D
  | k + 1 => orConvPMF (orIterPMF D k) (orIterPMF D k)

@[simp] theorem orIterPMF_zero (D : PMF (ι → Bool)) : orIterPMF D 0 = D := rfl

@[simp] theorem orIterPMF_succ (D : PMF (ι → Bool)) (k : ℕ) :
    orIterPMF D (k + 1) = orConvPMF (orIterPMF D k) (orIterPMF D k) := rfl

theorem orIterPMF_support_subset_of_isOrClosed {C : Finset (ι → Bool)} (hC : IsOrClosed C)
    {D : PMF (ι → Bool)} (hD : D.support ⊆ (C : Set (ι → Bool))) :
    ∀ k : ℕ, (orIterPMF D k).support ⊆ (C : Set (ι → Bool))
  | 0 => hD
  | k + 1 => orConvPMF_support_subset_of_isOrClosed hC
      (orIterPMF_support_subset_of_isOrClosed hC hD k)
      (orIterPMF_support_subset_of_isOrClosed hC hD k)

theorem coordExpect_orIterPMF [Fintype ι] [DecidableEq ι] (D : PMF (ι → Bool)) (i : ι) :
    ∀ k : ℕ, coordExpect (orIterPMF D k) i = 1 - (1 - coordExpect D i) ^ (2 ^ k)
  | 0 => by simp
  | k + 1 => by
    rw [orIterPMF_succ, coordExpect_orConvPMF, coordExpect_orIterPMF D i k, pow_succ]
    ring

/-- Joint `PMF` of `n` independent samples from `D : PMF α`. -/
@[expose] noncomputable def iidPMF {α : Type*} [Fintype α] (D : PMF α) (n : ℕ) : PMF (Fin n → α) :=
  PMF.ofFintype (fun f : Fin n → α ↦ ∏ j : Fin n, D (f j)) (by
    rw [← Fintype.prod_sum fun (_ : Fin n) (a : α) ↦ D a]
    refine Finset.prod_eq_one fun _ _ ↦ ?_
    rw [← D.tsum_coe, tsum_fintype])

@[simp] theorem iidPMF_apply {α : Type*} [Fintype α] (D : PMF α) (n : ℕ) (f : Fin n → α) :
    iidPMF D n f = ∏ j : Fin n, D (f j) := rfl

private lemma iidPMF_add_map {α : Type*} [Fintype α] (D : PMF α) (m n : ℕ) :
    iidPMF D (m + n) =
      (iidPMF D m).bind fun f₁ ↦ (iidPMF D n).map fun f₂ j ↦
        if h : j.1 < m then f₁ ⟨j.1, h⟩ else f₂ ⟨j.1 - m, by omega⟩ := by
  classical
  ext f
  rw [iidPMF_apply, PMF.bind_apply, tsum_fintype]
  have hf1 : ∀ f₁ : Fin m → α, ((iidPMF D n).map fun f₂ j ↦
        if h : j.1 < m then f₁ ⟨j.1, h⟩ else f₂ ⟨j.1 - m, by omega⟩) f =
      if (∀ k : Fin m, f₁ k = f ⟨k.1, Nat.lt_add_right n k.2⟩) then
        ∏ l : Fin n, D (f ⟨m + l.1, by omega⟩)
      else 0 := fun f₁ ↦ by
    rw [PMF.map_apply, tsum_fintype]
    split_ifs with hmatch
    · let f₂₀ : Fin n → α := fun l ↦ f ⟨m + l.1, by omega⟩
      rw [Finset.sum_eq_single f₂₀]
      · simp only [iidPMF_apply]
        have heq : f = (fun j : Fin (m + n) ↦
            if h : j.1 < m then f₁ ⟨j.1, h⟩ else f₂₀ ⟨j.1 - m, by omega⟩) := by
          ext j
          by_cases hj : j.1 < m
          · simp [hj, hmatch ⟨j.1, hj⟩]
          · have hj2 : m + (j.1 - m) = j.1 := by omega
            simp [hj, f₂₀, hj2]
        rw [← heq]
        split_ifs with hrfl
        · rfl
        · exact absurd rfl hrfl
      · intro f₂ _ hne
        have hnot : f ≠ (fun j : Fin (m + n) ↦
            if h : j.1 < m then f₁ ⟨j.1, h⟩ else f₂ ⟨j.1 - m, by omega⟩) := by
          intro heq
          apply hne; ext l
          have hl := congrFun heq ⟨m + l.1, by omega⟩
          simpa [f₂₀, show ¬ (m + l.1 < m) by omega] using hl.symm
        split_ifs with heq
        · exact absurd heq hnot
        · rfl
      · intro hmem; exact absurd (Finset.mem_univ f₂₀) hmem
    · refine Finset.sum_eq_zero fun f₂ _ ↦ ?_
      have hnot : f ≠ (fun j : Fin (m + n) ↦
          if h : j.1 < m then f₁ ⟨j.1, h⟩ else f₂ ⟨j.1 - m, by omega⟩) := by
        intro heq; apply hmatch; intro k
        have hk := congrFun heq ⟨k.1, Nat.lt_add_right n k.2⟩
        simpa [k.isLt] using hk.symm
      split_ifs <;> simp_all
  simp_rw [hf1]
  let f₁₀ : Fin m → α := fun k ↦ f ⟨k.1, Nat.lt_add_right n k.2⟩
  rw [Finset.sum_eq_single f₁₀]
  · simp only [iidPMF_apply, f₁₀]
    split_ifs
    · rw [Fin.prod_univ_add (fun j ↦ D (f j))]; rfl
    · simp_all
  · intro f₁ _ hne
    have hnot : ¬ (∀ k : Fin m, f₁ k = f ⟨k.1, Nat.lt_add_right n k.2⟩) := fun h ↦
      hne (funext h)
    split_ifs
    · exact mul_zero _
  · intro hmem; exact absurd (Finset.mem_univ f₁₀) hmem

theorem orIterPMF_eq_map_bitwiseOrFin [Fintype ι] [DecidableEq ι] (D : PMF (ι → Bool)) :
    ∀ k : ℕ, orIterPMF D k = (iidPMF D (2 ^ k)).map bitwiseOrFin
  | 0 => by
    ext c
    rw [orIterPMF_zero, pow_zero]
    simp only [PMF.map_apply, tsum_fintype, iidPMF_apply]
    let fc : Fin 1 → ι → Bool := fun _ ↦ c
    have heq : ∀ f : Fin 1 → ι → Bool, (c = bitwiseOrFin f) ↔ f = fc := fun f ↦ by
      constructor
      · intro h; ext ⟨k, hk⟩ i
        have hk0 : (⟨k, hk⟩ : Fin 1) = 0 := Fin.eq_zero _
        rw [hk0, show fc 0 i = c i from rfl, h]
        rw [Bool.eq_iff_iff, bitwiseOrFin_apply]
        exact ⟨fun h0 ↦ ⟨0, h0⟩, fun ⟨j, hj⟩ ↦ by rwa [Fin.eq_zero j] at hj⟩
      · rintro rfl; ext i
        rw [Bool.eq_iff_iff, bitwiseOrFin_apply]
        exact ⟨fun hc ↦ ⟨0, hc⟩, fun ⟨_, hj⟩ ↦ hj⟩
    simp_rw [heq]
    symm
    rw [Finset.sum_eq_single fc]
    · simp [fc]
    · intro f _ hf; split_ifs <;> simp_all
    · intro h; exact absurd (Finset.mem_univ fc) h
  | k + 1 => by
    rw [orIterPMF_succ, orIterPMF_eq_map_bitwiseOrFin D k, pow_succ', two_mul,
      iidPMF_add_map, PMF.map_bind, orConvPMF_def]
    simp only [PMF.bind_map, PMF.map_comp]
    refine congrArg (PMF.bind (iidPMF D (2 ^ k))) (funext fun f₁ ↦
      congrArg (fun φ ↦ PMF.map φ (iidPMF D (2 ^ k))) (funext fun f₂ ↦ funext fun i ↦ ?_))
    simp only [Function.comp_apply]
    rw [Bool.eq_iff_iff, bitwiseOr_apply, Bool.or_eq_true, bitwiseOrFin_apply, bitwiseOrFin_apply,
      bitwiseOrFin_apply]
    constructor
    · rintro (⟨j, hj⟩ | ⟨j, hj⟩)
      · exact ⟨⟨j.1, Nat.lt_add_right (2 ^ k) j.2⟩, by simp [j.isLt, hj]⟩
      · exact ⟨⟨2 ^ k + j.1, by omega⟩, by simp [show ¬ (2 ^ k + j.1 < 2 ^ k) by omega, hj]⟩
    · rintro ⟨j, hj⟩
      by_cases hlt : j.1 < 2 ^ k
      · left; exact ⟨⟨j.1, hlt⟩, by simpa [hlt] using hj⟩
      · right; exact ⟨⟨j.1 - 2 ^ k, by omega⟩, by simpa [hlt] using hj⟩

/-- A distribution `D` over `ι → Bool` is `θ`-sparse if `coordExpect D i ≤ θ⁻¹` for all `i`. -/
@[expose] def IsThetaSparse [Fintype ι] [DecidableEq ι] (θ : ℝ) (D : PMF (ι → Bool)) : Prop :=
  ∀ i : ι, coordExpect D i ≤ θ⁻¹

theorem isThetaSparse_def [Fintype ι] [DecidableEq ι] (θ : ℝ) (D : PMF (ι → Bool)) :
    IsThetaSparse θ D = (∀ i : ι, coordExpect D i ≤ θ⁻¹) := rfl

@[simp] theorem isThetaSparse_iff [Fintype ι] [DecidableEq ι] {θ : ℝ} {D : PMF (ι → Bool)} :
    IsThetaSparse θ D ↔ ∀ i : ι, coordExpect D i ≤ θ⁻¹ := Iff.rfl

theorem coordExpect_mix [Fintype ι] [DecidableEq ι] {a b : ℝ≥0} (hab : a + b = 1)
    (D₁ D₂ : PMF (ι → Bool)) (i : ι) :
    coordExpect (D₁.mix hab D₂) i = (a : ℝ) * coordExpect D₁ i + (b : ℝ) * coordExpect D₂ i := by
  rw [coordExpect_def, coordExpect_def, coordExpect_def, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  by_cases hc : c i = true
  · simp only [hc, ↓reduceIte, PMF.mix_apply]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.coe_ne_top (D₁.apply_ne_top c))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (D₂.apply_ne_top c)),
      ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.coe_toReal]
  · simp [hc]

theorem IsThetaSparse.mix [Fintype ι] [DecidableEq ι] {θ : ℝ} {a b : ℝ≥0} (hab : a + b = 1)
    {D₁ D₂ : PMF (ι → Bool)} (h₁ : IsThetaSparse θ D₁) (h₂ : IsThetaSparse θ D₂) :
    IsThetaSparse θ (D₁.mix hab D₂) := fun i ↦ by
  rw [coordExpect_mix hab]
  have hab_real : (a : ℝ) + (b : ℝ) = 1 := by exact_mod_cast hab
  calc (a : ℝ) * coordExpect D₁ i + (b : ℝ) * coordExpect D₂ i
      ≤ (a : ℝ) * θ⁻¹ + (b : ℝ) * θ⁻¹ :=
        add_le_add (mul_le_mul_of_nonneg_left (h₁ i) a.coe_nonneg)
          (mul_le_mul_of_nonneg_left (h₂ i) b.coe_nonneg)
    _ = ((a : ℝ) + (b : ℝ)) * θ⁻¹ := by ring
    _ = θ⁻¹ := by rw [hab_real, one_mul]

private lemma coordExpect_map_reindex [Fintype ι] [Fintype ι'] [DecidableEq ι] [DecidableEq ι']
    (e : ι ≃ ι') (D : PMF (ι → Bool)) (j : ι') :
    coordExpect (D.map fun c ↦ c ∘ e.symm) j = coordExpect D (e.symm j) := by
  rw [coordExpect_def, coordExpect_def]
  have hmap : ∀ c' : ι' → Bool,
      ((D.map fun c ↦ c ∘ e.symm) c').toReal = (D (c' ∘ e)).toReal := fun c' ↦ by
    rw [PMF.map_apply, tsum_fintype, Finset.sum_eq_single (c' ∘ e)]
    · have heq : (c' ∘ e) ∘ e.symm = c' := by ext i; simp
      simp [heq]
    · intro c _ hne; have : c' ≠ c ∘ e.symm := fun h ↦ hne (by ext i; simp [h])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ (c' ∘ e)) h
  simp_rw [hmap]
  exact (Fintype.sum_equiv (Equiv.piCongrLeft' (fun _ ↦ Bool) e)
    (fun c ↦ if c (e.symm j) then (D c).toReal else 0)
    (fun c' ↦ if c' j then (D (c' ∘ e)).toReal else 0)
    fun c ↦ by
      have hc : (fun x ↦ c (e.symm x)) ∘ e = c := by ext i; simp
      simp [Equiv.piCongrLeft', hc]).symm

private lemma orConvPMF_map_reindex (e : ι ≃ ι') (D : PMF (ι → Bool)) :
    (orConvPMF D D).map (fun c ↦ c ∘ e.symm) =
      orConvPMF (D.map fun c ↦ c ∘ e.symm) (D.map fun c ↦ c ∘ e.symm) := by
  simp only [orConvPMF_def, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  rfl

end OrConvolutions

/-! ### Section 2: Sawin's Theorem (`thm:sawin`), Gilmer's Theorem, and Power Amplification -/

section SawinAndGilmer

private lemma strictMonoOn_binEntropy_Icc : StrictMonoOn Real.binEntropy (Set.Icc 0 (1 / 2)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2))
    Real.binEntropy_continuous.continuousOn ?_
  intro x hx; rw [interior_Icc] at hx
  have h1 : x < 1 - x := by linarith [hx.2]
  have hx1 : x ≠ 1 := by linarith [hx.2]
  rw [(Real.hasDerivAt_binEntropy hx.1.ne' hx1).deriv]
  rw [← Real.log_div (sub_pos.mpr (by linarith [hx.2])).ne' hx.1.ne']
  exact Real.log_pos ((one_lt_div hx.1).mpr h1)

private lemma sawinRatio_zero_eq : sawinRatio (0 : ℝ) = 0 := by
  have h0 : sawinRatio (0 : ℝ) = if (0 : ℝ) ≤ 0 then 0 else if (1 : ℝ) ≤ 0 then 2 else
      Real.binEntropy ((0 : ℝ) ^ 2) / Real.binEntropy 0 := rfl
  simp [h0]

private lemma sawinRatio_expect_ge {β : Type*} [Fintype β] {q w : β → ℝ}
    (hq : ∀ b, 0 ≤ q b ∧ q b ≤ 1) (hw : ∀ b, 0 ≤ w b) (hsum : ∑ b : β, w b = 1)
    {u₀ : ℝ} (hu₀_ge : (Real.sqrt 5 - 1) / 2 ≤ u₀) (hu₀_lt : u₀ < 1)
    (hmean : u₀ ≤ ∑ b : β, w b * q b) :
    Real.binEntropy (u₀ ^ 2) / Real.binEntropy u₀ ≤ ∑ b : β, w b * sawinRatio (q b) := by
  have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs5_gt1 : (1 : ℝ) < Real.sqrt 5 :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) (by rw [hs5_sq]; norm_num)
  have hu₀_pos : 0 < u₀ := by linarith
  let X := -Real.log u₀; let Y := -Real.log (1 - u₀); let Z := Real.log (1 + u₀)
  let R0 := Real.binEntropy (u₀ ^ 2) / Real.binEntropy u₀
  let Rp0 := (2 * u₀ * (2 * X + Z - Y) * Real.binEntropy u₀ -
    Real.binEntropy (u₀ ^ 2) * (X - Y)) / (Real.binEntropy u₀) ^ 2
  have h0_line := sawinRatio_supporting_line hu₀_ge hu₀_lt (v := 0) le_rfl zero_le_one
  rw [sawinRatio_zero_eq] at h0_line
  have hR0_nn : 0 ≤ R0 := div_nonneg (Real.binEntropy_nonneg (by positivity) (by nlinarith))
    (Real.binEntropy_nonneg hu₀_pos.le hu₀_lt.le)
  have hRp0_nn : 0 ≤ Rp0 := by nlinarith
  have hpt : ∀ b : β, w b * (R0 + Rp0 * (q b - u₀)) ≤ w b * sawinRatio (q b) := fun b ↦
    mul_le_mul_of_nonneg_left
      (sawinRatio_supporting_line hu₀_ge hu₀_lt (hq b).1 (hq b).2) (hw b)
  calc R0 ≤ R0 + Rp0 * ((∑ b : β, w b * q b) - u₀) := by nlinarith
    _ = ∑ b : β, w b * (R0 + Rp0 * (q b - u₀)) := by
        have hid : ∑ b : β, w b * (R0 + Rp0 * (q b - u₀)) =
            (∑ b : β, w b) * R0 + Rp0 * (∑ b : β, w b * q b) -
              (∑ b : β, w b) * (Rp0 * u₀) := by
          calc ∑ b : β, w b * (R0 + Rp0 * (q b - u₀))
              = ∑ b : β, (w b * R0 + Rp0 * (w b * q b) - w b * (Rp0 * u₀)) :=
                Finset.sum_congr rfl fun b _ ↦ by ring
            _ = (∑ b : β, w b) * R0 + Rp0 * (∑ b : β, w b * q b) -
                  (∑ b : β, w b) * (Rp0 * u₀) := by
                rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum,
                  Finset.sum_mul]
        rw [hid, hsum]; ring
    _ ≤ ∑ b : β, w b * sawinRatio (q b) := Finset.sum_le_sum fun b _ ↦ hpt b

private lemma condEntropyReal_bool_bernoulli {Y : Type*} [Fintype Y] [MeasurableSpace Y]
    [MeasurableSingletonClass Y] (ρ : Measure (Bool × Y)) [IsProbabilityMeasure ρ]
    (α : Y → ℝ) (hα : ∀ y, 0 ≤ α y ∧ α y ≤ 1)
    (hfalse : ∀ y, ρ.real {(false, y)} = ρ.snd.real {y} * α y) :
    InformationTheory.condEntropyReal ρ = ∑ y : Y, ρ.snd.real {y} * Real.binEntropy (α y) := by
  rw [InformationTheory.condEntropyReal_def]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Fintype.sum_bool]
  have hsnd_eq : ρ.snd.real {y} = ρ.real {(true, y)} + ρ.real {(false, y)} := by
    have hmeas : ρ.snd {y} = ρ.map Prod.snd {y} := rfl
    rw [Measure.real, hmeas, Measure.map_apply measurable_snd (measurableSet_singleton y)]
    have hpre : Prod.snd ⁻¹' ({y} : Set Y) = {(true, y), (false, y)} := by
      ext ⟨b, y'⟩; cases b <;> simp [eq_comm]
    rw [hpre, ← Set.singleton_union,
      measure_union (Set.disjoint_singleton.mpr (by simp)) (measurableSet_singleton _),
      ENNReal.toReal_add (measure_ne_top ρ _) (measure_ne_top ρ _)]; rfl
  have htrue : ρ.real {(true, y)} = ρ.snd.real {y} * (1 - α y) := by linarith [hfalse y]
  rw [htrue, hfalse y]
  by_cases hy : ρ.snd.real {y} = 0
  · simp [hy]
  · rcases (hα y).1.eq_or_lt with hα0 | hα_pos
    · simp [← hα0]
    · rcases (hα y).2.eq_or_lt with hα1 | hα_lt1
      · simp [hα1]
      · have h1α : 0 < 1 - α y := sub_pos.mpr hα_lt1
        have hdiv1 : ρ.snd.real {y} / (ρ.snd.real {y} * (1 - α y)) = (1 - α y)⁻¹ := by
          field_simp [hy, h1α.ne']
        have hdiv0 : ρ.snd.real {y} / (ρ.snd.real {y} * α y) = (α y)⁻¹ := by
          field_simp [hy, hα_pos.ne']
        rw [hdiv1, hdiv0, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub,
          Real.negMulLog_def, Real.log_inv, Real.log_inv]
        dsimp only; ring

private lemma eq_measure_of_singleton {γ : Type*} [Finite γ] [MeasurableSpace γ]
    [MeasurableSingletonClass γ] {μ ν : Measure γ} (h : ∀ z, μ {z} = ν {z}) : μ = ν := by
  cases nonempty_fintype γ
  ext s _; rw [← s.toFinite.coe_toFinset, ← sum_measure_singleton, ← sum_measure_singleton]
  exact Finset.sum_congr rfl fun z _ ↦ h z

private lemma prod_toMeasure_map_apply {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β]
    [MeasurableSpace γ] [MeasurableSingletonClass γ]
    (D₁ : PMF α) (D₂ : PMF β) (g : α × β → γ) (z : γ) :
    ((D₁.toMeasure.prod D₂.toMeasure).map g) {z} =
      ∑ a : α, ∑ b : β, if g (a, b) = z then D₁ a * D₂ b else 0 := by
  classical
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton z)]
  have hpre : g ⁻¹' ({z} : Set γ) =
      ⋃ p ∈ (Finset.univ.filter fun p : α × β ↦ g p = z), ({p} : Set (α × β)) := by
    ext ⟨a, b⟩; simp
  have hdisj : (↑(Finset.univ.filter fun p : α × β ↦ g p = z) : Set (α × β)).PairwiseDisjoint
      (fun p ↦ ({p} : Set (α × β))) := fun _ _ _ _ hne ↦ Set.disjoint_singleton.mpr hne
  rw [hpre, measure_biUnion_finset hdisj (fun _ _ ↦ measurableSet_singleton _),
    Finset.sum_filter, Fintype.sum_prod_type]
  simp_rw [← Set.singleton_prod_singleton, Measure.prod_prod,
    D₁.toMeasure_apply_singleton _ (measurableSet_singleton _),
    D₂.toMeasure_apply_singleton _ (measurableSet_singleton _)]

private lemma sum_toReal_eq_one {α : Type*} [Fintype α] (D : PMF α) :
    ∑ a : α, (D a).toReal = 1 := by
  have hsum : ∑ a : α, D a = 1 := by rw [← D.tsum_coe, tsum_fintype]
  rw [← ENNReal.toReal_sum (fun a _ ↦ D.apply_ne_top a), hsum, ENNReal.toReal_one]

private lemma sawin_orConvPMF_entropy_ge_fin : ∀ (m : ℕ) (D : PMF (Fin m → Bool)) {p : ℝ},
    0 ≤ p → p ≤ (3 - Real.sqrt 5) / 2 → (∀ i : Fin m, coordExpect D i ≤ p) →
    entropy2PMF D * (binEntropy2 (1 - (1 - p) ^ 2) / binEntropy2 p) ≤
      entropy2PMF (orConvPMF D D)
  | 0, D, p, _, _, _ => by
    have huniq : D = PMF.pure (fun _ : Fin 0 ↦ false) := by
      ext c
      have hs : ∑ x : Fin 0 → Bool, D x = 1 := by rw [← D.tsum_coe, tsum_fintype]
      have hc_eq : ∀ x : Fin 0 → Bool, x = fun _ ↦ false := fun x ↦ funext fun i ↦ i.elim0
      have hDc : D (fun _ ↦ false) = 1 := by
        rwa [Finset.sum_eq_single (fun _ : Fin 0 ↦ false)
          (fun x _ hx ↦ absurd (hc_eq x) hx) (fun h ↦ absurd (Finset.mem_univ _) h)] at hs
      rw [hc_eq c, hDc, PMF.pure_apply]; simp
    have hH0 : entropy2PMF D = 0 := by rw [huniq, entropy2PMF_def]; simp
    rw [hH0, zero_mul]; exact entropy2PMF_nonneg _
  | m + 1, D, p, hp0, hp_ub, hcoord => by
    have hs5_sq : (Real.sqrt 5) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
    have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) (by rw [hs5_sq]; norm_num)
    have hp_lt1 : p < 1 := by linarith
    rcases hp0.eq_or_lt with rfl | hp_pos
    · simp only [binEntropy2_zero, div_zero, mul_zero]; exact entropy2PMF_nonneg _
    · let u₀ : ℝ := 1 - p
      have hu₀_ge : (Real.sqrt 5 - 1) / 2 ≤ u₀ := by dsimp only [u₀]; linarith
      have hu₀_lt1 : u₀ < 1 := by dsimp only [u₀]; linarith
      have hu₀_pos : 0 < u₀ := by linarith
      have hR0_eq : binEntropy2 (1 - (1 - p) ^ 2) / binEntropy2 p =
          Real.binEntropy (u₀ ^ 2) / Real.binEntropy u₀ := by
        have h1 : binEntropy2 (1 - (1 - p) ^ 2) = Real.binEntropy (u₀ ^ 2) / Real.log 2 := by
          rw [binEntropy2_def, ← Real.binEntropy_one_sub (u₀ ^ 2)]
        have h2 : binEntropy2 p = Real.binEntropy u₀ / Real.log 2 := by
          rw [binEntropy2_def, ← Real.binEntropy_one_sub p]
        rw [h1, h2, div_div_div_cancel_right₀ (Real.log_pos (by norm_num)).ne']
      let head : (Fin (m + 1) → Bool) → Bool := fun c ↦ c 0
      let tail : (Fin (m + 1) → Bool) → (Fin m → Bool) := fun c i ↦ c i.succ
      let split : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
        { toFun := fun c ↦ (head c, tail c)
          invFun := fun ⟨b, t⟩ ↦ Fin.cons b t
          left_inv := fun c ↦ funext (Fin.cases rfl fun _ ↦ rfl)
          right_inv := fun ⟨b, t⟩ ↦ Prod.ext rfl (funext fun _ ↦ rfl) }
      let D_tail : PMF (Fin m → Bool) := D.map tail
      have htail_val : ∀ t : Fin m → Bool, D_tail t = D (Fin.cons true t) + D (Fin.cons false t) :=
        fun t ↦ by
          dsimp only [D_tail]; rw [PMF.map_apply, tsum_fintype]
          trans ∑ x : Bool × (Fin m → Bool), if t = x.2 then D (split.symm x) else 0
          · refine Fintype.sum_equiv split _ _ fun c ↦ ?_
            have hinv : Fin.cons (head c) (tail c) = c := split.left_inv c
            by_cases htc : t = tail c <;> simp [htc, split, hinv]
          · rw [Fintype.sum_prod_type]
            trans ∑ b : Bool, D (Fin.cons b t)
            · refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.sum_ite_eq]; simp [split]
            · exact Fintype.sum_bool _
      have hcoord_tail : ∀ i : Fin m, coordExpect D_tail i ≤ p := fun i ↦ by
        have hce : coordExpect D_tail i = coordExpect D i.succ := by
          rw [coordExpect_def, coordExpect_def]
          have hm : ∀ t : Fin m → Bool, (D_tail t).toReal =
              ∑ c : Fin (m + 1) → Bool, if tail c = t then (D c).toReal else 0 := fun t ↦ by
            dsimp only [D_tail]
            rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun c _ ↦ by
              split_ifs <;> [exact D.apply_ne_top c; exact ENNReal.zero_ne_top])]
            refine Finset.sum_congr rfl fun c _ ↦ by
              by_cases htc : tail c = t
              · simp [htc]
              · simp [htc, Ne.symm htc]
          simp_rw [hm]
          calc ∑ t : Fin m → Bool, (if t i then ∑ c : Fin (m + 1) → Bool,
                  if tail c = t then (D c).toReal else 0 else 0)
              = ∑ t : Fin m → Bool, ∑ c : Fin (m + 1) → Bool,
                  if tail c = t ∧ t i = true then (D c).toReal else 0 := by
                refine Finset.sum_congr rfl fun t _ ↦ ?_
                by_cases hti : t i = true <;> simp [hti]
            _ = ∑ c : Fin (m + 1) → Bool, ∑ t : Fin m → Bool,
                  if t = tail c ∧ tail c i = true then (D c).toReal else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun t _ ↦ by
                  by_cases htc : tail c = t
                  · subst htc; simp
                  · simp [htc, Ne.symm htc]
            _ = ∑ c : Fin (m + 1) → Bool, if c i.succ then (D c).toReal else 0 := by
                refine Finset.sum_congr rfl fun c _ ↦ ?_
                by_cases hci : c i.succ = true
                · simp [tail, hci]
                · simp [tail, hci]
        rw [hce]; exact hcoord i.succ
      have hIH := sawin_orConvPMF_entropy_ge_fin m D_tail hp0 hp_ub hcoord_tail
      rw [hR0_eq] at hIH ⊢
      let P : Measure ((Fin (m + 1) → Bool) × (Fin (m + 1) → Bool)) := D.toMeasure.prod D.toMeasure
      have hP_prob : IsProbabilityMeasure P := by dsimp only [P]; infer_instance
      let U : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) → Bool := fun ω ↦ head ω.1 || head ω.2
      let V : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) →
          (Fin m → Bool) × (Fin m → Bool) := fun ω ↦ (tail ω.1, tail ω.2)
      let g_or : (Fin m → Bool) × (Fin m → Bool) → (Fin m → Bool) := fun ab ↦ bitwiseOr ab.1 ab.2
      have hmap_or_eq : P.map (fun ω ↦ bitwiseOr ω.1 ω.2) = (orConvPMF D D).toMeasure := by
        refine eq_measure_of_singleton fun c ↦ ?_
        rw [prod_toMeasure_map_apply, (orConvPMF D D).toMeasure_apply_singleton _
          (measurableSet_singleton c), orConvPMF_apply]
      have hmap_V : P.map V = D_tail.toMeasure.prod D_tail.toMeasure := by
        refine eq_measure_of_singleton fun ⟨a', b'⟩ ↦ ?_
        dsimp only [D_tail]
        rw [prod_toMeasure_map_apply, ← Set.singleton_prod_singleton, Measure.prod_prod,
          (D.map tail).toMeasure_apply_singleton _ (measurableSet_singleton _),
          (D.map tail).toMeasure_apply_singleton _ (measurableSet_singleton _),
          PMF.map_apply, PMF.map_apply, tsum_fintype, tsum_fintype, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        by_cases ha : tail a = a' <;> by_cases hb : tail b = b'
        · simp [V, ha, hb]
        · simp [V, ha, hb, Ne.symm hb]
        · simp [V, ha, hb, Ne.symm ha]
        · simp [V, ha, hb, Ne.symm ha, Ne.symm hb]
      have hmap_gor : P.map (g_or ∘ V) = (orConvPMF D_tail D_tail).toMeasure := by
        rw [← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap_V]
        refine eq_measure_of_singleton fun t ↦ ?_
        rw [prod_toMeasure_map_apply, (orConvPMF D_tail D_tail).toMeasure_apply_singleton _
          (measurableSet_singleton t), orConvPMF_apply]
      let splitM : (Fin (m + 1) → Bool) ≃ᵐ Bool × (Fin m → Bool) :=
        ⟨split, Measurable.of_discrete, Measurable.of_discrete⟩
      have h_or_split : InformationTheory.shannonEntropyRVReal (fun ω ↦ (U ω, (g_or ∘ V) ω)) P =
          InformationTheory.pmfShannonEntropyReal (orConvPMF D D) := by
        have hcomp : (fun ω : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) ↦
            (U ω, (g_or ∘ V) ω)) = (⇑splitM) ∘ (fun ω ↦ bitwiseOr ω.1 ω.2) :=
          funext fun _ ↦ Prod.ext rfl (funext fun _ ↦ rfl)
        rw [hcomp, InformationTheory.shannonEntropyRVReal_comp_equiv splitM
            Measurable.of_discrete.aemeasurable,
          InformationTheory.shannonEntropyRVReal_def, hmap_or_eq,
          InformationTheory.shannonEntropyReal_toMeasure]
      have h_or_chain : InformationTheory.pmfShannonEntropyReal (orConvPMF D D) =
          InformationTheory.pmfShannonEntropyReal (orConvPMF D_tail D_tail) +
            InformationTheory.condEntropyRVReal U (g_or ∘ V) P := by
        rw [← h_or_split, InformationTheory.shannonEntropyRVReal_prod_eq_right
            Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
          InformationTheory.shannonEntropyRVReal_def, hmap_gor,
          InformationTheory.shannonEntropyReal_toMeasure]
      have h_dp : InformationTheory.condEntropyRVReal U V P ≤
          InformationTheory.condEntropyRVReal U (g_or ∘ V) P :=
        InformationTheory.condEntropyRVReal_le_comp_right
          Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable
          Measurable.of_discrete
      have hmap_fst : P.map Prod.fst = D.toMeasure := by
        change P.fst = D.toMeasure
        rw [Measure.fst_prod]
      have hmap_tail : P.map (fun ω ↦ tail ω.1) = D_tail.toMeasure := by
        rw [show (fun ω : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) ↦ tail ω.1) =
            tail ∘ Prod.fst from rfl,
          ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap_fst,
          ← PMF.toMeasure_map _ _ Measurable.of_discrete]
      have h_D_chain : InformationTheory.pmfShannonEntropyReal D =
          InformationTheory.pmfShannonEntropyReal D_tail +
            InformationTheory.condEntropyRVReal (fun ω ↦ head ω.1) (fun ω ↦ tail ω.1) P := by
        have hcomp : (fun ω : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) ↦
            (head ω.1, tail ω.1)) = (⇑splitM) ∘ Prod.fst := rfl
        have h1 : InformationTheory.shannonEntropyRVReal (fun ω ↦ (head ω.1, tail ω.1)) P =
            InformationTheory.pmfShannonEntropyReal D := by
          rw [hcomp, InformationTheory.shannonEntropyRVReal_comp_equiv splitM
              Measurable.of_discrete.aemeasurable,
            InformationTheory.shannonEntropyRVReal_def, hmap_fst,
            InformationTheory.shannonEntropyReal_toMeasure]
        rw [← h1, InformationTheory.shannonEntropyRVReal_prod_eq_right
            Measurable.of_discrete.aemeasurable Measurable.of_discrete.aemeasurable,
          InformationTheory.shannonEntropyRVReal_def, hmap_tail,
          InformationTheory.shannonEntropyReal_toMeasure]
      let p_tail : (Fin m → Bool) → ℝ := fun t ↦ (D_tail t).toReal
      let q : (Fin m → Bool) → ℝ := fun t ↦
        if p_tail t = 0 then 0 else (D (Fin.cons false t)).toReal / p_tail t
      have hp_tail_nn : ∀ t, 0 ≤ p_tail t := fun _ ↦ ENNReal.toReal_nonneg
      have hp_tail_sum : ∑ t : Fin m → Bool, p_tail t = 1 := sum_toReal_eq_one D_tail
      have hptail_eq : ∀ t, p_tail t =
          (D (Fin.cons true t)).toReal + (D (Fin.cons false t)).toReal := fun t ↦ by
        dsimp only [p_tail]; rw [htail_val]
        exact ENNReal.toReal_add (D.apply_ne_top _) (D.apply_ne_top _)
      have hq_mem : ∀ t, 0 ≤ q t ∧ q t ≤ 1 := fun t ↦ by
        dsimp only [q]; split_ifs with ht0
        · exact ⟨le_rfl, zero_le_one⟩
        · have ht_pos : 0 < p_tail t := lt_of_le_of_ne (hp_tail_nn t) (Ne.symm ht0)
          have hle : (D (Fin.cons false t)).toReal ≤ p_tail t := by
            rw [hptail_eq]; linarith [ENNReal.toReal_nonneg (a := D (Fin.cons true t))]
          exact ⟨div_nonneg ENNReal.toReal_nonneg ht_pos.le, (div_le_one ht_pos).mpr hle⟩
      have hq_ab : ∀ ab : (Fin m → Bool) × (Fin m → Bool),
          0 ≤ q ab.1 * q ab.2 ∧ q ab.1 * q ab.2 ≤ 1 := fun ab ↦
        ⟨mul_nonneg (hq_mem ab.1).1 (hq_mem ab.2).1,
          by nlinarith [(hq_mem ab.1).1, (hq_mem ab.1).2, (hq_mem ab.2).1, (hq_mem ab.2).2]⟩
      have hfalse_mul : ∀ t, (D (Fin.cons false t)).toReal = p_tail t * q t := fun t ↦ by
        dsimp only [q]; split_ifs with ht0
        · have hle : (D (Fin.cons false t)).toReal ≤ p_tail t := by
            rw [hptail_eq]; linarith [ENNReal.toReal_nonneg (a := D (Fin.cons true t))]
          have h0 : (D (Fin.cons false t)).toReal = 0 := le_antisymm (hle.trans_eq ht0)
            ENNReal.toReal_nonneg
          simp [h0, ht0]
        · field_simp [ht0]
      have hfalse_UV : ∀ ab : (Fin m → Bool) × (Fin m → Bool),
          (P.map (fun ω ↦ (U ω, V ω))).real {(false, ab)} =
            (P.map (fun ω ↦ (U ω, V ω))).snd.real {ab} * (q ab.1 * q ab.2) := by
        rintro ⟨a', b'⟩
        rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aemeasurable, hmap_V,
          Measure.real, Measure.real, ← Set.singleton_prod_singleton (a := a') (b := b'),
          Measure.prod_prod, ENNReal.toReal_mul,
          D_tail.toMeasure_apply_singleton _ (measurableSet_singleton _),
          D_tail.toMeasure_apply_singleton _ (measurableSet_singleton _),
          prod_toMeasure_map_apply]
        have heq_ab : ∀ a b : Fin (m + 1) → Bool,
            ((U (a, b), V (a, b)) = (false, (a', b'))) ↔
              a = Fin.cons false a' ∧ b = Fin.cons false b' := fun a b ↦ by
          simp only [Prod.ext_iff, U, V, head, tail, Bool.or_eq_false_iff]
          constructor
          · rintro ⟨⟨ha0, hb0⟩, rfl, rfl⟩
            exact ⟨split.injective (Prod.ext ha0 rfl), split.injective (Prod.ext hb0 rfl)⟩
          · rintro ⟨rfl, rfl⟩; simp
        have hsum_single : (∑ a : Fin (m + 1) → Bool, ∑ b : Fin (m + 1) → Bool,
              if (U (a, b), V (a, b)) = (false, (a', b')) then D a * D b else 0).toReal =
            (D (Fin.cons false a')).toReal * (D (Fin.cons false b')).toReal := by
          rw [ENNReal.toReal_sum (fun a _ ↦ ENNReal.sum_ne_top.mpr fun b _ ↦ by
            split_ifs <;> [exact ENNReal.mul_ne_top (D.apply_ne_top a) (D.apply_ne_top b);
              exact ENNReal.zero_ne_top])]
          simp_rw [heq_ab]
          rw [Finset.sum_eq_single (Fin.cons false a')]
          · rw [ENNReal.toReal_sum (fun b _ ↦ by
              split_ifs <;> [exact ENNReal.mul_ne_top (D.apply_ne_top _) (D.apply_ne_top b);
                exact ENNReal.zero_ne_top])]
            rw [Finset.sum_eq_single (Fin.cons false b')]
            · simp [ENNReal.toReal_mul]
            · intro b _ hb; simp [hb]
            · intro h; exact absurd (Finset.mem_univ _) h
          · intro a _ ha
            rw [ENNReal.toReal_sum (fun b _ ↦ by
              split_ifs <;> [exact ENNReal.mul_ne_top (D.apply_ne_top a) (D.apply_ne_top b);
                exact ENNReal.zero_ne_top])]
            exact Finset.sum_eq_zero fun b _ ↦ by simp [ha]
          · intro h; exact absurd (Finset.mem_univ _) h
        rw [hsum_single, hfalse_mul a', hfalse_mul b']
        dsimp only [p_tail]; ring
      have hcond_UV : InformationTheory.condEntropyRVReal U V P =
          ∑ a' : Fin m → Bool, ∑ b' : Fin m → Bool,
            p_tail a' * p_tail b' * Real.binEntropy (q a' * q b') := by
        rw [InformationTheory.condEntropyRVReal_def,
          condEntropyReal_bool_bernoulli _ (fun ab ↦ q ab.1 * q ab.2) hq_ab hfalse_UV,
          Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun a' _ ↦ Finset.sum_congr rfl fun b' _ ↦ ?_
        rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aemeasurable, hmap_V,
          Measure.real, ← Set.singleton_prod_singleton (a := a') (b := b'),
          Measure.prod_prod, ENNReal.toReal_mul,
          D_tail.toMeasure_apply_singleton _ (measurableSet_singleton _),
          D_tail.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      have hfalse_head : ∀ t : Fin m → Bool,
          (P.map (fun ω ↦ (head ω.1, tail ω.1))).real {(false, t)} =
            (P.map (fun ω ↦ (head ω.1, tail ω.1))).snd.real {t} * q t := fun t ↦ by
        rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aemeasurable, hmap_tail, Measure.real, Measure.real,
          D_tail.toMeasure_apply_singleton _ (measurableSet_singleton _),
          show (fun ω : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) ↦
              (head ω.1, tail ω.1)) = split ∘ Prod.fst from rfl,
          ← Measure.map_map Measurable.of_discrete Measurable.of_discrete, hmap_fst,
          Measure.map_apply Measurable.of_discrete (measurableSet_singleton (false, t)),
          show split ⁻¹' ({(false, t)} : Set (Bool × (Fin m → Bool))) =
            {Fin.cons false t} by
              ext c
              rw [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_singleton_iff]
              exact ⟨fun h ↦ (split.left_inv c).symm.trans (congrArg split.symm h),
                fun h ↦ h ▸ Prod.ext rfl (funext fun _ ↦ rfl)⟩,
          D.toMeasure_apply_singleton _ (measurableSet_singleton _), hfalse_mul t]
      have hcond_single : InformationTheory.condEntropyRVReal (fun ω ↦ head ω.1)
          (fun ω ↦ tail ω.1) P = ∑ t : Fin m → Bool, p_tail t * Real.binEntropy (q t) := by
        rw [InformationTheory.condEntropyRVReal_def,
          condEntropyReal_bool_bernoulli _ q hq_mem hfalse_head]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [Measure.snd_map_prodMk₀ Measurable.of_discrete.aemeasurable
            Measurable.of_discrete.aemeasurable, hmap_tail, Measure.real,
          D_tail.toMeasure_apply_singleton _ (measurableSet_singleton _)]
      have hmean_ge : u₀ ≤ ∑ t : Fin m → Bool, p_tail t * q t := by
        have hsum_f : (∑ t : Fin m → Bool, p_tail t * q t) = 1 - coordExpect D 0 := by
          simp_rw [← hfalse_mul]
          rw [one_sub_coordExpect_eq]
          symm
          calc (∑ c : Fin (m + 1) → Bool, if c 0 = false then (D c).toReal else 0)
              = ∑ x : Bool × (Fin m → Bool),
                  if x.1 = false then (D (split.symm x)).toReal else 0 :=
                Fintype.sum_equiv split _ _ fun c ↦ by
                  simp only [Equiv.symm_apply_apply]; rfl
            _ = ∑ b : Bool, ∑ t : Fin m → Bool,
                  if b = false then (D (Fin.cons b t)).toReal else 0 := Fintype.sum_prod_type _
            _ = ∑ t : Fin m → Bool, (D (Fin.cons false t)).toReal := by
                rw [Fintype.sum_bool]; simp
        rw [hsum_f]; exact sub_le_sub_left (hcoord 0) 1
      have hsaw_sum :
          (∑ t : Fin m → Bool, p_tail t * Real.binEntropy (q t)) *
            (Real.binEntropy (u₀ ^ 2) / Real.binEntropy u₀) ≤
          ∑ a' : Fin m → Bool, ∑ b' : Fin m → Bool,
            p_tail a' * p_tail b' * Real.binEntropy (q a' * q b') := by
        have h1 : (∑ t : Fin m → Bool, p_tail t * Real.binEntropy (q t)) *
              (Real.binEntropy (u₀ ^ 2) / Real.binEntropy u₀) ≤
            (∑ a' : Fin m → Bool, p_tail a' * Real.binEntropy (q a')) *
              (∑ b' : Fin m → Bool, p_tail b' * sawinRatio (q b')) :=
          mul_le_mul_of_nonneg_left
            (sawinRatio_expect_ge hq_mem hp_tail_nn hp_tail_sum hu₀_ge hu₀_lt1 hmean_ge)
            (Finset.sum_nonneg fun t _ ↦
              mul_nonneg (hp_tail_nn t) (Real.binEntropy_nonneg (hq_mem t).1 (hq_mem t).2))
        have h2 : (∑ a' : Fin m → Bool, p_tail a' * Real.binEntropy (q a')) *
              (∑ b' : Fin m → Bool, p_tail b' * sawinRatio (q b')) =
            ∑ a' : Fin m → Bool, ∑ b' : Fin m → Bool,
              p_tail a' * p_tail b' *
                ((Real.binEntropy (q a') * sawinRatio (q b') +
                  Real.binEntropy (q b') * sawinRatio (q a')) / 2) := by
          have hS1 : (∑ a' : Fin m → Bool, p_tail a' * Real.binEntropy (q a')) *
              (∑ b' : Fin m → Bool, p_tail b' * sawinRatio (q b')) =
              ∑ a' : Fin m → Bool, ∑ b' : Fin m → Bool,
                p_tail a' * p_tail b' * (Real.binEntropy (q a') * sawinRatio (q b')) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ by ring
          have hS2 : (∑ a' : Fin m → Bool, p_tail a' * Real.binEntropy (q a')) *
              (∑ b' : Fin m → Bool, p_tail b' * sawinRatio (q b')) =
              ∑ a' : Fin m → Bool, ∑ b' : Fin m → Bool,
                p_tail a' * p_tail b' * (Real.binEntropy (q b') * sawinRatio (q a')) := by
            rw [mul_comm, Finset.sum_mul]; refine Finset.sum_congr rfl fun a' _ ↦ ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b' _ ↦ by ring
          calc (∑ a' : Fin m → Bool, p_tail a' * Real.binEntropy (q a')) *
                (∑ b' : Fin m → Bool, p_tail b' * sawinRatio (q b'))
              = ((∑ a' : Fin m → Bool, p_tail a' * Real.binEntropy (q a')) *
                  (∑ b' : Fin m → Bool, p_tail b' * sawinRatio (q b')) +
                 (∑ a' : Fin m → Bool, p_tail a' * Real.binEntropy (q a')) *
                  (∑ b' : Fin m → Bool, p_tail b' * sawinRatio (q b'))) / 2 := by ring
            _ = ((∑ a' : Fin m → Bool, ∑ b' : Fin m → Bool,
                    p_tail a' * p_tail b' * (Real.binEntropy (q a') * sawinRatio (q b'))) +
                 (∑ a' : Fin m → Bool, ∑ b' : Fin m → Bool,
                    p_tail a' * p_tail b' * (Real.binEntropy (q b') * sawinRatio (q a')))) / 2 := by
                  nth_rw 1 [hS1]; rw [hS2]
            _ = _ := by
                  rw [← Finset.sum_add_distrib, Finset.sum_div]
                  refine Finset.sum_congr rfl fun a' _ ↦ ?_
                  rw [← Finset.sum_add_distrib, Finset.sum_div]
                  refine Finset.sum_congr rfl fun b' _ ↦ by ring
        refine h1.trans (h2.trans_le (Finset.sum_le_sum fun a' _ ↦ Finset.sum_le_sum fun b' _ ↦ ?_))
        exact mul_le_mul_of_nonneg_left
          (sawinRatio_submod (hq_mem a').1 (hq_mem a').2 (hq_mem b').1 (hq_mem b').2)
          (mul_nonneg (hp_tail_nn a') (hp_tail_nn b'))
      have hIH_real : InformationTheory.pmfShannonEntropyReal D_tail *
            (Real.binEntropy (u₀ ^ 2) / Real.binEntropy u₀) ≤
          InformationTheory.pmfShannonEntropyReal (orConvPMF D_tail D_tail) := by
        rw [entropy2PMF_def, entropy2PMF_def, div_mul_eq_mul_div] at hIH
        exact (div_le_div_iff_of_pos_right (Real.log_pos (by norm_num))).mp hIH
      have h_real : InformationTheory.pmfShannonEntropyReal D *
            (Real.binEntropy (u₀ ^ 2) / Real.binEntropy u₀) ≤
          InformationTheory.pmfShannonEntropyReal (orConvPMF D D) := by
        rw [h_D_chain, add_mul, h_or_chain]
        refine add_le_add hIH_real ?_
        rw [← hcond_single, ← hcond_UV] at hsaw_sum
        exact hsaw_sum.trans h_dp
      rw [entropy2PMF_def, entropy2PMF_def, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right h_real (Real.log_nonneg (by norm_num))

/-- Theorem 4.8 (`thm:sawin`, adapted from Sawin 2023): if `D` is a distribution on `ι → Bool`
with `∀ i, E[D]_i ≤ p ≤ (3 - √5) / 2`, then for independent `A, B ~ D`,
`H(A ∨ B) ≥ H(A) * h(1 - (1 - p)^2) / h(p)`. -/
theorem sawin_orConvPMF_entropy_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) {p : ℝ} (hp0 : 0 ≤ p) (hp_ub : p ≤ (3 - Real.sqrt 5) / 2)
    (hcoord : ∀ i : ι, coordExpect D i ≤ p) :
    entropy2PMF D * (binEntropy2 (1 - (1 - p) ^ 2) / binEntropy2 p) ≤
      entropy2PMF (orConvPMF D D) := by
  let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let φ : (ι → Bool) ≃ (Fin (Fintype.card ι) → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) e
  let D' : PMF (Fin (Fintype.card ι) → Bool) := D.map (fun c ↦ c ∘ e.symm)
  have hD' : entropy2PMF D' = entropy2PMF D :=
    entropy2PMF_map_of_injective D (f := φ) φ.injective
  have hor' : entropy2PMF (orConvPMF D' D') = entropy2PMF (orConvPMF D D) := by
    rw [← orConvPMF_map_reindex e D]
    exact entropy2PMF_map_of_injective (orConvPMF D D) (f := φ) φ.injective
  have hcoord' : ∀ j : Fin (Fintype.card ι), coordExpect D' j ≤ p := fun j ↦ by
    rw [coordExpect_map_reindex]; exact hcoord (e.symm j)
  rw [← hD', ← hor']
  exact sawin_orConvPMF_entropy_ge_fin (Fintype.card ι) D' hp0 hp_ub hcoord'

/-- Theorem 4.7 (`thm:gilmer`, corrected with `2 ≤ #C`): for any OR-closed code `C` of size at
least `2`, the uniform distribution over `C` has some coordinate with expectation at least
`1/100`. -/
theorem exists_coordExpect_ge_one_div_hundred {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (ι → Bool)} (hC : IsOrClosed C) (hcard : 2 ≤ #C) :
    ∃ i : ι, (1 / 100 : ℝ) ≤ coordExpect (uniformFinsetPMF C (card_pos.mp (by omega))) i := by
  by_contra hall
  push Not at hall
  have hne : C.Nonempty := card_pos.mp (by omega)
  let D := uniformFinsetPMF C hne
  have hp_ub : (1 / 100 : ℝ) ≤ (3 - Real.sqrt 5) / 2 := by
    have hs5 : Real.sqrt 5 ≤ 149 / 50 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    linarith
  have hsaw := sawin_orConvPMF_entropy_ge D (by norm_num) hp_ub (fun i ↦ (hall i).le)
  have hsupp : (orConvPMF D D).support ⊆ (C : Set (ι → Bool)) :=
    orConvPMF_support_subset_of_isOrClosed hC
      (support_uniformFinsetPMF C hne).le (support_uniformFinsetPMF C hne).le
  have hub : entropy2PMF (orConvPMF D D) ≤ Real.logb 2 (#C : ℝ) :=
    entropy2PMF_le_logb_card_of_support_subset (orConvPMF D D) hsupp
  have hD_eq : entropy2PMF D = Real.logb 2 (#C : ℝ) := entropy2PMF_uniformFinsetPMF C hne
  have hC_gt1 : (1 : ℝ) < #C := by exact_mod_cast hcard
  have hH_pos : 0 < entropy2PMF D := by
    rw [hD_eq]; exact Real.logb_pos (by norm_num) hC_gt1
  have hratio_gt1 : 1 < binEntropy2 (1 - (1 - (1 / 100 : ℝ)) ^ 2) / binEntropy2 (1 / 100) := by
    have hp0 : (0 : ℝ) < 1 / 100 := by norm_num
    have hq_eq : 1 - (1 - (1 / 100 : ℝ)) ^ 2 = 199 / 10000 := by norm_num
    have hlt : Real.binEntropy (1 / 100 : ℝ) < Real.binEntropy (199 / 10000) :=
      strictMonoOn_binEntropy_Icc ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
        (by norm_num)
    have hbp : 0 < binEntropy2 (1 / 100) := binEntropy2_pos (by norm_num) (by norm_num)
    rw [hq_eq, one_lt_div hbp, binEntropy2_def, binEntropy2_def]
    exact div_lt_div_of_pos_right hlt (Real.log_pos (by norm_num))
  have hstrict := (lt_mul_iff_one_lt_right hH_pos).mpr hratio_gt1
  linarith

/-- Witness showing `2 ≤ #C` is sharp for Gilmer's theorem (`thm:gilmer`): the OR-closed code
`{0^m}` of size `1` has zero expectation on every coordinate. -/
theorem exists_orClosed_card_one_coordExpect_zero (m : ℕ) :
    let C : Finset (Fin m → Bool) := {fun _ ↦ false}
    IsOrClosed C ∧ #C = 1 ∧
      ∀ i : Fin m, coordExpect (uniformFinsetPMF C (singleton_nonempty _)) i = 0 := by
  refine ⟨?_, card_singleton _, fun i ↦ ?_⟩
  · rw [isOrClosed_iff_zero_mem_and_bitwiseOr]
    refine ⟨mem_singleton_self _, fun a ha b hb ↦ ?_⟩
    rw [mem_singleton.mp ha, mem_singleton.mp hb, bitwiseOr_zero_left]
    exact mem_singleton_self _
  · rw [coordExpect_def]
    refine Finset.sum_eq_zero fun c _ ↦ ?_
    by_cases hc : c = (fun _ ↦ false)
    · subst hc; simp
    · simp [uniformFinsetPMF_apply, hc]

private lemma one_sub_mul_le_one_sub_pow {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ n : ℕ, 1 - (n : ℝ) * p ≤ (1 - p) ^ n
  | 0 => by simp
  | n + 1 => by
    have ih := one_sub_mul_le_one_sub_pow hp0 hp1 n
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    calc 1 - ((n + 1 : ℕ) : ℝ) * p
        = (1 - (n : ℝ) * p) * (1 - p) - (n : ℝ) * p ^ 2 := by push_cast; ring
      _ ≤ (1 - (n : ℝ) * p) * (1 - p) := by
          have : 0 ≤ (n : ℝ) * p ^ 2 := by positivity
          linarith
      _ ≤ (1 - p) ^ n * (1 - p) := mul_le_mul_of_nonneg_right ih h1p
      _ = (1 - p) ^ (n + 1) := (pow_succ (1 - p) n).symm

/-- Corollary 4.9 (`cor:entropy-power`, recursive OR-convolution form): if `max_i E[D]_i ≤ p ≤ 1`
and `1 - (1 - p)^(2^(k - 1)) ≤ (3 - √5) / 2`, then
`H(orIterPMF D k) ≥ H(D) * h(1 - (1 - p)^(2^k)) / h(p)`. -/
theorem entropy_orIterPMF_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcoord : ∀ i : ι, coordExpect D i ≤ p) :
    ∀ k : ℕ, 1 - (1 - p) ^ (2 ^ (k - 1)) ≤ (3 - Real.sqrt 5) / 2 →
      entropy2PMF D * (binEntropy2 (1 - (1 - p) ^ (2 ^ k)) / binEntropy2 p) ≤
        entropy2PMF (orIterPMF D k)
  | 0, _ => by
    rw [orIterPMF_zero, pow_zero, pow_one, sub_sub_cancel]
    by_cases hp : binEntropy2 p = 0
    · rw [hp, div_zero, mul_zero]; exact entropy2PMF_nonneg D
    · rw [div_self hp, mul_one]
  | k + 1, hmid => by
    have h1p0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have h1p1 : 1 - p ≤ 1 := by linarith
    have hk_sub : k - 1 ≤ k := Nat.sub_le k 1
    have hpow_le : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk_sub
    have hpow_ge : (1 - p) ^ (2 ^ k) ≤ (1 - p) ^ (2 ^ (k - 1)) :=
      pow_le_pow_of_le_one h1p0 h1p1 hpow_le
    have hmid_k : 1 - (1 - p) ^ (2 ^ (k - 1)) ≤ (3 - Real.sqrt 5) / 2 := by
      have : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
      rw [this] at hmid; linarith
    have ih := entropy_orIterPMF_ge D hp0 hp1 hcoord k hmid_k
    let q : ℝ := 1 - (1 - p) ^ (2 ^ k)
    have hq0 : 0 ≤ q := sub_nonneg.mpr (pow_le_one₀ h1p0 h1p1)
    have hq_ub : q ≤ (3 - Real.sqrt 5) / 2 := by
      have : (k + 1) - 1 = k := Nat.add_sub_cancel k 1
      rwa [this] at hmid
    have hs5_gt2 : (2 : ℝ) < Real.sqrt 5 :=
      lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg 5) (by rw [Real.sq_sqrt (by norm_num)]; norm_num)
    have hq_lt1 : q < 1 := by linarith
    have hcoord_k : ∀ i : ι, coordExpect (orIterPMF D k) i ≤ q := fun i ↦ by
      rw [coordExpect_orIterPMF]
      have hi1 : 1 - p ≤ 1 - coordExpect D i := sub_le_sub_left (hcoord i) 1
      have hpow : (1 - p) ^ (2 ^ k) ≤ (1 - coordExpect D i) ^ (2 ^ k) :=
        pow_le_pow_left₀ h1p0 hi1 (2 ^ k)
      dsimp only [q]; linarith
    have hsaw := sawin_orConvPMF_entropy_ge (orIterPMF D k) hq0 hq_ub hcoord_k
    have h1q_sq : 1 - (1 - q) ^ 2 = 1 - (1 - p) ^ (2 ^ (k + 1)) := by
      dsimp only [q]; rw [sub_sub_cancel, ← pow_mul, ← pow_succ]
    rw [← orIterPMF_succ D k, h1q_sq] at hsaw
    rcases hp0.eq_or_lt with rfl | hp_pos
    · simp only [binEntropy2_zero, div_zero, mul_zero]; exact entropy2PMF_nonneg _
    · rcases hp1.eq_or_lt with rfl | hp_lt1
      · have h10 : 1 - (1 - (1 : ℝ)) ^ (2 ^ k) = 1 := by simp
        dsimp only [q] at hq_lt1; rw [h10] at hq_lt1; exact absurd hq_lt1 (lt_irrefl 1)
      · have hq_pos : 0 < q := by
          dsimp only [q]; rw [sub_pos]; exact pow_lt_one₀ h1p0 (by linarith) (by positivity)
        have hbp_nn : 0 ≤ binEntropy2 p := binEntropy2_nonneg hp0 hp1
        have hbq_pos : 0 < binEntropy2 q := binEntropy2_pos hq_pos hq_lt1
        have hratio_nn : 0 ≤ binEntropy2 (1 - (1 - p) ^ (2 ^ (k + 1))) / binEntropy2 q :=
          div_nonneg (binEntropy2_nonneg (sub_nonneg.mpr (pow_le_one₀ h1p0 h1p1))
            (by linarith [pow_nonneg h1p0 (2 ^ (k + 1))])) hbq_pos.le
        have hmul := mul_le_mul_of_nonneg_right ih hratio_nn
        calc entropy2PMF D * (binEntropy2 (1 - (1 - p) ^ (2 ^ (k + 1))) / binEntropy2 p)
            = entropy2PMF D * (binEntropy2 q / binEntropy2 p) *
                (binEntropy2 (1 - (1 - p) ^ (2 ^ (k + 1))) / binEntropy2 q) := by
              rw [mul_assoc, mul_comm (binEntropy2 q / binEntropy2 p),
                div_mul_div_cancel₀ hbq_pos.ne']
          _ ≤ entropy2PMF (orIterPMF D k) *
                (binEntropy2 (1 - (1 - p) ^ (2 ^ (k + 1))) / binEntropy2 q) := hmul
          _ ≤ entropy2PMF (orIterPMF D (k + 1)) := hsaw

/-- Corollary 4.9 (`cor:entropy-power`, i.i.d. `2^k`-fold bitwise-OR form):
`H(⋁_{j=1}^{2^k} A_j) ≥ H(D) * h(1 - (1 - p)^(2^k)) / h(p)`. -/
theorem entropy_bitwiseOrFin_iidPMF_ge {ι : Type*} [Fintype ι] [DecidableEq ι]
    (D : PMF (ι → Bool)) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hcoord : ∀ i : ι, coordExpect D i ≤ p)
    (k : ℕ) (hmid : 1 - (1 - p) ^ (2 ^ (k - 1)) ≤ (3 - Real.sqrt 5) / 2) :
    entropy2PMF D * (binEntropy2 (1 - (1 - p) ^ (2 ^ k)) / binEntropy2 p) ≤
      entropy2PMF ((iidPMF D (2 ^ k)).map bitwiseOrFin) := by
  rw [← orIterPMF_eq_map_bitwiseOrFin D k]
  exact entropy_orIterPMF_ge D hp0 hp1 hcoord k hmid

private lemma one_third_lt_binEntropy2_eleven_fiftieths :
    (1 / 3 : ℝ) < binEntropy2 (11 / 50) := by
  have hl1 : 2 * ((50 / 11 : ℝ) - 1) / ((50 / 11 : ℝ) + 1) ≤ Real.log (50 / 11 : ℝ) :=
    InformationTheory.log_ge_two_mul_sub_div_add (by norm_num)
  have hl2 : 2 * ((50 / 39 : ℝ) - 1) / ((50 / 39 : ℝ) + 1) ≤ Real.log (50 / 39 : ℝ) :=
    InformationTheory.log_ge_two_mul_sub_div_add (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have hexp : (2 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    exact (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp
  have hH_gt : (1 : ℝ) / 3 * Real.log 2 < Real.binEntropy (11 / 50 : ℝ) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    have hlog1 : -Real.log (11 / 50 : ℝ) = Real.log (50 / 11 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    have hlog2 : -Real.log (1 - (11 / 50 : ℝ)) = Real.log (50 / 39 : ℝ) := by
      rw [show (1 : ℝ) - 11 / 50 = (50 / 39 : ℝ)⁻¹ by norm_num, Real.log_inv, neg_neg]
    have hcomb : 1 / 3 < (11 / 50 : ℝ) * (2 * (50 / 11 - 1) / (50 / 11 + 1)) +
        (1 - 11 / 50) * (2 * (50 / 39 - 1) / (50 / 39 + 1)) := by norm_num
    calc (1 : ℝ) / 3 * Real.log 2 < 1 / 3 * 1 := mul_lt_mul_of_pos_left hlog2_lt1 (by norm_num)
      _ = 1 / 3 := mul_one _
      _ < (11 / 50 : ℝ) * (2 * (50 / 11 - 1) / (50 / 11 + 1)) +
          (1 - 11 / 50) * (2 * (50 / 39 - 1) / (50 / 39 + 1)) := hcomb
      _ ≤ (11 / 50 : ℝ) * Real.log (50 / 11) + (1 - 11 / 50) * Real.log (50 / 39) :=
          add_le_add (mul_le_mul_of_nonneg_left hl1 (by norm_num))
            (mul_le_mul_of_nonneg_left hl2 (by norm_num))
      _ = (11 / 50 : ℝ) * (-Real.log (11 / 50)) + (1 - 11 / 50) * (-Real.log (1 - 11 / 50)) := by
          rw [hlog1, hlog2]
      _ = _ := by dsimp only; ring
  rw [binEntropy2_def, lt_div_iff₀ (Real.log_pos (by norm_num))]
  exact hH_gt

private lemma binEntropy2_inv_le_logb_div {θ : ℝ} (hθ : 4 ≤ θ) :
    binEntropy2 θ⁻¹ ≤ Real.logb 2 (3 * θ) / θ := by
  have hθ0 : 0 < θ := by linarith
  have h1θ : 0 < 1 - θ⁻¹ := sub_pos.mpr (inv_lt_one_of_one_lt₀ (by linarith))
  have hθ1 : 0 < θ - 1 := by linarith
  have hlog_step : (θ - 1) * (-Real.log (1 - θ⁻¹)) ≤ 1 := by
    have heq : 1 - θ⁻¹ = (1 + (θ - 1)⁻¹)⁻¹ := by field_simp [hθ0.ne', hθ1.ne']; ring
    rw [heq, Real.log_inv, neg_neg]
    have hle : Real.log (1 + (θ - 1)⁻¹) ≤ (θ - 1)⁻¹ := by
      linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + (θ - 1)⁻¹ by positivity)]
    exact (mul_le_mul_of_nonneg_left hle hθ1.le).trans_eq (mul_inv_cancel₀ hθ1.ne')
  have hone_le_log3 : 1 ≤ Real.log 3 := by
    have hexp : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
    exact (Real.le_log_iff_exp_le (by norm_num)).mpr hexp
  have hreal : Real.binEntropy θ⁻¹ ≤ Real.log (3 * θ) / θ := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog_def]
    dsimp only
    rw [Real.log_inv, neg_mul_neg, Real.log_mul (by norm_num) hθ0.ne']
    have hid1 : (1 - θ⁻¹) * (-Real.log (1 - θ⁻¹)) = θ⁻¹ * ((θ - 1) * (-Real.log (1 - θ⁻¹))) := by
      field_simp [hθ0.ne']
    have hid2 : θ⁻¹ * (Real.log 3 + Real.log θ) = (Real.log 3 + Real.log θ) / θ := by ring
    rw [← hid2]
    calc θ⁻¹ * Real.log θ + -(1 - θ⁻¹) * Real.log (1 - θ⁻¹)
        = θ⁻¹ * Real.log θ + θ⁻¹ * ((θ - 1) * (-Real.log (1 - θ⁻¹))) := by
          rw [neg_mul, ← mul_neg, ← hid1]
      _ ≤ θ⁻¹ * Real.log θ + θ⁻¹ * 1 := by
          gcongr
      _ ≤ θ⁻¹ * Real.log θ + θ⁻¹ * Real.log 3 := by gcongr
      _ = θ⁻¹ * (Real.log 3 + Real.log θ) := by ring
  rw [binEntropy2_def, Real.logb, div_div, mul_comm (Real.log 2) θ,
    div_le_div_iff₀ (Real.log_pos (by norm_num)) (mul_pos hθ0 (Real.log_pos (by norm_num)))]
  calc Real.binEntropy θ⁻¹ * (θ * Real.log 2)
      ≤ (Real.log (3 * θ) / θ) * (θ * Real.log 2) :=
        mul_le_mul_of_nonneg_right hreal (mul_nonneg hθ0.le (Real.log_nonneg (by norm_num)))
    _ = Real.log (3 * θ) * Real.log 2 := by field_simp [hθ0.ne']

end SawinAndGilmer

/-! ### Section 3: Entropy Bound for `θ`-Sparse Distributions (§4.3) -/

section ThetaSparse

/-- Lemma 4.12 (`lem:or-closed-sparse-bound`): for an OR-closed code `C` and any `θ ≥ 1`, every
`θ`-sparse distribution `D` supported on `C` satisfies
`H(D) ≤ (3 * log_2(3θ) / θ) * log_2 |C|`. -/
theorem entropy2PMF_le_of_isOrClosed_of_isThetaSparse {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (ι → Bool)} (hC : IsOrClosed C) {θ : ℝ} (hθ : 1 ≤ θ)
    {D : PMF (ι → Bool)} (hsupp : D.support ⊆ (C : Set (ι → Bool)))
    (hsp : IsThetaSparse θ D) :
    entropy2PMF D ≤ (3 * Real.logb 2 (3 * θ) / θ) * Real.logb 2 (#C : ℝ) := by
  have hD_card : entropy2PMF D ≤ Real.logb 2 (#C : ℝ) :=
    entropy2PMF_le_logb_card_of_support_subset D hsupp
  have hC_pos : 0 < #C := by
    obtain ⟨c, hc⟩ := D.support_nonempty; exact card_pos.mpr ⟨c, hsupp hc⟩
  have hlogC_nn : 0 ≤ Real.logb 2 (#C : ℝ) :=
    Real.logb_nonneg (by norm_num) (Nat.one_le_cast.mpr hC_pos)
  by_cases hθ4 : θ < 4
  · have hlog3_gt : (4 / 3 : ℝ) < Real.logb 2 3 := by
      have hp1 : (2 : ℝ) ^ 4 < 3 ^ 3 := by norm_num
      have hlog : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 : ℝ) ^ 3) :=
        Real.log_lt_log (by positivity) hp1
      rw [Real.log_pow, Real.log_pow] at hlog
      push_cast at hlog
      rw [Real.logb, lt_div_iff₀ (Real.log_pos (by norm_num))]
      linarith
    have hlog3θ : Real.logb 2 3 ≤ Real.logb 2 (3 * θ) :=
      Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by linarith)
    have hcoeff : 1 ≤ 3 * Real.logb 2 (3 * θ) / θ := by
      rw [one_le_div (by linarith)]; linarith
    exact hD_card.trans (le_mul_of_one_le_left hlogC_nn hcoeff)
  · push Not at hθ4
    let p : ℝ := θ⁻¹
    let k : ℕ := Nat.log 2 (Nat.floor θ) - 1
    let N : ℕ := 2 ^ k
    have hfl_ge4 : 4 ≤ Nat.floor θ := Nat.le_floor hθ4
    have hlog_ge2 : 2 ≤ Nat.log 2 (Nat.floor θ) :=
      Nat.le_log_of_pow_le (by norm_num) hfl_ge4
    have hk_ge1 : 1 ≤ k := by dsimp only [k]; omega
    have hk1_eq : k + 1 = Nat.log 2 (Nat.floor θ) := by dsimp only [k]; omega
    have hk2_eq : k + 2 = Nat.log 2 (Nat.floor θ) + 1 := by dsimp only [k]; omega
    have h2N_le : (2 * N : ℝ) ≤ θ := by
      have h1 : 2 ^ (k + 1) ≤ Nat.floor θ := hk1_eq ▸ Nat.pow_log_le_self 2 (by omega)
      have h2 : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (Nat.floor θ : ℝ) := by exact_mod_cast h1
      have h3 : (Nat.floor θ : ℝ) ≤ θ := Nat.floor_le (by linarith)
      have h4 : (2 * N : ℝ) = ((2 ^ (k + 1) : ℕ) : ℝ) := by
        dsimp only [N]; push_cast; rw [pow_succ']
      linarith
    have hθ_lt4N : θ < 4 * N := by
      have h1 : Nat.floor θ < 2 ^ (k + 2) := hk2_eq ▸ Nat.lt_pow_succ_log_self (by norm_num) _
      have h2 : (Nat.floor θ + 1 : ℕ) ≤ 2 ^ (k + 2) := h1
      have h3 : ((Nat.floor θ + 1 : ℕ) : ℝ) ≤ ((2 ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast h2
      have h4 : θ < (Nat.floor θ : ℝ) + 1 := Nat.lt_floor_add_one θ
      have h5 : (4 * N : ℝ) = (2 : ℝ) ^ (k + 2) := by
        dsimp only [N]; push_cast; rw [pow_add]; ring
      push_cast at h3; linarith
    have hp0 : 0 < p := inv_pos.mpr (by linarith)
    have hp_lt1 : p < 1 := by
      dsimp only [p]; rw [inv_lt_one_iff₀]; exact Or.inr (by linarith)
    have hp1 : p ≤ 1 := hp_lt1.le
    have hpN_le : p * (N : ℝ) ≤ 1 / 2 := by
      rw [show p = θ⁻¹ from rfl, inv_mul_le_iff₀ (by linarith)]; linarith
    have hpN_gt : 1 / 4 < p * (N : ℝ) := by
      rw [show p = θ⁻¹ from rfl, lt_inv_mul_iff₀ (by linarith)]; linarith
    have hpow_half : (2 ^ (k - 1) : ℝ) = (N : ℝ) / 2 := by
      have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hk_ge1]
      dsimp only [N]; rw [h1]; push_cast; ring
    have hber_mid : 1 - (1 - p) ^ (2 ^ (k - 1)) ≤ (3 - Real.sqrt 5) / 2 := by
      have hber := one_sub_mul_le_one_sub_pow hp0.le hp1 (2 ^ (k - 1))
      have hmul : (2 ^ (k - 1) : ℕ) * p = p * ((N : ℝ) / 2) := by
        push_cast; rw [hpow_half]; ring
      have hs5 : Real.sqrt 5 ≤ 5 / 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
      linarith
    have hber_ub : 1 - (1 - p) ^ N ≤ 1 / 2 := by
      have hber := one_sub_mul_le_one_sub_pow hp0.le hp1 N
      have : (N : ℝ) * p = p * N := mul_comm _ _
      linarith
    have hexp_lt : Real.exp (-p * (N : ℝ)) < 78 / 100 := by
      have h4 : Real.exp (-1) < (78 / 100 : ℝ) ^ 4 := by
        have he1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
        have hinv : (Real.exp 1)⁻¹ < (2.7182818283 : ℝ)⁻¹ :=
          inv_strictAnti₀ (by norm_num) he1
        rw [Real.exp_neg]
        exact hinv.trans (by norm_num)
      have h_quarter : Real.exp (-1 / 4) < 78 / 100 := by
        refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
        rw [← Real.exp_nat_mul, show (4 : ℕ) * (-1 / 4 : ℝ) = -1 by norm_num]
        exact h4
      exact (Real.exp_lt_exp.mpr (by linarith)).trans h_quarter
    have hber_lb : (11 / 50 : ℝ) < 1 - (1 - p) ^ N := by
      have h1p : (1 - p) ^ N ≤ Real.exp (-p * (N : ℝ)) := by
        have h0 : 0 ≤ 1 - p := sub_nonneg.mpr hp1
        have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
        calc (1 - p) ^ N ≤ (Real.exp (-p)) ^ N := pow_le_pow_left₀ h0 h1 N
          _ = Real.exp ((N : ℝ) * (-p)) := (Real.exp_nat_mul (-p) N).symm
          _ = Real.exp (-p * (N : ℝ)) := by ring_nf
      linarith
    have hber_nn : 0 ≤ 1 - (1 - p) ^ N :=
      sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith))
    have hnum_gt : (1 / 3 : ℝ) < binEntropy2 (1 - (1 - p) ^ N) := by
      have hlt : Real.binEntropy (11 / 50 : ℝ) < Real.binEntropy (1 - (1 - p) ^ N) :=
        strictMonoOn_binEntropy_Icc ⟨by norm_num, by norm_num⟩ ⟨hber_nn, hber_ub⟩ hber_lb
      refine one_third_lt_binEntropy2_eleven_fiftieths.trans ?_
      rw [binEntropy2_def, binEntropy2_def]
      exact div_lt_div_of_pos_right hlt (Real.log_pos (by norm_num))
    have hden_ub : binEntropy2 p ≤ Real.logb 2 (3 * θ) / θ := binEntropy2_inv_le_logb_div hθ4
    have hden_pos : 0 < binEntropy2 p := binEntropy2_pos hp0 hp_lt1
    have hlog3θ_pos0 : 0 < Real.logb 2 (3 * θ) := Real.logb_pos (by norm_num) (by linarith)
    have hlog3θ_pos : 0 < Real.logb 2 (3 * θ) / θ := div_pos hlog3θ_pos0 (by linarith)
    have hratio_ge :
        θ / (3 * Real.logb 2 (3 * θ)) ≤ binEntropy2 (1 - (1 - p) ^ N) / binEntropy2 p := by
      calc θ / (3 * Real.logb 2 (3 * θ))
          = (1 / 3) / (Real.logb 2 (3 * θ) / θ) := by
            field_simp [hlog3θ_pos0.ne', show θ ≠ 0 by linarith]
        _ ≤ (1 / 3) / binEntropy2 p :=
            div_le_div_of_nonneg_left (by norm_num) hden_pos hden_ub
        _ ≤ binEntropy2 (1 - (1 - p) ^ N) / binEntropy2 p :=
            div_le_div_of_nonneg_right hnum_gt.le hden_pos.le
    have hor_ent := entropy_orIterPMF_ge D hp0.le hp1 (fun i ↦ hsp i) k hber_mid
    have hor_supp : (orIterPMF D k).support ⊆ (C : Set (ι → Bool)) :=
      orIterPMF_support_subset_of_isOrClosed hC hsupp k
    have hor_ub : entropy2PMF (orIterPMF D k) ≤ Real.logb 2 (#C : ℝ) :=
      entropy2PMF_le_logb_card_of_support_subset (orIterPMF D k) hor_supp
    have hprod_le : entropy2PMF D * (θ / (3 * Real.logb 2 (3 * θ))) ≤ Real.logb 2 (#C : ℝ) := by
      have h1 : entropy2PMF D * (θ / (3 * Real.logb 2 (3 * θ))) ≤
          entropy2PMF D * (binEntropy2 (1 - (1 - p) ^ (2 ^ k)) / binEntropy2 p) :=
        mul_le_mul_of_nonneg_left hratio_ge (entropy2PMF_nonneg D)
      exact h1.trans (hor_ent.trans hor_ub)
    have hcoeff_pos : 0 < 3 * Real.logb 2 (3 * θ) / θ :=
      div_pos (mul_pos (by norm_num) hlog3θ_pos0) (by linarith)
    have hid_prod :
        (θ / (3 * Real.logb 2 (3 * θ))) * (3 * Real.logb 2 (3 * θ) / θ) = 1 := by
      have hθ_ne : θ ≠ 0 := by linarith
      rw [div_mul_div_comm, mul_comm θ (3 * Real.logb 2 (3 * θ)),
        div_self (mul_ne_zero (mul_ne_zero (by norm_num) hlog3θ_pos0.ne') hθ_ne)]
    calc entropy2PMF D
        = entropy2PMF D * (θ / (3 * Real.logb 2 (3 * θ))) * (3 * Real.logb 2 (3 * θ) / θ) := by
          rw [mul_assoc, hid_prod, mul_one]
      _ ≤ Real.logb 2 (#C : ℝ) * (3 * Real.logb 2 (3 * θ) / θ) :=
          mul_le_mul_of_nonneg_right hprod_le hcoeff_pos.le
      _ = (3 * Real.logb 2 (3 * θ) / θ) * Real.logb 2 (#C : ℝ) := mul_comm _ _

/-- Upper bound `H(C, θ) = (3 log_2(3θ) / θ) * NRD(C) * log_2(m + 1)` on the entropy of any
`θ`-sparse distribution over `C` (`cor:entropy-Karger`). -/
@[expose] noncomputable def thetaEntropyBound {ι : Type*} [Fintype ι] (C : Finset (ι → Bool))
    (θ : ℝ) : ℝ :=
  3 * Real.logb 2 (3 * θ) / θ * (nrdCode C : ℝ) * Real.logb 2 (Fintype.card ι + 1)

theorem thetaEntropyBound_def {ι : Type*} [Fintype ι] (C : Finset (ι → Bool)) (θ : ℝ) :
    thetaEntropyBound C θ =
      3 * Real.logb 2 (3 * θ) / θ * (nrdCode C : ℝ) * Real.logb 2 (Fintype.card ι + 1) := rfl

theorem thetaEntropyBound_nonneg {ι : Type*} [Fintype ι] (C : Finset (ι → Bool)) {θ : ℝ}
    (hθ : 1 ≤ θ) : 0 ≤ thetaEntropyBound C θ := by
  rw [thetaEntropyBound_def]
  have h1 : 0 ≤ Real.logb 2 (3 * θ) := Real.logb_nonneg (by norm_num) (by linarith)
  have h2 : 0 ≤ Real.logb 2 ((Fintype.card ι : ℝ) + 1) :=
    Real.logb_nonneg (by norm_num) (by linarith [show (0 : ℝ) ≤ Fintype.card ι by positivity])
  have hθ0 : 0 ≤ θ := by linarith
  positivity

/-- Corollary 4.13 (`cor:entropy-Karger`): for any code `C`, `θ ≥ 1`, and `θ`-sparse
distribution `D` supported on `C`, `H(D) ≤ H(C, θ) = (3 log_2(3θ) / θ) * NRD(C) * log_2(m + 1)`. -/
theorem entropy2PMF_le_thetaEntropyBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Finset (ι → Bool)} {θ : ℝ} (hθ : 1 ≤ θ) {D : PMF (ι → Bool)}
    (hsupp : D.support ⊆ (C : Set (ι → Bool))) (hsp : IsThetaSparse θ D) :
    entropy2PMF D ≤ thetaEntropyBound C θ := by
  have hsupp_or : D.support ⊆ (orSpan C : Set (ι → Bool)) :=
    hsupp.trans (coe_subset.mpr (subset_orSpan C))
  have h1 := entropy2PMF_le_of_isOrClosed_of_isThetaSparse (isOrClosed_orSpan C) hθ hsupp_or hsp
  have hcard : (#(orSpan C) : ℝ) ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ nrdCode C := by
    exact_mod_cast card_orSpan_le_pow C
  have hlog : Real.logb 2 (#(orSpan C) : ℝ) ≤
      (nrdCode C : ℝ) * Real.logb 2 (Fintype.card ι + 1) := by
    have hpos : (0 : ℝ) < #(orSpan C) :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨_, zero_mem_orSpan C⟩)
    calc Real.logb 2 (#(orSpan C) : ℝ)
        ≤ Real.logb 2 (((Fintype.card ι + 1 : ℕ) : ℝ) ^ nrdCode C) :=
          Real.logb_le_logb_of_le (by norm_num) hpos hcard
      _ = (nrdCode C : ℝ) * Real.logb 2 (Fintype.card ι + 1) := by
          rw [Real.logb_pow]; push_cast; rfl
  have hcoeff_nn : 0 ≤ 3 * Real.logb 2 (3 * θ) / θ := by
    have hlog3θ : 0 ≤ Real.logb 2 (3 * θ) := Real.logb_nonneg (by norm_num) (by linarith)
    have hθ0 : 0 ≤ θ := by linarith
    positivity
  rw [thetaEntropyBound_def]
  calc entropy2PMF D ≤ 3 * Real.logb 2 (3 * θ) / θ * Real.logb 2 (#(orSpan C) : ℝ) := h1
    _ ≤ 3 * Real.logb 2 (3 * θ) / θ * ((nrdCode C : ℝ) * Real.logb 2 (Fintype.card ι + 1)) :=
        mul_le_mul_of_nonneg_left hlog hcoeff_nn
    _ = 3 * Real.logb 2 (3 * θ) / θ * (nrdCode C : ℝ) * Real.logb 2 (Fintype.card ι + 1) := by
        ring

end ThetaSparse

end Papers.arxiv_2411_03451
