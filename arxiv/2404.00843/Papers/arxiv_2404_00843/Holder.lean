module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melvyn B. Nathanson, "Landau's converse to
   H\" older's inequality", arXiv:2404.00843, https://arxiv.org/abs/2404.00843. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.PNat.Basic

import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Finite and Infinite Hölder Inequalities and the Finite Converse

This module formalizes the finite Young sum inequality, the finite and infinite Hölder
inequalities, the equivalence between the finite and infinite forms, and the converse to the
finite Hölder inequality from Melvyn B. Nathanson's *Landau's converse to Hölder's inequality*
(`arXiv:2404.00843`), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2404_00843.finite_young_sum_le`: Summed Young inequality for positive finite
  vectors via concavity of `Real.log`.
* `Papers.arxiv_2404_00843.finite_holder_inequality`: Finite Hölder inequality for positive
  vectors, deduced from `finite_young_sum_le` by normalization.
* `Papers.arxiv_2404_00843.infinite_holder_of_finite_holder`: Deduction of the infinite
  `ℓ^p`/`ℓ^q` Hölder inequality over any `RCLike` scalar field from the finite case.
* `Papers.arxiv_2404_00843.infinite_holder_inequality`: Infinite Hölder inequality in
  `lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p)`.
* `Papers.arxiv_2404_00843.finite_holder_of_infinite_holder`: Deduction of the finite Hölder
  inequality from the infinite case via zero-padding into `lp`.
* `Papers.arxiv_2404_00843.finite_holder_iff_infinite_holder`: Logical equivalence of the
  finite and infinite Hölder inequalities.
* `Papers.arxiv_2404_00843.finite_holder_converse`: Converse to the finite Hölder inequality.
* `Papers.arxiv_2404_00843.holder_nonvacuity_witness`: Concrete `Fin 2 → ℝ` and `lp` witness
  verifying joint satisfiability of the hypotheses.

## Source correspondence

* Section 1 of `arXiv:2404.00843`: `finite_young_sum_le`, `finite_holder_inequality`,
  `infinite_holder_of_finite_holder`, `infinite_holder_inequality`,
  `finite_holder_of_infinite_holder`, and `finite_holder_iff_infinite_holder`.
* Section 3 of `arXiv:2404.00843`: `finite_holder_converse`.
-/

public section

namespace Papers.arxiv_2404_00843

open scoped ENNReal

/-- Summed Young inequality for positive finite vectors, proved by concavity of `Real.log` on
`(0, ∞)` and exponentiation. -/
theorem finite_young_sum_le {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ∑ i, x i * y i ≤ (1 / p) * ∑ i, x i ^ p + (1 / q) * ∑ i, y i ^ q := by
  have h1 : (1 : ℝ) / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  have hpoint : ∀ i : Fin n, x i * y i ≤ (1 / p) * x i ^ p + (1 / q) * y i ^ q := by
    intro i
    have hxp : 0 < x i ^ p := Real.rpow_pos_of_pos (hx i) p
    have hyq : 0 < y i ^ q := Real.rpow_pos_of_pos (hy i) q
    have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hxp hyq
      hpq.one_div_nonneg hpq.symm.one_div_nonneg h1
    simp only [smul_eq_mul] at hlog
    have hlog_lhs :
        (1 / p) * Real.log (x i ^ p) + (1 / q) * Real.log (y i ^ q) =
          Real.log (x i * y i) := by
      rw [Real.log_rpow (hx i) p, Real.log_rpow (hy i) q,
        Real.log_mul (hx i).ne' (hy i).ne']
      have hp0 : p ≠ 0 := hpq.ne_zero
      have hq0 : q ≠ 0 := hpq.symm.ne_zero
      field_simp
    have hsum_pos : 0 < (1 / p) * x i ^ p + (1 / q) * y i ^ q :=
      add_pos (mul_pos hpq.one_div_pos hxp) (mul_pos hpq.symm.one_div_pos hyq)
    rw [hlog_lhs] at hlog
    have hexp := Real.exp_le_exp.mpr hlog
    rwa [Real.exp_log (mul_pos (hx i) (hy i)), Real.exp_log hsum_pos] at hexp
  calc
    ∑ i, x i * y i ≤ ∑ i, ((1 / p) * x i ^ p + (1 / q) * y i ^ q) :=
      Finset.sum_le_sum fun i _ ↦ hpoint i
    _ = (1 / p) * ∑ i, x i ^ p + (1 / q) * ∑ i, y i ^ q := by
      rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

/-- Finite Hölder inequality for positive real vectors, deduced from `finite_young_sum_le` by
normalizing each vector by its `p`-norm or `q`-norm. -/
theorem finite_holder_inequality {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ∑ i, x i * y i ≤ (∑ i, x i ^ p) ^ (1 / p) * (∑ i, y i ^ q) ^ (1 / q) := by
  rcases n with _ | m
  · simp [hpq.inv_ne_zero]
  set Sx : ℝ := ∑ i, x i ^ p
  set Sy : ℝ := ∑ i, y i ^ q
  have hSx : 0 < Sx :=
    Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hx i) p) Finset.univ_nonempty
  have hSy : 0 < Sy :=
    Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hy i) q) Finset.univ_nonempty
  set X : ℝ := Sx ^ (1 / p)
  set Y : ℝ := Sy ^ (1 / q)
  have hX : 0 < X := Real.rpow_pos_of_pos hSx (1 / p)
  have hY : 0 < Y := Real.rpow_pos_of_pos hSy (1 / q)
  have hXp : X ^ p = Sx := by
    dsimp [X]
    rw [← Real.rpow_mul hSx.le, one_div_mul_cancel hpq.ne_zero, Real.rpow_one]
  have hYq : Y ^ q = Sy := by
    dsimp [Y]
    rw [← Real.rpow_mul hSy.le, one_div_mul_cancel hpq.symm.ne_zero, Real.rpow_one]
  have hx' : ∀ i, 0 < x i / X := fun i ↦ div_pos (hx i) hX
  have hy' : ∀ i, 0 < y i / Y := fun i ↦ div_pos (hy i) hY
  have hyoung := finite_young_sum_le hpq hx' hy'
  have hnorm_x : ∑ i, (x i / X) ^ p = 1 := by
    calc
      ∑ i, (x i / X) ^ p = ∑ i, x i ^ p / X ^ p := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Real.div_rpow (hx i).le hX.le p
      _ = Sx / X ^ p := (Finset.sum_div _ _ _).symm
      _ = Sx / Sx := by rw [hXp]
      _ = 1 := div_self hSx.ne'
  have hnorm_y : ∑ i, (y i / Y) ^ q = 1 := by
    calc
      ∑ i, (y i / Y) ^ q = ∑ i, y i ^ q / Y ^ q := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        exact Real.div_rpow (hy i).le hY.le q
      _ = Sy / Y ^ q := (Finset.sum_div _ _ _).symm
      _ = Sy / Sy := by rw [hYq]
      _ = 1 := div_self hSy.ne'
  have hsum_div : (∑ i, x i * y i) / (X * Y) ≤ 1 := by
    calc
      (∑ i, x i * y i) / (X * Y) = ∑ i, (x i / X) * (y i / Y) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      _ ≤ (1 / p) * ∑ i, (x i / X) ^ p + (1 / q) * ∑ i, (y i / Y) ^ q := hyoung
      _ = 1 / p + 1 / q := by rw [hnorm_x, hnorm_y, mul_one, mul_one]
      _ = 1 := by simpa using hpq.one_div_add_one_div
  exact (div_le_one (mul_pos hX hY)).mp hsum_div

/-- Helper embedding a finite vector `Fin n → ℝ` into `lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p)`
by zero-padding indices beyond `n`. -/
private noncomputable def finToLp {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ) :
    lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p) where
  val := fun i ↦ if h : (i : ℕ) - 1 < n then x ⟨(i : ℕ) - 1, h⟩ else 0
  property := by
    change Memℓp (fun i : ℕ+ ↦ if h : (i : ℕ) - 1 < n then x ⟨(i : ℕ) - 1, h⟩ else 0)
      (ENNReal.ofReal p)
    have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
    have hp_pos : 0 < (ENNReal.ofReal p).toReal := hp_toReal.symm ▸ hp
    rw [memℓp_gen_iff hp_pos, hp_toReal]
    let eFin : Fin n ↪ ℕ+ :=
      ⟨fun k ↦ ⟨k.1 + 1, Nat.succ_pos k.1⟩, fun a b hab ↦
        Fin.ext (Nat.succ.inj (congrArg PNat.val hab))⟩
    refine summable_of_ne_finset_zero (s := Finset.univ.map eFin) fun i hi ↦ ?_
    have hnot : ¬ (i : ℕ) - 1 < n := by
      intro hlt
      apply hi
      refine Finset.mem_map.mpr ⟨⟨(i : ℕ) - 1, hlt⟩, Finset.mem_univ _, ?_⟩
      exact Subtype.ext (Nat.sub_add_cancel i.pos)
    simp [hnot, hp.ne']

private lemma finToLp_apply_succ {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ) (k : Fin n) :
    finToLp hp x ⟨k.1 + 1, Nat.succ_pos k.1⟩ = x k := by
  change (if h : (k.1 + 1 : ℕ) - 1 < n then x ⟨(k.1 + 1) - 1, h⟩ else 0) = x k
  simp [k.isLt]

private lemma finToLp_eq_zero_of_not_mem {n : ℕ} {p : ℝ} (hp : 0 < p) (x : Fin n → ℝ)
    {i : ℕ+} (hi : n < (i : ℕ)) : finToLp hp x i = 0 := by
  have hnot : ¬ (i : ℕ) - 1 < n := by omega
  change (if h : (i : ℕ) - 1 < n then x ⟨(i : ℕ) - 1, h⟩ else 0) = 0
  exact dite_eq_right hnot

private lemma norm_finToLp {n : ℕ} {p : ℝ} (hp : 0 < p) {x : Fin n → ℝ}
    (hx : ∀ i, 0 < x i) :
    ‖finToLp hp x‖ = (∑ i, x i ^ p) ^ (1 / p) := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hp.le
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := hp_toReal.symm ▸ hp
  rw [lp.norm_eq_tsum_rpow hp_pos, hp_toReal]
  let eFin : Fin n ↪ ℕ+ :=
    ⟨fun k ↦ ⟨k.1 + 1, Nat.succ_pos k.1⟩, fun a b hab ↦
      Fin.ext (Nat.succ.inj (congrArg PNat.val hab))⟩
  have hsum : ∑' i : ℕ+, ‖finToLp hp x i‖ ^ p = ∑ k : Fin n, x k ^ p := by
    rw [tsum_eq_sum (s := Finset.univ.map eFin)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ‖finToLp hp x ⟨k.1 + 1, Nat.succ_pos k.1⟩‖ ^ p = x k ^ p
      rw [finToLp_apply_succ, Real.norm_of_nonneg (hx k).le]
    · intro i hi
      have hgt : n < (i : ℕ) := by
        by_contra hle
        have hlt : (i : ℕ) - 1 < n := by
          have := i.pos
          omega
        apply hi
        refine Finset.mem_map.mpr ⟨⟨(i : ℕ) - 1, hlt⟩, Finset.mem_univ _, ?_⟩
        exact Subtype.ext (Nat.sub_add_cancel i.pos)
      rw [finToLp_eq_zero_of_not_mem hp x hgt, norm_zero, Real.zero_rpow hp.ne']
  rw [hsum]

private lemma infinite_holder_of_finite_holder_aux
    (hfin : ∀ {n : ℕ} {p q : ℝ}, p.HolderConjugate q → ∀ {x y : Fin n → ℝ},
      (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      ∑ i, x i * y i ≤ (∑ i, x i ^ p) ^ (1 / p) * (∑ i, y i ^ q) ^ (1 / q))
    {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ} (hpq : p.HolderConjugate q)
    (x : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (y : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    Memℓp (fun i ↦ x i * y i) 1 ∧ ∑' i : ℕ+, ‖x i * y i‖ ≤ ‖x‖ * ‖y‖ := by
  have hp_toReal : (ENNReal.ofReal p).toReal = p := ENNReal.toReal_ofReal hpq.nonneg
  have hq_toReal : (ENNReal.ofReal q).toReal = q := ENNReal.toReal_ofReal hpq.symm.nonneg
  have hp_pos : 0 < (ENNReal.ofReal p).toReal := hp_toReal.symm ▸ hpq.pos
  have hq_pos : 0 < (ENNReal.ofReal q).toReal := hq_toReal.symm ▸ hpq.symm.pos
  have hx_sum : Summable (fun i : ℕ+ ↦ ‖x i‖ ^ p) := by
    simpa [hp_toReal] using (lp.memℓp x).summable hp_pos
  have hy_sum : Summable (fun i : ℕ+ ↦ ‖y i‖ ^ q) := by
    simpa [hq_toReal] using (lp.memℓp y).summable hq_pos
  have hx_norm : ‖x‖ = (∑' i : ℕ+, ‖x i‖ ^ p) ^ (1 / p) := by
    simpa [hp_toReal] using lp.norm_eq_tsum_rpow hp_pos x
  have hy_norm : ‖y‖ = (∑' i : ℕ+, ‖y i‖ ^ q) ^ (1 / q) := by
    simpa [hq_toReal] using lp.norm_eq_tsum_rpow hq_pos y
  have hfinite : ∀ s : Finset ℕ+, ∑ i ∈ s, ‖x i * y i‖ ≤ ‖x‖ * ‖y‖ := by
    intro s
    classical
    let s₀ : Finset ℕ+ := s.filter (fun i ↦ x i ≠ 0 ∧ y i ≠ 0)
    have hfilter : ∑ i ∈ s, ‖x i * y i‖ = ∑ i ∈ s₀, ‖x i‖ * ‖y i‖ := by
      calc
        ∑ i ∈ s, ‖x i * y i‖ = ∑ i ∈ s₀, ‖x i * y i‖ := by
          refine (Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_).symm
          simp only [Finset.mem_filter, not_and, not_not] at hi
          by_cases hx0 : x i = 0
          · simp [hx0]
          · simp [hi ‹_› hx0]
        _ = ∑ i ∈ s₀, ‖x i‖ * ‖y i‖ := Finset.sum_congr rfl fun i _ ↦ norm_mul (x i) (y i)
    let e : Fin (Fintype.card s₀) ≃ s₀ := (Fintype.equivFin s₀).symm
    let a : Fin (Fintype.card s₀) → ℝ := fun k ↦ ‖x (e k)‖
    let b : Fin (Fintype.card s₀) → ℝ := fun k ↦ ‖y (e k)‖
    have ha : ∀ k, 0 < a k := fun k ↦ by
      have hk : (e k).1 ∈ s₀ := (e k).2
      simp only [s₀, Finset.mem_filter] at hk
      exact norm_pos_iff.mpr hk.2.1
    have hb : ∀ k, 0 < b k := fun k ↦ by
      have hk : (e k).1 ∈ s₀ := (e k).2
      simp only [s₀, Finset.mem_filter] at hk
      exact norm_pos_iff.mpr hk.2.2
    have hbound := hfin hpq ha hb
    have hsum_ab : ∑ k, a k * b k = ∑ i ∈ s₀, ‖x i‖ * ‖y i‖ := by
      rw [← Finset.sum_coe_sort s₀ (fun i ↦ ‖x i‖ * ‖y i‖)]
      exact Equiv.sum_comp e (fun i : s₀ ↦ ‖x i‖ * ‖y i‖)
    have hsum_a : ∑ k, a k ^ p = ∑ i ∈ s₀, ‖x i‖ ^ p := by
      rw [← Finset.sum_coe_sort s₀ (fun i ↦ ‖x i‖ ^ p)]
      exact Equiv.sum_comp e (fun i : s₀ ↦ ‖x i‖ ^ p)
    have hsum_b : ∑ k, b k ^ q = ∑ i ∈ s₀, ‖y i‖ ^ q := by
      rw [← Finset.sum_coe_sort s₀ (fun i ↦ ‖y i‖ ^ q)]
      exact Equiv.sum_comp e (fun i : s₀ ↦ ‖y i‖ ^ q)
    rw [hfilter, ← hsum_ab]
    refine hbound.trans ?_
    rw [hsum_a, hsum_b, hx_norm, hy_norm]
    have hle_x : (∑ i ∈ s₀, ‖x i‖ ^ p) ^ (1 / p) ≤ (∑' i : ℕ+, ‖x i‖ ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (hx_sum.sum_le_tsum s₀ (fun _ _ ↦ by positivity)) hpq.one_div_nonneg
    have hle_y : (∑ i ∈ s₀, ‖y i‖ ^ q) ^ (1 / q) ≤ (∑' i : ℕ+, ‖y i‖ ^ q) ^ (1 / q) :=
      Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ by positivity)
        (hy_sum.sum_le_tsum s₀ (fun _ _ ↦ by positivity)) hpq.symm.one_div_nonneg
    exact mul_le_mul hle_x hle_y (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity) _)
      (Real.rpow_nonneg (tsum_nonneg fun _ ↦ by positivity) _)
  have hmem : Memℓp (fun i ↦ x i * y i) 1 := by
    refine memℓp_gen' (C := ‖x‖ * ‖y‖) fun s ↦ ?_
    simpa only [ENNReal.toReal_one, Real.rpow_one] using hfinite s
  refine ⟨hmem, Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hfinite⟩

private lemma finite_holder_of_infinite_holder_aux
    (hinf : ∀ {p q : ℝ}, p.HolderConjugate q →
      ∀ (x : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p))
        (y : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q)),
      Memℓp (fun i ↦ x i * y i) 1 ∧ ∑' i : ℕ+, ‖x i * y i‖ ≤ ‖x‖ * ‖y‖)
    {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ∑ i, x i * y i ≤ (∑ i, x i ^ p) ^ (1 / p) * (∑ i, y i ^ q) ^ (1 / q) := by
  let Xlp := finToLp hpq.pos x
  let Ylp := finToLp hpq.symm.pos y
  have h := (hinf hpq Xlp Ylp).2
  let eFin : Fin n ↪ ℕ+ :=
    ⟨fun k ↦ ⟨k.1 + 1, Nat.succ_pos k.1⟩, fun a b hab ↦
      Fin.ext (Nat.succ.inj (congrArg PNat.val hab))⟩
  have hsum_prod : ∑' i : ℕ+, ‖Xlp i * Ylp i‖ = ∑ k : Fin n, x k * y k := by
    rw [tsum_eq_sum (s := Finset.univ.map eFin)]
    · rw [Finset.sum_map]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change ‖finToLp hpq.pos x ⟨k.1 + 1, Nat.succ_pos k.1⟩ *
        finToLp hpq.symm.pos y ⟨k.1 + 1, Nat.succ_pos k.1⟩‖ = x k * y k
      rw [finToLp_apply_succ, finToLp_apply_succ, Real.norm_of_nonneg (mul_pos (hx k) (hy k)).le]
    · intro i hi
      have hgt : n < (i : ℕ) := by
        by_contra hle
        have hlt : (i : ℕ) - 1 < n := by
          have := i.pos
          omega
        apply hi
        refine Finset.mem_map.mpr ⟨⟨(i : ℕ) - 1, hlt⟩, Finset.mem_univ _, ?_⟩
        exact Subtype.ext (Nat.sub_add_cancel i.pos)
      change ‖finToLp hpq.pos x i * finToLp hpq.symm.pos y i‖ = 0
      rw [finToLp_eq_zero_of_not_mem hpq.pos x hgt, zero_mul, norm_zero]
  rw [hsum_prod, norm_finToLp hpq.pos hx, norm_finToLp hpq.symm.pos hy] at h
  exact h

/-- Infinite Hölder inequality over an `RCLike` field, deduced directly from
`finite_holder_inequality` via partial sums over nonzero terms. -/
theorem infinite_holder_of_finite_holder {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (x : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (y : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    Memℓp (fun i ↦ x i * y i) 1 ∧ ∑' i : ℕ+, ‖x i * y i‖ ≤ ‖x‖ * ‖y‖ :=
  infinite_holder_of_finite_holder_aux
    (fun {_ _ _} hpq {_ _} hx hy ↦ finite_holder_inequality hpq hx hy) hpq x y

/-- Infinite Hölder inequality for `lp` sequences over any `RCLike` scalar field. -/
theorem infinite_holder_inequality {𝕜 : Type*} [RCLike 𝕜] {p q : ℝ}
    (hpq : p.HolderConjugate q)
    (x : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
    (y : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)) :
    Memℓp (fun i ↦ x i * y i) 1 ∧ ∑' i : ℕ+, ‖x i * y i‖ ≤ ‖x‖ * ‖y‖ :=
  infinite_holder_of_finite_holder hpq x y

/-- Finite Hölder inequality deduced from `infinite_holder_inequality` by zero-padding finite
vectors into `lp`. -/
theorem finite_holder_of_infinite_holder {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {x y : Fin n → ℝ} (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i) :
    ∑ i, x i * y i ≤ (∑ i, x i ^ p) ^ (1 / p) * (∑ i, y i ^ q) ^ (1 / q) :=
  finite_holder_of_infinite_holder_aux (fun {_ _} hpq x y ↦ infinite_holder_inequality hpq x y)
    hpq hx hy

/-- Equivalence between the finite Hölder inequality for positive real vectors and the infinite
Hölder inequality on `lp` spaces over `RCLike` fields. -/
theorem finite_holder_iff_infinite_holder :
    (∀ {n : ℕ} {p q : ℝ}, p.HolderConjugate q → ∀ {x y : Fin n → ℝ},
      (∀ i, 0 < x i) → (∀ i, 0 < y i) →
      ∑ i, x i * y i ≤ (∑ i, x i ^ p) ^ (1 / p) * (∑ i, y i ^ q) ^ (1 / q)) ↔
    (∀ {𝕜 : Type} [RCLike 𝕜] {p q : ℝ}, p.HolderConjugate q →
      ∀ (x : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal p))
        (y : lp (fun _ : ℕ+ ↦ 𝕜) (ENNReal.ofReal q)),
      Memℓp (fun i ↦ x i * y i) 1 ∧ ∑' i : ℕ+, ‖x i * y i‖ ≤ ‖x‖ * ‖y‖) :=
  ⟨fun hfin _ _ _ _ hpq x y ↦ infinite_holder_of_finite_holder_aux hfin hpq x y,
   fun hinf _ _ _ hpq _ _ hx hy ↦
    finite_holder_of_infinite_holder_aux (hinf (𝕜 := ℝ)) hpq hx hy⟩

/-- Converse to the finite Hölder inequality: if `∑ i, x i * y i ≤ C * (∑ i, y i ^ q) ^ (1 / q)`
for all positive vectors `y`, then `(∑ i, x i ^ p) ^ (1 / p) ≤ C`. -/
theorem finite_holder_converse {n : ℕ} {p q : ℝ} (hpq : p.HolderConjugate q)
    {x : Fin n → ℝ} (hx : ∀ i, 0 < x i) {C : ℝ} (hC : 0 < C)
    (hbound : ∀ y : Fin n → ℝ, (∀ i, 0 < y i) →
      ∑ i, x i * y i ≤ C * (∑ i, y i ^ q) ^ (1 / q)) :
    (∑ i, x i ^ p) ^ (1 / p) ≤ C := by
  rcases n with _ | m
  · simp only [Finset.univ_eq_empty, Finset.sum_empty, one_div]
    rw [Real.zero_rpow hpq.inv_ne_zero]
    exact hC.le
  let y : Fin (m + 1) → ℝ := fun i ↦ x i ^ (1 / (q - 1))
  have hy : ∀ i, 0 < y i := fun i ↦ Real.rpow_pos_of_pos (hx i) _
  have hq1 : q - 1 ≠ 0 := hpq.symm.sub_one_ne_zero
  have hp_eq : q / (q - 1) = p := hpq.symm.conjugate_eq.symm
  have hxy : ∀ i, x i * y i = x i ^ p := by
    intro i
    have hexp : (1 : ℝ) + 1 / (q - 1) = p := by
      calc
        (1 : ℝ) + 1 / (q - 1) = q / (q - 1) := by field_simp; ring
        _ = p := hp_eq
    calc
      x i * y i = x i ^ (1 : ℝ) * x i ^ (1 / (q - 1)) := by rw [Real.rpow_one]
      _ = x i ^ ((1 : ℝ) + 1 / (q - 1)) := (Real.rpow_add (hx i) 1 (1 / (q - 1))).symm
      _ = x i ^ p := by rw [hexp]
  have hyq : ∀ i, y i ^ q = x i ^ p := by
    intro i
    dsimp [y]
    rw [← Real.rpow_mul (hx i).le, one_div_mul_eq_div, hp_eq]
  set S : ℝ := ∑ i, x i ^ p
  have hS : 0 < S :=
    Finset.sum_pos (fun i _ ↦ Real.rpow_pos_of_pos (hx i) p) Finset.univ_nonempty
  have hle : S ≤ C * S ^ (1 / q) := by
    calc
      S = ∑ i, x i * y i := (Finset.sum_congr rfl fun i _ ↦ hxy i).symm
      _ ≤ C * (∑ i, y i ^ q) ^ (1 / q) := hbound y hy
      _ = C * S ^ (1 / q) := by
        congr 2
        exact Finset.sum_congr rfl fun i _ ↦ hyq i
  have h1 : (1 : ℝ) / p + 1 / q = 1 := by simpa using hpq.one_div_add_one_div
  have hS_split : S = S ^ (1 / p) * S ^ (1 / q) := by
    rw [← Real.rpow_add hS, h1, Real.rpow_one]
  conv_lhs at hle => rw [hS_split]
  exact le_of_mul_le_mul_right hle (Real.rpow_pos_of_pos hS (1 / q))

/-- Non-vacuity witness verifying joint satisfiability of the hypotheses for the finite Hölder
inequality, the infinite Hölder inequality, and the finite converse on `p = q = 2`,
`x = ![3, 4]`, `y = ![4, 3]`, `C = 5`, and their `lp` extensions. -/
theorem holder_nonvacuity_witness :
    let p : ℝ := 2
    let q : ℝ := 2
    let x : Fin 2 → ℝ := ![3, 4]
    let y : Fin 2 → ℝ := ![4, 3]
    let C : ℝ := 5
    p.HolderConjugate q ∧
      (∀ i, 0 < x i) ∧
      (∀ i, 0 < y i) ∧
      0 < C ∧
      (∀ z : Fin 2 → ℝ, (∀ i, 0 < z i) → ∑ i, x i * z i ≤ C * (∑ i, z i ^ q) ^ (1 / q)) ∧
      (∑ i, x i * y i = 24 ∧
        (∑ i, x i ^ p) ^ (1 / p) = 5 ∧
        (∑ i, y i ^ q) ^ (1 / q) = 5) ∧
      ∃ (xInf : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p))
        (yInf : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q)),
        xInf 1 = 3 ∧ xInf 2 = 4 ∧ (∀ i : ℕ+, 2 < i → xInf i = 0) ∧
        yInf 1 = 4 ∧ yInf 2 = 3 ∧ (∀ i : ℕ+, 2 < i → yInf i = 0) ∧
        ‖xInf‖ = 5 ∧ ‖yInf‖ = 5 ∧
        Memℓp (fun i ↦ xInf i * yInf i) 1 ∧ ∑' i : ℕ+, ‖xInf i * yInf i‖ = 24 := by
  intro p q x y C
  have hpq : p.HolderConjugate q := Real.HolderConjugate.two_two
  have hx : ∀ i, 0 < x i := Fin.forall_fin_two.mpr ⟨by norm_num [x], by norm_num [x]⟩
  have hy : ∀ i, 0 < y i := Fin.forall_fin_two.mpr ⟨by norm_num [y], by norm_num [y]⟩
  have hC : 0 < C := by norm_num [C]
  have hx_norm : (∑ i, x i ^ p) ^ (1 / p) = 5 := by
    have hsum : ∑ i, x i ^ p = 25 := by
      simp [x, p, Fin.sum_univ_two]
      norm_num
    rw [hsum]
    have h25 : (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h25, ← Real.rpow_mul (by positivity)]
    norm_num
  have hy_norm : (∑ i, y i ^ q) ^ (1 / q) = 5 := by
    have hsum : ∑ i, y i ^ q = 25 := by
      simp [y, q, Fin.sum_univ_two]
      norm_num
    rw [hsum]
    have h25 : (25 : ℝ) = (5 : ℝ) ^ (2 : ℝ) := by norm_num
    rw [h25, ← Real.rpow_mul (by positivity)]
    norm_num
  have hxy_sum : ∑ i, x i * y i = 24 := by
    simp [x, y, Fin.sum_univ_two]
    norm_num
  have hbound : ∀ z : Fin 2 → ℝ, (∀ i, 0 < z i) →
      ∑ i, x i * z i ≤ C * (∑ i, z i ^ q) ^ (1 / q) := by
    intro z hz
    calc
      ∑ i, x i * z i ≤ (∑ i, x i ^ p) ^ (1 / p) * (∑ i, z i ^ q) ^ (1 / q) :=
        finite_holder_inequality hpq hx hz
      _ = C * (∑ i, z i ^ q) ^ (1 / q) := by rw [hx_norm]
  let xInf : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal p) := finToLp hpq.pos x
  let yInf : lp (fun _ : ℕ+ ↦ ℝ) (ENNReal.ofReal q) := finToLp hpq.symm.pos y
  have hxInf_norm : ‖xInf‖ = 5 := by
    rw [norm_finToLp hpq.pos hx, hx_norm]
  have hyInf_norm : ‖yInf‖ = 5 := by
    rw [norm_finToLp hpq.symm.pos hy, hy_norm]
  have hinf_holder := infinite_holder_inequality hpq xInf yInf
  have htsum_24 : ∑' i : ℕ+, ‖xInf i * yInf i‖ = 24 := by
    let s2 : Finset ℕ+ := {1, 2}
    rw [tsum_eq_sum (s := s2)]
    · have h12 : (1 : ℕ+) ≠ 2 := by decide
      rw [Finset.sum_pair h12]
      have hx1 : xInf 1 = 3 := finToLp_apply_succ hpq.pos x 0
      have hx2 : xInf 2 = 4 := finToLp_apply_succ hpq.pos x 1
      have hy1 : yInf 1 = 4 := finToLp_apply_succ hpq.symm.pos y 0
      have hy2 : yInf 2 = 3 := finToLp_apply_succ hpq.symm.pos y 1
      rw [hx1, hx2, hy1, hy2]
      norm_num
    · intro i hi
      have hgt : 2 < (i : ℕ) := by
        simp only [s2, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have hpos := i.pos
        have hi1 : (i : ℕ) ≠ 1 := fun h ↦ hi.1 (Subtype.ext h)
        have hi2 : (i : ℕ) ≠ 2 := fun h ↦ hi.2 (Subtype.ext h)
        omega
      rw [finToLp_eq_zero_of_not_mem hpq.pos x hgt, zero_mul, norm_zero]
  refine ⟨hpq, hx, hy, hC, hbound, ⟨hxy_sum, hx_norm, hy_norm⟩, xInf, yInf, ?_⟩
  refine ⟨finToLp_apply_succ hpq.pos x 0, finToLp_apply_succ hpq.pos x 1,
    fun i hi ↦ finToLp_eq_zero_of_not_mem hpq.pos x (by exact hi),
    finToLp_apply_succ hpq.symm.pos y 0, finToLp_apply_succ hpq.symm.pos y 1,
    fun i hi ↦ finToLp_eq_zero_of_not_mem hpq.symm.pos y (by exact hi),
    hxInf_norm, hyInf_norm, hinf_holder.1, htsum_24⟩

end Papers.arxiv_2404_00843
