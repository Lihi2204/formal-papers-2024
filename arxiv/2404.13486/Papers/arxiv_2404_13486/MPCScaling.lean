module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2404_13486.MPCSearch

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Fully-Scalable MPC Parameter Schedule and Section 2.2 Basic Tools

This module constructs the unified power-of-two MPC parameter schedule `ScaleSchedule` for any
constant `0 < δ < 1` and compiles the Section 2.2 primitives (`\label{lem:tools_inv}`,
`\label{lem:tools_prefix}`, `\label{lem:tools_sort}`, `\label{lem:tools_search}`) onto fixed-width
`O(log n)`-bit machine words (`Fin (2 ^ w)` or `α ⊕ Fin (2 ^ w)`), with canonical `distArray`
inputs and outputs.

## Main definitions

- `ScaleSchedule`: unified machine schedule `cs`, branching factor `H`, grid size `G = H ^ 10`,
  and block size `b` satisfying ColumnSort, TreeScan, and Section 3 grid-divisibility invariants.
- `scaleDepthBound`, `scaleSmallBound`, `scaleWordCoeff`, `chooseScaleSchedule`: constructive
  parameter choice for arbitrary `0 < δ < 1` and `n ≥ 1`.
- `encodeNatWord`: canonical bounded-integer encoding into `Fin (2 ^ w)`.
- `inclusivePrefixVal`: inclusive monoid prefix product on `Fin n → M`.

## Main results

- `chooseScaleSchedule_spec`: proves `m ≤ 2 * ⌈n ^ δ⌉₊`, `b ≤ max 2 N₀ * ⌈n ^ (1 - δ)⌉₊`,
  `cs.length ≤ D_δ`, ColumnSort admissibility, and `G ∣ b`.
- `scaleWord_capacity`: universal `O(log n)`-bit word capacity bound for intermediate quantities.
- `lemma_tools_inv`: fully-scalable `O(1)`-round deterministic MPC permutation inversion
  (`\label{lem:tools_inv}`, `main.tex:323-326`) on `Fin (2 ^ w)`.
- `lemma_tools_prefix`: fully-scalable `O(1)`-round deterministic MPC inclusive prefix scan
  (`\label{lem:tools_prefix}`, `main.tex:332-334`) on `M ⊕ Fin (2 ^ w)`.
- `lemma_tools_sort`: fully-scalable `O(1)`-round deterministic MPC sorting
  (`\label{lem:tools_sort}`, `main.tex:337-339`) on `α ⊕ Fin (2 ^ w)`.
- `lemma_tools_search`: fully-scalable `O(1)`-round deterministic MPC offline rank searching
  (`\label{lem:tools_search}`, `main.tex:344-346`) on `K ⊕ Fin (2 ^ w)`.
-/

public section

namespace Papers.arxiv_2404_13486

section ScalingSchedule

/-- Constant depth `D_δ = 15 * (⌈δ / (1 - δ)⌉₊ + 1)` governing ColumnSort and Section 3
recursion depth for scalability exponent `δ ∈ (0, 1)`. -/
noncomputable def scaleDepthBound (δ : ℝ) : ℕ :=
  15 * (⌈δ / (1 - δ)⌉₊ + 1)

/-- Constant threshold `N₀(δ) = max (2 ^ 20) ⌈(2 ^ 20) ^ (1 / (1 - δ))⌉₊` separating the
single-machine small-`n` regime (`S_cap < 2 ^ 20`) from the multi-machine regime. -/
noncomputable def scaleSmallBound (δ : ℝ) : ℕ :=
  max (2 ^ 20) ⌈((2 ^ 20 : ℝ)) ^ (1 / (1 - δ))⌉₊

/-- Constant bit-width multiplier `C_w(δ)` so `w = C_w(δ) * (Nat.log 2 (n + 2) + 1)` strictly
exceeds every intermediate index, tree node address, offset, and count across Sections 2–4. -/
noncomputable def scaleWordCoeff (δ : ℝ) : ℕ :=
  (scaleDepthBound δ + 2) * (Nat.log 2 (scaleSmallBound δ + 16) + 4) + 16

/-- Unified MPC parameter schedule for problem size `n`:
- `cs`: list of fanout factors with `m = cs.prod` machines;
- `H`: power-of-two branching factor (`4 ≤ H`);
- `G = H ^ 10`: Section 3 grid spacing;
- `qG`: grid multiplier (`1 ≤ qG ≤ 1024`) with `b = qG * G` whenever `cs ≠ []`;
- `b`: per-machine block size with `n ≤ cs.prod * b`. -/
structure ScaleSchedule (n : ℕ) where
  /-- ColumnSort / recursion fanout schedule (`m = cs.prod`). -/
  cs : List ℕ
  /-- Branching factor (`4 ≤ H`, `1024 ≤ H ^ 5`). -/
  H : ℕ
  /-- Section 3 grid spacing `G = H ^ 10`. -/
  G : ℕ
  /-- Grid multiplicity `qG` (`b = qG * G` whenever `cs ≠ []`). -/
  qG : ℕ
  /-- Per-machine block size `b`. -/
  b : ℕ
  /-- Lower bound `4 ≤ H`. -/
  hH : 4 ≤ H
  /-- Grid definition `G = H ^ 10`. -/
  hG : G = H ^ 10
  /-- Positivity `0 < b`. -/
  hb : 0 < b
  /-- Coverage `n ≤ cs.prod * b`. -/
  hnm : n ≤ cs.prod * b
  /-- Every schedule factor lies in `[2, H]`. -/
  hcs : ∀ c ∈ cs, 2 ≤ c ∧ c ≤ H
  /-- Whenever `cs ≠ []`, `b = qG * G` with `1 ≤ qG ≤ 1024`. -/
  hgrid : cs ≠ [] → b = qG * G ∧ 1 ≤ qG ∧ qG ≤ 1024

/-- Product of every `ScaleSchedule` is positive. -/
theorem ScaleSchedule.prod_pos {n : ℕ} (sch : ScaleSchedule n) : 0 < sch.cs.prod := by
  have haux : ∀ L : List ℕ, (∀ c ∈ L, 1 ≤ c) → 0 < L.prod := fun L hL ↦ by
    induction L with
    | nil => simp
    | cons c t ih =>
      rw [List.prod_cons]
      exact Nat.mul_pos (hL c List.mem_cons_self)
        (ih fun x hx ↦ hL x (List.mem_cons_of_mem c hx))
  exact haux sch.cs (fun c hc ↦ le_trans (by omega) (sch.hcs c hc).1)

/-- Product of `sch.cs` is bounded by `sch.H ^ sch.cs.length`. -/
theorem ScaleSchedule.prod_le_H_pow {n : ℕ} (sch : ScaleSchedule n) :
    sch.cs.prod ≤ sch.H ^ sch.cs.length := by
  have haux : ∀ L : List ℕ, (∀ c ∈ L, c ≤ sch.H) → L.prod ≤ sch.H ^ L.length := by
    intro L hL
    induction L with
    | nil => simp
    | cons c t ih =>
      simp only [List.prod_cons, List.length_cons, pow_succ']
      exact Nat.mul_le_mul (hL c List.mem_cons_self)
        (ih fun x hx ↦ hL x (List.mem_cons_of_mem c hx))
  exact haux sch.cs (fun c hc ↦ (sch.hcs c hc).2)

/-- ColumnSort admissibility of `sch.cs` with `b_sort = 2 * sch.b`. -/
theorem ScaleSchedule.colSort_admissible {n : ℕ} (sch : ScaleSchedule n) :
    ∀ c ∈ sch.cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * sch.b := by
  intro c hc
  have hne : sch.cs ≠ [] := fun h ↦ by simp [h] at hc
  rcases sch.hcs c hc with ⟨hc2, hcH⟩
  rcases sch.hgrid hne with ⟨hbEq, hq1, _⟩
  refine ⟨hc2, ?_⟩
  have hH2 : c ^ 2 ≤ sch.G := by
    rw [sch.hG]
    calc c ^ 2 ≤ sch.H ^ 2 := Nat.pow_le_pow_left hcH 2
      _ ≤ sch.H ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
  have hGb : sch.G ≤ sch.b := by
    rw [hbEq]; exact Nat.le_mul_of_pos_left sch.G hq1
  omega

/-- Auxiliary real-power arithmetic: `n ≤ ⌈n ^ δ⌉₊ * ⌈n ^ (1 - δ)⌉₊`. -/
private lemma nat_le_ceil_rpow_mul {δ : ℝ} {n : ℕ} (hn : 1 ≤ n) :
    n ≤ ⌈(n : ℝ) ^ δ⌉₊ * ⌈(n : ℝ) ^ (1 - δ)⌉₊ := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (n : ℝ) = (n : ℝ) ^ δ * (n : ℝ) ^ (1 - δ) := by
    rw [← Real.rpow_add hn_pos, add_sub_cancel, Real.rpow_one]
  have h2 : (n : ℝ) ^ δ ≤ (⌈(n : ℝ) ^ δ⌉₊ : ℝ) := Nat.le_ceil _
  have h3 : (n : ℝ) ^ (1 - δ) ≤ (⌈(n : ℝ) ^ (1 - δ)⌉₊ : ℝ) := Nat.le_ceil _
  have h4 : (n : ℝ) ≤ (↑(⌈(n : ℝ) ^ δ⌉₊ * ⌈(n : ℝ) ^ (1 - δ)⌉₊) : ℝ) := by
    rw [Nat.cast_mul]; conv_lhs => rw [h1]
    exact mul_le_mul h2 h3 (Real.rpow_nonneg (le_of_lt hn_pos) _)
      (le_trans (Real.rpow_nonneg (le_of_lt hn_pos) _) h2)
  exact_mod_cast h4

/-- Real-power bound `⌈n ^ δ⌉₊ ≤ ⌈n ^ (1 - δ)⌉₊ ^ (⌈δ / (1 - δ)⌉₊ + 1)`. -/
private lemma ceil_rpow_le_pow {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {n : ℕ} (hn : 1 ≤ n) :
    ⌈(n : ℝ) ^ δ⌉₊ ≤ ⌈(n : ℝ) ^ (1 - δ)⌉₊ ^ (⌈δ / (1 - δ)⌉₊ + 1) := by
  have h1m : 0 < 1 - δ := by linarith
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let K := ⌈δ / (1 - δ)⌉₊ + 1
  have hK : δ ≤ (1 - δ) * (K : ℝ) := by
    have hceil : δ / (1 - δ) ≤ (⌈δ / (1 - δ)⌉₊ : ℝ) := Nat.le_ceil _
    have hK_ge : δ / (1 - δ) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith
    have := mul_le_mul_of_nonneg_left hK_ge (le_of_lt h1m)
    rwa [mul_div_cancel₀ _ (ne_of_gt h1m)] at this
  have hpow : (n : ℝ) ^ δ ≤ ((⌈(n : ℝ) ^ (1 - δ)⌉₊ ^ K : ℕ) : ℝ) := by
    calc (n : ℝ) ^ δ
        ≤ (n : ℝ) ^ ((1 - δ) * (K : ℝ)) := Real.rpow_le_rpow_of_exponent_le hn1 hK
      _ = ((n : ℝ) ^ (1 - δ)) ^ (K : ℝ) := Real.rpow_mul (by linarith) (1 - δ) (K : ℝ)
      _ = ((n : ℝ) ^ (1 - δ)) ^ K := Real.rpow_natCast _ K
      _ ≤ (⌈(n : ℝ) ^ (1 - δ)⌉₊ : ℝ) ^ K :=
          pow_le_pow_left₀ (Real.rpow_nonneg (by linarith) _) (Nat.le_ceil _) K
      _ = ((⌈(n : ℝ) ^ (1 - δ)⌉₊ ^ K : ℕ) : ℝ) := by rw [Nat.cast_pow]
  exact Nat.ceil_le.mpr hpow

/-- Small-`n` bound: if `⌈n ^ (1 - δ)⌉₊ < 2 ^ 20`, then `n ≤ scaleSmallBound δ`. -/
private lemma nat_le_scaleSmallBound_of_ceil_lt {δ : ℝ} (hδ1 : δ < 1) {n : ℕ}
    (hS : ⌈(n : ℝ) ^ (1 - δ)⌉₊ < 2 ^ 20) :
    n ≤ scaleSmallBound δ := by
  by_cases hn0 : n = 0
  · subst hn0; exact Nat.zero_le _
  · have h1m : 0 < 1 - δ := by linarith
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    have hle : (n : ℝ) ^ (1 - δ) ≤ (2 ^ 20 : ℝ) := by
      have h1 : (n : ℝ) ^ (1 - δ) ≤ (⌈(n : ℝ) ^ (1 - δ)⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : (⌈(n : ℝ) ^ (1 - δ)⌉₊ : ℝ) ≤ (2 ^ 20 : ℝ) := by
        exact_mod_cast le_of_lt hS
      linarith
    have hpow : (n : ℝ) ≤ ((2 ^ 20 : ℝ)) ^ (1 / (1 - δ)) := by
      have hinv_nn : (0 : ℝ) ≤ 1 / (1 - δ) := by positivity
      have := Real.rpow_le_rpow (Real.rpow_nonneg hn_nn _) hle hinv_nn
      rwa [← Real.rpow_mul hn_nn, mul_one_div_cancel (ne_of_gt h1m), Real.rpow_one] at this
    have hn_le_ceil : n ≤ ⌈((2 ^ 20 : ℝ)) ^ (1 / (1 - δ))⌉₊ := by
      have h3 : (n : ℝ) ≤ (⌈((2 ^ 20 : ℝ)) ^ (1 / (1 - δ))⌉₊ : ℝ) :=
        le_trans hpow (Nat.le_ceil _)
      exact_mod_cast h3
    exact le_trans hn_le_ceil (le_max_right _ _)

/-- Internal bundle pairing `ScaleSchedule n` with its full parameter specification. -/
private structure ScaleScheduleWithSpec (δ : ℝ) (n : ℕ) where
  sch : ScaleSchedule n
  spec :
    sch.cs.length ≤ scaleDepthBound δ ∧
    sch.cs.prod ≤ 2 * ⌈(n : ℝ) ^ δ⌉₊ ∧
    sch.b ≤ max 2 (scaleSmallBound δ) * ⌈(n : ℝ) ^ (1 - δ)⌉₊ ∧
    sch.H ≤ sch.b + 4 ∧
    sch.b ≤ max 2 (scaleSmallBound δ) * (n + 1) ∧
    (sch.cs ≠ [] → 1024 ≤ sch.H ^ 5)

/-- Construct the unified power-of-two `ScaleSchedule n` together with its parameter bounds. -/
private noncomputable def chooseScaleScheduleAux (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (n : ℕ) (hn : 1 ≤ n) : ScaleScheduleWithSpec δ n := by
  classical
  let M_cap := ⌈(n : ℝ) ^ δ⌉₊
  let S_cap := ⌈(n : ℝ) ^ (1 - δ)⌉₊
  have hM_pos : 1 ≤ M_cap := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)))
  have hS_pos : 1 ≤ S_cap := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)))
  have hS_le_n : S_cap ≤ n + 1 := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hle : (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) := by
      calc (n : ℝ) ^ (1 - δ) ≤ (n : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ = (n : ℝ) := Real.rpow_one _
    exact le_trans (Nat.ceil_le.mpr hle) (by omega)
  by_cases hS : S_cap < 2 ^ 20
  · have hn_small : n ≤ scaleSmallBound δ := nat_le_scaleSmallBound_of_ceil_lt hδ1 hS
    refine ⟨
      { cs := []
        H := 4
        G := 4 ^ 10
        qG := 1
        b := n
        hH := le_rfl
        hG := rfl
        hb := hn
        hnm := by simp
        hcs := fun _ hc ↦ by simp at hc
        hgrid := fun hne ↦ False.elim (hne rfl) },
      ⟨Nat.zero_le _, by simp; omega, ?_, by dsimp only; omega, ?_, fun h ↦ False.elim (h rfl)⟩⟩
    · calc n ≤ scaleSmallBound δ := hn_small
        _ ≤ max 2 (scaleSmallBound δ) := le_max_right _ _
        _ = max 2 (scaleSmallBound δ) * 1 := (mul_one _).symm
        _ ≤ max 2 (scaleSmallBound δ) * S_cap := Nat.mul_le_mul_left _ hS_pos
    · calc n ≤ scaleSmallBound δ := hn_small
        _ ≤ max 2 (scaleSmallBound δ) := le_max_right _ _
        _ ≤ max 2 (scaleSmallBound δ) * (n + 1) := Nat.le_mul_of_pos_right _ (by omega)
  · have hS_ge : 2 ^ 20 ≤ S_cap := le_of_not_gt hS
    let k := Nat.log 2 S_cap / 10
    have hlog_ge : 20 ≤ Nat.log 2 S_cap := by
      have := Nat.log_mono_right (b := 2) hS_ge
      rwa [Nat.log_pow (show 1 < 2 by decide)] at this
    have hk_ge : 2 ≤ k := by dsimp only [k]; omega
    let H := 2 ^ k
    have hH_ge : 4 ≤ H := by
      dsimp only [H]
      exact le_trans (by decide : 4 ≤ 2 ^ 2) (Nat.pow_le_pow_right (by omega) hk_ge)
    let G := H ^ 10
    have hG_pos : 0 < G := by dsimp only [G]; positivity
    have hG_eq : G = 2 ^ (10 * k) := by dsimp only [G, H]; rw [← pow_mul, mul_comm]
    have hG_le_S : G ≤ S_cap := by
      rw [hG_eq]
      exact le_trans (Nat.pow_le_pow_right (by omega) (Nat.mul_div_le _ _))
        (Nat.pow_log_le_self 2 (by omega))
    have hS_lt_1024G : S_cap < 1024 * G := by
      have hlt := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) S_cap
      have hlog_lt : Nat.log 2 S_cap + 1 ≤ 10 * k + 10 := by dsimp only [k]; omega
      calc S_cap < 2 ^ (Nat.log 2 S_cap + 1) := hlt
        _ ≤ 2 ^ (10 * k + 10) := Nat.pow_le_pow_right (by omega) hlog_lt
        _ = 1024 * 2 ^ (10 * k) := by rw [pow_add, mul_comm]; rfl
        _ = 1024 * G := by rw [hG_eq]
    have h1024_le_H5 : 1024 ≤ H ^ 5 := by
      dsimp only [H]; rw [← pow_mul]
      exact le_trans (by decide : 1024 ≤ 2 ^ 10) (Nat.pow_le_pow_right (by omega) (by omega))
    have hS_lt_H15 : S_cap < H ^ 15 := by
      calc S_cap < 1024 * G := hS_lt_1024G
        _ ≤ H ^ 5 * H ^ 10 := Nat.mul_le_mul_right G h1024_le_H5
        _ = H ^ 15 := by rw [← pow_add]
    have hM_le_HD : M_cap ≤ H ^ scaleDepthBound δ := by
      calc M_cap ≤ S_cap ^ (⌈δ / (1 - δ)⌉₊ + 1) := ceil_rpow_le_pow hδ0 hδ1 hn
        _ ≤ (H ^ 15) ^ (⌈δ / (1 - δ)⌉₊ + 1) := Nat.pow_le_pow_left (le_of_lt hS_lt_H15) _
        _ = H ^ scaleDepthBound δ := by rw [← pow_mul]; rfl
    let qG := (S_cap + G - 1) / G
    have hqG_pos : 1 ≤ qG := by dsimp only [qG]; exact Nat.div_pos (by omega) hG_pos
    have hqG_le : qG ≤ 1024 := by
      dsimp only [qG]
      have hlt : S_cap + G - 1 < G * 1025 := by rw [mul_comm]; omega
      have := Nat.div_lt_of_lt_mul hlt; omega
    let b := qG * G
    have hS_le_b : S_cap ≤ b := by
      dsimp only [b, qG]
      have hdm := Nat.div_add_mod (S_cap + G - 1) G
      have hmod := Nat.mod_lt (S_cap + G - 1) hG_pos
      rw [mul_comm] at hdm; omega
    have hb_le_2S : b ≤ 2 * S_cap := by
      have h1 : qG * G ≤ S_cap + G - 1 := by
        dsimp only [qG]; rw [mul_comm]; exact Nat.mul_div_le _ _
      dsimp only [b]; omega
    have hH_le_b : H ≤ b :=
      le_trans (le_trans (by dsimp only [G]; exact le_self_pow₀ (by omega) (by omega)) hG_le_S)
        hS_le_b
    have hb_le_max : b ≤ max 2 (scaleSmallBound δ) * S_cap :=
      le_trans hb_le_2S (Nat.mul_le_mul_right S_cap (le_max_left _ _))
    have hb_le_n : b ≤ max 2 (scaleSmallBound δ) * (n + 1) :=
      le_trans hb_le_max (Nat.mul_le_mul_left _ hS_le_n)
    have hb_pos : 0 < b := lt_of_lt_of_le (by omega) hS_le_b
    let ex : ∃ t, M_cap ≤ H ^ t := ⟨scaleDepthBound δ, hM_le_HD⟩
    let d := Nat.find ex
    have hd_spec : M_cap ≤ H ^ d := Nat.find_spec ex
    have hd_le : d ≤ scaleDepthBound δ := Nat.find_min' ex hM_le_HD
    by_cases hd0 : d = 0
    · have hM_le_1 : M_cap ≤ 1 := by rw [hd0] at hd_spec; simpa using hd_spec
      have hn_le_b : n ≤ b := by
        have hmul : n ≤ M_cap * S_cap := nat_le_ceil_rpow_mul (δ := δ) hn
        have h1 : M_cap * S_cap ≤ 1 * b := Nat.mul_le_mul hM_le_1 hS_le_b
        omega
      exact ⟨
        { cs := []
          H := H
          G := G
          qG := qG
          b := b
          hH := hH_ge
          hG := rfl
          hb := hb_pos
          hnm := by simpa using hn_le_b
          hcs := fun _ hc ↦ by simp at hc
          hgrid := fun hne ↦ False.elim (hne rfl) },
        ⟨Nat.zero_le _, by simp; omega, hb_le_max, by dsimp only; omega, hb_le_n,
          fun h ↦ False.elim (h rfl)⟩⟩
    · let d' := d - 1
      have hd_eq : d = d' + 1 := by dsimp only [d']; omega
      have hHd'_lt : H ^ d' < M_cap := lt_of_not_ge (Nat.find_min ex (m := d') (by omega))
      have hHd'_pos : 0 < H ^ d' := by positivity
      let H_top := (M_cap + H ^ d' - 1) / H ^ d'
      have hHtop_ge : 2 ≤ H_top := by
        dsimp only [H_top]
        have h1 : 2 * H ^ d' ≤ M_cap + H ^ d' - 1 := by omega
        have := Nat.div_le_div_right (c := H ^ d') h1
        rwa [Nat.mul_div_cancel _ hHd'_pos] at this
      have hHtop_le : H_top ≤ H := by
        dsimp only [H_top]
        have hM_le_prod : M_cap ≤ H * H ^ d' := by
          rw [hd_eq, pow_succ'] at hd_spec; exact hd_spec
        have h1 : M_cap + H ^ d' - 1 < H ^ d' * (H + 1) := by
          have : H ^ d' * (H + 1) = H * H ^ d' + H ^ d' := by ring
          omega
        have := Nat.div_lt_of_lt_mul h1; omega
      have hM_le_prod : M_cap ≤ H_top * H ^ d' := by
        dsimp only [H_top]
        have hdm := Nat.div_add_mod (M_cap + H ^ d' - 1) (H ^ d')
        have hmod := Nat.mod_lt (M_cap + H ^ d' - 1) hHd'_pos
        rw [mul_comm] at hdm; omega
      have hprod_le : H_top * H ^ d' ≤ 2 * M_cap := by
        have h1 : H_top * H ^ d' ≤ M_cap + H ^ d' - 1 := by
          dsimp only [H_top]; rw [mul_comm]; exact Nat.mul_div_le _ _
        omega
      let cs := H_top :: List.replicate d' H
      have hcs_prod : cs.prod = H_top * H ^ d' := by
        simp [cs, List.prod_cons, List.prod_replicate]
      exact ⟨
        { cs := cs
          H := H
          G := G
          qG := qG
          b := b
          hH := hH_ge
          hG := rfl
          hb := hb_pos
          hnm := by
            rw [hcs_prod]
            exact le_trans (nat_le_ceil_rpow_mul (δ := δ) hn) (Nat.mul_le_mul hM_le_prod hS_le_b)
          hcs := fun c hc ↦ by
            simp only [cs, List.mem_cons, List.mem_replicate] at hc
            rcases hc with rfl | ⟨_, rfl⟩
            · exact ⟨hHtop_ge, hHtop_le⟩
            · exact ⟨by omega, le_rfl⟩
          hgrid := fun _ ↦ ⟨rfl, hqG_pos, hqG_le⟩ },
        ⟨by simp only [cs, List.length_cons, List.length_replicate]; omega,
         by rw [hcs_prod]; exact hprod_le,
         hb_le_max, by dsimp only; omega, hb_le_n, fun _ ↦ h1024_le_H5⟩⟩

/-- Construct the unified power-of-two `ScaleSchedule n` for any `δ ∈ (0, 1)` and `n ≥ 1`. -/
noncomputable def chooseScaleSchedule (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (n : ℕ) (hn : 1 ≤ n) : ScaleSchedule n :=
  (chooseScaleScheduleAux δ hδ0 hδ1 n hn).sch

/-- Full parameter specification for `chooseScaleSchedule`:
1. `cs.length ≤ scaleDepthBound δ`;
2. `cs.prod ≤ 2 * ⌈n ^ δ⌉₊`;
3. `b ≤ max 2 (scaleSmallBound δ) * ⌈n ^ (1 - δ)⌉₊`;
4. `H ≤ b + 4`;
5. `b ≤ max 2 (scaleSmallBound δ) * (n + 1)`;
6. `1024 ≤ H ^ 5` whenever `cs ≠ []`. -/
theorem chooseScaleSchedule_spec {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1)
    {n : ℕ} (hn : 1 ≤ n) :
    let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
    sch.cs.length ≤ scaleDepthBound δ ∧
    sch.cs.prod ≤ 2 * ⌈(n : ℝ) ^ δ⌉₊ ∧
    sch.b ≤ max 2 (scaleSmallBound δ) * ⌈(n : ℝ) ^ (1 - δ)⌉₊ ∧
    sch.H ≤ sch.b + 4 ∧
    sch.b ≤ max 2 (scaleSmallBound δ) * (n + 1) ∧
    (sch.cs ≠ [] → 1024 ≤ sch.H ^ 5) :=
  (chooseScaleScheduleAux δ hδ0 hδ1 n hn).spec

/-- Pure arithmetic lemma for word-capacity exponents without unfolding `2 ^ 20`. -/
private lemma word_capacity_core {D a l b H m n : ℕ}
    (hl : 2 ≤ l) (h2b : 2 * b + 16 < 2 ^ (a + 4) * 2 ^ l)
    (hn : n + 1 < 2 ^ l) (hH : H ≤ b + 4) (hH1 : 1 ≤ H) (hm : m ≤ H ^ (D + 1)) :
    let w := ((D + 2) * (a + 4) + 16) * l
    n + 1 < 2 ^ w ∧ 2 * b + 1 < 2 ^ w ∧ m * (2 * b) + 1 < 2 ^ w ∧
    H ^ (D + 1) < 2 ^ w ∧ (D + 1) + 16 < 2 ^ w := by
  intro w
  let base := 2 ^ (a + 4) * 2 ^ l
  have hbase_pos : 1 ≤ base := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hbase_le : base ≤ 2 ^ ((a + 4) * l) := by
    dsimp only [base]; rw [← pow_add]
    refine Nat.pow_le_pow_right (by omega) ?_
    have hstep : a + 4 + l ≤ (a + 4) * l := by
      have h1 : (a + 4) * 2 ≤ (a + 4) * l := Nat.mul_le_mul_left _ hl
      have h2 : 4 * (l - 1) ≤ (a + 4) * (l - 1) := Nat.mul_le_mul_right _ (by omega)
      have h3 : (a + 4) * l = (a + 4) + (a + 4) * (l - 1) := by
        cases l with | zero => omega | succ l' => simp [Nat.mul_succ]; omega
      omega
    exact hstep
  have hbase_pow : base ^ (D + 2) < 2 ^ w := by
    calc base ^ (D + 2)
        ≤ (2 ^ ((a + 4) * l)) ^ (D + 2) := Nat.pow_le_pow_left hbase_le _
      _ = 2 ^ ((D + 2) * (a + 4) * l) := by rw [← pow_mul]; congr 1; ring
      _ < 2 ^ w := by
          refine Nat.pow_lt_pow_right (by omega) ?_
          dsimp only [w]
          have h1 : ((D + 2) * (a + 4) + 16) * l = (D + 2) * (a + 4) * l + 16 * l := by ring
          omega
  have hH_lt : H < base := by omega
  have hHL_lt : H ^ (D + 1) < 2 ^ w := by
    calc H ^ (D + 1) ≤ base ^ (D + 1) := Nat.pow_le_pow_left (le_of_lt hH_lt) _
      _ ≤ base ^ (D + 2) := Nat.pow_le_pow_right hbase_pos (by omega)
      _ < 2 ^ w := hbase_pow
  have hm2b_lt : m * (2 * b) + 1 < 2 ^ w := by
    have h1 : m * (2 * b) + 1 ≤ H ^ (D + 1) * (2 * b + 1) := by
      have hmul := Nat.mul_le_mul hm (le_refl (2 * b))
      have hpow_pos : 1 ≤ H ^ (D + 1) := Nat.one_le_pow _ _ hH1
      have hdist : H ^ (D + 1) * (2 * b + 1) = H ^ (D + 1) * (2 * b) + H ^ (D + 1) := by ring
      omega
    calc m * (2 * b) + 1 ≤ H ^ (D + 1) * (2 * b + 1) := h1
      _ ≤ base ^ (D + 1) * base :=
          Nat.mul_le_mul (Nat.pow_le_pow_left (le_of_lt hH_lt) _) (by omega)
      _ = base ^ (D + 2) := (pow_succ base (D + 1)).symm
      _ < 2 ^ w := hbase_pow
  have hL16_lt : (D + 1) + 16 < 2 ^ w := by
    have hD_le_w : D + 17 ≤ w := by
      dsimp only [w]
      have h1 : (D + 2) * 4 ≤ (D + 2) * (a + 4) := Nat.mul_le_mul_left _ (by omega)
      have h2 : ((D + 2) * (a + 4) + 16) * 1 ≤ ((D + 2) * (a + 4) + 16) * l :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    exact lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by omega) hD_le_w)
  have hl_le_w : l ≤ w := by
    dsimp only [w]; exact Nat.le_mul_of_pos_left l (by omega)
  refine ⟨lt_of_lt_of_le hn (Nat.pow_le_pow_right (by omega) hl_le_w), ?_,
    hm2b_lt, hHL_lt, hL16_lt⟩
  exact lt_of_lt_of_le (by omega) (le_of_lt (lt_of_le_of_lt
    (le_self_pow₀ hbase_pos (by omega : D + 2 ≠ 0)) hbase_pow))

/-- Universal word-capacity bound: with `w = scaleWordCoeff δ * (Nat.log 2 (n + 2) + 1)`, every
intermediate quantity (`n + 1`, `2 * sch.b + 1`, `sch.cs.prod * (2 * sch.b) + 1`,
`sch.H ^ (scaleDepthBound δ + 1)`, `scaleDepthBound δ + 17`) fits strictly below `2 ^ w`. -/
theorem scaleWord_capacity {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {n : ℕ} (hn : 1 ≤ n) :
    let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
    let L := scaleDepthBound δ + 1
    let w := scaleWordCoeff δ * (Nat.log 2 (n + 2) + 1)
    n + 1 < 2 ^ w ∧
    2 * sch.b + 1 < 2 ^ w ∧
    sch.cs.prod * (2 * sch.b) + 1 < 2 ^ w ∧
    sch.H ^ L < 2 ^ w ∧
    L + 16 < 2 ^ w := by
  intro sch L w
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hn
  set N0 := scaleSmallBound δ
  set D := scaleDepthBound δ
  set a := Nat.log 2 (N0 + 16)
  set l := Nat.log 2 (n + 2) + 1
  have hl : 2 ≤ l := by
    have h1 : 2 ^ 1 ≤ n + 2 := by omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (show 1 < 2 by decide)] at h2
    dsimp only [l]; omega
  have hN0_lt : N0 + 16 < 2 ^ (a + 1) := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (N0 + 16)
  have hn_lt : n + 1 < 2 ^ l := by
    have := Nat.lt_pow_succ_log_self (show 1 < 2 by decide) (n + 2)
    dsimp only [l]; omega
  have h2b_lt : 2 * sch.b + 16 < 2 ^ (a + 4) * 2 ^ l := by
    have hmax_le : max 2 N0 ≤ N0 + 16 := by omega
    have hb_le : sch.b ≤ (N0 + 16) * (n + 1) :=
      le_trans hspec.2.2.2.2.1 (Nat.mul_le_mul_right _ hmax_le)
    have h1 : 2 * sch.b + 16 ≤ 4 * (N0 + 16) * (n + 1) := by
      have hmul : 2 * sch.b ≤ 2 * (N0 + 16) * (n + 1) := by
        have := Nat.mul_le_mul_left 2 hb_le; linarith
      have h16 : 16 ≤ 2 * (N0 + 16) * (n + 1) := by
        have : 1 ≤ n + 1 := by omega
        have : 16 ≤ 2 * (N0 + 16) := by omega
        exact le_trans this (Nat.le_mul_of_pos_right _ (by omega))
      linarith
    have h2 : 4 * (N0 + 16) < 2 ^ (a + 4) := by
      have hmul : 4 * (N0 + 16) < 4 * 2 ^ (a + 1) := Nat.mul_lt_mul_of_pos_left hN0_lt (by omega)
      have hpow : 4 * 2 ^ (a + 1) = 2 ^ (a + 3) := by
        change 2 ^ 2 * 2 ^ (a + 1) = 2 ^ (a + 3); rw [← pow_add]; congr 1; omega
      exact lt_of_lt_of_le (hpow ▸ hmul) (Nat.pow_le_pow_right (by omega) (by omega))
    exact lt_of_le_of_lt h1 (Nat.mul_lt_mul_of_lt_of_lt h2 hn_lt)
  have hprod_le : sch.cs.prod ≤ sch.H ^ (D + 1) :=
    le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right (by have := sch.hH; omega)
      (le_trans hspec.1 (Nat.le_succ _)))
  exact word_capacity_core hl h2b_lt hn_lt hspec.2.2.2.1 (by have := sch.hH; omega) hprod_le

/-- Canonical bounded-integer word constructor `Fin (2 ^ w)` clamping via `% (2 ^ w)`. -/
def encodeNatWord (w x : ℕ) : Fin (2 ^ w) :=
  ⟨x % 2 ^ w, Nat.mod_lt x (Nat.two_pow_pos w)⟩

/-- `encodeNatWord w x` preserves exact value whenever `x < 2 ^ w`. -/
theorem encodeNatWord_val {w x : ℕ} (hx : x < 2 ^ w) : (encodeNatWord w x).val = x :=
  Nat.mod_eq_of_lt hx

end ScalingSchedule

section Section22Headlines

/-- Helper: unpack `(distArray b f u).map (encodeNatWord w)` into
`distArray b (fun i ↦ (i.val, (f i).val))` using local `zipIdx` on machine `u`. -/
private lemma zipIdx_map_encodeNatWord {m n b w : ℕ} (hb : 0 < b) (hw : n < 2 ^ w)
    (f : Fin n → Fin n) (u : Fin m) :
    ((distArray b (fun i : Fin n ↦ encodeNatWord w (f i).val) u).zipIdx.map fun q ↦
      (u.val * b + q.2, q.1.val)) =
    distArray b (fun i : Fin n ↦ (i.val, (f i).val)) u := by
  rw [distArray_zipIdx hb, distArray_eq_filterMap, List.map_filterMap]
  refine List.filterMap_congr fun i _ ↦ ?_
  by_cases hdiv : i.val / b = u.val
  · have hdm : u.val * b + i.val % b = i.val := by rw [← hdiv]; exact Nat.div_add_mod' i.val b
    have hval : (encodeNatWord w (f i).val).val = (f i).val :=
      encodeNatWord_val (lt_trans (f i).isLt hw)
    simp only [hdiv, ↓reduceIte, Option.map_some, Option.some.injEq]
    exact Prod.ext hdm hval
  · simp [hdiv]

/-- Fixed-width 2-word encoder for `ℕ × ℕ` into `Fin (2 ^ w)`. -/
private def invEnc (w : ℕ) (p : ℕ × ℕ) : List (Fin (2 ^ w)) :=
  [encodeNatWord w p.1, encodeNatWord w p.2]

/-- Fixed-width 2-word decoder for `ℕ × ℕ` from `Fin (2 ^ w)`. -/
private def invDec (w : ℕ) : List (Fin (2 ^ w)) → Option (ℕ × ℕ)
  | [a, b] => some (a.val, b.val)
  | _ => none

private lemma invDec_invEnc {n w : ℕ} (hw : n < 2 ^ w) (p : ℕ × ℕ)
    (hp : p.1 < n ∧ p.2 < n) :
    invDec w (invEnc w p) = some p := by
  dsimp only [invDec, invEnc]
  rw [encodeNatWord_val (lt_trans hp.1 hw), encodeNatWord_val (lt_trans hp.2 hw)]

/-- **Lemma 2.3 (Inverse Permutation)** (`\label{lem:tools_inv}`, `main.tex:323-326`):
for every constant `0 < δ < 1`, there exist `O_\delta(1)` rounds `R` and constants `C_m, C_s, C_w`
such that for every `n ≥ 1`, there is a uniform deterministic `R`-round MPC protocol on
`m ≤ C_m * ⌈n ^ δ⌉₊` machines, `s ≤ C_s * ⌈n ^ (1 - δ)⌉₊` local space, and `O(log n)`-bit
words (`Fin (2 ^ w)`) that transforms `distArray b (fun i ↦ p i)` into
`distArray b (fun i ↦ p⁻¹ i)` for every permutation `p : Equiv.Perm (Fin n)`. -/
theorem lemma_tools_inv (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ R C_m C_s C_w : ℕ, ∀ (n : ℕ), 1 ≤ n →
      ∃ (m b s w : ℕ) (P : MPCProtocol m (Fin (2 ^ w))),
        0 < m ∧ 0 < b ∧ n ≤ m * b ∧
        m ≤ C_m * ⌈(n : ℝ) ^ δ⌉₊ ∧
        s ≤ C_s * ⌈(n : ℝ) ^ (1 - δ)⌉₊ ∧
        w ≤ C_w * (Nat.log 2 (n + 2) + 1) ∧
        ∀ p : Equiv.Perm (Fin n),
          let init : Fin m → List (Fin (2 ^ w)) :=
            distArray b fun i : Fin n ↦ encodeNatWord w (p i).val
          (∀ u : Fin m, P.run init R u =
            distArray b (fun i : Fin n ↦ encodeNatWord w (p.symm i).val) u) ∧
          P.RespectsSpace init R s := by
  refine ⟨4, 2, 2 * max 2 (scaleSmallBound δ), scaleWordCoeff δ, fun n hn ↦ ?_⟩
  let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hn
  have hcap := scaleWord_capacity hδ0 hδ1 hn
  let m := sch.cs.prod
  let b := sch.b
  let w := scaleWordCoeff δ * (Nat.log 2 (n + 2) + 1)
  have hm : 0 < m := sch.prod_pos
  have hb : 0 < b := sch.hb
  have hnm : n ≤ m * b := sch.hnm
  have hw : n < 2 ^ w := lt_trans (Nat.lt_succ_self n) hcap.1
  let pre : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    (mem.zipIdx.map fun q ↦ (u.val * b + q.2, q.1.val)).flatMap (invEnc w)
  let core : MPCProtocol m (Fin (2 ^ w)) :=
    (mpcInvPermProto m b hm).compileFixed 2 (by omega) (invEnc w) (invDec w)
  let post : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream 2 (by omega) (invDec w) mem).map fun p ↦ encodeNatWord w p.2
  let P : MPCProtocol m (Fin (2 ^ w)) := pre.seq 1 (core.seq 2 post)
  refine ⟨m, b, 2 * b, w, P, hm, hb, hnm, hspec.2.1,
    by rw [mul_assoc]; exact Nat.mul_le_mul_left 2 hspec.2.2.1, le_rfl, fun p ↦ ?_⟩
  intro init
  let initPair : Fin m → List (ℕ × ℕ) := distArray b fun i : Fin n ↦ (i.val, (p i).val)
  let Good : ℕ × ℕ → Prop := fun q ↦ q.1 < n ∧ q.2 < n
  have hlen2 : ∀ l : List (ℕ × ℕ), (l.flatMap (invEnc w)).length = 2 * l.length := by
    intro l
    induction l with | nil => simp | cons x t ih => simp [invEnc, ih]; omega
  have hpre_run : pre.run init 1 = fun u ↦ (initPair u).flatMap (invEnc w) := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [pre, init, initPair]
    rw [zipIdx_map_encodeNatWord hb hw p u]
  have hpre_sp : pre.RespectsSpace init 1 (2 * b) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ le_trans (distArray_length_le hb _ u) (by omega))
      (fun u ↦ by
        dsimp only [init]; rw [zipIdx_map_encodeNatWord hb hw p u, hlen2]
        exact Nat.mul_le_mul_left 2 (distArray_length_le hb _ u))
  have hcore_pg := mpcInvPermProto_preservesGood (b := b) hm p
  have hcore_run : core.run (fun u ↦ (initPair u).flatMap (invEnc w)) 2 =
      fun u ↦ (distArray b (fun j : Fin n ↦ (j.val, (p.symm j).val)) u).flatMap (invEnc w) := by
    have hr := MPCProtocol.compileFixed_run_of_good 2 (by omega) Good (invEnc w) (invDec w)
      (fun _ ↦ rfl) (fun x hx ↦ invDec_invEnc hw x hx) (mpcInvPermProto m b hm) initPair 2
      ((MPCProtocol.preservesGood_iff ..).mp hcore_pg).1
      ((MPCProtocol.preservesGood_iff ..).mp hcore_pg).2 2 le_rfl
    rw [hr]; funext u; rw [mpcInvPermProto_correct hm hb hnm p u]
  have hcore_sp : core.RespectsSpace (fun u ↦ (initPair u).flatMap (invEnc w)) 2 (2 * b) :=
    MPCProtocol.compileFixed_respectsSpace_of_good 2 (by omega) Good (invEnc w) (invDec w)
      (fun _ ↦ rfl) (fun x hx ↦ invDec_invEnc hw x hx)
      (mpcInvPermProto_respectsSpace hm hb hnm p)
      ((MPCProtocol.preservesGood_iff ..).mp hcore_pg).1
      ((MPCProtocol.preservesGood_iff ..).mp hcore_pg).2
  have hgood_out : ∀ u,
      ∀ x ∈ distArray (m := m) b (fun j : Fin n ↦ (j.val, (p.symm j).val)) u,
        Good x := fun u x hx ↦ by
    rw [distArray_eq_filterMap, List.mem_filterMap] at hx
    rcases hx with ⟨j, _, hj⟩; split_ifs at hj; simp only [Option.some.injEq] at hj; subst hj
    exact ⟨j.isLt, (p.symm j).isLt⟩
  have hpost_run : post.run
      (fun u ↦ (distArray b (fun j : Fin n ↦ (j.val, (p.symm j).val)) u).flatMap (invEnc w)) 1 =
      distArray b fun j : Fin n ↦ encodeNatWord w (p.symm j).val := by
    funext u; rw [MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good 2 (by omega) Good (invEnc w) (invDec w)
      (fun _ ↦ rfl) (fun x hx ↦ invDec_invEnc hw x hx) _ (hgood_out u)]
    rw [distArray_eq_filterMap, distArray_eq_filterMap, List.map_filterMap]
    refine List.filterMap_congr fun i _ ↦ ?_
    by_cases h : i.val / b = u.val <;> simp [h]
  have hpost_sp : post.RespectsSpace
      (fun u ↦ (distArray b (fun j : Fin n ↦ (j.val, (p.symm j).val)) u).flatMap (invEnc w)) 1
      (2 * b) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by rw [hlen2]; exact Nat.mul_le_mul_left 2 (distArray_length_le hb _ u))
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good 2 (by omega) Good (invEnc w) (invDec w)
          (fun _ ↦ rfl) (fun x hx ↦ invDec_invEnc hw x hx) _ (hgood_out u), List.length_map]
        exact le_trans (distArray_length_le hb _ u) (by omega))
  refine ⟨fun u ↦ ?_, ?_⟩
  · change P.run init (1 + (2 + 1)) u = _
    dsimp only [P]
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, hpost_run]
  · change P.RespectsSpace init (1 + (2 + 1)) (2 * b)
    dsimp only [P]
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    exact hpost_sp

/-- Fixed-width 4-word encoder for `TreeMsg M ⊕ M × M` into `M ⊕ Fin (2 ^ w)`. -/
private def prefixEnc {M : Type*} (w : ℕ) :
    (TreeMsg M ⊕ M × M) → List (M ⊕ Fin (2 ^ w))
  | Sum.inl (Sum.inl (lv, cid, x)) =>
      [Sum.inr (encodeNatWord w 0), Sum.inr (encodeNatWord w lv),
       Sum.inr (encodeNatWord w cid), Sum.inl x]
  | Sum.inl (Sum.inr (lv, x)) =>
      [Sum.inr (encodeNatWord w 1), Sum.inr (encodeNatWord w lv),
       Sum.inr (encodeNatWord w 0), Sum.inl x]
  | Sum.inr (a, b) =>
      [Sum.inr (encodeNatWord w 2), Sum.inl a, Sum.inl b, Sum.inr (encodeNatWord w 0)]

/-- Fixed-width 4-word decoder for `TreeMsg M ⊕ M × M` from `M ⊕ Fin (2 ^ w)`. -/
private def prefixDec {M : Type*} (w : ℕ) :
    List (M ⊕ Fin (2 ^ w)) → Option (TreeMsg M ⊕ M × M)
  | [Sum.inr t, Sum.inr lv, Sum.inr cid, Sum.inl x] =>
      if t.val = 0 then some (Sum.inl (Sum.inl (lv.val, cid.val, x)))
      else if t.val = 1 then some (Sum.inl (Sum.inr (lv.val, x)))
      else none
  | [Sum.inr t, Sum.inl a, Sum.inl b, Sum.inr _] =>
      if t.val = 2 then some (Sum.inr (a, b)) else none
  | _ => none

private lemma prefixEnc_length {M : Type*} (w : ℕ) (msg : TreeMsg M ⊕ M × M) :
    (prefixEnc w msg).length = 4 := by
  cases msg with
  | inl t => cases t <;> rfl
  | inr p => rfl

private lemma prefixDec_prefixEnc {M : Type*} {B L w : ℕ}
    (hL : L < 2 ^ w) (hB : B < 2 ^ w) (h2 : 2 < 2 ^ w)
    (msg : TreeMsg M ⊕ M × M)
    (hgood : match msg with | Sum.inl t => TreeMsgGood B L t | Sum.inr _ => True) :
    prefixDec w (prefixEnc w msg) = some msg := by
  cases msg with
  | inl t =>
    cases t with
    | inl p =>
      rcases p with ⟨lv, cid, x⟩
      rcases (treeMsgGood_inl B L lv cid x).mp hgood with ⟨hl, hcid⟩
      dsimp only [prefixEnc, prefixDec]
      rw [encodeNatWord_val (by omega), encodeNatWord_val (lt_of_le_of_lt hl hL),
        encodeNatWord_val (lt_trans hcid hB)]
      simp
    | inr p =>
      rcases p with ⟨lv, x⟩
      have hl : lv ≤ L := (treeMsgGood_inr B L lv x).mp hgood
      dsimp only [prefixEnc, prefixDec]
      rw [encodeNatWord_val (by omega), encodeNatWord_val (lt_of_le_of_lt hl hL)]
      simp
  | inr p =>
    rcases p with ⟨a, b⟩
    dsimp only [prefixEnc, prefixDec]
    rw [encodeNatWord_val h2]
    simp

/-- Inclusive prefix product of `A : Fin n → M` at index `i : Fin n`. -/
def inclusivePrefixVal {M : Type*} (op : M → M → M) (e : M) {n : ℕ}
    (A : Fin n → M) (i : Fin n) : M :=
  ((List.finRange n).take (i.val + 1)).foldl (fun acc j ↦ op acc (A j)) e

/-- **Lemma 2.4 (Prefix Sums)** (`\label{lem:tools_prefix}`, `main.tex:332-334`):
for every constant `0 < δ < 1`, there exist `O_\delta(1)` rounds `R` and constants `C_m, C_s, C_w`
such that for every `n ≥ 1` and every associative monoid `(M, op, e)`, there is a uniform
deterministic `R`-round MPC protocol on `m ≤ C_m * ⌈n ^ δ⌉₊` machines with
`s ≤ C_s * ⌈n ^ (1 - δ)⌉₊` local space and word alphabet `M ⊕ Fin (2 ^ w)`
(`w ≤ C_w * (Nat.log 2 (n + 2) + 1)`) computing `inclusivePrefixVal op e A` from `distArray b A`.
-/
theorem lemma_tools_prefix (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ R C_m C_s C_w : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ {M : Type*} (op : M → M → M) (e : M),
      (∀ x y z, op (op x y) z = op x (op y z)) → (∀ x, op e x = x) → (∀ x, op x e = x) →
      ∃ (m b s w : ℕ) (P : MPCProtocol m (M ⊕ Fin (2 ^ w))),
        0 < m ∧ 0 < b ∧ n ≤ m * b ∧
        m ≤ C_m * ⌈(n : ℝ) ^ δ⌉₊ ∧
        s ≤ C_s * ⌈(n : ℝ) ^ (1 - δ)⌉₊ ∧
        w ≤ C_w * (Nat.log 2 (n + 2) + 1) ∧
        ∀ A : Fin n → M,
          let init : Fin m → List (M ⊕ Fin (2 ^ w)) := fun u ↦ (distArray b A u).map Sum.inl
          (∀ u : Fin m, P.run init R u =
            (distArray b (inclusivePrefixVal op e A) u).map Sum.inl) ∧
          P.RespectsSpace init R s := by
  let L := scaleDepthBound δ + 1
  refine ⟨2 * L + 4, 2, (20 * (L + 2) + 20) * max 2 (scaleSmallBound δ), scaleWordCoeff δ,
    fun n hn M op e hAssoc hLeft hRight ↦ ?_⟩
  let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hn
  have hcap := scaleWord_capacity hδ0 hδ1 hn
  let m := sch.cs.prod
  let B := sch.H
  let b := sch.b
  let w := scaleWordCoeff δ * (Nat.log 2 (n + 2) + 1)
  have hm : 0 < m := sch.prod_pos
  have hB : 0 < B := by have := sch.hH; omega
  have hL : 1 ≤ L := Nat.succ_pos _
  have hb : 0 < b := sch.hb
  have hnm : n ≤ m * b := sch.hnm
  have hmL : m ≤ B ^ L :=
    le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right hB (le_trans hspec.1 (Nat.le_succ _)))
  let Good : (TreeMsg M ⊕ M × M) → Prop := Sum.elim (TreeMsgGood B L) fun _ ↦ True
  let pre : MPCProtocol m (M ⊕ Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (mem.filterMap fun z ↦ match z with | Sum.inl x => some x | Sum.inr _ => none).flatMap
      fun x ↦ prefixEnc w (Sum.inr (x, e))
  let core : MPCProtocol m (M ⊕ Fin (2 ^ w)) :=
    (mpcPrefixScanInclProto m B L op e).compileFixed 4 (by omega) (prefixEnc w) (prefixDec w)
  let post : MPCProtocol m (M ⊕ Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream 4 (by omega) (prefixDec w) mem).filterMap fun msg ↦
      match msg with | Sum.inr (_, pref) => some (Sum.inl pref) | Sum.inl _ => none
  let P : MPCProtocol m (M ⊕ Fin (2 ^ w)) := pre.seq 1 (core.seq (2 * L + 2) post)
  let s := 4 * ((L + 1) * B + 1 + b)
  have hs_le : s ≤
      (20 * (L + 2) + 20) * max 2 (scaleSmallBound δ) * ⌈(n : ℝ) ^ (1 - δ)⌉₊ := by
    set X := max 2 (scaleSmallBound δ) * ⌈(n : ℝ) ^ (1 - δ)⌉₊
    have hHb : B ≤ b + 4 := hspec.2.2.2.1
    have hb_le : b ≤ X := hspec.2.2.1
    have hS1 : 1 ≤ ⌈(n : ℝ) ^ (1 - δ)⌉₊ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)))
    have hX1 : 1 ≤ X := le_trans (by omega) (Nat.mul_le_mul (le_max_left 2 _) hS1)
    have hB_le : B ≤ 5 * X := by omega
    have h1 : (L + 1) * B ≤ (L + 1) * (5 * X) := Nat.mul_le_mul_left (L + 1) hB_le
    have h2 : s ≤ (20 * (L + 1) + 8) * X := by
      dsimp only [s]; nlinarith
    rw [mul_assoc]
    exact le_trans h2 (Nat.mul_le_mul_right X (by omega))
  refine ⟨m, b, s, w, P, hm, hb, hnm, hspec.2.1, hs_le, le_rfl, fun A ↦ ?_⟩
  intro init
  let xs : Fin m → List M := distArray b A
  let initMsg : Fin m → List (TreeMsg M ⊕ M × M) :=
    fun u ↦ (xs u).map fun x ↦ Sum.inr (x, e)
  have hfm_inl : ∀ l : List M,
      ((l.map (Sum.inl (β := Fin (2 ^ w)))).filterMap fun z ↦
        match z with | Sum.inl x => some x | Sum.inr _ => none) = l := fun l ↦ by
    induction l with | nil => rfl | cons x t ih => simp [ih]
  have hpre_run : pre.run init 1 = fun u ↦ (initMsg u).flatMap (prefixEnc w) := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [pre, init, initMsg, xs]
    rw [hfm_inl, List.flatMap_map]
  have hlen4 : ∀ l : List (TreeMsg M ⊕ M × M),
      (l.flatMap (prefixEnc w)).length = 4 * l.length := fun l ↦ by
    induction l with | nil => simp | cons x t ih => simp [prefixEnc_length, ih]; omega
  have hpre_sp : pre.RespectsSpace init 1 s :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, s]; rw [List.length_map]
        have := distArray_length_le hb A u; omega)
      (fun u ↦ by
        dsimp only [init]
        rw [hfm_inl, ← List.flatMap_map (f := fun x ↦ Sum.inr (x, e)), hlen4]
        simp only [List.length_map]; have := distArray_length_le hb A u; dsimp only [s]; omega)
  have hcore_pg := mpcPrefixScanInclProto_preservesGood (L := L) op e hB xs
  have hB_lt : B < 2 ^ w := lt_of_le_of_lt (le_self_pow₀ hB (by omega : L ≠ 0)) hcap.2.2.2.1
  have hdec : ∀ x, Good x → prefixDec w (prefixEnc w x) = some x := fun x hx ↦
    prefixDec_prefixEnc (L := L)
      (by have h := hcap.2.2.2.2; change L + 16 < 2 ^ w at h; omega) hB_lt
      (by have h := hcap.2.2.2.2; change L + 16 < 2 ^ w at h; omega) x
      (by cases x <;> exact hx)
  have hcore_run : core.run (fun u ↦ (initMsg u).flatMap (prefixEnc w)) (2 * L + 2) =
      fun u ↦ ((mpcPrefixScanInclProto m B L op e).run initMsg (2 * L + 2) u).flatMap
        (prefixEnc w) :=
    MPCProtocol.compileFixed_run_of_good 4 (by omega) Good (prefixEnc w) (prefixDec w)
      (prefixEnc_length w) hdec (mpcPrefixScanInclProto m B L op e) initMsg (2 * L + 2)
      ((MPCProtocol.preservesGood_iff ..).mp hcore_pg).1
      ((MPCProtocol.preservesGood_iff ..).mp hcore_pg).2 (2 * L + 2) le_rfl
  have hcore_sp : core.RespectsSpace (fun u ↦ (initMsg u).flatMap (prefixEnc w)) (2 * L + 2) s :=
    MPCProtocol.compileFixed_respectsSpace_of_good 4 (by omega) Good (prefixEnc w) (prefixDec w)
      (prefixEnc_length w) hdec
      (mpcPrefixScanInclProto_respectsSpace op e hAssoc hLeft hRight hB hmL xs
        (fun u ↦ distArray_length_le hb A u))
      ((MPCProtocol.preservesGood_iff ..).mp hcore_pg).1
      ((MPCProtocol.preservesGood_iff ..).mp hcore_pg).2
  have hscan_flat : (List.finRange m).flatMap (fun u ↦
      (scanListIncl op (rangeProd op e (fun w ↦ (xs w).foldl op e) 0 u.val)
        (xs u)).map Prod.snd) =
      (List.finRange n).map (inclusivePrefixVal op e A) := by
    rw [← List.map_flatMap, flatMap_scanListIncl op e hAssoc hLeft hRight xs]
    have hflat_xs : (List.finRange m).flatMap xs = List.ofFn A := distArray_flatMap_eq hb hnm A
    rw [hflat_xs]
    have haux : ∀ k ≤ n,
        (scanListIncl op e ((List.finRange n).take k |>.map A)).map Prod.snd =
          ((List.finRange n).take k).map (inclusivePrefixVal op e A) := by
      intro k hk; induction k with
      | zero => simp [scanListIncl_nil]
      | succ k ih =>
        have htake : (List.finRange n).take (k + 1) =
            (List.finRange n).take k ++ [⟨k, hk⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp; omega)]; simp
        rw [htake, List.map_append, List.map_singleton, scanListIncl_append, List.map_append,
          ih (by omega), List.map_append, List.map_singleton]
        congr 1
        simp only [scanListIncl_cons, scanListIncl_nil, List.map_cons, List.map_nil,
          inclusivePrefixVal, htake, List.foldl_append, List.foldl_cons, List.foldl_nil]
        congr 1; rw [List.foldl_map]
    have h1 := haux n le_rfl
    rwa [List.take_of_length_le (by simp), ← List.ofFn_eq_map] at h1
  let scanSlice : Fin m → List M := fun w ↦
    (scanListIncl op (rangeProd op e (fun v ↦ (xs v).foldl op e) 0 w.val) (xs w)).map Prod.snd
  have hscan_u : ∀ u : Fin m, scanSlice u = distArray b (inclusivePrefixVal op e A) u := by
    intro u
    have hslice_len : ∀ w : Fin m,
        (scanSlice w).length = (distArray (m := m) b (inclusivePrefixVal op e A) w).length :=
      fun w ↦ by
        dsimp only [scanSlice, xs]
        rw [List.length_map, scanListIncl_length, distArray_eq_filterMap, distArray_eq_filterMap]
        generalize List.finRange n = L; induction L with
        | nil => rfl | cons a t ih => simp only [List.filterMap_cons]; split_ifs <;> simp [ih]
    have hflat_rhs : (List.finRange m).flatMap (distArray b (inclusivePrefixVal op e A)) =
        (List.finRange n).map (inclusivePrefixVal op e A) := by
      rw [distArray_flatMap_eq hb hnm, List.ofFn_eq_map]
    have hEq_flat : (List.finRange m).flatMap scanSlice =
        (List.finRange m).flatMap (distArray b (inclusivePrefixVal op e A)) :=
      hscan_flat.trans hflat_rhs.symm
    have hsplit : List.finRange m =
        (List.finRange m).take u.val ++ u :: (List.finRange m).drop (u.val + 1) := by
      have : (List.finRange m).drop u.val = u :: (List.finRange m).drop (u.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp only [List.length_finRange]; exact u.isLt)]
        simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta]
      rw [← this, List.take_append_drop]
    have hpref_len : (((List.finRange m).take u.val).flatMap scanSlice).length =
        (((List.finRange m).take u.val).flatMap (distArray b (inclusivePrefixVal op e A))).length :=
      by
        rw [List.length_flatMap, List.length_flatMap]; congr 1
        exact List.map_congr_left fun w _ ↦ hslice_len w
    rw [hsplit, List.flatMap_append, List.flatMap_cons, List.flatMap_append,
      List.flatMap_cons] at hEq_flat
    have htail := (List.append_inj hEq_flat hpref_len).2
    exact (List.append_inj htail (hslice_len u)).1
  have hpost_run : post.run
      (fun u ↦ ((mpcPrefixScanInclProto m B L op e).run initMsg (2 * L + 2) u).flatMap
        (prefixEnc w)) 1 =
      fun u ↦ (distArray b (inclusivePrefixVal op e A) u).map Sum.inl := by
    funext u; rw [MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good 4 (by omega) Good (prefixEnc w) (prefixDec w)
      (prefixEnc_length w) hdec _
      (fun x hx ↦ MPCProtocol.preservesGood_run_mem hcore_pg le_rfl u hx)]
    rw [mpcPrefixScanInclProto_correct op e hAssoc hLeft hRight hB hL hmL xs u]
    have hfm : ∀ l : List (M × M),
        ((l.map (Sum.inr (α := TreeMsg M))).filterMap fun msg ↦
          match msg with | Sum.inr (_, pref) => some (Sum.inl pref) | Sum.inl _ => none) =
        (l.map Prod.snd).map (Sum.inl (β := Fin (2 ^ w))) := fun l ↦ by
      induction l with | nil => rfl | cons p t ih => simp [ih]
    rw [hfm]; exact congrArg (List.map Sum.inl) (hscan_u u)
  have hpost_sp : post.RespectsSpace
      (fun u ↦ ((mpcPrefixScanInclProto m B L op e).run initMsg (2 * L + 2) u).flatMap
        (prefixEnc w)) 1 s :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        have := ((MPCProtocol.respectsSpace_iff ..).mp hcore_sp).2.2 (2 * L + 2) le_rfl u
        rwa [hcore_run] at this)
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good 4 (by omega) Good (prefixEnc w) (prefixDec w)
          (prefixEnc_length w) hdec _
          (fun x hx ↦ MPCProtocol.preservesGood_run_mem hcore_pg le_rfl u hx),
          mpcPrefixScanInclProto_correct op e hAssoc hLeft hRight hB hL hmL xs u]
        refine le_trans (List.length_filterMap_le _ _) ?_
        rw [List.length_map, scanListIncl_length]
        have := distArray_length_le hb A u; dsimp only [xs, s]; omega)
  have hRsplit : 2 * L + 4 = 1 + ((2 * L + 2) + 1) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, hpost_run]
  · rw [hRsplit]; dsimp only [P]
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    exact hpost_sp

/-- Fixed-width 3-word encoder for `ℕ × WithTop α` into `α ⊕ Fin (2 ^ w)`. -/
private def sortEnc {α : Type*} (w : ℕ) : (ℕ × WithTop α) → List (α ⊕ Fin (2 ^ w))
  | (off, WithTop.some a) =>
      [Sum.inr (encodeNatWord w 0), Sum.inr (encodeNatWord w off), Sum.inl a]
  | (off, ⊤) =>
      [Sum.inr (encodeNatWord w 1), Sum.inr (encodeNatWord w off), Sum.inr (encodeNatWord w 0)]

/-- Fixed-width 3-word decoder for `ℕ × WithTop α` from `α ⊕ Fin (2 ^ w)`. -/
private def sortDec {α : Type*} (w : ℕ) :
    List (α ⊕ Fin (2 ^ w)) → Option (ℕ × WithTop α)
  | [Sum.inr t, Sum.inr off, Sum.inl a] =>
      if t.val = 0 then some (off.val, WithTop.some a) else none
  | [Sum.inr t, Sum.inr off, Sum.inr _] =>
      if t.val = 1 then some (off.val, ⊤) else none
  | _ => none

private lemma sortEnc_length {α : Type*} (w : ℕ) (p : ℕ × WithTop α) :
    (sortEnc w p).length = 3 := by
  cases p with | mk _ x => cases x <;> rfl

private lemma sortDec_sortEnc {α : Type*} {b_sort w : ℕ}
    (hb : b_sort < 2 ^ w) (h1 : 1 < 2 ^ w) (p : ℕ × WithTop α) (hp : p.1 < b_sort) :
    sortDec w (sortEnc w p) = some p := by
  cases p with
  | mk off x =>
    cases x with
    | top =>
      dsimp only [sortEnc, sortDec]
      rw [encodeNatWord_val h1, encodeNatWord_val (lt_trans hp hb)]; simp
    | coe a =>
      dsimp only [sortEnc, sortDec]
      rw [encodeNatWord_val (by omega), encodeNatWord_val (lt_trans hp hb)]; simp

private lemma distArray_list_congr {m b : ℕ} {X : Type*} {l₁ l₂ : List X}
    (h : l₁ = l₂) (u : Fin m) :
    distArray b (fun i : Fin l₁.length ↦ l₁[i.val]) u =
      distArray b (fun i : Fin l₂.length ↦ l₂[i.val]) u := by
  subst h; rfl

/-- Monotonicity of `colSortRounds`. -/
theorem colSortRounds_mono : Monotone colSortRounds :=
  monotone_nat_of_le_succ fun d ↦ by rw [colSortRounds_succ]; omega

/-- **Lemma 2.5 (Sorting)** (`\label{lem:tools_sort}`, `main.tex:337-339`):
for every constant `0 < δ < 1`, there exist `O_\delta(1)` rounds `R` and constants `C_m, C_s, C_w`
such that for every `n ≥ 1` and `[LinearOrder α]`, there is a uniform deterministic `R`-round MPC
protocol on `m ≤ C_m * ⌈n ^ δ⌉₊` machines with `s ≤ C_s * ⌈n ^ (1 - δ)⌉₊` local space and alphabet
`α ⊕ Fin (2 ^ w)` (`w ≤ C_w * (Nat.log 2 (n + 2) + 1)`) sorting `distArray b A` into
`distArray (2 * b) sorted` (`sorted = (List.ofFn A).mergeSort (· ≤ ·)`). -/
theorem lemma_tools_sort (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ R C_m C_s C_w : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ {α : Type*} [LinearOrder α],
      ∃ (m b s w : ℕ) (P : MPCProtocol m (α ⊕ Fin (2 ^ w))),
        0 < m ∧ 0 < b ∧ n ≤ m * b ∧
        m ≤ C_m * ⌈(n : ℝ) ^ δ⌉₊ ∧
        s ≤ C_s * ⌈(n : ℝ) ^ (1 - δ)⌉₊ ∧
        w ≤ C_w * (Nat.log 2 (n + 2) + 1) ∧
        ∀ A : Fin n → α,
          let sorted := (List.ofFn A).mergeSort (fun x y ↦ decide (x ≤ y))
          let init : Fin m → List (α ⊕ Fin (2 ^ w)) := fun u ↦ (distArray b A u).map Sum.inl
          sorted.Perm (List.ofFn A) ∧
          sorted.Pairwise (· ≤ ·) ∧
          (∀ u : Fin m, P.run init R u =
            (distArray (2 * b) (fun i : Fin sorted.length ↦ sorted[i.val]) u).map Sum.inl) ∧
          P.RespectsSpace init R s := by
  let D := scaleDepthBound δ
  refine ⟨colSortRounds D + 4, 2, 6 * max 2 (scaleSmallBound δ), scaleWordCoeff δ,
    fun n hn α _ ↦ ?_⟩
  let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hn
  have hcap := scaleWord_capacity hδ0 hδ1 hn
  let m := sch.cs.prod
  let b := sch.b
  let b_sort := 2 * b
  let w := scaleWordCoeff δ * (Nat.log 2 (n + 2) + 1)
  have hm : 0 < m := sch.prod_pos
  have hb : 0 < b := sch.hb
  have hbs : 0 < b_sort := by dsimp only [b_sort]; omega
  have h2bs : 2 ∣ b_sort := ⟨b, rfl⟩
  have hnm : n ≤ m * b := sch.hnm
  have hcs1 : ∀ c ∈ sch.cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (sch.hcs c hc).1
  have hcs_adm := sch.colSort_admissible
  have hR_le : colSortRounds sch.cs.length + 2 ≤ colSortRounds D + 2 :=
    Nat.add_le_add_right (colSortRounds_mono hspec.1) 2
  let pre : MPCProtocol m (α ⊕ Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (mem.filterMap fun z ↦ match z with | Sum.inl a => some a | Sum.inr _ => none).flatMap
      fun a ↦ sortEnc w (0, WithTop.some a)
  let core : MPCProtocol m (α ⊕ Fin (2 ^ w)) :=
    ((mpcSortArrayProto (α := α) b_sort sch.cs hcs1).padRounds
      (colSortRounds sch.cs.length + 2)).compileFixed 3 (by omega) (sortEnc w) (sortDec w)
  let post : MPCProtocol m (α ⊕ Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream 3 (by omega) (sortDec w) mem).filterMap fun p ↦
      match p with | (_, WithTop.some a) => some (Sum.inl a) | (_, ⊤) => none
  let P : MPCProtocol m (α ⊕ Fin (2 ^ w)) := pre.seq 1 (core.seq (colSortRounds D + 2) post)
  have hs_le : 3 * b_sort ≤ 6 * max 2 (scaleSmallBound δ) * ⌈(n : ℝ) ^ (1 - δ)⌉₊ := by
    have := hspec.2.2.1; dsimp only [b_sort]; nlinarith
  refine ⟨m, b, 3 * b_sort, w, P, hm, hb, hnm, hspec.2.1, hs_le, le_rfl, fun A ↦ ?_⟩
  intro sorted init
  have hperm : sorted.Perm (List.ofFn A) := List.mergeSort_perm _ _
  have hpw : sorted.Pairwise (· ≤ ·) :=
    List.Pairwise.imp (fun h ↦ of_decide_eq_true h)
      (List.pairwise_mergeSort (fun _ _ _ hab hbc ↦ by
        simp only [decide_eq_true_eq] at hab hbc ⊢; exact le_trans hab hbc)
        (fun a c ↦ by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total a c) _)
  let xs : Fin m → List α := distArray b A
  have hxs_le : ∀ u, (xs u).length ≤ b_sort := fun u ↦
    le_trans (distArray_length_le hb A u) (by dsimp only [b_sort]; omega)
  have hflat_xs : (List.finRange m).flatMap xs = List.ofFn A := distArray_flatMap_eq hb hnm A
  let initMsg : Fin m → List (ℕ × WithTop α) :=
    fun u ↦ (xs u).map fun a ↦ (0, WithTop.some a)
  have hfm_inl : ∀ l : List α,
      ((l.map (Sum.inl (β := Fin (2 ^ w)))).filterMap fun z ↦
        match z with | Sum.inl a => some a | Sum.inr _ => none) = l := fun l ↦ by
    induction l with | nil => rfl | cons x t ih => simp [ih]
  have hlen3 : ∀ l : List (ℕ × WithTop α), (l.flatMap (sortEnc w)).length = 3 * l.length :=
    fun l ↦ by induction l with | nil => simp | cons x t ih => simp [sortEnc_length, ih]; omega
  have hpre_run : pre.run init 1 = fun u ↦ (initMsg u).flatMap (sortEnc w) := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [pre, init, initMsg, xs]
    rw [hfm_inl, List.flatMap_map]
  have hpre_sp : pre.RespectsSpace init 1 (3 * b_sort) :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init]; rw [List.length_map]
        have := hxs_le u; dsimp only [xs] at this; omega)
      (fun u ↦ by
        dsimp only [init]
        rw [hfm_inl, ← List.flatMap_map (f := fun a ↦ (0, WithTop.some a)), hlen3]
        simp only [List.length_map]; exact Nat.mul_le_mul_left 3 (hxs_le u))
  have hsort := mpcSortArrayProto_correct_and_space hbs h2bs sch.cs hcs_adm xs hxs_le
  have hpg := mpcSortArrayProto_preservesGood hbs h2bs sch.cs hcs_adm xs hxs_le
  have hpad_pg := MPCProtocol.preservesGood_padRounds hpg hR_le
  have hpad_sp := MPCProtocol.respectsSpace_padRounds hsort.2 hR_le
  have hdec : ∀ p : ℕ × WithTop α, p.1 < b_sort → sortDec w (sortEnc w p) = some p := by
    intro p hp
    exact sortDec_sortEnc
      (by have h1 := hcap.2.1; change 2 * b + 1 < 2 ^ w at h1; dsimp only [b_sort]; omega)
      (by have h2 := hcap.2.2.2.2; change _ + 16 < 2 ^ w at h2; omega) p hp
  have hcore_run : core.run (fun u ↦ (initMsg u).flatMap (sortEnc w)) (colSortRounds D + 2) =
      fun u ↦ ((distArray b_sort (fun i : Fin sorted.length ↦ sorted[i.val]) u).map
        fun a ↦ (0, WithTop.some a)).flatMap (sortEnc w) := by
    have hr := MPCProtocol.compileFixed_run_of_good 3 (by omega)
      (fun p : ℕ × WithTop α ↦ p.1 < b_sort) (sortEnc w) (sortDec w) (sortEnc_length w) hdec
      ((mpcSortArrayProto (α := α) b_sort sch.cs hcs1).padRounds
        (colSortRounds sch.cs.length + 2))
      initMsg (colSortRounds D + 2)
      ((MPCProtocol.preservesGood_iff ..).mp hpad_pg).1
      ((MPCProtocol.preservesGood_iff ..).mp hpad_pg).2 (colSortRounds D + 2) le_rfl
    rw [hr]; funext u; rw [MPCProtocol.run_padRounds _ _ hR_le]
    have h1 := hsort.1 u
    have hms : ((List.finRange m).flatMap xs).mergeSort
        (fun x y ↦ decide (x ≤ y)) = sorted := by
      dsimp only [sorted]; rw [hflat_xs]
    rw [h1, distArray_list_congr hms u]
  have hcore_sp : core.RespectsSpace (fun u ↦ (initMsg u).flatMap (sortEnc w))
      (colSortRounds D + 2) (3 * b_sort) :=
    MPCProtocol.compileFixed_respectsSpace_of_good 3 (by omega)
      (fun p : ℕ × WithTop α ↦ p.1 < b_sort) (sortEnc w) (sortDec w) (sortEnc_length w) hdec
      hpad_sp ((MPCProtocol.preservesGood_iff ..).mp hpad_pg).1
      ((MPCProtocol.preservesGood_iff ..).mp hpad_pg).2
  have hRsplit : colSortRounds D + 4 = 1 + ((colSortRounds D + 2) + 1) := by omega
  refine ⟨hperm, hpw, fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good 3 (by omega) (fun p : ℕ × WithTop α ↦ p.1 < b_sort)
      (sortEnc w) (sortDec w) (sortEnc_length w) hdec _
      (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact hbs)]
    generalize distArray (m := m) b_sort (fun i : Fin sorted.length ↦ sorted[i.val]) u = L
    induction L with | nil => rfl | cons a t ih => simp [ih]
  · rw [hRsplit]; dsimp only [P]
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [hlen3, List.length_map]
        exact Nat.mul_le_mul_left 3 (distArray_length_le hbs _ u))
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good 3 (by omega)
          (fun p : ℕ × WithTop α ↦ p.1 < b_sort)
          (sortEnc w) (sortDec w) (sortEnc_length w) hdec _
          (fun x hx ↦ by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact hbs)]
        exact le_trans (List.length_filterMap_le _ _)
          (by rw [List.length_map]; have := distArray_length_le hbs
                (fun i : Fin sorted.length ↦ sorted[i.val]) u; omega))

/-- Fixed-width 5-word encoder for `SearchMsg K NIdx M` into `K ⊕ Fin (2 ^ w)`. -/
private def searchEnc {K : Type*} {NIdx M : ℕ} (w : ℕ) :
    SearchMsg K NIdx M → List (K ⊕ Fin (2 ^ w))
  | SearchMsg.inArr a =>
      [Sum.inr (encodeNatWord w 0), Sum.inl a, Sum.inr (encodeNatWord w 0),
       Sum.inr (encodeNatWord w 0), Sum.inr (encodeNatWord w 0)]
  | SearchMsg.inQry q =>
      [Sum.inr (encodeNatWord w 1), Sum.inl q, Sum.inr (encodeNatWord w 0),
       Sum.inr (encodeNatWord w 0), Sum.inr (encodeNatWord w 0)]
  | SearchMsg.sort (off, ⊤) =>
      [Sum.inr (encodeNatWord w 2), Sum.inr (encodeNatWord w off), Sum.inr (encodeNatWord w 0),
       Sum.inr (encodeNatWord w 0), Sum.inr (encodeNatWord w 0)]
  | SearchMsg.sort (off, WithTop.some k) =>
      [Sum.inr (encodeNatWord w 3), Sum.inr (encodeNatWord w off), Sum.inl (ofLex k).1,
       Sum.inr (encodeNatWord w (if (ofLex (ofLex k).2).1 then 1 else 0)),
       Sum.inr (encodeNatWord w (ofLex (ofLex k).2).2.val)]
  | SearchMsg.scan (Sum.inl (Sum.inl (lv, cid, v))) =>
      [Sum.inr (encodeNatWord w 4), Sum.inr (encodeNatWord w lv), Sum.inr (encodeNatWord w cid),
       Sum.inr (encodeNatWord w v.val), Sum.inr (encodeNatWord w 0)]
  | SearchMsg.scan (Sum.inl (Sum.inr (lv, v))) =>
      [Sum.inr (encodeNatWord w 5), Sum.inr (encodeNatWord w lv), Sum.inr (encodeNatWord w 0),
       Sum.inr (encodeNatWord w v.val), Sum.inr (encodeNatWord w 0)]
  | SearchMsg.scan (Sum.inr (a, b)) =>
      [Sum.inr (encodeNatWord w 6), Sum.inr (encodeNatWord w a.val),
       Sum.inr (encodeNatWord w b.val), Sum.inr (encodeNatWord w 0), Sum.inr (encodeNatWord w 0)]
  | SearchMsg.tag isArr idx =>
      [Sum.inr (encodeNatWord w 7), Sum.inr (encodeNatWord w (if isArr then 1 else 0)),
       Sum.inr (encodeNatWord w idx.val), Sum.inr (encodeNatWord w 0), Sum.inr (encodeNatWord w 0)]
  | SearchMsg.routed off r =>
      [Sum.inr (encodeNatWord w 8), Sum.inr (encodeNatWord w off), Sum.inr (encodeNatWord w r.val),
       Sum.inr (encodeNatWord w 0), Sum.inr (encodeNatWord w 0)]
  | SearchMsg.outRank r =>
      [Sum.inr (encodeNatWord w 9), Sum.inr (encodeNatWord w r.val), Sum.inr (encodeNatWord w 0),
       Sum.inr (encodeNatWord w 0), Sum.inr (encodeNatWord w 0)]

/-- Fixed-width 5-word decoder for `SearchMsg K NIdx M` from `K ⊕ Fin (2 ^ w)`. -/
private def searchDec {K : Type*} {NIdx M : ℕ} (w : ℕ) :
    List (K ⊕ Fin (2 ^ w)) → Option (SearchMsg K NIdx M)
  | [Sum.inr t, Sum.inl a, Sum.inr _, Sum.inr _, Sum.inr _] =>
      if t.val = 0 then some (SearchMsg.inArr a)
      else if t.val = 1 then some (SearchMsg.inQry a)
      else none
  | [Sum.inr t, Sum.inr off, Sum.inl k, Sum.inr flg, Sum.inr idx] =>
      if t.val = 3 then
        if h : idx.val < NIdx then
          some (SearchMsg.sort (off.val, WithTop.some
            (toLex (k, toLex (decide (flg.val = 1), ⟨idx.val, h⟩)))))
        else none
      else none
  | [Sum.inr t, Sum.inr a, Sum.inr b, Sum.inr c, Sum.inr _] =>
      if t.val = 2 then some (SearchMsg.sort (a.val, ⊤))
      else if t.val = 4 then
        if h : c.val < M then
          some (SearchMsg.scan (Sum.inl (Sum.inl (a.val, b.val, ⟨c.val, h⟩))))
        else none
      else if t.val = 5 then
        if h : c.val < M then some (SearchMsg.scan (Sum.inl (Sum.inr (a.val, ⟨c.val, h⟩))))
        else none
      else if t.val = 6 then
        if h : a.val < M ∧ b.val < M then
          some (SearchMsg.scan (Sum.inr (⟨a.val, h.1⟩, ⟨b.val, h.2⟩)))
        else none
      else if t.val = 7 then
        if h : b.val < NIdx then some (SearchMsg.tag (decide (a.val = 1)) ⟨b.val, h⟩)
        else none
      else if t.val = 8 then
        if h : b.val < M then some (SearchMsg.routed a.val ⟨b.val, h⟩)
        else none
      else if t.val = 9 then
        if h : a.val < M then some (SearchMsg.outRank ⟨a.val, h⟩)
        else none
      else none
  | _ => none

private lemma searchEnc_length {K : Type*} {NIdx M : ℕ} (w : ℕ) (msg : SearchMsg K NIdx M) :
    (searchEnc w msg).length = 5 := by
  cases msg with
  | inArr _ => rfl
  | inQry _ => rfl
  | sort p => cases p with | mk _ x => cases x <;> rfl
  | scan z => cases z with | inl t => cases t <;> rfl | inr _ => rfl
  | tag _ _ => rfl
  | routed _ _ => rfl
  | outRank _ => rfl

private lemma searchDec_searchEnc {K : Type*} {B L b_sort NIdx M w : ℕ}
    (h10 : 10 < 2 ^ w) (hL : L < 2 ^ w) (hB : B < 2 ^ w)
    (hbs : b_sort < 2 ^ w) (hNIdx : NIdx < 2 ^ w) (hM : M < 2 ^ w)
    (msg : SearchMsg K NIdx M) (hgood : SearchMsgGood B L b_sort msg) :
    searchDec w (searchEnc w msg) = some msg := by
  cases msg with
  | inArr a =>
    dsimp only [searchEnc, searchDec]; rw [encodeNatWord_val (by omega)]; simp
  | inQry q =>
    dsimp only [searchEnc, searchDec]; rw [encodeNatWord_val (by omega)]; simp
  | sort p =>
    have hp : p.1 < b_sort := (searchMsgGood_sort p).mp hgood
    rcases p with ⟨off, x⟩
    cases x with
    | top =>
      dsimp only [searchEnc, searchDec]
      rw [encodeNatWord_val (by omega)]; simp only [↓reduceIte]
      rw [encodeNatWord_val (lt_trans hp hbs)]
    | coe k =>
      dsimp only [searchEnc, searchDec]
      rw [encodeNatWord_val (by omega)]; simp only [↓reduceIte]
      rw [encodeNatWord_val (lt_trans hp hbs),
        encodeNatWord_val (lt_trans (ofLex (ofLex k).2).2.isLt hNIdx)]
      cases hb : (ofLex (ofLex k).2).1
      · simp only [Bool.false_eq_true, ↓reduceIte, encodeNatWord_val (by omega : 0 < 2 ^ w),
          (ofLex (ofLex k).2).2.isLt, ↓reduceDIte]
        simp [← hb]
      · simp only [↓reduceIte, encodeNatWord_val (by omega : 1 < 2 ^ w),
          (ofLex (ofLex k).2).2.isLt, ↓reduceDIte]
        simp [← hb]
  | scan s =>
    cases s with
    | inl t =>
      have ht : TreeMsgGood B L t := (searchMsgGood_scan_inl t).mp hgood
      cases t with
      | inl p =>
        rcases p with ⟨lv, cid, v⟩
        rcases (treeMsgGood_inl B L lv cid v).mp ht with ⟨hl, hcid⟩
        dsimp only [searchEnc, searchDec]
        rw [encodeNatWord_val (by omega)]
        simp only [show (4 : ℕ) ≠ 2 by decide, ↓reduceIte]
        rw [encodeNatWord_val (lt_of_le_of_lt hl hL), encodeNatWord_val (lt_trans hcid hB),
          encodeNatWord_val (lt_trans v.isLt hM)]
        simp [v.isLt]
      | inr p =>
        rcases p with ⟨lv, v⟩
        have hl : lv ≤ L := (treeMsgGood_inr B L lv v).mp ht
        dsimp only [searchEnc, searchDec]
        rw [encodeNatWord_val (by omega)]
        simp only [show (5 : ℕ) ≠ 2 by decide, show (5 : ℕ) ≠ 4 by decide, ↓reduceIte]
        rw [encodeNatWord_val (lt_of_le_of_lt hl hL), encodeNatWord_val (lt_trans v.isLt hM)]
        simp [v.isLt]
    | inr p =>
      rcases p with ⟨a, b⟩
      dsimp only [searchEnc, searchDec]
      rw [encodeNatWord_val (by omega)]
      simp only [show (6 : ℕ) ≠ 2 by decide, show (6 : ℕ) ≠ 4 by decide,
        show (6 : ℕ) ≠ 5 by decide, ↓reduceIte, encodeNatWord_val (lt_trans a.isLt hM),
        encodeNatWord_val (lt_trans b.isLt hM), a.isLt, b.isLt, and_self, ↓reduceDIte, Fin.eta]
  | tag isArr idx =>
    dsimp only [searchEnc, searchDec]
    rw [encodeNatWord_val (by omega)]
    simp only [show (7 : ℕ) ≠ 2 by decide, show (7 : ℕ) ≠ 4 by decide,
      show (7 : ℕ) ≠ 5 by decide, show (7 : ℕ) ≠ 6 by decide, ↓reduceIte]
    rw [encodeNatWord_val (lt_trans idx.isLt hNIdx)]
    cases isArr
    · simp only [Bool.false_eq_true, ↓reduceIte, encodeNatWord_val (by omega : 0 < 2 ^ w),
        idx.isLt, ↓reduceDIte, Fin.eta]; simp
    · simp only [↓reduceIte, encodeNatWord_val (by omega : 1 < 2 ^ w),
        idx.isLt, ↓reduceDIte, Fin.eta]; simp
  | routed off r =>
    have hoff : off < b_sort := (searchMsgGood_routed off r).mp hgood
    dsimp only [searchEnc, searchDec]
    rw [encodeNatWord_val (by omega)]
    simp only [show (8 : ℕ) ≠ 2 by decide, show (8 : ℕ) ≠ 4 by decide,
      show (8 : ℕ) ≠ 5 by decide, show (8 : ℕ) ≠ 6 by decide,
      show (8 : ℕ) ≠ 7 by decide, ↓reduceIte]
    rw [encodeNatWord_val (lt_trans hoff hbs), encodeNatWord_val (lt_trans r.isLt hM)]
    simp [r.isLt]
  | outRank r =>
    dsimp only [searchEnc, searchDec]
    rw [encodeNatWord_val (by omega)]
    simp only [show (9 : ℕ) ≠ 2 by decide, show (9 : ℕ) ≠ 4 by decide,
      show (9 : ℕ) ≠ 5 by decide, show (9 : ℕ) ≠ 6 by decide,
      show (9 : ℕ) ≠ 7 by decide, show (9 : ℕ) ≠ 8 by decide, ↓reduceIte]
    rw [encodeNatWord_val (lt_trans r.isLt hM)]
    simp [r.isLt]

/-- Split a machine's input stream `arrs.map inl ++ [inr sep] ++ qrys.map inl` at the first
`Sum.inr` separator into `(arrs, qrys)`. -/
private def splitBySentinel {K : Type*} {W : Type*} : List (K ⊕ W) → List K × List K
  | [] => ([], [])
  | Sum.inl x :: t =>
      let (l, r) := splitBySentinel t
      (x :: l, r)
  | Sum.inr _ :: t =>
      ([], t.filterMap fun z ↦ match z with | Sum.inl y => some y | Sum.inr _ => none)

private lemma splitBySentinel_spec {K : Type*} {W : Type*} (l₁ l₂ : List K) (sep : W) :
    splitBySentinel (l₁.map Sum.inl ++ [Sum.inr sep] ++ l₂.map Sum.inl) = (l₁, l₂) := by
  induction l₁ with
  | nil =>
    simp only [List.map_nil, List.nil_append, List.singleton_append, splitBySentinel]
    congr 1
    induction l₂ with | nil => rfl | cons y t ih => simp [ih]
  | cons x t ih =>
    simp only [List.map_cons, List.cons_append, splitBySentinel, ih]

/-- **Lemma 2.6 (Offline Rank Searching)** (`\label{lem:tools_search}`, `main.tex:344-346`):
for every constant `0 < δ < 1`, there exist `O_\delta(1)` rounds `R` and constants `C_m, C_s, C_w`
such that for every `n ≥ 1` and `[LinearOrder K]`, there is a uniform deterministic `R`-round MPC
protocol on `m ≤ C_m * ⌈n ^ δ⌉₊` machines with `s ≤ C_s * ⌈n ^ (1 - δ)⌉₊` local space and
word alphabet `K ⊕ Fin (2 ^ w)` (`w ≤ C_w * (Nat.log 2 (n + 2) + 1)`) answering all offline rank
queries `rankLt A (Q j)` for arbitrary `nA, nQ ≤ n` (`A : Fin nA → K`, `Q : Fin nQ → K`). -/
theorem lemma_tools_search (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ R C_m C_s C_w : ℕ, ∀ (n : ℕ), 1 ≤ n → ∀ {K : Type*} [LinearOrder K],
      ∃ (m b s w : ℕ) (P : MPCProtocol m (K ⊕ Fin (2 ^ w))),
        0 < m ∧ 0 < b ∧ n ≤ m * b ∧
        m ≤ C_m * ⌈(n : ℝ) ^ δ⌉₊ ∧
        s ≤ C_s * ⌈(n : ℝ) ^ (1 - δ)⌉₊ ∧
        w ≤ C_w * (Nat.log 2 (n + 2) + 1) ∧
        ∀ {nA nQ : ℕ} (_ : nA ≤ n) (_ : nQ ≤ n) (A : Fin nA → K) (Q : Fin nQ → K),
          let init : Fin m → List (K ⊕ Fin (2 ^ w)) := fun u ↦
            (distArray b A u).map Sum.inl ++ [Sum.inr (encodeNatWord w 0)] ++
              (distArray b Q u).map Sum.inl
          (∀ u : Fin m, P.run init R u =
            (distArray b (fun j : Fin nQ ↦ Sum.inr (encodeNatWord w (rankLt A (Q j)))) u)) ∧
          P.RespectsSpace init R s := by
  let D := scaleDepthBound δ
  let L := D + 1
  refine ⟨colSortRounds D + 2 * L + 10, 2,
    (25 * (L + 2) + 40) * max 2 (scaleSmallBound δ), scaleWordCoeff δ,
    fun n hn K _ ↦ ?_⟩
  let sch := chooseScaleSchedule δ hδ0 hδ1 n hn
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hn
  have hcap := scaleWord_capacity hδ0 hδ1 hn
  let m := sch.cs.prod
  let B := sch.H
  let b := sch.b
  let b_sort := 2 * b
  let w := scaleWordCoeff δ * (Nat.log 2 (n + 2) + 1)
  have hm : 0 < m := sch.prod_pos
  have hB : 0 < B := by have := sch.hH; omega
  have hL : 1 ≤ L := Nat.succ_pos _
  have hb : 0 < b := sch.hb
  have h2bs : 2 ∣ b_sort := ⟨b, rfl⟩
  have hnm : n ≤ m * b := sch.hnm
  have hcs1 : ∀ c ∈ sch.cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (sch.hcs c hc).1
  have hcs_adm := sch.colSort_admissible
  have hmL : m ≤ B ^ L :=
    le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right hB (le_trans hspec.1 (Nat.le_succ _)))
  have hR_le : colSortRounds sch.cs.length + 2 * L + 8 ≤ colSortRounds D + 2 * L + 8 := by
    have hmono : colSortRounds sch.cs.length ≤ colSortRounds D := colSortRounds_mono hspec.1
    omega
  let NIdx := m * b
  let M := m * b_sort + 1
  let pre : MPCProtocol m (K ⊕ Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let (arrs, qrys) := splitBySentinel mem
    (arrs.flatMap fun a ↦ searchEnc (NIdx := NIdx) (M := M) w (SearchMsg.inArr a)) ++
    (qrys.flatMap fun q ↦ searchEnc (NIdx := NIdx) (M := M) w (SearchMsg.inQry q))
  let core : MPCProtocol m (K ⊕ Fin (2 ^ w)) :=
    ((mpcSearchProto (K := K) sch.cs hcs1 B L b b_sort).padRounds
      (colSortRounds sch.cs.length + 2 * L + 8)).compileFixed 5 (by omega)
      (searchEnc w) (searchDec w)
  let post : MPCProtocol m (K ⊕ Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    (decodeStream 5 (by omega) (searchDec (K := K) (NIdx := NIdx) (M := M) w) mem).filterMap
      fun msg ↦ match msg with
        | SearchMsg.outRank r => some (Sum.inr (encodeNatWord w r.val))
        | _ => none
  let P : MPCProtocol m (K ⊕ Fin (2 ^ w)) :=
    pre.seq 1 (core.seq (colSortRounds D + 2 * L + 8) post)
  let s := 5 * ((L + 1) * B + 1 + 2 * b_sort)
  have hs_le : s ≤
      (25 * (L + 2) + 40) * max 2 (scaleSmallBound δ) * ⌈(n : ℝ) ^ (1 - δ)⌉₊ := by
    set X := max 2 (scaleSmallBound δ) * ⌈(n : ℝ) ^ (1 - δ)⌉₊
    have hHb : B ≤ b + 4 := hspec.2.2.2.1
    have hb_le : b ≤ X := hspec.2.2.1
    have hS1 : 1 ≤ ⌈(n : ℝ) ^ (1 - δ)⌉₊ := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      exact Nat.one_le_iff_ne_zero.mpr (ne_of_gt (Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hn_pos _)))
    have hX1 : 1 ≤ X := le_trans (by omega) (Nat.mul_le_mul (le_max_left 2 _) hS1)
    have hB_le : B ≤ 5 * X := by omega
    have h1 : (L + 1) * B ≤ (L + 1) * (5 * X) := Nat.mul_le_mul_left (L + 1) hB_le
    have h2 : s ≤ (25 * (L + 1) + 25) * X := by
      dsimp only [s, b_sort]; nlinarith
    rw [mul_assoc]
    exact le_trans h2 (Nat.mul_le_mul_right X (by omega))
  refine ⟨m, b, s, w, P, hm, hb, hnm, hspec.2.1, hs_le, le_rfl, fun {nA nQ} hnA hnQ A Q ↦ ?_⟩
  intro init
  have hnA_mb : nA ≤ m * b := le_trans hnA hnm
  have hnQ_mb : nQ ≤ m * b := le_trans hnQ hnm
  let initMsg : Fin m → List (SearchMsg K NIdx M) := fun u ↦
    (distArray b A u).map SearchMsg.inArr ++ (distArray b Q u).map SearchMsg.inQry
  have hlen5 : ∀ l : List (SearchMsg K NIdx M), (l.flatMap (searchEnc w)).length = 5 * l.length :=
    fun l ↦ by induction l with | nil => simp | cons x t ih => simp [searchEnc_length, ih]; omega
  have hpre_run : pre.run init 1 = fun u ↦ (initMsg u).flatMap (searchEnc w) := by
    funext u; rw [MPCProtocol.run_localStep]; dsimp only [pre, init, initMsg]
    rw [splitBySentinel_spec, List.flatMap_append, List.flatMap_map, List.flatMap_map]
  have hpre_sp : pre.RespectsSpace init 1 s :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init]; simp only [List.length_append, List.length_map, List.length_singleton]
        have h1 := distArray_length_le (m := m) hb A u
        have h2 := distArray_length_le (m := m) hb Q u
        dsimp only [s, b_sort]; omega)
      (fun u ↦ by
        dsimp only [init]; rw [splitBySentinel_spec]
        have h1 : ((distArray (m := m) b A u).flatMap
            fun a ↦ searchEnc (NIdx := NIdx) (M := M) w (SearchMsg.inArr a)).length =
            5 * (distArray (m := m) b A u).length := by
          rw [← List.flatMap_map (f := SearchMsg.inArr), hlen5, List.length_map]
        have h2 : ((distArray (m := m) b Q u).flatMap
            fun q ↦ searchEnc (NIdx := NIdx) (M := M) w (SearchMsg.inQry q)).length =
            5 * (distArray (m := m) b Q u).length := by
          rw [← List.flatMap_map (f := SearchMsg.inQry), hlen5, List.length_map]
        rw [List.length_append, h1, h2]
        have ha := distArray_length_le (m := m) hb A u
        have hq := distArray_length_le (m := m) hb Q u
        dsimp only [s, b_sort]; omega)
  have hsearch := mpcSearchProto_correct_and_space hB hL hb (le_refl b_sort) h2bs hcs_adm hmL
    hnA_mb hnQ_mb A Q
  have hpad_sp := MPCProtocol.respectsSpace_padRounds hsearch.2.1 hR_le
  have hpad_pg := MPCProtocol.preservesGood_padRounds hsearch.2.2 hR_le
  have hB_lt : B < 2 ^ w := lt_of_le_of_lt (le_self_pow₀ hB (by omega : L ≠ 0)) hcap.2.2.2.1
  have hdec : ∀ msg : SearchMsg K NIdx M, SearchMsgGood B L b_sort msg →
      searchDec w (searchEnc w msg) = some msg := fun msg hgood ↦
    searchDec_searchEnc
      (by have h := hcap.2.2.2.2; change L + 16 < 2 ^ w at h; omega)
      (by have h := hcap.2.2.2.2; change L + 16 < 2 ^ w at h; omega) hB_lt
      (by have h := hcap.2.1; change 2 * b + 1 < 2 ^ w at h; dsimp only [b_sort]; omega)
      (by
        have hmul : m * b ≤ m * b_sort := Nat.mul_le_mul_left m (by dsimp only [b_sort]; omega)
        have h := hcap.2.2.1; change m * b_sort + 1 < 2 ^ w at h; dsimp only [NIdx]; omega)
      (by have h := hcap.2.2.1; change m * b_sort + 1 < 2 ^ w at h; dsimp only [M]; omega)
      msg hgood
  let rankFn : Fin nQ → Fin M := fun j ↦
    ⟨rankLt A (Q j), by
      have hle : rankLt A (Q j) ≤ nA := by
        rw [rankLt_eq_card_filter]; exact le_trans (Finset.card_filter_le _ _) (by simp)
      have hmul : m * b ≤ m * b_sort := Nat.mul_le_mul_left m (by dsimp only [b_sort]; omega)
      dsimp only [M]; omega⟩
  have hcore_run : core.run (fun u ↦ (initMsg u).flatMap (searchEnc w))
      (colSortRounds D + 2 * L + 8) =
      fun u ↦ ((distArray b rankFn u).map
        (SearchMsg.outRank (K := K) (NIdx := NIdx))).flatMap (searchEnc w) := by
    have hr := MPCProtocol.compileFixed_run_of_good 5 (by omega) (SearchMsgGood B L b_sort)
      (searchEnc w) (searchDec w) (searchEnc_length w) hdec
      ((mpcSearchProto (K := K) sch.cs hcs1 B L b b_sort).padRounds
        (colSortRounds sch.cs.length + 2 * L + 8))
      initMsg (colSortRounds D + 2 * L + 8)
      ((MPCProtocol.preservesGood_iff ..).mp hpad_pg).1
      ((MPCProtocol.preservesGood_iff ..).mp hpad_pg).2
      (colSortRounds D + 2 * L + 8) le_rfl
    rw [hr]; funext u; rw [MPCProtocol.run_padRounds _ _ hR_le]
    exact congrArg _ (hsearch.1 u)
  have hcore_sp : core.RespectsSpace (fun u ↦ (initMsg u).flatMap (searchEnc w))
      (colSortRounds D + 2 * L + 8) s :=
    MPCProtocol.compileFixed_respectsSpace_of_good 5 (by omega) (SearchMsgGood B L b_sort)
      (searchEnc w) (searchDec w) (searchEnc_length w) hdec hpad_sp
      ((MPCProtocol.preservesGood_iff ..).mp hpad_pg).1
      ((MPCProtocol.preservesGood_iff ..).mp hpad_pg).2
  have hRsplit : colSortRounds D + 2 * L + 10 = 1 + ((colSortRounds D + 2 * L + 8) + 1) := by omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hRsplit]; dsimp only [P]
    rw [MPCProtocol.run_seq, hpre_run, MPCProtocol.run_seq, hcore_run, MPCProtocol.run_localStep]
    rw [decodeStream_flatMap_enc_of_good 5 (by omega) (SearchMsgGood B L b_sort)
      (searchEnc w) (searchDec w) (searchEnc_length w) hdec _
      (fun x hx ↦ by
        rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact searchMsgGood_outRank _)]
    rw [distArray_eq_filterMap, distArray_eq_filterMap, List.map_filterMap,
      List.filterMap_filterMap]
    refine List.filterMap_congr fun j _ ↦ ?_
    by_cases hdiv : j.val / b = u.val <;> simp [hdiv, rankFn]
  · rw [hRsplit]; dsimp only [P]
    refine MPCProtocol.respectsSpace_seq hpre_sp ?_; rw [hpre_run]
    refine MPCProtocol.respectsSpace_seq hcore_sp ?_; rw [hcore_run]
    refine MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        rw [hlen5, List.length_map]
        have := distArray_length_le (m := m) hb rankFn u
        dsimp only [s, b_sort]; omega)
      (fun u ↦ by
        rw [decodeStream_flatMap_enc_of_good 5 (by omega) (SearchMsgGood B L b_sort)
          (searchEnc w) (searchDec w) (searchEnc_length w) hdec _
          (fun x hx ↦ by
            rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; exact searchMsgGood_outRank _)]
        refine le_trans (List.length_filterMap_le _ _) ?_
        rw [List.length_map]
        have := distArray_length_le (m := m) hb rankFn u
        dsimp only [s, b_sort]; omega)

end Section22Headlines

end Papers.arxiv_2404_13486
