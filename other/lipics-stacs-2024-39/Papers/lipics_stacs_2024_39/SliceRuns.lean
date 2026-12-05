module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyi Guan, Yunqi Huang, Penghui Yao, and
   Zekun Ye, "Quantum and Classical Communication Complexity of Permutation-Invariant Functions",
   lipics-stacs-2024-39, DOI: https://doi.org/10.4230/LIPIcs.STACS.2024.39. Original paper
   copyright (c) the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.Communication.Protocol
public import CslibFrontier.Computability.Communication.Randomized
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Data.Nat.Log
public import Papers.lipics_stacs_2024_39.Defs
public import Papers.lipics_stacs_2024_39.SetIncUpper

import CslibFrontier.Computability.Communication.Operations
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.EventBind
import CslibFrontier.Probability.PMF.ToReal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.lipics_stacs_2024_39.ClassicalSampling

/-!
# Slice-Run Decomposition and Classical Upper Bound (Theorem 14 Randomized Part)

This module develops the monochromatic Hamming-weight slice-run decomposition (`sliceRuns`) and
PMF mapping utilities (`pmfFunFromList`, `pmf_map_pure`) used by both the randomized and quantum
binary-search upper bounds of Theorem 14, and establishes the randomized upper bound:

* `theorem14_randomized_upper`:
  `R(f) ≤ O((max 1 m(f))² · log²(max 2 n) · log log(max 4 n))`
* `theorem14_randomized_upper_of_isNonTrivial`:
  `R(f) ≤ O(m(f)² · log²(max 2 n) · log log(max 4 n))` when `IsNonTrivial f`.
-/

public section

namespace Papers.lipics_stacs_2024_39

open Cslib Cslib.BitString Cslib.Communication Cslib.Probability Finset Real

/-! ### Part 1: Real / Natural Logarithm Utilities & PMF Glue Helpers -/

theorem one_le_logb_max2 (n : ℕ) : 1 ≤ Real.logb 2 (max 2 n) := by
  have h1 : (2 : ℝ) ≤ max (2 : ℝ) (n : ℝ) := le_max_left _ _
  have hle : Real.logb 2 2 ≤ Real.logb 2 (max (2 : ℝ) (n : ℝ)) :=
    Real.logb_le_logb_of_le (by norm_num) (by norm_num) h1
  rw [Real.logb_self_eq_one (by norm_num)] at hle
  simpa only [Nat.cast_max, Nat.cast_ofNat] using hle

theorem two_le_logb_max4_logb (n : ℕ) :
    2 ≤ Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
  have h1 : ((2 : ℝ) ^ (2 : ℕ)) ≤ max 4 (Real.logb 2 (max 2 n)) := by
    norm_num
  have hle : Real.logb 2 ((2 : ℝ) ^ (2 : ℕ)) ≤ Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) :=
    Real.logb_le_logb_of_le (by norm_num) (by positivity) h1
  rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle

theorem nat_clog_add_one_le_two_mul_logb (n : ℕ) :
    (Nat.clog 2 (n + 1) : ℝ) ≤ 2 * Real.logb 2 (max 2 n) := by
  have hL : 1 ≤ Real.logb 2 (max 2 n) := one_le_logb_max2 n
  rcases Nat.lt_trichotomy n 3 with hn3 | rfl | hn3
  · interval_cases n
    · have : Nat.clog 2 (0 + 1) = 0 := by decide
      rw [this]; push_cast at hL ⊢; linarith
    · have : Nat.clog 2 (1 + 1) = 1 := by decide
      rw [this]; push_cast at hL ⊢; linarith
    · have : Nat.clog 2 (2 + 1) = 2 := by decide
      rw [this]; push_cast at hL ⊢; linarith
  · have : Nat.clog 2 (3 + 1) = 2 := by decide
    rw [this]; push_cast at hL ⊢; linarith
  · have hn_ge4 : 4 ≤ n := by omega
    have hmaxR : max (2 : ℝ) (n : ℝ) = (n : ℝ) :=
      max_eq_right (by exact_mod_cast (by omega : 2 ≤ n))
    have hclog_pos : 1 ≤ Nat.clog 2 (n + 1) := Nat.clog_pos one_lt_two (by omega)
    have hpred : 2 ^ (Nat.clog 2 (n + 1) - 1) < n + 1 :=
      Nat.pow_pred_clog_lt_self 2 (by omega)
    have hpow_le : (2 : ℝ) ^ (Nat.clog 2 (n + 1) - 1) ≤ 2 * (n : ℝ) := by
      have : 2 ^ (Nat.clog 2 (n + 1) - 1) ≤ 2 * n := by omega
      exact_mod_cast this
    have hlog_pow : (Nat.clog 2 (n + 1) : ℝ) - 1 ≤ Real.logb 2 (2 * (n : ℝ)) := by
      have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_le
      have hcast : ((Nat.clog 2 (n + 1) - 1 : ℕ) : ℝ) = (Nat.clog 2 (n + 1) : ℝ) - 1 := by
        simpa using Nat.cast_sub (R := ℝ) hclog_pos
      rwa [← Real.rpow_natCast, hcast, Real.logb_rpow (by norm_num) (by norm_num)] at this
    have hlog_mul : Real.logb 2 (2 * (n : ℝ)) = 1 + Real.logb 2 (n : ℝ) := by
      rw [Real.logb_mul (by norm_num) (Nat.cast_ne_zero.mpr (by omega)),
        Real.logb_self_eq_one (by norm_num)]
    have h2n : 2 ≤ Real.logb 2 (n : ℝ) := by
      have hle := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num)
        (show ((2 : ℝ) ^ (2 : ℕ)) ≤ (n : ℝ) by exact_mod_cast hn_ge4)
      rwa [Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at hle
    rw [hmaxR]
    linarith

theorem nat_clog_max2_le_two_mul_logb (n : ℕ) :
    (Nat.clog 2 (max 2 n) : ℝ) ≤ 2 * Real.logb 2 (max 2 n) := by
  have hL : 1 ≤ Real.logb 2 (max 2 n) := one_le_logb_max2 n
  by_cases hn2 : n ≤ 2
  · have h1 : Nat.clog 2 (max 2 n) = 1 := by interval_cases n <;> decide
    rw [h1]; push_cast at hL ⊢; linarith
  · have hmaxN : max 2 n = n := by omega
    have hmaxR : max (2 : ℝ) (n : ℝ) = (n : ℝ) :=
      max_eq_right (by exact_mod_cast (by omega : 2 ≤ n))
    rw [hmaxN]
    have h1 := (Nat.cast_le (α := ℝ)).mpr (Nat.clog_mono_right 2 (Nat.le_succ n))
    have h2 := nat_clog_add_one_le_two_mul_logb n
    rw [hmaxR] at h2 ⊢
    exact h1.trans h2

theorem nat_clog_max4_clog_le_two_mul_loglog (n : ℕ) :
    (Nat.clog 2 (max 4 (Nat.clog 2 (max 2 n))) : ℝ) ≤
      2 * Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
  set N := Nat.clog 2 (max 2 n)
  set L := Real.logb 2 (max 2 n)
  set M := max 4 N
  have hM_ge4 : 4 ≤ M := le_max_left 4 N
  have hclog_pos : 1 ≤ Nat.clog 2 M := Nat.clog_pos one_lt_two (by omega)
  have hN_le : (N : ℝ) ≤ 2 * L := nat_clog_max2_le_two_mul_logb n
  have hM_le : (M : ℝ) ≤ 2 * max 4 L := by
    have : ((max 4 N : ℕ) : ℝ) = max (4 : ℝ) (N : ℝ) := by push_cast; rfl
    rw [this, max_le_iff]
    refine ⟨?_, ?_⟩
    · have : (4 : ℝ) ≤ max 4 L := le_max_left _ _
      linarith
    · exact hN_le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
  have hpred : (2 : ℝ) ^ (Nat.clog 2 M - 1) < (M : ℝ) := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow_le : (2 : ℝ) ^ (Nat.clog 2 M - 1) ≤ 2 * max 4 L := hpred.le.trans hM_le
  have hlog_pow : (Nat.clog 2 M : ℝ) - 1 ≤ Real.logb 2 (2 * max 4 L) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) hpow_le
    have hcast : ((Nat.clog 2 M - 1 : ℕ) : ℝ) = (Nat.clog 2 M : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) hclog_pos
    rwa [← Real.rpow_natCast, hcast, Real.logb_rpow (by norm_num) (by norm_num)] at this
  have hmax_pos : (0 : ℝ) < max 4 L := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hlog_mul : Real.logb 2 (2 * max 4 L) = 1 + Real.logb 2 (max 4 L) := by
    rw [Real.logb_mul (by norm_num) hmax_pos.ne', Real.logb_self_eq_one (by norm_num)]
  have h2_le : 2 ≤ Real.logb 2 (max 4 L) := two_le_logb_max4_logb n
  linarith

/-- Product PMF on `κ → α` built sequentially over a finite key list `l : List κ`. -/
noncomputable def pmfFunFromList {κ α : Type*} [DecidableEq κ]
    (μ : κ → PMF α) (default : α) : List κ → PMF (κ → α)
  | [] => PMF.pure (fun _ ↦ default)
  | k :: ks =>
    (μ k).bind fun a ↦
      (pmfFunFromList μ default ks).map fun f x ↦ if x = k then a else f x

theorem mem_support_pmfFunFromList {κ α : Type*} [DecidableEq κ]
    (μ : κ → PMF α) (default : α) (l : List κ) (g : κ → α)
    (hg : g ∈ (pmfFunFromList μ default l).support) :
    ∀ k ∈ l, g k ∈ (μ k).support := by
  induction l generalizing g with
  | nil => simp
  | cons k ks ih =>
    simp only [pmfFunFromList, PMF.support_bind, Set.mem_iUnion, PMF.support_map,
      Set.mem_image] at hg
    obtain ⟨a, ha, f, hf, rfl⟩ := hg
    intro k' hk'
    rcases List.mem_cons.mp hk' with rfl | hks
    · simpa using ha
    · by_cases hkk' : k' = k
      · subst hkk'; simpa using ha
      · simpa [hkk'] using ih f hf k' hks

theorem map_pmfFunFromList {κ α : Type*} [DecidableEq κ]
    (μ : κ → PMF α) (default : α) (l : List κ) (hl : l.Nodup) (k : κ) (hk : k ∈ l) :
    (pmfFunFromList μ default l).map (fun g ↦ g k) = μ k := by
  induction l with
  | nil => simp at hk
  | cons k₀ ks ih =>
    rw [List.nodup_cons] at hl
    rcases List.mem_cons.mp hk with rfl | hks
    · have hc : ∀ a : α,
          ((pmfFunFromList μ default ks).map fun f x ↦ if x = k then a else f x).map
            (fun g ↦ g k) = PMF.pure a := fun a ↦ by
        rw [PMF.map_comp]
        have hfn : ((fun g : κ → α ↦ g k) ∘ fun (f : κ → α) x ↦ if x = k then a else f x) =
            Function.const (κ → α) a := by
          funext f; simp
        rw [hfn, PMF.map_const]
      simp [pmfFunFromList, PMF.map_bind, hc]
    · have hne : k ≠ k₀ := fun heq ↦ hl.1 (heq ▸ hks)
      have hc : ∀ a : α,
          ((pmfFunFromList μ default ks).map fun f x ↦ if x = k₀ then a else f x).map
            (fun g ↦ g k) = (pmfFunFromList μ default ks).map (fun f ↦ f k) := fun a ↦ by
        rw [PMF.map_comp]
        congr 1
        funext f
        simp [hne]
      simp [pmfFunFromList, PMF.map_bind, hc, ih hl.2 hks]

theorem tsum_toReal_bind_mul {α β : Type*} (μ : PMF α) (k : α → PMF β)
    (g : β → ℝ) (hg0 : ∀ b, 0 ≤ g b) (hg1 : ∀ b, g b ≤ 1) :
    (∑' b : β, ((μ.bind k) b).toReal * g b) =
      ∑' a : α, (μ a).toReal * ∑' b : β, (k a b).toReal * g b := by
  have hb_eq : ∀ b : β,
      ((μ.bind k) b).toReal * g b = ∑' a : α, (μ a).toReal * (k a b).toReal * g b := by
    intro b
    rw [PMF.bind_apply]
    have hne : ∀ a : α, μ a * k a b ≠ ⊤ := fun a ↦
      ENNReal.mul_ne_top (μ.apply_ne_top a) ((k a).apply_ne_top b)
    rw [ENNReal.tsum_toReal_eq hne, ← tsum_mul_right]
    refine tsum_congr fun a ↦ ?_
    rw [ENNReal.toReal_mul]
  simp_rw [hb_eq]
  have hs_all : Summable fun a : α ↦ (μ a).toReal :=
    ENNReal.summable_toReal (by rw [μ.tsum_coe]; exact ENNReal.one_ne_top)
  let F : β → α → ℝ := fun b a ↦ (μ a).toReal * (k a b).toReal * g b
  have hsF_b : ∀ b : β, Summable (F b) := fun b ↦
    Summable.of_nonneg_of_le
      (fun a ↦ mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hg0 b))
      (fun a ↦ by
        have hk1 : (k a b).toReal ≤ 1 :=
          ENNReal.toReal_mono ENNReal.one_ne_top ((k a).coe_le_one b)
        calc (μ a).toReal * (k a b).toReal * g b
            ≤ (μ a).toReal * (k a b).toReal * 1 :=
              mul_le_mul_of_nonneg_left (hg1 b)
                (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
          _ ≤ (μ a).toReal * 1 * 1 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hk1 ENNReal.toReal_nonneg) zero_le_one
          _ = (μ a).toReal := by ring)
      hs_all
  have hsF_out : Summable fun b : β ↦ ∑' a : α, F b a := by
    have hs_bind : Summable fun b : β ↦ ((μ.bind k) b).toReal :=
      ENNReal.summable_toReal (by rw [(μ.bind k).tsum_coe]; exact ENNReal.one_ne_top)
    have hsum_eq : (fun b : β ↦ ∑' a : α, F b a) = fun b : β ↦ ((μ.bind k) b).toReal * g b :=
      funext fun b ↦ (hb_eq b).symm
    rw [hsum_eq]
    exact Summable.of_nonneg_of_le
      (fun b ↦ mul_nonneg ENNReal.toReal_nonneg (hg0 b))
      (fun b ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (hg1 b))
      hs_bind
  have hsF : Summable (Function.uncurry F) :=
    (summable_prod_of_nonneg (f := Function.uncurry F) fun ⟨b, a⟩ ↦
      mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) (hg0 b)).mpr
      ⟨hsF_b, hsF_out⟩
  rw [← Summable.tsum_comm hsF]
  refine tsum_congr fun a ↦ ?_
  dsimp only [F]
  simp_rw [mul_assoc, tsum_mul_left]

theorem tsum_toReal_map_mul {α β : Type*} (μ : PMF α) (φ : α → β)
    (g : β → ℝ) (hg0 : ∀ b, 0 ≤ g b) (hg1 : ∀ b, g b ≤ 1) :
    (∑' b : β, ((μ.map φ) b).toReal * g b) = ∑' a : α, (μ a).toReal * g (φ a) := by
  classical
  change (∑' b : β, ((μ.bind fun a ↦ PMF.pure (φ a)) b).toReal * g b) =
    ∑' a : α, (μ a).toReal * g (φ a)
  rw [tsum_toReal_bind_mul μ (fun a ↦ PMF.pure (φ a)) g hg0 hg1]
  refine tsum_congr fun a ↦ ?_
  rw [tsum_eq_single (φ a)]
  · simp
  · intro b hb; simp [PMF.pure_apply, hb]

theorem pmf_map_pure {α β : Type*} (f : α → β) (a : α) :
    (PMF.pure a).map f = PMF.pure (f a) := by
  simp [PMF.map]

/-! ### Part 2: Monochromatic Run Decomposition of Hamming-Weight Slices -/

/-- Monochromatic interval run on a Hamming-weight slice. -/
structure MonoRun where
  /-- Lower endpoint of the run. -/
  lo : ℕ
  /-- Upper endpoint of the run. -/
  hi : ℕ
  /-- Constant Boolean value of the function on the run. -/
  val : Bool

private def definedPts {n : ℕ} (f : PartialBoolFun n) (a b : ℕ) : List (ℕ × Bool) :=
  (List.range (n + 1)).filterMap fun z ↦ (sliceFun f a b z).map fun v ↦ (z, v)

private def consRun (z : ℕ) (v : Bool) : List MonoRun → List MonoRun
  | [] => [⟨z, z, v⟩]
  | r :: rs =>
    if v = r.val then ⟨z, r.hi, v⟩ :: rs
    else ⟨z, z, v⟩ :: r :: rs

private def collapseRuns : List (ℕ × Bool) → List MonoRun
  | [] => []
  | (z, v) :: rest => consRun z v (collapseRuns rest)

/-- Monochromatic run decomposition of the defined points of `sliceFun f a b`. -/
def sliceRuns {n : ℕ} (f : PartialBoolFun n) (a b : ℕ) : List MonoRun :=
  collapseRuns (definedPts f a b)

private theorem definedPts_length_le {n : ℕ} (f : PartialBoolFun n) (a b : ℕ) :
    (definedPts f a b).length ≤ n + 1 := by
  unfold definedPts
  exact (List.length_filterMap_le _ _).trans (by rw [List.length_range])

private theorem mem_definedPts_iff {n : ℕ} {f : PartialBoolFun n} {a b z : ℕ} {v : Bool} :
    (z, v) ∈ definedPts f a b ↔ z ≤ n ∧ sliceFun f a b z = some v := by
  unfold definedPts
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨z', hz', hmap⟩
    rw [List.mem_range] at hz'
    cases hsf : sliceFun f a b z' with
    | none => simp [hsf] at hmap
    | some w =>
      simp only [hsf, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmap
      rcases hmap with ⟨rfl, rfl⟩
      exact ⟨Nat.lt_succ_iff.mp hz', hsf⟩
  · rintro ⟨hzn, hsf⟩
    refine ⟨z, List.mem_range.mpr (Nat.lt_succ_of_le hzn), ?_⟩
    simp [hsf]

private theorem pairwise_filterMap {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    {l : List α} (hl : l.Pairwise R) (g : α → Option β)
    (hRS : ∀ a₁ a₂ b₁ b₂, R a₁ a₂ → g a₁ = some b₁ → g a₂ = some b₂ → S b₁ b₂) :
    (l.filterMap g).Pairwise S := by
  induction hl with
  | nil => simp
  | @cons a l ha _ ih =>
    cases hg : g a with
    | none => simpa [List.filterMap_cons, hg] using ih
    | some b =>
      simp only [List.filterMap_cons, hg, List.pairwise_cons]
      refine ⟨fun b' hb' ↦ ?_, ih⟩
      rw [List.mem_filterMap] at hb'
      obtain ⟨a', ha', hga'⟩ := hb'
      exact hRS a a' b b' (ha a' ha') hg hga'

private theorem definedPts_pairwise {n : ℕ} (f : PartialBoolFun n) (a b : ℕ) :
    (definedPts f a b).Pairwise (fun p q ↦ p.1 < q.1) := by
  refine pairwise_filterMap List.pairwise_lt_range _ fun z₁ z₂ p₁ p₂ hlt h1 h2 ↦ ?_
  cases hsf1 : sliceFun f a b z₁ with
  | none => simp [hsf1] at h1
  | some v₁ =>
    cases hsf2 : sliceFun f a b z₂ with
    | none => simp [hsf2] at h2
    | some v₂ =>
      simp only [hsf1, Option.map_some, Option.some.injEq] at h1
      simp only [hsf2, Option.map_some, Option.some.injEq] at h2
      simpa [← h1, ← h2] using hlt

private theorem consRun_length_le (z : ℕ) (v : Bool) (rs : List MonoRun) :
    (consRun z v rs).length ≤ rs.length + 1 := by
  cases rs with
  | nil => simp [consRun]
  | cons r rs =>
    dsimp [consRun]
    split_ifs <;> simp

private theorem collapseRuns_length_le (l : List (ℕ × Bool)) :
    (collapseRuns l).length ≤ l.length := by
  induction l with
  | nil => simp [collapseRuns]
  | cons p rest ih =>
    rcases p with ⟨z, v⟩
    simp only [collapseRuns, List.length_cons]
    exact (consRun_length_le z v (collapseRuns rest)).trans (Nat.succ_le_succ ih)

private theorem collapseRuns_cons_head (p : ℕ × Bool) (rest : List (ℕ × Bool)) :
    ∃ r rs, collapseRuns (p :: rest) = r :: rs ∧ r.lo = p.1 := by
  rcases p with ⟨z, v⟩
  simp only [collapseRuns]
  cases collapseRuns rest with
  | nil => exact ⟨⟨z, z, v⟩, [], rfl, rfl⟩
  | cons r rs =>
    dsimp only [consRun]
    split_ifs
    · exact ⟨⟨z, r.hi, v⟩, rs, rfl, rfl⟩
    · exact ⟨⟨z, z, v⟩, r :: rs, rfl, rfl⟩

private theorem collapseRuns_spec :
    ∀ l : List (ℕ × Bool), l.Pairwise (fun p q ↦ p.1 < q.1) →
      (collapseRuns l).Pairwise (fun r₁ r₂ ↦ r₁.hi < r₂.lo) ∧
      (∀ r ∈ collapseRuns l, r.lo ≤ r.hi ∧ (r.lo, r.val) ∈ l ∧ (r.hi, r.val) ∈ l) ∧
      (∀ p ∈ l, ∃ r ∈ collapseRuns l, r.lo ≤ p.1 ∧ p.1 ≤ r.hi ∧ r.val = p.2) ∧
      (∀ (i : ℕ) (hi : i + 1 < (collapseRuns l).length),
        let r₁ := (collapseRuns l)[i]
        let r₂ := (collapseRuns l)[i + 1]
        r₁.val ≠ r₂.val ∧ ∀ p ∈ l, ¬ (r₁.hi < p.1 ∧ p.1 < r₂.lo))
  | [], _ => by simp [collapseRuns]
  | (z, v) :: rest, hl => by
    rw [List.pairwise_cons] at hl
    obtain ⟨hpw_rest, hmem_rest, hcov_rest, hadj_rest⟩ := collapseRuns_spec rest hl.2
    have hhead : ∀ r rs, collapseRuns rest = r :: rs → r.lo ∈ (rest.map Prod.fst) ∧ z < r.lo := by
      intro r rs hcr
      cases rest with
      | nil => simp [collapseRuns] at hcr
      | cons p' rest' =>
        obtain ⟨r', rs', hcr', hr'lo⟩ := collapseRuns_cons_head p' rest'
        rw [hcr] at hcr'
        cases hcr'
        refine ⟨hr'lo ▸ List.mem_map_of_mem (f := Prod.fst) List.mem_cons_self, ?_⟩
        rw [hr'lo]
        exact hl.1 p' List.mem_cons_self
    simp only [collapseRuns]
    have hcr_ex : collapseRuns rest = [] ∨ ∃ r₀ rs₀, collapseRuns rest = r₀ :: rs₀ := by
      cases collapseRuns rest <;> simp
    rcases hcr_ex with hcr | ⟨r₀, rs₀, hcr⟩
    · simp only [hcr]
      have hnil : rest = [] := by
        cases rest with
        | nil => rfl
        | cons p' rest' =>
          obtain ⟨r', rs', hcr', _⟩ := collapseRuns_cons_head p' rest'
          rw [hcr] at hcr'; cases hcr'
      subst hnil
      simp only [consRun, List.pairwise_singleton, List.mem_cons, List.not_mem_nil, or_false,
        List.length_singleton, true_and]
      refine ⟨fun r hr ↦ ?_, fun p hp ↦ ?_, fun i hi ↦ ?_⟩
      · subst hr; exact ⟨le_rfl, rfl, rfl⟩
      · subst hp; exact ⟨⟨z, z, v⟩, rfl, le_rfl, le_rfl, rfl⟩
      · omega
    · simp only [hcr]
      have ⟨_, hzr₀⟩ := hhead r₀ rs₀ hcr
      have hr₀_mem := hmem_rest r₀ (hcr ▸ List.mem_cons_self)
      have hpw_list := hcr ▸ hpw_rest
      rw [List.pairwise_cons] at hpw_list
      by_cases hv : v = r₀.val
      · simp only [consRun, hv, ↓reduceIte]
        have hval : v = r₀.val := hv
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          exact ⟨fun r' hr' ↦ hpw_list.1 r' hr', hpw_list.2⟩
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hrs
          · exact ⟨le_trans (le_of_lt hzr₀) hr₀_mem.1, List.mem_cons_self,
              List.mem_cons_of_mem _ (hval ▸ hr₀_mem.2.2)⟩
          · obtain ⟨h1, h2, h3⟩ := hmem_rest r (hcr ▸ List.mem_cons_of_mem _ hrs)
            exact ⟨h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_rest
          · exact ⟨⟨z, r₀.hi, r₀.val⟩, List.mem_cons_self, le_rfl,
              le_trans (le_of_lt hzr₀) hr₀_mem.1, rfl⟩
          · obtain ⟨r, hr_mem, h1, h2, h3⟩ := hcov_rest p hp_rest
            rw [hcr] at hr_mem
            rcases List.mem_cons.mp hr_mem with rfl | hrs
            · exact ⟨⟨z, r.hi, r.val⟩, List.mem_cons_self,
                le_trans (le_of_lt hzr₀) h1, h2, h3⟩
            · exact ⟨r, List.mem_cons_of_mem _ hrs, h1, h2, h3⟩
        · intro i hi
          rcases i with _ | j
          · simp only [List.length_cons] at hi
            have hi0 : 0 + 1 < (collapseRuns rest).length := by rw [hcr]; simp; omega
            have hadj0 := hadj_rest 0 hi0
            simp only [hcr, List.getElem_cons_zero, List.getElem_cons_succ] at hadj0 ⊢
            refine ⟨hadj0.1, fun p hp ↦ ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp_rest
            · intro ⟨hgt, _⟩; exact absurd (lt_of_le_of_lt hr₀_mem.1 hgt) (lt_asymm hzr₀)
            · exact hadj0.2 p hp_rest
          · have hij : (j + 1) + 1 < (collapseRuns rest).length := by
              rw [hcr]; simp at hi ⊢; omega
            have hadjj := hadj_rest (j + 1) hij
            simp only [hcr, List.getElem_cons_succ] at hadjj ⊢
            refine ⟨hadjj.1, fun p hp ↦ ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp_rest
            · intro ⟨hgt, _⟩
              have hj_lt : j < rs₀.length := by simp only [List.length_cons] at hi; omega
              have hpw_head : r₀.hi < rs₀[j].lo := hpw_list.1 _ (List.getElem_mem hj_lt)
              have hr_mem : rs₀[j] ∈ collapseRuns rest := by
                rw [hcr]
                exact List.mem_cons_of_mem _ (List.getElem_mem hj_lt)
              have hle_j := (hmem_rest _ hr_mem).1
              omega
            · exact hadjj.2 p hp_rest
      · simp only [consRun, hv, ↓reduceIte]
        refine ⟨?_, ?_, ?_, ?_⟩
        · rw [List.pairwise_cons]
          refine ⟨fun r' hr' ↦ ?_, hcr ▸ hpw_rest⟩
          rcases List.mem_cons.mp hr' with rfl | hrs
          · exact hzr₀
          · exact lt_trans hzr₀ (lt_of_le_of_lt hr₀_mem.1 (hpw_list.1 r' hrs))
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hr_rest
          · exact ⟨le_rfl, List.mem_cons_self, List.mem_cons_self⟩
          · obtain ⟨h1, h2, h3⟩ := hmem_rest r (hcr ▸ hr_rest)
            exact ⟨h1, List.mem_cons_of_mem _ h2, List.mem_cons_of_mem _ h3⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp_rest
          · exact ⟨⟨z, z, v⟩, List.mem_cons_self, le_rfl, le_rfl, rfl⟩
          · obtain ⟨r, hr_mem, h1, h2, h3⟩ := hcov_rest p hp_rest
            exact ⟨r, List.mem_cons_of_mem _ (hcr ▸ hr_mem), h1, h2, h3⟩
        · intro i hi
          rcases i with _ | j
          · simp only [List.getElem_cons_zero, List.getElem_cons_succ]
            refine ⟨hv, fun p hp ↦ ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp_rest
            · omega
            · have hz_lt : z < p.1 := hl.1 p hp_rest
              intro ⟨_, hlt⟩
              obtain ⟨r', hr'_mem, hr'lo, _, _⟩ := hcov_rest p hp_rest
              rw [hcr] at hr'_mem
              rcases List.mem_cons.mp hr'_mem with rfl | hrs
              · omega
              · have := hpw_list.1 r' hrs
                omega
          · have hij : j + 1 < (collapseRuns rest).length := by
              rw [hcr]; simp only [List.length_cons] at hi ⊢; omega
            have hadjj := hadj_rest j hij
            simp only [hcr, List.getElem_cons_succ] at hadjj ⊢
            refine ⟨hadjj.1, fun p hp ↦ ?_⟩
            rcases List.mem_cons.mp hp with rfl | hp_rest
            · intro ⟨hgt, _⟩
              have hj_lt : j < (r₀ :: rs₀).length := by simp only [List.length_cons] at hi ⊢; omega
              have hr_mem : (r₀ :: rs₀)[j] ∈ collapseRuns rest := by
                rw [hcr]; exact List.getElem_mem hj_lt
              have hle_j := (hmem_rest _ hr_mem).1
              cases j with
              | zero =>
                change r₀.hi < z at hgt
                omega
              | succ j' =>
                have hj'_lt : j' < rs₀.length := by simp only [List.length_cons] at hi; omega
                change rs₀[j'].hi < z at hgt
                change rs₀[j'].lo ≤ rs₀[j'].hi at hle_j
                have hpw_j' := hpw_list.1 (rs₀[j']) (List.getElem_mem hj'_lt)
                omega
            · exact hadjj.2 p hp_rest

theorem isJump_of_sliceRuns_adj {n a b : ℕ} {f : PartialBoolFun n} {i : ℕ}
    (hi : i + 1 < (sliceRuns f a b).length) :
    let runs := sliceRuns f a b
    IsJump f a b (((runs[i].hi : ℝ) + runs[i + 1].lo) / 2)
      (((runs[i + 1].lo : ℝ) - runs[i].hi) / 2) := by
  dsimp only
  obtain ⟨hpw, hmem, _, hadj⟩ := collapseRuns_spec (definedPts f a b) (definedPts_pairwise f a b)
  change (sliceRuns f a b).Pairwise (fun r₁ r₂ ↦ r₁.hi < r₂.lo) at hpw
  have hi0 : i < (sliceRuns f a b).length := Nat.lt_of_succ_lt hi
  have h1_lt : (sliceRuns f a b)[i].hi < (sliceRuns f a b)[i + 1].lo := by
    rw [List.pairwise_iff_getElem] at hpw
    exact hpw i (i + 1) hi0 hi (Nat.lt_succ_self i)
  have hr1_mem := mem_definedPts_iff.mp (hmem (sliceRuns f a b)[i] (List.getElem_mem hi0)).2.2
  have hr2_mem := mem_definedPts_iff.mp (hmem (sliceRuns f a b)[i + 1] (List.getElem_mem hi)).2.1
  have hadj_i := hadj i hi
  refine ⟨(sliceRuns f a b)[i].hi, (sliceRuns f a b)[i + 1].lo, h1_lt, by ring, by ring,
    (sliceRuns f a b)[i].val, (sliceRuns f a b)[i + 1].val, hr1_mem.2, hr2_mem.2, hadj_i.1,
    fun r hr1 hr2 ↦ ?_⟩
  cases hsf : sliceFun f a b r with
  | none => rfl
  | some w =>
    exfalso
    have hrn : r ≤ n := by omega
    exact hadj_i.2 (r, w) (mem_definedPts_iff.mpr ⟨hrn, hsf⟩) ⟨hr1, hr2⟩

theorem esetIncFeasible_of_isJump' {n a b : ℕ} {f : PartialBoolFun n} {c g : ℝ}
    (hjump : IsJump f a b c g) : ESetIncFeasible n a b c g := by
  obtain ⟨l, u, hlu, hl, hu, v₁, v₂, hfl, hfu, _, _⟩ := hjump
  have h1 : a ≤ n ∧ b ≤ n ∧ l ≤ a ∧ l ≤ b ∧ a + b ≤ n + l := by
    by_contra h
    rw [sliceFun_eq_ite] at hfl
    simp only [h, ↓reduceIte] at hfl
    cases hfl
  have h2 : a ≤ n ∧ b ≤ n ∧ u ≤ a ∧ u ≤ b ∧ a + b ≤ n + u := by
    by_contra h
    rw [sliceFun_eq_ite] at hfu
    simp only [h, ↓reduceIte] at hfu
    cases hfu
  exact ⟨l, u, hlu, hl, hu, h1.1, h1.2.1, h2.2.2.1, h2.2.2.2.1, h1.2.2.2.2⟩

theorem sliceRuns_length_le {n : ℕ} (f : PartialBoolFun n) (a b : ℕ) :
    (sliceRuns f a b).length ≤ n + 1 :=
  (collapseRuns_length_le _).trans (definedPts_length_le f a b)

theorem sliceRuns_find_of_eq_some {n a b : ℕ} {f : PartialBoolFun n}
    (hf : IsPermInvariant f) {x y : BitString n} {v : Bool}
    (hx : weight x = a) (hy : weight y = b) (hfxy : f x y = some v) :
    ∃ (k : ℕ) (hk : k < (sliceRuns f a b).length),
      (sliceRuns f a b)[k].lo ≤ weight (bitAnd x y) ∧
      weight (bitAnd x y) ≤ (sliceRuns f a b)[k].hi ∧
      (sliceRuns f a b)[k].val = v := by
  have hsf : sliceFun f a b (weight (bitAnd x y)) = some v := by
    rw [← hx, ← hy, ← eq_sliceFun_of_isPermInvariant hf x y, hfxy]
  have hzn : weight (bitAnd x y) ≤ n := weight_le_length _
  obtain ⟨_, _, hcov, _⟩ := collapseRuns_spec (definedPts f a b) (definedPts_pairwise f a b)
  obtain ⟨r, hr_mem, h1, h2, h3⟩ := hcov _ (mem_definedPts_iff.mpr ⟨hzn, hsf⟩)
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hr_mem
  exact ⟨k, hk, h1, h2, h3⟩

theorem setInc_true_of_sliceRuns {n a b : ℕ} {f : PartialBoolFun n}
    {x y : BitString n} {k mid : ℕ}
    (hx : weight x = a) (hy : weight y = b)
    (hmid : mid + 1 < (sliceRuns f a b).length) (hk : k ≤ mid)
    (hz : weight (bitAnd x y) ≤ (sliceRuns f a b)[k].hi) :
    let runs := sliceRuns f a b
    let c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
    let g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
    setInc n a b c g x y = some true := by
  dsimp only
  obtain ⟨hpw, hmem, _, _⟩ := collapseRuns_spec (definedPts f a b) (definedPts_pairwise f a b)
  change (sliceRuns f a b).Pairwise (fun r₁ r₂ ↦ r₁.hi < r₂.lo) at hpw
  have hmid0 : mid < (sliceRuns f a b).length := Nat.lt_of_succ_lt hmid
  have hk_lt : k < (sliceRuns f a b).length := lt_of_le_of_lt hk hmid0
  have hk_hi : (sliceRuns f a b)[k].hi ≤ (sliceRuns f a b)[mid].hi := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · rw [List.pairwise_iff_getElem] at hpw
      have := hpw k mid hk_lt hmid0 hlt
      exact le_trans (le_of_lt this) (hmem (sliceRuns f a b)[mid] (List.getElem_mem hmid0)).1
  have hz_le : (weight (bitAnd x y) : ℝ) ≤
      (((sliceRuns f a b)[mid].hi : ℝ) + (sliceRuns f a b)[mid + 1].lo) / 2 -
      (((sliceRuns f a b)[mid + 1].lo : ℝ) - (sliceRuns f a b)[mid].hi) / 2 := by
    have : (weight (bitAnd x y) : ℝ) ≤ ((sliceRuns f a b)[mid].hi : ℝ) := by
      exact_mod_cast le_trans hz hk_hi
    linarith
  rw [setInc_apply]
  simp [hx, hy, hz_le]

theorem setInc_false_of_sliceRuns {n a b : ℕ} {f : PartialBoolFun n}
    {x y : BitString n} {k mid : ℕ}
    (hx : weight x = a) (hy : weight y = b)
    (hk_len : k < (sliceRuns f a b).length) (hk : mid + 1 ≤ k)
    (hz : (sliceRuns f a b)[k].lo ≤ weight (bitAnd x y)) :
    let runs := sliceRuns f a b
    let c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
    let g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
    setInc n a b c g x y = some false := by
  dsimp only
  obtain ⟨hpw, hmem, _, _⟩ := collapseRuns_spec (definedPts f a b) (definedPts_pairwise f a b)
  change (sliceRuns f a b).Pairwise (fun r₁ r₂ ↦ r₁.hi < r₂.lo) at hpw
  have hm1_lt : mid + 1 < (sliceRuns f a b).length := lt_of_le_of_lt hk hk_len
  have hmid0 : mid < (sliceRuns f a b).length := Nat.lt_of_succ_lt hm1_lt
  have h1_lt : (sliceRuns f a b)[mid].hi < (sliceRuns f a b)[mid + 1].lo := by
    rw [List.pairwise_iff_getElem] at hpw
    exact hpw mid (mid + 1) hmid0 hm1_lt (Nat.lt_succ_self mid)
  have hlo_le : (sliceRuns f a b)[mid + 1].lo ≤ (sliceRuns f a b)[k].lo := by
    rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · rw [List.pairwise_iff_getElem] at hpw
      have := hpw (mid + 1) k hm1_lt hk_len hlt
      exact le_trans (hmem (sliceRuns f a b)[mid + 1] (List.getElem_mem hm1_lt)).1 (le_of_lt this)
  have hz_ge :
      (((sliceRuns f a b)[mid].hi : ℝ) + (sliceRuns f a b)[mid + 1].lo) / 2 +
      (((sliceRuns f a b)[mid + 1].lo : ℝ) - (sliceRuns f a b)[mid].hi) / 2 ≤
      (weight (bitAnd x y) : ℝ) := by
    have : ((sliceRuns f a b)[mid + 1].lo : ℝ) ≤ (weight (bitAnd x y) : ℝ) := by
      exact_mod_cast le_trans hlo_le hz
    linarith
  have hnot_le : ¬ ((weight (bitAnd x y) : ℝ) ≤
      (((sliceRuns f a b)[mid].hi : ℝ) + (sliceRuns f a b)[mid + 1].lo) / 2 -
      (((sliceRuns f a b)[mid + 1].lo : ℝ) - (sliceRuns f a b)[mid].hi) / 2) := by
    have hlt_real : ((sliceRuns f a b)[mid].hi : ℝ) < ((sliceRuns f a b)[mid + 1].lo : ℝ) := by
      exact_mod_cast h1_lt
    linarith
  rw [setInc_apply]
  simp [hx, hy, hnot_le, hz_ge]

/-! ### Part 3: Classical Weight Exchange & Binary Search (`theorem14_randomized_upper`) -/

private def aliceSendBits {X Y : Type*} : (k : ℕ) → (X → BitString k) → Protocol X Y (BitString k)
  | 0, _ => .output Fin.elim0
  | k + 1, m =>
    .alice (fun x ↦ m x 0)
      ((aliceSendBits k (fun x ↦ Fin.tail (m x))).map (Fin.cons false))
      ((aliceSendBits k (fun x ↦ Fin.tail (m x))).map (Fin.cons true))

private def bobSendBits {X Y : Type*} : (k : ℕ) → (Y → BitString k) → Protocol X Y (BitString k)
  | 0, _ => .output Fin.elim0
  | k + 1, m =>
    .bob (fun y ↦ m y 0)
      ((bobSendBits k (fun y ↦ Fin.tail (m y))).map (Fin.cons false))
      ((bobSendBits k (fun y ↦ Fin.tail (m y))).map (Fin.cons true))

private theorem depth_aliceSendBits {X Y : Type*} (k : ℕ) (m : X → BitString k) :
    (aliceSendBits k m : Protocol X Y (BitString k)).depth ≤ k := by
  induction k with
  | zero => simp [aliceSendBits]
  | succ k ih =>
    simp only [aliceSendBits, Protocol.depth, Protocol.depth_map]
    have h1 := ih (fun x ↦ Fin.tail (m x))
    omega

private theorem depth_bobSendBits {X Y : Type*} (k : ℕ) (m : Y → BitString k) :
    (bobSendBits k m : Protocol X Y (BitString k)).depth ≤ k := by
  induction k with
  | zero => simp [bobSendBits]
  | succ k ih =>
    simp only [bobSendBits, Protocol.depth, Protocol.depth_map]
    have h1 := ih (fun y ↦ Fin.tail (m y))
    omega

private theorem run_aliceSendBits {X Y : Type*} (k : ℕ) (m : X → BitString k) (x : X) (y : Y) :
    (aliceSendBits k m : Protocol X Y (BitString k)).run x y = m x := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    simp only [aliceSendBits, Protocol.run]
    cases hm : m x 0 <;> simp only [Protocol.run_map, ih]
    · funext i; refine Fin.cases (by simp [hm]) (fun j ↦ rfl) i
    · funext i; refine Fin.cases (by simp [hm]) (fun j ↦ rfl) i

private theorem run_bobSendBits {X Y : Type*} (k : ℕ) (m : Y → BitString k) (x : X) (y : Y) :
    (bobSendBits k m : Protocol X Y (BitString k)).run x y = m y := by
  induction k with
  | zero => exact Subsingleton.elim _ _
  | succ k ih =>
    simp only [bobSendBits, Protocol.run]
    cases hm : m y 0 <;> simp only [Protocol.run_map, ih]
    · funext i; refine Fin.cases (by simp [hm]) (fun j ↦ rfl) i
    · funext i; refine Fin.cases (by simp [hm]) (fun j ↦ rfl) i

private def weightExchangeCl {n : ℕ}
    (P : Fin (n + 1) × Fin (n + 1) → Protocol (BitString n) (BitString n) Bool) :
    Protocol (BitString n) (BitString n) Bool :=
  let D := Nat.clog 2 (n + 1)
  (aliceSendBits D (fun x ↦ natToBits D (weight x))).bind fun bitsA ↦
    (bobSendBits D (fun y ↦ natToBits D (weight y))).bind fun bitsB ↦
      if hA : bitsToNat bitsA ≤ n then
        if hB : bitsToNat bitsB ≤ n then
          P (⟨bitsToNat bitsA, Nat.lt_succ_of_le hA⟩, ⟨bitsToNat bitsB, Nat.lt_succ_of_le hB⟩)
        else .output false
      else .output false

private theorem depth_weightExchangeCl_le {n : ℕ}
    (P : Fin (n + 1) × Fin (n + 1) → Protocol (BitString n) (BitString n) Bool)
    {B : ℕ} (hP : ∀ k, (P k).depth ≤ B) :
    (weightExchangeCl P).depth ≤ 2 * Nat.clog 2 (n + 1) + B := by
  have hA : (aliceSendBits (Nat.clog 2 (n + 1))
      (fun x ↦ natToBits (Nat.clog 2 (n + 1)) (weight x)) :
      Protocol (BitString n) (BitString n) _).depth ≤ Nat.clog 2 (n + 1) :=
    depth_aliceSendBits _ _
  have hB : (bobSendBits (Nat.clog 2 (n + 1))
      (fun y ↦ natToBits (Nat.clog 2 (n + 1)) (weight y)) :
      Protocol (BitString n) (BitString n) _).depth ≤ Nat.clog 2 (n + 1) :=
    depth_bobSendBits _ _
  have hmain : (weightExchangeCl P).depth ≤
      (aliceSendBits (Nat.clog 2 (n + 1))
        (fun x ↦ natToBits (Nat.clog 2 (n + 1)) (weight x)) :
        Protocol (BitString n) (BitString n) _).depth +
      ((bobSendBits (Nat.clog 2 (n + 1))
        (fun y ↦ natToBits (Nat.clog 2 (n + 1)) (weight y)) :
        Protocol (BitString n) (BitString n) _).depth + B) := by
    dsimp only [weightExchangeCl]
    refine Protocol.depth_bind_le fun bitsA ↦ Protocol.depth_bind_le fun bitsB ↦ ?_
    split_ifs
    · exact hP _
    · simp [Protocol.depth]
    · simp [Protocol.depth]
  omega

private theorem run_weightExchangeCl {n : ℕ}
    (P : Fin (n + 1) × Fin (n + 1) → Protocol (BitString n) (BitString n) Bool)
    (x y : BitString n) :
    (weightExchangeCl P).run x y =
      (P (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩,
        ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)).run x y := by
  dsimp only [weightExchangeCl]
  simp only [Protocol.run_bind, run_aliceSendBits, run_bobSendBits]
  have hx_lt : weight x < 2 ^ Nat.clog 2 (n + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (weight_le_length x)) (Nat.le_pow_clog one_lt_two (n + 1))
  have hy_lt : weight y < 2 ^ Nat.clog 2 (n + 1) :=
    lt_of_lt_of_le (Nat.lt_succ_of_le (weight_le_length y)) (Nat.le_pow_clog one_lt_two (n + 1))
  have hdx : bitsToNat (natToBits (Nat.clog 2 (n + 1)) (weight x)) = weight x :=
    bitsToNat_natToBits (Nat.clog 2 (n + 1)) (weight x) hx_lt
  have hdy : bitsToNat (natToBits (Nat.clog 2 (n + 1)) (weight y)) = weight y :=
    bitsToNat_natToBits (Nat.clog 2 (n + 1)) (weight y) hy_lt
  simp only [hdx, hdy, weight_le_length x, weight_le_length y, ↓reduceDIte]

private noncomputable def stepProtoCl {n : ℕ} (f : PartialBoolFun n) (a b : ℕ)
    (ha : a ≤ n) (hb : b ≤ n)
    (step : ∀ mid, mid + 1 < (sliceRuns f a b).length →
      PublicCoin (BitString n) (BitString n) Bool) :
    (d : ℕ) → ℕ → ℕ → PMF (Protocol (BitString n) (BitString n) Bool)
  | 0, lo, _hi =>
    let v := if h : lo < (sliceRuns f a b).length then (sliceRuns f a b)[lo].val else false
    PMF.pure (.output v)
  | d + 1, lo, hi =>
    if hlt : lo < hi then
      if hhi : hi < (sliceRuns f a b).length then
        let mid := (lo + hi) / 2
        (step mid (by omega)).bind fun pS ↦
          (stepProtoCl f a b ha hb step d lo mid).bind fun pL ↦
            (stepProtoCl f a b ha hb step d (mid + 1) hi).map fun pR ↦
              pS.bind fun ans ↦ if ans then pL else pR
      else PMF.pure (.output false)
    else
      let v := if h : lo < (sliceRuns f a b).length then (sliceRuns f a b)[lo].val else false
      PMF.pure (.output v)

private theorem depth_stepProtoCl {n : ℕ} (f : PartialBoolFun n) (a b : ℕ)
    (ha : a ≤ n) (hb : b ≤ n)
    (step : ∀ mid, mid + 1 < (sliceRuns f a b).length →
      PublicCoin (BitString n) (BitString n) Bool)
    {B_step : ℕ}
    (hdepth : ∀ mid hm p, p ∈ (step mid hm).support → p.depth ≤ B_step) :
    ∀ d lo hi p, p ∈ (stepProtoCl f a b ha hb step d lo hi).support → p.depth ≤ d * B_step := by
  intro d
  induction d with
  | zero =>
    intro lo hi p hp
    simp only [stepProtoCl, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    simp [Protocol.depth]
  | succ d ih =>
    intro lo hi p hp
    dsimp only [stepProtoCl] at hp
    by_cases hlt : lo < hi
    · by_cases hhi : hi < (sliceRuns f a b).length
      · simp only [hlt, hhi, ↓reduceDIte, PMF.support_bind, Set.mem_iUnion, PMF.support_map,
          Set.mem_image] at hp
        obtain ⟨pS, hpS, pL, hpL, pR, hpR, rfl⟩ := hp
        have hS := hdepth _ _ pS hpS
        have hL := ih _ _ pL hpL
        have hR := ih _ _ pR hpR
        refine (Protocol.depth_bind_le (d := d * B_step) fun ans ↦ ?_).trans ?_
        · cases ans <;> [exact hR; exact hL]
        · simp only [Nat.succ_mul]; omega
      · simp only [hlt, hhi, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hp
        subst hp
        simp [Protocol.depth]
    · simp only [hlt, ↓reduceDIte, PMF.support_pure, Set.mem_singleton_iff] at hp
      subst hp
      simp [Protocol.depth]

private theorem error_stepProtoCl {n : ℕ} (f : PartialBoolFun n) (a b : ℕ)
    (ha : a ≤ n) (hb : b ≤ n)
    (step : ∀ mid, mid + 1 < (sliceRuns f a b).length →
      PublicCoin (BitString n) (BitString n) Bool)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hsol : ∀ mid (hm : mid + 1 < (sliceRuns f a b).length),
      let runs := sliceRuns f a b
      let c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
      let g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
      (step mid hm).Solves ε (PartialRel (setInc n a b c g)) Set.univ Set.univ)
    {x y : BitString n} (hx : weight x = a) (hy : weight y = b) {v : Bool} :
    ∀ d lo hi k, lo ≤ k → k ≤ hi → hi < (sliceRuns f a b).length →
      ∀ (hk : k < (sliceRuns f a b).length), hi - lo + 1 ≤ 2 ^ d →
      (sliceRuns f a b)[k].lo ≤ weight (bitAnd x y) →
      weight (bitAnd x y) ≤ (sliceRuns f a b)[k].hi →
      (sliceRuns f a b)[k].val = v →
      (((stepProtoCl f a b ha hb step d lo hi).toOuterMeasure {p | p.run x y ≠ v}).toReal) ≤
        (d : ℝ) * ε := by
  intro d
  induction d with
  | zero =>
    intro lo hi k hlk hkh hhi hk hpow _ _ hval
    simp only [pow_zero] at hpow
    have hkl : lo = k := by omega
    subst hkl
    simp only [stepProtoCl, hk, ↓reduceDIte, hval, Nat.cast_zero, zero_mul]
    rw [PMF.toOuterMeasure_pure_apply]
    simp
  | succ d ih =>
    intro lo hi k hlk hkh hhi hk hpow hz_lo hz_hi hval
    dsimp only [stepProtoCl]
    by_cases hlt : lo < hi
    · simp only [hlt, hhi, ↓reduceDIte]
      set mid := (lo + hi) / 2
      have hmid_lt : mid + 1 < (sliceRuns f a b).length := by omega
      have hpowL : mid - lo + 1 ≤ 2 ^ d := by
        have : 2 * (mid - lo + 1) ≤ hi - lo + 2 := by dsimp [mid]; omega
        rw [pow_succ] at hpow; omega
      have hpowR : hi - (mid + 1) + 1 ≤ 2 ^ d := by
        have : 2 * (hi - (mid + 1) + 1) ≤ hi - lo + 1 := by dsimp [mid]; omega
        rw [pow_succ] at hpow; omega
      let runs := sliceRuns f a b
      let c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
      let g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
      by_cases hkm : k ≤ mid
      · have hinc : setInc n a b c g x y = some true :=
          setInc_true_of_sliceRuns hx hy hmid_lt hkm hz_hi
        have herrS : (((step mid hmid_lt).toOuterMeasure {pS | pS.run x y ≠ true}).toReal) ≤ ε := by
          have h1 := hsol mid hmid_lt x trivial y trivial
          have heq : {pS : Protocol (BitString n) (BitString n) Bool |
              ¬ PartialRel (setInc n a b c g) x y (pS.run x y)} = {pS | pS.run x y ≠ true} := by
            ext pS; simp [PartialRel_def, hinc]
          change ((step mid hmid_lt).toOuterMeasure
            {pS | ¬ PartialRel (setInc n a b c g) x y (pS.run x y)}).toReal ≤ ε at h1
          rwa [heq] at h1
        have herrL := ih lo mid k hlk hkm (by omega) hk hpowL hz_lo hz_hi hval
        have hstep_bind := PMF.toOuterMeasure_bind_failure_toReal_le (step mid hmid_lt)
          (fun pS ↦ (stepProtoCl f a b ha hb step d lo mid).bind fun pL ↦
            (stepProtoCl f a b ha hb step d (mid + 1) hi).map fun pR ↦
              pS.bind fun ans ↦ if ans then pL else pR)
          {pS | pS.run x y = true} {q | q.run x y ≠ v} (mul_nonneg (Nat.cast_nonneg d) hε)
          (fun pS _ hpS ↦ by
            have hpS_eq : pS.run x y = true := hpS
            refine (PMF.toOuterMeasure_bind_failure_toReal_le
              (stepProtoCl f a b ha hb step d lo mid)
              (fun pL ↦ (stepProtoCl f a b ha hb step d (mid + 1) hi).map fun pR ↦
                pS.bind fun ans ↦ if ans then pL else pR)
              {pL | pL.run x y = v} {q | q.run x y ≠ v} le_rfl
              (fun pL _ hpL ↦ by
                have hpL_eq : pL.run x y = v := hpL
                rw [PMF.toOuterMeasure_map_apply]
                have hpre : (fun pR ↦ pS.bind fun ans ↦ if ans then pL else pR) ⁻¹'
                    {q | q.run x y ≠ v} = ∅ := by
                  ext pR
                  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_bind, hpS_eq,
                    ↓reduceIte, hpL_eq, ne_eq, not_true_eq_false, Set.mem_empty_iff_false]
                rw [hpre]
                simp)).trans ?_
            have hc : {pL : Protocol (BitString n) (BitString n) Bool | pL.run x y = v}ᶜ =
                {pL | pL.run x y ≠ v} := by ext pL; simp
            rw [hc, add_zero]
            exact herrL)
        have hcS : {pS : Protocol (BitString n) (BitString n) Bool | pS.run x y = true}ᶜ =
            {pS | pS.run x y ≠ true} := by ext pS; simp
        rw [hcS] at hstep_bind
        push_cast
        linarith
      · have hk_ge : mid + 1 ≤ k := by omega
        have hinc : setInc n a b c g x y = some false :=
          setInc_false_of_sliceRuns hx hy hk hk_ge hz_lo
        have herrS :
            (((step mid hmid_lt).toOuterMeasure {pS | pS.run x y ≠ false}).toReal) ≤ ε := by
          have h1 := hsol mid hmid_lt x trivial y trivial
          have heq : {pS : Protocol (BitString n) (BitString n) Bool |
              ¬ PartialRel (setInc n a b c g) x y (pS.run x y)} = {pS | pS.run x y ≠ false} := by
            ext pS; simp [PartialRel_def, hinc]
          change ((step mid hmid_lt).toOuterMeasure
            {pS | ¬ PartialRel (setInc n a b c g) x y (pS.run x y)}).toReal ≤ ε at h1
          rwa [heq] at h1
        have herrR := ih (mid + 1) hi k hk_ge hkh hhi hk hpowR hz_lo hz_hi hval
        have hstep_bind := PMF.toOuterMeasure_bind_failure_toReal_le (step mid hmid_lt)
          (fun pS ↦ (stepProtoCl f a b ha hb step d lo mid).bind fun pL ↦
            (stepProtoCl f a b ha hb step d (mid + 1) hi).map fun pR ↦
              pS.bind fun ans ↦ if ans then pL else pR)
          {pS | pS.run x y = false} {q | q.run x y ≠ v} (mul_nonneg (Nat.cast_nonneg d) hε)
          (fun pS _ hpS ↦ by
            have hpS_eq : pS.run x y = false := hpS
            have hle_enn : ((stepProtoCl f a b ha hb step d lo mid).bind fun pL ↦
                  (stepProtoCl f a b ha hb step d (mid + 1) hi).map fun pR ↦
                    pS.bind fun ans ↦ if ans then pL else pR).toOuterMeasure {q | q.run x y ≠ v} ≤
                (stepProtoCl f a b ha hb step d (mid + 1) hi).toOuterMeasure
                  {pR | pR.run x y ≠ v} := by
              refine PMF.toOuterMeasure_bind_le _ _ _ fun pL ↦ ?_
              rw [PMF.toOuterMeasure_map_apply]
              have hpre : (fun pR ↦ pS.bind fun ans ↦ if ans then pL else pR) ⁻¹'
                  {q | q.run x y ≠ v} = {pR | pR.run x y ≠ v} := by
                ext pR
                simp only [Set.mem_preimage, Set.mem_ofPred_eq, Protocol.run_bind, hpS_eq,
                  Bool.false_eq_true, ↓reduceIte]
              rw [hpre]
            exact (ENNReal.toReal_mono (PMF.toOuterMeasure_ne_top _ _) hle_enn).trans herrR)
        have hcS : {pS : Protocol (BitString n) (BitString n) Bool | pS.run x y = false}ᶜ =
            {pS | pS.run x y ≠ false} := by ext pS; simp
        rw [hcS] at hstep_bind
        push_cast
        linarith
    · have hkl : lo = k := by omega
      subst hkl
      simp only [hlt, ↓reduceDIte, hk, hval]
      rw [PMF.toOuterMeasure_pure_apply]
      simp only [Set.mem_ofPred_eq, Protocol.run_output, ne_eq, not_true_eq_false, ↓reduceIte,
        ENNReal.toReal_zero]
      exact mul_nonneg (Nat.cast_nonneg (d + 1)) hε

/-- **Theorem 14 (Randomized Upper Bound)**: for any permutation-invariant partial Boolean function
`f` on `n` bits,
`R(f) ≤ O((max 1 m(f))² · log²(max 2 n) · log log(max 4 n))`. -/
theorem theorem14_randomized_upper {n : ℕ} {f : PartialBoolFun n} (hf : IsPermInvariant f) :
    ∃ c : ℕ, randComplexity f ≤ (c : ℕ∞) ∧
      (c : ℝ) ≤ 1400000000 * (max 1 (measureM f)) ^ 2 * (Real.logb 2 (max 2 n)) ^ 2 *
        Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
  classical
  let D := Nat.clog 2 (n + 1)
  let L_nat := Nat.clog 2 (max 2 n)
  let LL_nat := Nat.clog 2 (max 4 L_nat)
  let M₁ := max 1 (measureM f)
  let B_step := 84000000 * Nat.ceil (M₁ ^ 2) * L_nat * LL_nat
  let ε_step := 1 / (6 * Real.logb 2 (max 2 n))
  have hlog2_ge1 : 1 ≤ Real.logb 2 (max 2 n) := one_le_logb_max2 n
  have hloglog_ge2 : 2 ≤ Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := two_le_logb_max4_logb n
  have hε_pos : 0 ≤ ε_step := by positivity
  have hM₁_ge1 : 1 ≤ M₁ := le_max_left _ _
  have hbuild : ∀ (k : Fin (n + 1) × Fin (n + 1)) (mid : ℕ)
      (hmid : mid + 1 < (sliceRuns f k.1.val k.2.val).length),
      ∃ μS : PublicCoin (BitString n) (BitString n) Bool,
        let runs := sliceRuns f k.1.val k.2.val
        let c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
        let g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
        μS.Solves ε_step (PartialRel (setInc n k.1.val k.2.val c g)) Set.univ Set.univ ∧
          μS.depth ≤ (B_step : ℕ∞) := by
    intro k mid hmid
    set runs := sliceRuns f k.1.val k.2.val
    set c := ((runs[mid].hi : ℝ) + runs[mid + 1].lo) / 2
    set g := ((runs[mid + 1].lo : ℝ) - runs[mid].hi) / 2
    have hjump : IsJump f k.1.val k.2.val c g := isJump_of_sliceRuns_adj hmid
    have hfeas : ESetIncFeasible n k.1.val k.2.val c g := esetIncFeasible_of_isJump' hjump
    have h20 := lemma20_setInc_classical hfeas
    have hjm_le : jumpMeasure n k.1.val k.2.val c g ≤ M₁ :=
      (jumpMeasure_le_measureM (Nat.lt_succ_iff.mp k.1.isLt)
        (Nat.lt_succ_iff.mp k.2.isLt) hjump).trans (le_max_right _ _)
    have ⟨hg_pos, hn1_ge, hn2_ge, _⟩ := one_le_jumpMeasure_of_isJump hjump
    have hn12_nonneg : 0 ≤ n1Val n k.1.val k.2.val c * n2Val n k.1.val k.2.val c :=
      mul_nonneg (le_trans hg_pos.le hn1_ge) (le_trans hg_pos.le hn2_ge)
    have hdiv_le : n1Val n k.1.val k.2.val c * n2Val n k.1.val k.2.val c / g ^ 2 ≤ M₁ ^ 2 := by
      have hsq_eq : n1Val n k.1.val k.2.val c * n2Val n k.1.val k.2.val c / g ^ 2 =
          (jumpMeasure n k.1.val k.2.val c g) ^ 2 := by
        symm
        rw [jumpMeasure_def, div_pow, Real.sq_sqrt hn12_nonneg]
      rw [hsq_eq]
      exact pow_le_pow_left₀ (div_nonneg (Real.sqrt_nonneg _) hg_pos.le) hjm_le 2
    have hceil_le : Nat.ceil (n1Val n k.1.val k.2.val c * n2Val n k.1.val k.2.val c / g ^ 2) ≤
        Nat.ceil (M₁ ^ 2) := Nat.ceil_mono hdiv_le
    have hB_le : 84000000 *
        Nat.ceil (n1Val n k.1.val k.2.val c * n2Val n k.1.val k.2.val c / g ^ 2) *
        L_nat * LL_nat ≤ B_step := by
      dsimp [B_step]; gcongr
    exact PublicCoin.ecomplexity_le_iff.mp (h20.trans (by exact_mod_cast hB_le))
  let stepCl (k : Fin (n + 1) × Fin (n + 1)) (mid : ℕ)
      (hmid : mid + 1 < (sliceRuns f k.1.val k.2.val).length) :
      PublicCoin (BitString n) (BitString n) Bool :=
    (hbuild k mid hmid).choose
  let νCl (k : Fin (n + 1) × Fin (n + 1)) : PMF (Protocol (BitString n) (BitString n) Bool) :=
    stepProtoCl f k.1.val k.2.val (Nat.lt_succ_iff.mp k.1.isLt) (Nat.lt_succ_iff.mp k.2.isLt)
      (stepCl k) D 0 ((sliceRuns f k.1.val k.2.val).length - 1)
  let L_idx : List (Fin (n + 1) × Fin (n + 1)) :=
    (List.finRange (n + 1)).product (List.finRange (n + 1))
  have hL_nodup : L_idx.Nodup := (List.nodup_finRange _).product (List.nodup_finRange _)
  have hL_mem : ∀ k : Fin (n + 1) × Fin (n + 1), k ∈ L_idx := fun k ↦
    List.mem_product.mpr ⟨List.mem_finRange _, List.mem_finRange _⟩
  let μG := pmfFunFromList νCl (.output false) L_idx
  let μ : PublicCoin (BitString n) (BitString n) Bool := μG.map weightExchangeCl
  have hμ_depth : μ.depth ≤ ((2 * D + D * B_step : ℕ) : ℕ∞) := by
    refine PublicCoin.depth_le_iff.mpr fun P hP ↦ ?_
    rw [PMF.mem_support_map_iff] at hP
    obtain ⟨g, hg, rfl⟩ := hP
    refine Nat.cast_le.mpr (depth_weightExchangeCl_le g fun k ↦ ?_)
    have hgk := mem_support_pmfFunFromList νCl (.output false) L_idx g hg k (hL_mem k)
    refine depth_stepProtoCl f k.1.val k.2.val _ _ (stepCl k) (fun mid hm p hp ↦ ?_) _ _ _ _ hgk
    have hd := (hbuild k mid hm).choose_spec.2
    exact Nat.cast_le.mp ((PMF.le_maxCost hp).trans hd)
  have hD_err : (D : ℝ) * ε_step ≤ 1 / 3 := by
    have hD_le := nat_clog_add_one_le_two_mul_logb n
    have hdenom : 0 < 6 * Real.logb 2 (max 2 n) := by positivity
    rw [show (D : ℝ) * ε_step = (D : ℝ) / (6 * Real.logb 2 (max 2 n)) by dsimp [ε_step]; ring]
    rw [div_le_div_iff₀ hdenom (by norm_num)]
    linarith
  have hμ_solves : μ.Solves (1 / 3) (PartialRel f) Set.univ Set.univ := by
    intro x _ y _
    cases hfx : f x y with
    | none =>
      have heq : {P : Protocol (BitString n) (BitString n) Bool |
          ¬ PartialRel f x y (P.run x y)} = ∅ := by
        ext P; simp [PartialRel_def, hfx]
      change (μ.toOuterMeasure {P | ¬ PartialRel f x y (P.run x y)}).toReal ≤ 1 / 3
      rw [heq]; simp
    | some v =>
      let kStar : Fin (n + 1) × Fin (n + 1) :=
        (⟨weight x, Nat.lt_succ_of_le (weight_le_length x)⟩,
         ⟨weight y, Nat.lt_succ_of_le (weight_le_length y)⟩)
      have heq : {P : Protocol (BitString n) (BitString n) Bool |
          ¬ PartialRel f x y (P.run x y)} = {P | P.run x y ≠ v} := by
        ext P; simp [PartialRel_def, hfx]
      change (μ.toOuterMeasure {P | ¬ PartialRel f x y (P.run x y)}).toReal ≤ 1 / 3
      rw [heq]
      dsimp only [μ]
      rw [PMF.toOuterMeasure_map_apply]
      have hpre : weightExchangeCl ⁻¹' {P | P.run x y ≠ v} =
          (fun g ↦ g kStar) ⁻¹' {P | P.run x y ≠ v} := by
        ext g
        simp only [Set.mem_preimage, Set.mem_ofPred_eq, run_weightExchangeCl, kStar]
      rw [hpre, ← PMF.toOuterMeasure_map_apply,
        map_pmfFunFromList _ _ _ hL_nodup kStar (hL_mem kStar)]
      obtain ⟨k, hk_lt, hlo, hhi, hval⟩ := sliceRuns_find_of_eq_some hf rfl rfl hfx
      have hk_star : k < (sliceRuns f kStar.1.val kStar.2.val).length := hk_lt
      have hlen_pow : ((sliceRuns f kStar.1.val kStar.2.val).length - 1) - 0 + 1 ≤ 2 ^ D := by
        have hlen_n : (sliceRuns f kStar.1.val kStar.2.val).length ≤ n + 1 :=
          sliceRuns_length_le f _ _
        have hnp : n + 1 ≤ 2 ^ D := Nat.le_pow_clog one_lt_two (n + 1)
        omega
      have herr := error_stepProtoCl f kStar.1.val kStar.2.val
        (Nat.lt_succ_iff.mp kStar.1.isLt) (Nat.lt_succ_iff.mp kStar.2.isLt) (stepCl kStar) hε_pos
        (fun mid hm ↦ (hbuild kStar mid hm).choose_spec.1) rfl rfl D 0
        ((sliceRuns f kStar.1.val kStar.2.val).length - 1) k (Nat.zero_le k)
        (Nat.le_sub_one_of_lt hk_star) (Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le k) hk_star)
          Nat.one_pos)
        hk_star hlen_pow hlo hhi hval
      exact herr.trans hD_err
  refine ⟨2 * D + D * B_step, (PublicCoin.ecomplexity_le_depth hμ_solves).trans hμ_depth, ?_⟩
  set L := Real.logb 2 (max 2 n)
  set LL := Real.logb 2 (max 4 L)
  have hD_le : (D : ℝ) ≤ 2 * L := nat_clog_add_one_le_two_mul_logb n
  have hLn_le : (L_nat : ℝ) ≤ 2 * L := nat_clog_max2_le_two_mul_logb n
  have hLLn_le : (LL_nat : ℝ) ≤ 2 * LL := nat_clog_max4_clog_le_two_mul_loglog n
  have hceil_le : (Nat.ceil (M₁ ^ 2) : ℝ) ≤ 2 * M₁ ^ 2 := by
    have hlt := Nat.ceil_lt_add_one (by positivity : 0 ≤ M₁ ^ 2)
    have h1_le : 1 ≤ M₁ ^ 2 := one_le_pow₀ hM₁_ge1
    linarith
  have hB_real : (B_step : ℝ) ≤ 672000000 * M₁ ^ 2 * L * LL := by
    have hcast : (B_step : ℝ) =
        84000000 * (Nat.ceil (M₁ ^ 2) : ℝ) * (L_nat : ℝ) * (LL_nat : ℝ) := by
      dsimp [B_step]; push_cast; ring
    rw [hcast]
    calc 84000000 * (Nat.ceil (M₁ ^ 2) : ℝ) * (L_nat : ℝ) * (LL_nat : ℝ)
        ≤ 84000000 * (2 * M₁ ^ 2) * (2 * L) * (2 * LL) := by gcongr
      _ = 672000000 * M₁ ^ 2 * L * LL := by ring
  have hDB_real : (D : ℝ) * (B_step : ℝ) ≤ 1344000000 * M₁ ^ 2 * L ^ 2 * LL := by
    calc (D : ℝ) * (B_step : ℝ)
        ≤ (2 * L) * (672000000 * M₁ ^ 2 * L * LL) := by gcongr
      _ = 1344000000 * M₁ ^ 2 * L ^ 2 * LL := by ring
  have h1_prod : 1 ≤ M₁ ^ 2 * L * LL := by
    have hM2 : 1 ≤ M₁ ^ 2 := one_le_pow₀ hM₁_ge1
    have h1 := one_le_mul_of_one_le_of_one_le hM2 hlog2_ge1
    exact one_le_mul_of_one_le_of_one_le h1 (by linarith)
  have hL_le_prod : L ≤ M₁ ^ 2 * L ^ 2 * LL := by
    calc L = L * 1 := (mul_one L).symm
      _ ≤ L * (M₁ ^ 2 * L * LL) := mul_le_mul_of_nonneg_left h1_prod (by linarith)
      _ = M₁ ^ 2 * L ^ 2 * LL := by ring
  have h2D_real : 2 * (D : ℝ) ≤ 4 * M₁ ^ 2 * L ^ 2 * LL := by linarith
  have htot : ((2 * D + D * B_step : ℕ) : ℝ) = 2 * (D : ℝ) + (D : ℝ) * (B_step : ℝ) := by
    push_cast; ring
  rw [htot]
  linarith

/-- **Theorem 14 (Randomized Upper Bound, non-trivial functions)**: whenever `IsNonTrivial f`,
`R(f) ≤ O(m(f)² · log²(max 2 n) · log log(max 4 n))`. -/
theorem theorem14_randomized_upper_of_isNonTrivial {n : ℕ} {f : PartialBoolFun n}
    (hf : IsPermInvariant f) (hnt : IsNonTrivial f) :
    ∃ c : ℕ, randComplexity f ≤ (c : ℕ∞) ∧
      (c : ℝ) ≤ 1400000000 * (measureM f) ^ 2 * (Real.logb 2 (max 2 n)) ^ 2 *
        Real.logb 2 (max 4 (Real.logb 2 (max 2 n))) := by
  have hm := one_le_measureM_of_isNonTrivial hnt
  simpa [max_eq_right hm] using theorem14_randomized_upper hf

end Papers.lipics_stacs_2024_39
