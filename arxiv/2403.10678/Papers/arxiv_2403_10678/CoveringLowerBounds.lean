module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ciprian Demeter, Ruixiang Zhang, "On the
   $N$-set occupancy problem", arXiv:2403.10678v1, https://arxiv.org/abs/2403.10678v1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SetFamily.SubsetCovering
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Papers.arxiv_2403_10678.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Covering lower bounds and self-similar tube bounds

This module formalizes the covering lower bounds from Section 2 (lines 226–259) and the
self-similar square-grid bound from Section 3 (lines 318–328) of *On the $N$-set occupancy
problem* (Demeter–Zhang), using standard Lean axioms:

* `exists_family_occupancyConstant_ge`: Theorem 2.3 (`\ref{19}`), constructing uniform families
  `𝒮` of `N`-subsets of `Fin (N ^ 2)` with `c₁ * m ^ (m - 1) * N ≤ 𝒮.card`,
  `𝒮.card ≤ c₂ * m ^ m * N * Real.log N`, `m ≤ occupancyConstant N 𝒮`, and uniform element
  degree lower bound `c₃ * m ^ (m - 1) ≤ (𝒮.filter (x ∈ ·)).card`.
* `sum_degree_eq`, `sum_degree_le_of_card_le`, `avg_degree_le_of_card_le`: double-counting
  degree sum and average degree upper bound remark.
* `exists_sparse_family_occupancyConstant_ge_log`: Corollary matching the probabilistic upper
  bound up to constants, producing families with `𝒮.card ≤ ε * N ^ (1 + s)` and
  `s * Real.log N / Real.log (Real.log N) ≤ occupancyConstant N 𝒮`.
* `exists_deterministic_family_occupancyConstant_ge_of_dvd`,
  `exists_deterministic_family_occupancyConstant_ge`, and
  `exists_deterministic_sparse_family_occupancyConstant_ge_log`: deterministic sub-block
  constructions with size `O((N / m) * (m ^ 2).choose m)` and
  `O(N ^ (1 + s * (1 + 1 / log log N)))`.
* `tubeOccupancyConstant_sq_le`, `tubeOccupancyConstant_pow_two_pow_le`,
  `tubeOccupancyConstant_pow_two_pow_le_of_le`, `tubeOccupancyConstant_pow_two_pow_le_rpow`, and
  `tubeOccupancyConstant_sq_le_four_mul`: the self-similar bound
  `tubeOccupancyConstant (M ^ 2) ≤ (tubeOccupancyConstant M) ^ 2` via exact affine rescaling of
  line segments and grid squares.
-/

public section

namespace Papers.arxiv_2403_10678

/-! ### Partition Blocks and Binomial Estimates -/

private def modBlock (N k : ℕ) (i : Fin k) : Finset (Fin (N ^ 2)) :=
  Finset.univ.filter fun x : Fin (N ^ 2) ↦ x.val % k = i.val

private lemma mem_modBlock {N k : ℕ} {i : Fin k} {x : Fin (N ^ 2)} :
    x ∈ modBlock N k i ↔ x.val % k = i.val := by
  simp [modBlock]

private lemma modBlock_disjoint {N k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    Disjoint (modBlock N k i) (modBlock N k j) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  rw [mem_modBlock] at hxi hxj
  exact hij (Fin.ext (hxi.symm.trans hxj))

private lemma modBlock_biUnion {N k : ℕ} (hk : 0 < k) :
    (Finset.univ : Finset (Fin k)).biUnion (modBlock N k) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, mem_modBlock]
  exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨⟨x.val % k, Nat.mod_lt x.val hk⟩, rfl⟩⟩

private lemma div_le_card_modBlock {N k : ℕ} (hk : 0 < k) (i : Fin k) :
    N ^ 2 / k ≤ (modBlock N k i).card := by
  let q := N ^ 2 / k
  let f : Fin q → Fin (N ^ 2) := fun t ↦ ⟨t.val * k + i.val, by
    have ht : t.val + 1 ≤ q := t.isLt
    have hq : q * k ≤ N ^ 2 := Nat.div_mul_le_self (N ^ 2) k
    have hi : i.val < k := i.isLt
    nlinarith⟩
  have hf_mem : ∀ t : Fin q, f t ∈ modBlock N k i := fun t ↦ by
    rw [mem_modBlock]
    simp [f, Nat.mod_eq_of_lt i.isLt]
  have hf_inj : Function.Injective f := fun t₁ t₂ h ↦ by
    have hval : t₁.val * k + i.val = t₂.val * k + i.val := congrArg Fin.val h
    have hmul : t₁.val * k = t₂.val * k := Nat.add_right_cancel hval
    exact Fin.ext (Nat.eq_of_mul_eq_mul_right hk hmul)
  calc q = (Finset.univ : Finset (Fin q)).card := (Finset.card_fin q).symm
    _ = ((Finset.univ : Finset (Fin q)).image f).card :=
      (Finset.card_image_of_injective _ hf_inj).symm
    _ ≤ (modBlock N k i).card := by
      refine Finset.card_le_card fun x hx ↦ ?_
      obtain ⟨t, _, rfl⟩ := Finset.mem_image.mp hx
      exact hf_mem t

private lemma card_modBlock_le_div_add_one {N k : ℕ} (i : Fin k) :
    (modBlock N k i).card ≤ N ^ 2 / k + 1 := by
  let g : Fin (N ^ 2) → Fin (N ^ 2 / k + 1) := fun x ↦ ⟨x.val / k, by
    have hle : x.val / k ≤ N ^ 2 / k := Nat.div_le_div_right x.isLt.le
    omega⟩
  have hg_inj : ((modBlock N k i : Set (Fin (N ^ 2)))).InjOn g := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, mem_modBlock] at hx hy
    have hdiv : x.val / k = y.val / k := congrArg Fin.val hxy
    have hx_eq := Nat.div_add_mod' x.val k
    have hy_eq := Nat.div_add_mod' y.val k
    rw [hx] at hx_eq
    rw [hy] at hy_eq
    exact Fin.ext (by rw [← hx_eq, ← hy_eq, hdiv])
  calc (modBlock N k i).card
      = ((modBlock N k i).image g).card := (Finset.card_image_of_injOn hg_inj).symm
    _ ≤ (Finset.univ : Finset (Fin (N ^ 2 / k + 1))).card :=
      Finset.card_le_card (Finset.subset_univ _)
    _ = N ^ 2 / k + 1 := Finset.card_fin _

private lemma card_modBlock_self {N : ℕ} (hN : 0 < N) (i : Fin N) :
    (modBlock N N i).card = N := by
  refine le_antisymm ?_ ?_
  · let g : Fin (N ^ 2) → Fin N := fun x ↦ ⟨x.val / N, by
      have hlt : x.val < N * N := by simpa [sq] using x.isLt
      exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩
    have hg_inj : ((modBlock N N i : Set (Fin (N ^ 2)))).InjOn g := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, mem_modBlock] at hx hy
      have hdiv : x.val / N = y.val / N := congrArg Fin.val hxy
      have hx_eq := Nat.div_add_mod' x.val N
      have hy_eq := Nat.div_add_mod' y.val N
      rw [hx] at hx_eq
      rw [hy] at hy_eq
      exact Fin.ext (by rw [← hx_eq, ← hy_eq, hdiv])
    calc (modBlock N N i).card
        = ((modBlock N N i).image g).card := (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = N := Finset.card_fin N
  · have hdiv : N ^ 2 / N = N := by simp [sq, Nat.mul_div_cancel _ hN]
    have hsub : N ^ 2 / N ≤ (modBlock N N i).card := div_le_card_modBlock hN i
    rwa [hdiv] at hsub

private lemma modBlock_card_bounds {N m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ N)
    (i : Fin (N / m)) :
    N * m ≤ (modBlock N (N / m) i).card ∧
      (modBlock N (N / m) i).card ≤ N * m + 3 * m ^ 2 := by
  let k := N / m
  have hk : 0 < k := Nat.div_pos (by omega) hm
  have hkm : k * m ≤ N := Nat.div_mul_le_self N m
  have hlower : N * m ≤ N ^ 2 / k := by
    refine (Nat.le_div_iff_mul_le hk).mpr ?_
    calc N * m * k = N * (k * m) := by ring
      _ ≤ N * N := Nat.mul_le_mul_left N hkm
      _ = N ^ 2 := (sq N).symm
  have hupper : N ^ 2 / k + 1 ≤ N * m + 3 * m ^ 2 := by
    suffices hlt : N ^ 2 < (N * m + 3 * m ^ 2) * k by
      have := (Nat.div_lt_iff_lt_mul hk).mpr hlt
      omega
    have hdiv : k * m + N % m = N := Nat.div_add_mod' N m
    have hrem : N % m < m := Nat.mod_lt N hm
    have hkm_z : (k : ℤ) * (m : ℤ) = (N : ℤ) - (N % m : ℕ) := by
      have : (k : ℤ) * m + (N % m : ℕ) = N := by exact_mod_cast hdiv
      linarith
    zify [hrem]
    have hmul : ((N * m + 3 * m ^ 2) * k : ℤ) =
        (N + 3 * m : ℤ) * ((N : ℤ) - (N % m : ℕ)) := by
      calc ((N * m + 3 * m ^ 2) * k : ℤ) = (N + 3 * m : ℤ) * ((k : ℤ) * m) := by ring
        _ = (N + 3 * m : ℤ) * ((N : ℤ) - (N % m : ℕ)) := by rw [hkm_z]
    rw [hmul]
    nlinarith
  exact ⟨hlower.trans (div_le_card_modBlock hk i), (card_modBlock_le_div_add_one i).trans hupper⟩

private lemma pow_mul_choose_le_choose {m k l n : ℕ} (hm : 1 ≤ m)
    (hmk : m * k ≤ n) :
    m ^ l * k.choose l ≤ n.choose l := by
  have hprod : m ^ l * k.descFactorial l ≤ n.descFactorial l := by
    rw [k.descFactorial_eq_prod_range, n.descFactorial_eq_prod_range]
    have hpow : m ^ l = ∏ _j ∈ Finset.range l, m := by simp
    rw [hpow, ← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod fun j hj ↦ ?_
    have hj_lt : j < l := Finset.mem_range.mp hj
    have hmj : j ≤ m * j := Nat.le_mul_of_pos_left j hm
    rw [Nat.mul_sub_left_distrib]
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose,
    Nat.descFactorial_eq_factorial_mul_choose] at hprod
  have hprod' : m ^ l * k.choose l * Nat.factorial l ≤ n.choose l * Nat.factorial l := by
    linarith [show m ^ l * (Nat.factorial l * k.choose l) =
        m ^ l * k.choose l * Nat.factorial l by ring,
      show Nat.factorial l * n.choose l = n.choose l * Nat.factorial l by ring]
  exact Nat.le_of_mul_le_mul_right hprod' (Nat.factorial_pos l)

private lemma choose_div_choose_le_pow_mul_exp {N m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ N)
    (h4m : 4 * (m : ℝ) ^ 2 ≤ (N : ℝ) - m) :
    (((N * m + 3 * m ^ 2).choose m : ℝ) / (N.choose m : ℝ)) ≤
      (m : ℝ) ^ m * Real.exp 1 := by
  let A := N * m + 3 * m ^ 2
  have hmN : m < N := by omega
  have hNpos : (0 : ℝ) < (N.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmN.le)
  have hNm_pos : (0 : ℝ) < (N : ℝ) - m := by
    have : (m : ℝ) < (N : ℝ) := by exact_mod_cast hmN
    linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdesc_A : ((A.choose m : ℝ) * (Nat.factorial m : ℝ)) = (A.descFactorial m : ℝ) := by
    exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose A m).symm
  have hdesc_N : ((N.choose m : ℝ) * (Nat.factorial m : ℝ)) = (N.descFactorial m : ℝ) := by
    exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose N m).symm
  have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hN_le_A : N ≤ A := by dsimp [A]; nlinarith
  have hratio : (A.choose m : ℝ) / (N.choose m : ℝ) =
      ∏ j ∈ Finset.range m, ((A - j : ℝ) / (N - j : ℝ)) := by
    rw [show (A.choose m : ℝ) / (N.choose m : ℝ) =
        ((A.choose m : ℝ) * (Nat.factorial m : ℝ)) /
          ((N.choose m : ℝ) * (Nat.factorial m : ℝ)) by field_simp]
    rw [hdesc_A, hdesc_N, A.descFactorial_eq_prod_range, N.descFactorial_eq_prod_range]
    push_cast
    rw [Finset.prod_div_distrib]
    refine congrArg₂ (· / ·) (Finset.prod_congr rfl fun j hj ↦ ?_)
      (Finset.prod_congr rfl fun j hj ↦ ?_)
    · have hjA : j ≤ A := ((Finset.mem_range.mp hj).le.trans hmN.le).trans hN_le_A
      rw [Nat.cast_sub hjA]
    · have hjN : j ≤ N := (Finset.mem_range.mp hj).le.trans hmN.le
      rw [Nat.cast_sub hjN]
  have hterm : ∀ j ∈ Finset.range m,
      ((A - j : ℝ) / (N - j : ℝ)) ≤ (m : ℝ) * Real.exp (4 * (m : ℝ) / (N - m : ℝ)) := by
    intro j hj
    have hj_lt : j < m := Finset.mem_range.mp hj
    have hj_real : (j : ℝ) < (m : ℝ) := by exact_mod_cast hj_lt
    have hNj_pos : (0 : ℝ) < (N : ℝ) - j := by linarith
    have hstep1 : ((A - j : ℝ) / (N - j : ℝ)) ≤ (A : ℝ) / ((N : ℝ) - m) :=
      div_le_div₀ (by positivity) (by linarith) hNm_pos (by linarith)
    have hid : (A : ℝ) / ((N : ℝ) - m) = (m : ℝ) * (1 + 4 * (m : ℝ) / ((N : ℝ) - m)) := by
      dsimp only [A]
      push_cast
      field_simp [hNm_pos.ne']
      ring
    have hexp :
        1 + 4 * (m : ℝ) / ((N : ℝ) - m) ≤ Real.exp (4 * (m : ℝ) / ((N : ℝ) - m)) := by
      simpa [add_comm] using Real.add_one_le_exp (4 * (m : ℝ) / ((N : ℝ) - m))
    calc ((A - j : ℝ) / (N - j : ℝ)) ≤ (A : ℝ) / ((N : ℝ) - m) := hstep1
      _ = (m : ℝ) * (1 + 4 * (m : ℝ) / ((N : ℝ) - m)) := hid
      _ ≤ (m : ℝ) * Real.exp (4 * (m : ℝ) / ((N : ℝ) - m)) :=
        mul_le_mul_of_nonneg_left hexp hm_pos.le
  calc (A.choose m : ℝ) / (N.choose m : ℝ)
      = ∏ j ∈ Finset.range m, ((A - j : ℝ) / (N - j : ℝ)) := hratio
    _ ≤ ∏ _j ∈ Finset.range m, ((m : ℝ) * Real.exp (4 * (m : ℝ) / ((N : ℝ) - m))) := by
        refine Finset.prod_le_prod₀ (fun j hj ↦ ?_) hterm
        have hj_real : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Finset.mem_range.mp hj).le
        have hNj_nonneg : 0 ≤ (N : ℝ) - j := by linarith
        have hAj_nonneg : 0 ≤ (A : ℝ) - j := by
          have : (N : ℝ) ≤ (A : ℝ) := by exact_mod_cast hN_le_A
          linarith
        exact div_nonneg hAj_nonneg hNj_nonneg
    _ = ((m : ℝ) * Real.exp (4 * (m : ℝ) / ((N : ℝ) - m))) ^ m := by simp
    _ = (m : ℝ) ^ m * (Real.exp (4 * (m : ℝ) / ((N : ℝ) - m))) ^ m := mul_pow _ _ _
    _ = (m : ℝ) ^ m * Real.exp (m * (4 * (m : ℝ) / ((N : ℝ) - m))) := by
        rw [← Real.exp_nat_mul]
    _ ≤ (m : ℝ) ^ m * Real.exp 1 := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hle : (m : ℝ) * (4 * (m : ℝ) / ((N : ℝ) - m)) =
            4 * (m : ℝ) ^ 2 / ((N : ℝ) - m) := by ring
        rw [hle, div_le_one hNm_pos]
        exact h4m

private lemma exists_subset_superset_card_eq {α : Type*} {U L : Finset α} {k : ℕ}
    (hLU : L ⊆ U) (hLk : L.card ≤ k) (hkU : k ≤ U.card) :
    ∃ S ⊆ U, S.card = k ∧ L ⊆ S := by
  classical
  have hdiff : k - L.card ≤ (U \ L).card := by
    rw [Finset.card_sdiff_of_subset hLU]
    omega
  obtain ⟨T, hTU, hTk⟩ := Finset.exists_subset_card_eq hdiff
  have hdisj : Disjoint L T := disjoint_sdiff_self_right.mono_right hTU
  refine ⟨L ∪ T, Finset.union_subset hLU (hTU.trans Finset.sdiff_subset), ?_,
    Finset.subset_union_left⟩
  rw [Finset.card_union_of_disjoint hdisj, hTk]
  omega

/-! ### Section 2: Theorem 2.3 and Covering Lower Bounds -/

private lemma one_lt_log_of_three_le {N : ℕ} (hN : 3 ≤ N) : 1 < Real.log N := by
  have hexp : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have h3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
    _ < Real.log 3 := Real.log_lt_log (Real.exp_pos 1) hexp
    _ ≤ Real.log N := Real.log_le_log (by norm_num) h3

/-- Existence of uniform covering lower-bound families: for any `C₀ > 0`, there exist constants
`c₁, c₂, c₃ > 0` and threshold `N₀ ≥ 3` such that for all `N ≥ N₀` and `1 ≤ m ≤ C₀ * N ^ (1/3)`,
there exists a family `𝒮` of `N`-element subsets of `Fin (N ^ 2)` satisfying
`c₁ * m ^ (m - 1) * N ≤ 𝒮.card ≤ c₂ * m ^ m * N * Real.log N`, `m ≤ occupancyConstant N 𝒮`,
and `c₃ * m ^ (m - 1) ≤ (𝒮.filter (x ∈ ·)).card` for every `x : Fin (N ^ 2)`. -/
theorem exists_family_occupancyConstant_ge (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ c₁ c₂ c₃ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ 0 < c₃ ∧
      ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N m : ℕ, N₀ ≤ N → 1 ≤ m →
        (m : ℝ) ≤ C₀ * (N : ℝ) ^ ((1 : ℝ) / 3) →
        ∃ 𝒮 : Finset (Finset (Fin (N ^ 2))),
          (∀ S ∈ 𝒮, S.card = N) ∧
          c₁ * (m : ℝ) ^ (m - 1) * N ≤ (𝒮.card : ℝ) ∧
          (𝒮.card : ℝ) ≤ c₂ * (m : ℝ) ^ m * N * Real.log N ∧
          m ≤ occupancyConstant N 𝒮 ∧
          ∀ x : Fin (N ^ 2), c₃ * (m : ℝ) ^ (m - 1) ≤ ((𝒮.filter (x ∈ ·)).card : ℝ) := by
  classical
  let c₁ : ℝ := 1 / 2
  let c₂ : ℝ := (1 + 2 / Real.log 2) * Real.exp 1
  let c₃ : ℝ := 1
  have hc₁ : 0 < c₁ := by norm_num
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc₂ : 0 < c₂ := by positivity
  have hc₃ : 0 < c₃ := by norm_num
  let M₀ : ℕ := Nat.ceil (8 * C₀ ^ 2 + 2 * C₀ + 3)
  have hM₀_ge : 3 ≤ M₀ := by
    have h3 : (3 : ℝ) ≤ (M₀ : ℝ) :=
      (by linarith [sq_nonneg C₀] : (3 : ℝ) ≤ 8 * C₀ ^ 2 + 2 * C₀ + 3).trans (Nat.le_ceil _)
    exact_mod_cast h3
  let N₀ : ℕ := M₀ ^ 3
  have hN₀_ge : 3 ≤ N₀ := by
    have h27 : 3 ^ 3 ≤ M₀ ^ 3 := Nat.pow_le_pow_left hM₀_ge 3
    dsimp only [N₀]
    omega
  refine ⟨c₁, c₂, c₃, hc₁, hc₂, hc₃, N₀, hN₀_ge, fun N m hN hm hmC ↦ ?_⟩
  have hN3 : 3 ≤ N := hN₀_ge.trans hN
  have hNpos : 0 < N := by omega
  have h1lt_log : 1 < Real.log N := one_lt_log_of_three_le hN3
  by_cases hm1 : m = 1
  · subst hm1
    let 𝒮 : Finset (Finset (Fin (N ^ 2))) := (Finset.univ : Finset (Fin N)).image (modBlock N N)
    have hS_inj : Function.Injective (modBlock N N) := by
      intro i j hij
      by_contra hne
      have hdisj := modBlock_disjoint (N := N) (k := N) hne
      rw [hij, disjoint_self, Finset.bot_eq_empty] at hdisj
      have hcard := card_modBlock_self hNpos j
      rw [hdisj, Finset.card_empty] at hcard
      omega
    have hScard : 𝒮.card = N := by
      rw [Finset.card_image_of_injective _ hS_inj, Finset.card_fin]
    refine ⟨𝒮, ?_, ?_, ?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hS
      exact card_modBlock_self hNpos i
    · rw [hScard]
      simp only [c₁, Nat.sub_self, pow_zero, mul_one, Nat.cast_one]
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith
    · rw [hScard]
      simp only [pow_one, Nat.cast_one, mul_one]
      have hc₂_ge : 1 ≤ c₂ := by
        have hexp1 : 1 ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        have hfac : 1 ≤ 1 + 2 / Real.log 2 := by
          have : 0 ≤ 2 / Real.log 2 := div_nonneg (by norm_num) hlog2.le
          linarith
        nlinarith
      calc (N : ℝ) = 1 * (N : ℝ) * 1 := by ring
        _ ≤ c₂ * (N : ℝ) * Real.log N := by
          refine mul_le_mul (mul_le_mul_of_nonneg_right hc₂_ge (Nat.cast_nonneg N))
            h1lt_log.le (by norm_num) (by positivity)
    · refine le_occupancyConstant_of_forall fun S' hS' ↦ ?_
      have hS'ne : S'.Nonempty := Finset.card_pos.mp (hS'.symm ▸ hNpos)
      obtain ⟨x, hxS'⟩ := hS'ne
      let i : Fin N := ⟨x.val % N, Nat.mod_lt x.val hNpos⟩
      refine ⟨modBlock N N i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩, ?_⟩
      refine Finset.card_pos.mpr ⟨x, Finset.mem_inter.mpr ⟨?_, hxS'⟩⟩
      exact mem_modBlock.mpr rfl
    · intro x
      let i : Fin N := ⟨x.val % N, Nat.mod_lt x.val hNpos⟩
      have hx_mem : modBlock N N i ∈ 𝒮.filter (x ∈ ·) :=
        Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
          mem_modBlock.mpr rfl⟩
      have hpos : 1 ≤ (𝒮.filter (x ∈ ·)).card := Finset.card_pos.mpr ⟨_, hx_mem⟩
      rw [show c₃ * ((1 : ℕ) : ℝ) ^ (1 - 1) = 1 by dsimp [c₃]; norm_num]
      exact_mod_cast hpos
  · have hm2 : 2 ≤ m := by omega
    have hM₀_le_N : (M₀ : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have hpow : ((M₀ : ℝ) ^ 3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have h3 : (((M₀ : ℝ) ^ 3) ^ ((1 : ℝ) / 3)) = (M₀ : ℝ) := by
        rw [← Real.rpow_natCast (M₀ : ℝ) 3, ← Real.rpow_mul (Nat.cast_nonneg M₀)]
        norm_num
      rw [← h3]
      exact Real.rpow_le_rpow (by positivity) hpow (by norm_num)
    let xN : ℝ := (N : ℝ) ^ ((1 : ℝ) / 3)
    have hxN_pos : 0 < xN := Real.rpow_pos_of_pos (by positivity) _
    have hxN_cube : xN ^ 3 = (N : ℝ) := by
      dsimp only [xN]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      norm_num
    have hxN_ge : 8 * C₀ ^ 2 + 2 * C₀ + 3 ≤ xN := le_trans (Nat.le_ceil _) hM₀_le_N
    have h2m_real : 2 * (m : ℝ) ≤ (N : ℝ) := by
      have h1 : 2 * (m : ℝ) ≤ 2 * C₀ * xN := by nlinarith
      have h2 : 2 * C₀ ≤ xN := by linarith [sq_nonneg C₀]
      have h3 : 1 ≤ xN := by linarith [sq_nonneg C₀]
      calc 2 * (m : ℝ) ≤ (2 * C₀) * xN := by nlinarith
        _ ≤ xN * xN := mul_le_mul_of_nonneg_right h2 hxN_pos.le
        _ ≤ xN * xN * xN := le_mul_of_one_le_right (by positivity) h3
        _ = xN ^ 3 := by ring
        _ = (N : ℝ) := hxN_cube
    have h2m : 2 * m ≤ N := by exact_mod_cast h2m_real
    have h4m_real : 4 * (m : ℝ) ^ 2 ≤ (N : ℝ) - m := by
      have h1 : 4 * (m : ℝ) ^ 2 ≤ (4 * C₀ ^ 2) * xN ^ 2 := by nlinarith
      have h2 : 4 * C₀ ^ 2 ≤ xN / 2 := by linarith
      have h3 : 4 * (m : ℝ) ^ 2 ≤ (N : ℝ) / 2 := by
        calc 4 * (m : ℝ) ^ 2 ≤ (4 * C₀ ^ 2) * xN ^ 2 := h1
          _ ≤ (xN / 2) * xN ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
          _ = xN ^ 3 / 2 := by ring
          _ = (N : ℝ) / 2 := by rw [hxN_cube]
      linarith
    let k := N / m
    have hk : 0 < k := Nat.div_pos (by omega) hm
    have hkm : k * m ≤ N := Nat.div_mul_le_self N m
    have hcov_ex : ∀ i : Fin k, ∃ 𝒞i : Finset (Finset (Fin (N ^ 2))),
        (modBlock N k i).IsSubsetCovering N m 𝒞i ∧
        𝒞i.card = (modBlock N k i).turanCoveringNumberOn N m := fun i ↦ by
      have hSi := (modBlock_card_bounds hm h2m i).1
      have hNSi : N ≤ (modBlock N k i).card := le_trans (by nlinarith) hSi
      exact Finset.exists_isSubsetCovering_card_eq (modBlock N k i) (by omega) hNSi
    choose 𝒞 h𝒞_cov h𝒞_card using hcov_ex
    let 𝒮 : Finset (Finset (Fin (N ^ 2))) := (Finset.univ : Finset (Fin k)).biUnion 𝒞
    have h𝒞_disj : Set.PairwiseDisjoint (Set.univ : Set (Fin k)) 𝒞 := by
      intro i _ j _ hij
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro S hSi hSj
      have hi_cov := (Finset.isSubsetCovering_def _ _ _ _).mp (h𝒞_cov i)
      have hj_cov := (Finset.isSubsetCovering_def _ _ _ _).mp (h𝒞_cov j)
      have hSsub_i := (hi_cov.1 S hSi).1
      have hSsub_j := (hj_cov.1 S hSj).1
      have hScard := (hi_cov.1 S hSi).2
      obtain ⟨y, hyS⟩ := Finset.card_pos.mp (hScard.symm ▸ hNpos)
      exact (Finset.disjoint_left.mp (modBlock_disjoint hij)) (hSsub_i hyS) (hSsub_j hyS)
    have hScard_eq : 𝒮.card = ∑ i : Fin k, (𝒞 i).card :=
      Finset.card_biUnion (fun i _ j _ hij ↦ h𝒞_disj (Set.mem_univ i) (Set.mem_univ j) hij)
    refine ⟨𝒮, ?_, ?_, ?_, ?_, ?_⟩
    · intro S hS
      obtain ⟨i, _, hSi⟩ := Finset.mem_biUnion.mp hS
      exact ((Finset.isSubsetCovering_def _ _ _ _).mp (h𝒞_cov i)).1 S hSi |>.2
    · have hci_lb : ∀ i : Fin k, m ^ m ≤ (𝒞 i).card := fun i ↦ by
        have hSi := (modBlock_card_bounds hm h2m i).1
        have hNSi : N ≤ (modBlock N k i).card := le_trans (by nlinarith) hSi
        have hturan := Finset.choose_le_turanCoveringNumberOn_mul_choose (modBlock N k i)
          (k := N) (l := m) (by omega) hNSi
        have hpow_le : m ^ m * N.choose m ≤ (modBlock N k i).card.choose m :=
          pow_mul_choose_le_choose hm (by rw [mul_comm]; exact hSi)
        rw [← h𝒞_card i] at hturan
        have hmul_le : m ^ m * N.choose m ≤ (𝒞 i).card * N.choose m := hpow_le.trans hturan
        exact Nat.le_of_mul_le_mul_right hmul_le (Nat.choose_pos (by omega))
      have hS_lb : k * m ^ m ≤ 𝒮.card := by
        rw [hScard_eq]
        calc k * m ^ m = ∑ _i : Fin k, m ^ m := by simp [Finset.sum_const, smul_eq_mul]
          _ ≤ ∑ i : Fin k, (𝒞 i).card := Finset.sum_le_sum fun i _ ↦ hci_lb i
      have hkm_half : (N : ℝ) / 2 ≤ (k : ℝ) * (m : ℝ) := by
        have hdiv : k * m + N % m = N := Nat.div_add_mod' N m
        have hrem : N % m < m := Nat.mod_lt N hm
        have hrem_r : ((N % m : ℕ) : ℝ) < (m : ℝ) := by exact_mod_cast hrem
        have hdiv_r : ((k * m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) = (N : ℝ) := by exact_mod_cast hdiv
        push_cast at hdiv_r
        linarith
      have hS_lb_r : (k : ℝ) * (m : ℝ) ^ m ≤ (𝒮.card : ℝ) := by exact_mod_cast hS_lb
      have hpow_split : (m : ℝ) ^ m = (m : ℝ) ^ (m - 1) * (m : ℝ) := by
        calc (m : ℝ) ^ m = (m : ℝ) ^ (m - 1 + 1) := congrArg ((m : ℝ) ^ ·) (by omega)
          _ = (m : ℝ) ^ (m - 1) * (m : ℝ) := pow_succ (m : ℝ) (m - 1)
      calc c₁ * (m : ℝ) ^ (m - 1) * (N : ℝ)
          = (m : ℝ) ^ (m - 1) * ((N : ℝ) / 2) := by dsimp [c₁]; ring
        _ ≤ (m : ℝ) ^ (m - 1) * ((k : ℝ) * (m : ℝ)) :=
          mul_le_mul_of_nonneg_left hkm_half (by positivity)
        _ = (k : ℝ) * ((m : ℝ) ^ (m - 1) * (m : ℝ)) := by ring
        _ = (k : ℝ) * (m : ℝ) ^ m := by rw [← hpow_split]
        _ ≤ (𝒮.card : ℝ) := hS_lb_r
    · have hci_ub : ∀ i : Fin k,
          ((𝒞 i).card : ℝ) ≤ c₂ * (m : ℝ) ^ m * (m : ℝ) * Real.log N := fun i ↦ by
        have hSi := modBlock_card_bounds hm h2m i
        have hNSi : N ≤ (modBlock N k i).card := le_trans (by nlinarith) hSi.1
        have hES := Finset.turanCoveringNumberOn_le_erdos_spencer (U := modBlock N k i)
          (k := N) (l := m) hm (by omega) hNSi
        rw [← h𝒞_card i] at hES
        have hchoose_le : ((modBlock N k i).card.choose m : ℝ) ≤
            ((N * m + 3 * m ^ 2).choose m : ℝ) := by
          exact_mod_cast Nat.choose_le_choose m hSi.2
        have hratio_le : ((modBlock N k i).card.choose m : ℝ) / (N.choose m : ℝ) ≤
            (m : ℝ) ^ m * Real.exp 1 := by
          refine (div_le_div_of_nonneg_right hchoose_le (by positivity)).trans ?_
          exact choose_div_choose_le_pow_mul_exp hm h2m h4m_real
        have hlog_le : Real.log (N.choose m) ≤ (m : ℝ) * Real.log N := by
          have hpos_ch : (0 : ℝ) < (N.choose m : ℝ) :=
            Nat.cast_pos.mpr (Nat.choose_pos (by omega))
          have hpow_ch : (N.choose m : ℝ) ≤ (N : ℝ) ^ m := by exact_mod_cast Nat.choose_le_pow N m
          calc Real.log (N.choose m) ≤ Real.log ((N : ℝ) ^ m) := Real.log_le_log hpos_ch hpow_ch
            _ = (m : ℝ) * Real.log N := Real.log_pow (N : ℝ) m
        have hfac_pos : 0 < 1 + 2 / Real.log 2 := by positivity
        have hlog_nonneg : 0 ≤ Real.log (N.choose m) := by
          refine Real.log_nonneg ?_
          exact_mod_cast Nat.choose_pos (by omega : m ≤ N)
        calc ((𝒞 i).card : ℝ)
            ≤ (1 + 2 / Real.log 2) *
                (((modBlock N k i).card.choose m : ℝ) / (N.choose m : ℝ)) *
                Real.log (N.choose m) := hES
          _ ≤ (1 + 2 / Real.log 2) * ((m : ℝ) ^ m * Real.exp 1) * ((m : ℝ) * Real.log N) := by
              refine mul_le_mul (mul_le_mul_of_nonneg_left hratio_le hfac_pos.le)
                hlog_le hlog_nonneg (by positivity)
          _ = c₂ * (m : ℝ) ^ m * (m : ℝ) * Real.log N := by dsimp [c₂]; ring
      have hsum_ub : (𝒮.card : ℝ) ≤ (k : ℝ) * (c₂ * (m : ℝ) ^ m * (m : ℝ) * Real.log N) := by
        rw [hScard_eq]
        push_cast
        calc ∑ i : Fin k, ((𝒞 i).card : ℝ)
            ≤ ∑ _i : Fin k, (c₂ * (m : ℝ) ^ m * (m : ℝ) * Real.log N) :=
              Finset.sum_le_sum fun i _ ↦ hci_ub i
          _ = (k : ℝ) * (c₂ * (m : ℝ) ^ m * (m : ℝ) * Real.log N) := by
              simp [Finset.sum_const]
      have hkm_r : (k : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkm
      have h1lt_nonneg : 0 ≤ Real.log N := le_trans zero_le_one h1lt_log.le
      calc (𝒮.card : ℝ)
          ≤ c₂ * (m : ℝ) ^ m * ((k : ℝ) * (m : ℝ)) * Real.log N := by linarith
        _ ≤ c₂ * (m : ℝ) ^ m * (N : ℝ) * Real.log N := by
            refine mul_le_mul_of_nonneg_right ?_ h1lt_nonneg
            exact mul_le_mul_of_nonneg_left hkm_r (by positivity)
    · refine le_occupancyConstant_of_forall fun S' hS' ↦ ?_
      have hex_block : ∃ i : Fin k, m ≤ (modBlock N k i ∩ S').card := by
        by_contra! hlt
        have hle : ∀ i : Fin k, (modBlock N k i ∩ S').card ≤ m - 1 := fun i ↦ by
          have := hlt i
          omega
        have hpart :
            S' = (Finset.univ : Finset (Fin k)).biUnion (fun i ↦ modBlock N k i ∩ S') := by
          rw [← Finset.biUnion_inter, modBlock_biUnion hk, Finset.univ_inter]
        have hS'_sum : S'.card = ∑ i : Fin k, (modBlock N k i ∩ S').card := by
          conv_lhs => rw [hpart]
          refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
          exact (modBlock_disjoint hij).mono Finset.inter_subset_left Finset.inter_subset_left
        have hcontra : N ≤ k * (m - 1) := by
          calc N = S'.card := hS'.symm
            _ = ∑ i : Fin k, (modBlock N k i ∩ S').card := hS'_sum
            _ ≤ ∑ _i : Fin k, (m - 1) := Finset.sum_le_sum fun i _ ↦ hle i
            _ = k * (m - 1) := by simp [Finset.sum_const, smul_eq_mul]
        have hkm1 : k * (m - 1) + k = k * m := by
          rw [Nat.mul_sub_left_distrib, mul_one]
          have : k ≤ k * m := Nat.le_mul_of_pos_right k hm
          omega
        have hle_N : k * (m - 1) + k ≤ N := hkm1.symm ▸ hkm
        omega
      obtain ⟨i, hi_card⟩ := hex_block
      obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hi_card
      have hL_cov : L ∈ (modBlock N k i).powersetCard m :=
        Finset.mem_powersetCard.mpr ⟨hL_sub.trans Finset.inter_subset_left, hL_card⟩
      obtain ⟨S, hS_mem, hLS⟩ := ((Finset.isSubsetCovering_def _ _ _ _).mp (h𝒞_cov i)).2 L hL_cov
      refine ⟨S, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hS_mem⟩, ?_⟩
      rw [← hL_card]
      exact Finset.card_le_card (Finset.subset_inter hLS (hL_sub.trans Finset.inter_subset_right))
    · intro x
      let i : Fin k := ⟨x.val % k, Nat.mod_lt x.val hk⟩
      have hxi : x ∈ modBlock N k i := mem_modBlock.mpr rfl
      let ℱx : Finset (Finset (Fin (N ^ 2))) := (𝒞 i).filter (x ∈ ·)
      let 𝒢 : Finset (Finset (Fin (N ^ 2))) := ℱx.image fun S ↦ S.erase x
      have hcov_i := (Finset.isSubsetCovering_def _ _ _ _).mp (h𝒞_cov i)
      have h𝒢_cov : ((modBlock N k i).erase x).IsSubsetCovering (N - 1) (m - 1) 𝒢 := by
        refine (Finset.isSubsetCovering_def _ _ _ _).mpr ⟨fun T hT ↦ ?_, fun L' hL' ↦ ?_⟩
        · obtain ⟨S, hS_fx, rfl⟩ := Finset.mem_image.mp hT
          rw [Finset.mem_filter] at hS_fx
          have hS_spec := hcov_i.1 S hS_fx.1
          refine ⟨Finset.erase_subset_erase x hS_spec.1, ?_⟩
          rw [Finset.card_erase_of_mem hS_fx.2, hS_spec.2]
        · obtain ⟨hL'_sub, hL'_card⟩ := Finset.mem_powersetCard.mp hL'
          have hx_not : x ∉ L' := fun hx ↦ (Finset.mem_erase.mp (hL'_sub hx)).1 rfl
          have hL'_blk : L' ⊆ modBlock N k i := hL'_sub.trans (Finset.erase_subset x _)
          let L := insert x L'
          have hL_cov : L ∈ (modBlock N k i).powersetCard m := by
            refine Finset.mem_powersetCard.mpr ⟨Finset.insert_subset_iff.mpr ⟨hxi, hL'_blk⟩, ?_⟩
            rw [Finset.card_insert_of_notMem hx_not, hL'_card]
            omega
          obtain ⟨S, hS_mem, hLS⟩ := hcov_i.2 L hL_cov
          have hxS : x ∈ S := hLS (Finset.mem_insert_self x L')
          refine ⟨S.erase x, Finset.mem_image.mpr
            ⟨S, Finset.mem_filter.mpr ⟨hS_mem, hxS⟩, rfl⟩, ?_⟩
          intro y hy
          exact Finset.mem_erase.mpr
            ⟨fun hyx ↦ hx_not (hyx ▸ hy), hLS (Finset.mem_insert_of_mem hy)⟩
      have hSi_le : N * m ≤ (modBlock N k i).card := by
        simpa [k] using (modBlock_card_bounds hm h2m i).1
      have hSi_erase : N * m - 1 ≤ ((modBlock N k i).erase x).card := by
        rw [Finset.card_erase_of_mem hxi]
        omega
      have hN1_le : N - 1 ≤ ((modBlock N k i).erase x).card := by
        have : N ≤ N * m := Nat.le_mul_of_pos_right N hm
        omega
      have hturan := Finset.choose_le_turanCoveringNumberOn_mul_choose ((modBlock N k i).erase x)
        (k := N - 1) (l := m - 1) (by omega) hN1_le
      have h𝒢_card : ((modBlock N k i).erase x).turanCoveringNumberOn (N - 1) (m - 1) ≤ 𝒢.card :=
        Finset.turanCoveringNumberOn_le_card h𝒢_cov
      have hm_mul : m * (N - 1) ≤ ((modBlock N k i).erase x).card := by
        have hsub_eq : m * (N - 1) = m * N - m := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        have hmul_comm : m * N = N * m := mul_comm m N
        omega
      have hpow_le : m ^ (m - 1) * (N - 1).choose (m - 1) ≤
          ((modBlock N k i).erase x).card.choose (m - 1) :=
        pow_mul_choose_le_choose hm hm_mul
      have hmul_le : m ^ (m - 1) * (N - 1).choose (m - 1) ≤
          ℱx.card * (N - 1).choose (m - 1) := by
        calc m ^ (m - 1) * (N - 1).choose (m - 1)
            ≤ ((modBlock N k i).erase x).card.choose (m - 1) := hpow_le
          _ ≤ ((modBlock N k i).erase x).turanCoveringNumberOn (N - 1) (m - 1) *
                (N - 1).choose (m - 1) := hturan
          _ ≤ 𝒢.card * (N - 1).choose (m - 1) := Nat.mul_le_mul_right _ h𝒢_card
          _ ≤ ℱx.card * (N - 1).choose (m - 1) := Nat.mul_le_mul_right _ Finset.card_image_le
      have hFx_le : ℱx.card ≤ (𝒮.filter (x ∈ ·)).card := by
        refine Finset.card_le_card fun S hS ↦ ?_
        rw [Finset.mem_filter] at hS ⊢
        exact ⟨Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hS.1⟩, hS.2⟩
      have hm_deg : m ^ (m - 1) ≤ (𝒮.filter (x ∈ ·)).card :=
        (Nat.le_of_mul_le_mul_right hmul_le (Nat.choose_pos (by omega))).trans hFx_le
      have hm_deg_r : ((m ^ (m - 1) : ℕ) : ℝ) ≤ ((𝒮.filter (x ∈ ·)).card : ℝ) := by
        exact_mod_cast hm_deg
      simpa [c₃] using hm_deg_r

/-- Double-counting identity for element degrees in a uniform family of `N`-sets. -/
theorem sum_degree_eq {N : ℕ} {𝒮 : Finset (Finset (Fin (N ^ 2)))}
    (hcard : ∀ S ∈ 𝒮, S.card = N) :
    ∑ x : Fin (N ^ 2), (𝒮.filter (x ∈ ·)).card = 𝒮.card * N := by
  classical
  calc ∑ x : Fin (N ^ 2), (𝒮.filter (x ∈ ·)).card
      = ∑ x : Fin (N ^ 2), ∑ S ∈ 𝒮, if x ∈ S then 1 else 0 :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.card_filter _ _
    _ = ∑ S ∈ 𝒮, ∑ x : Fin (N ^ 2), if x ∈ S then 1 else 0 := Finset.sum_comm
    _ = ∑ S ∈ 𝒮, S.card := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        simp
    _ = ∑ _S ∈ 𝒮, N := Finset.sum_congr rfl fun S hS ↦ hcard S hS
    _ = 𝒮.card * N := by simp

/-- Bounding `𝒮.card` by `B` gives a sum of element degrees at most `B * N`. -/
theorem sum_degree_le_of_card_le {N : ℕ} {𝒮 : Finset (Finset (Fin (N ^ 2)))}
    (hcard : ∀ S ∈ 𝒮, S.card = N) {B : ℝ} (hB : (𝒮.card : ℝ) ≤ B) :
    (∑ x : Fin (N ^ 2), ((𝒮.filter (x ∈ ·)).card : ℝ)) ≤ B * (N : ℝ) := by
  have hsum : (∑ x : Fin (N ^ 2), ((𝒮.filter (x ∈ ·)).card : ℝ)) = (𝒮.card : ℝ) * (N : ℝ) := by
    exact_mod_cast sum_degree_eq hcard
  rw [hsum]
  exact mul_le_mul_of_nonneg_right hB (Nat.cast_nonneg N)

/-- When `1 ≤ N` and `(𝒮.card : ℝ) ≤ B`, the average element degree over `Fin (N ^ 2)` is at most
`B / N`. -/
theorem avg_degree_le_of_card_le {N : ℕ} (hN : 1 ≤ N) {𝒮 : Finset (Finset (Fin (N ^ 2)))}
    (hcard : ∀ S ∈ 𝒮, S.card = N) {B : ℝ} (hB : (𝒮.card : ℝ) ≤ B) :
    (∑ x : Fin (N ^ 2), ((𝒮.filter (x ∈ ·)).card : ℝ)) / ((N : ℝ) ^ 2) ≤ B / (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum := sum_degree_le_of_card_le hcard hB
  calc (∑ x : Fin (N ^ 2), ((𝒮.filter (x ∈ ·)).card : ℝ)) / ((N : ℝ) ^ 2)
      ≤ (B * (N : ℝ)) / ((N : ℝ) ^ 2) := div_le_div_of_nonneg_right hsum (by positivity)
    _ = B / (N : ℝ) := by field_simp [hNpos.ne']

private lemma log_ceil_mul_ceil_le {u : ℝ} (hu1 : 1 ≤ u) :
    (Nat.ceil u : ℝ) * Real.log (Nat.ceil u : ℝ) ≤ u * Real.log u + Real.log u + 2 := by
  let m : ℕ := Nat.ceil u
  have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu1
  have hm_ge : u ≤ (m : ℝ) := Nat.le_ceil u
  have hm_ge1 : 1 ≤ (m : ℝ) := hu1.trans hm_ge
  have hm_lt : (m : ℝ) < u + 1 := Nat.ceil_lt_add_one hu_pos.le
  have hlog_m : Real.log (m : ℝ) ≤ Real.log (u + 1) :=
    Real.log_le_log (by positivity) hm_lt.le
  have hlog_m_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hlog_u1 : Real.log (u + 1) ≤ Real.log u + 1 / u := by
    have hdiv : (u + 1) / u = 1 + 1 / u := by field_simp [hu_pos.ne']
    have hlog_div : Real.log (u + 1) - Real.log u = Real.log (1 + 1 / u) := by
      rw [← Real.log_div (by positivity) hu_pos.ne', hdiv]
    have hle := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 1 / u)
    linarith
  have hmul_le : (m : ℝ) * Real.log (m : ℝ) ≤ (u + 1) * (Real.log u + 1 / u) :=
    mul_le_mul hm_lt.le (hlog_m.trans hlog_u1) hlog_m_nonneg (by positivity)
  have hinv_le : 1 / u ≤ 1 := div_le_one_of_le₀ hu1 (by positivity)
  have hexp : (u + 1) * (Real.log u + 1 / u) =
      u * Real.log u + Real.log u + u * (1 / u) + 1 / u := by ring
  have hu_cancel : u * (1 / u) = 1 := by field_simp [hu_pos.ne']
  linarith

private lemma log_log_setup {Y₀ : ℝ} (hY₀ : 1 ≤ Y₀) {N : ℕ} (hN3 : 3 ≤ N)
    (hN_exp : Real.exp (Real.exp Y₀) ≤ (N : ℝ)) :
    Y₀ ≤ Real.log (Real.log N) ∧ 1 ≤ Real.log (Real.log N) ∧
      (Real.log (Real.log N)) ^ 2 / 2 ≤ Real.log N ∧
      (Real.log (Real.log N)) ^ 3 / 6 ≤ Real.log N := by
  have hN3_r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hlogN_ge : Real.exp Y₀ ≤ Real.log N := by
    calc Real.exp Y₀ = Real.log (Real.exp (Real.exp Y₀)) := (Real.log_exp _).symm
      _ ≤ Real.log N := Real.log_le_log (Real.exp_pos _) hN_exp
  have hy_ge : Y₀ ≤ Real.log (Real.log N) := by
    calc Y₀ = Real.log (Real.exp Y₀) := (Real.log_exp _).symm
      _ ≤ Real.log (Real.log N) := Real.log_le_log (Real.exp_pos _) hlogN_ge
  have hy1 : 1 ≤ Real.log (Real.log N) := hY₀.trans hy_ge
  have hy_nonneg : 0 ≤ Real.log (Real.log N) := by linarith
  have h2 := Real.pow_div_factorial_le_exp (x := Real.log (Real.log N)) hy_nonneg 2
  have h3 := Real.pow_div_factorial_le_exp (x := Real.log (Real.log N)) hy_nonneg 3
  have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
  have hfac3 : (Nat.factorial 3 : ℝ) = 6 := by norm_num
  rw [hfac2] at h2
  rw [hfac3] at h3
  exact ⟨hy_ge, hy1, h2.trans (Real.exp_log hlogN_pos).le, h3.trans (Real.exp_log hlogN_pos).le⟩

private lemma ceil_div_log_log_le_rpow_sixth {s : ℝ} (hs : 0 < s) {N : ℕ} (hN3 : 3 ≤ N)
    (hy1 : 1 ≤ Real.log (Real.log N)) :
    (Nat.ceil (s * Real.log N / Real.log (Real.log N)) : ℝ) ≤
      (6 * s + 1) * (N : ℝ) ^ ((1 : ℝ) / 6) := by
  have hN3_r : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  let u : ℝ := s * Real.log N / Real.log (Real.log N)
  have hu_nonneg : 0 ≤ u := div_nonneg (mul_nonneg hs.le hlogN_pos.le) (by linarith)
  have hu_le : u ≤ s * Real.log N := div_le_self (mul_nonneg hs.le hlogN_pos.le) hy1
  have hlog_le : Real.log N ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 6) := by
    have := Real.log_le_rpow_div hNpos.le (by norm_num : (0 : ℝ) < 1 / 6)
    linarith
  have hN6_1 : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Real.one_le_rpow (by linarith) (by norm_num)
  calc (Nat.ceil u : ℝ) ≤ u + 1 := (Nat.ceil_lt_add_one hu_nonneg).le
    _ ≤ s * Real.log N + 1 := by linarith
    _ ≤ s * (6 * (N : ℝ) ^ ((1 : ℝ) / 6)) + 1 := by nlinarith
    _ ≤ (6 * s + 1) * (N : ℝ) ^ ((1 : ℝ) / 6) := by nlinarith

private lemma sparse_prob_exponent_le {c₂ s ε logN : ℝ} {m : ℕ}
    (hs : 0 < s) (hlogN_pos : 0 < logN)
    (hy1 : 1 ≤ Real.log logN) (hlog_y : Real.log s + 2 ≤ Real.log (Real.log logN))
    (hy_12s : 12 ≤ s * Real.log logN)
    (hy_C : |Real.log c₂ + Real.log s + 2 - Real.log ε| + 1 ≤ s / 6 * Real.log logN)
    (hu1 : 1 ≤ s * logN / Real.log logN)
    (hy3 : (Real.log logN) ^ 3 / 6 ≤ logN)
    (hm_eq : m = Nat.ceil (s * logN / Real.log logN)) :
    Real.log c₂ + Real.log logN + (m : ℝ) * Real.log (m : ℝ) ≤ Real.log ε + s * logN := by
  let y : ℝ := Real.log logN
  let u : ℝ := s * logN / y
  have hy_pos : 0 < y := by linarith
  have hu_pos : 0 < u := by linarith
  have hm_log : (m : ℝ) * Real.log (m : ℝ) ≤ u * Real.log u + Real.log u + 2 :=
    hm_eq ▸ log_ceil_mul_ceil_le hu1
  have hlog_u : Real.log u = Real.log s + y - Real.log y := by
    dsimp only [u, y]
    rw [Real.log_div (by positivity) hy_pos.ne', Real.log_mul hs.ne' hlogN_pos.ne']
  have hlog_y_nonneg : 0 ≤ Real.log y := Real.log_nonneg hy1
  have hlog_u_le : Real.log u ≤ Real.log s + y := by linarith
  have hu_y : u * y = s * logN := by dsimp only [u]; field_simp [hy_pos.ne']
  have hu_ge_quad : s / 6 * y ^ 2 ≤ u := by
    have h1 : s * (y ^ 3 / 6) / y ≤ s * logN / y :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy3 hs.le) hy_pos.le
    calc s / 6 * y ^ 2 = s * (y ^ 3 / 6) / y := by field_simp [hy_pos.ne']
      _ ≤ u := h1
  have h2y_le : 2 * y ≤ s / 6 * y ^ 2 := by nlinarith
  have hC_le : Real.log c₂ + Real.log s + 2 - Real.log ε + 1 ≤ s / 6 * y ^ 2 := by
    have hle1 : Real.log c₂ + Real.log s + 2 - Real.log ε ≤
        |Real.log c₂ + Real.log s + 2 - Real.log ε| := le_abs_self _
    have hle2 : s / 6 * y ≤ s / 6 * y ^ 2 := by nlinarith
    linarith
  have hu_log_u : u * Real.log u ≤ s * logN - 2 * u := by
    have hdiff : Real.log s - Real.log y ≤ -2 := by linarith
    have hmul : u * (Real.log s - Real.log y) ≤ -2 * u := by nlinarith
    have hsplit : u * Real.log u = u * y + u * (Real.log s - Real.log y) := by
      rw [hlog_u]; ring
    linarith [hu_y]
  have hcomb : Real.log c₂ + y + (m : ℝ) * Real.log (m : ℝ) ≤
      s * logN + (Real.log c₂ + Real.log s + 2) + 2 * y - 2 * u := by
    linarith [hm_log, hlog_u_le, hu_log_u]
  have hrhs :
      s * logN + (Real.log c₂ + Real.log s + 2) + 2 * y - 2 * u ≤ Real.log ε + s * logN := by
    linarith [h2y_le, hC_le, hu_ge_quad]
  exact hcomb.trans hrhs

/-- Sparse covering lower-bound family: for every `s > 0` and `ε > 0`, for all sufficiently large
`N`, there exists a family `𝒮` of `N`-subsets of `Fin (N ^ 2)` with `𝒮.card ≤ ε * N ^ (1 + s)` and
`s * Real.log N / Real.log (Real.log N) ≤ occupancyConstant N 𝒮`. -/
theorem exists_sparse_family_occupancyConstant_ge_log (s ε : ℝ) (hs : 0 < s) (hε : 0 < ε) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ 𝒮 : Finset (Finset (Fin (N ^ 2))),
        (∀ S ∈ 𝒮, S.card = N) ∧
        (𝒮.card : ℝ) ≤ ε * (N : ℝ) ^ (1 + s) ∧
        s * Real.log N / Real.log (Real.log N) ≤ (occupancyConstant N 𝒮 : ℝ) := by
  obtain ⟨c₁, c₂, c₃, _, hc₂, _, N₁, hN₁, hthm⟩ :=
    exists_family_occupancyConstant_ge 1 zero_lt_one
  let C : ℝ := Real.log c₂ + Real.log s + 2 - Real.log ε
  let Y₀ : ℝ := max 1 (max (Real.exp (Real.log s + 2))
    (max (12 / s) (6 * (|C| + 1) / s)))
  let K₀ : ℕ := Nat.ceil (max (Real.exp (Real.exp Y₀)) ((6 * s + 1) ^ 6))
  let N₀ : ℕ := max N₁ K₀
  have hN₀ : 3 ≤ N₀ := le_trans hN₁ (le_max_left N₁ K₀)
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  have hN_N₁ : N₁ ≤ N := (le_max_left N₁ K₀).trans hN
  have hN_K₀ : K₀ ≤ N := (le_max_right N₁ K₀).trans hN
  have hN3_nat : 3 ≤ N := hN₀.trans hN
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hK₀_real : max (Real.exp (Real.exp Y₀)) ((6 * s + 1) ^ 6) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN_K₀)
  have hN_exp : Real.exp (Real.exp Y₀) ≤ (N : ℝ) := (le_max_left _ _).trans hK₀_real
  have hN_pow6 : (6 * s + 1) ^ 6 ≤ (N : ℝ) := (le_max_right _ _).trans hK₀_real
  have hY₀_ge1 : 1 ≤ Y₀ := le_max_left _ _
  obtain ⟨hy_ge_Y₀, hy1, _, hy3_exp⟩ := log_log_setup hY₀_ge1 hN3_nat hN_exp
  let y : ℝ := Real.log (Real.log N)
  have hy_pos : 0 < y := by linarith
  have hy_exp : Real.exp (Real.log s + 2) ≤ y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hy_ge_Y₀)
  have hlog_y : Real.log s + 2 ≤ Real.log y := by
    calc Real.log s + 2 = Real.log (Real.exp (Real.log s + 2)) := (Real.log_exp _).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos _) hy_exp
  have hy_12s : 12 ≤ s * y :=
    (div_le_iff₀' hs).mp ((le_max_left _ _).trans ((le_max_right _ _).trans
      ((le_max_right _ _).trans hy_ge_Y₀)))
  have hy_C : |C| + 1 ≤ s / 6 * y := by
    have h1 : 6 * (|C| + 1) ≤ s * y :=
      (div_le_iff₀' hs).mp ((le_max_right _ _).trans ((le_max_right _ _).trans
        ((le_max_right _ _).trans hy_ge_Y₀)))
    linarith
  let u : ℝ := s * Real.log N / y
  have hu1 : 1 ≤ u := by
    have h1 : s * (y ^ 3 / 6) / y ≤ u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy3_exp hs.le) hy_pos.le
    have h2 : s / 6 * y ^ 2 = s * (y ^ 3 / 6) / y := by field_simp [hy_pos.ne']
    have h3 : 1 ≤ s / 6 * y ^ 2 := by nlinarith
    linarith
  let m : ℕ := Nat.ceil u
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
  have hm_rpow : (m : ℝ) ≤ 1 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have hm_le := ceil_div_log_log_le_rpow_sixth hs hN3_nat hy1
    have hN6_ge : 6 * s + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
      have hpow : ((6 * s + 1 : ℝ) ^ 6) ^ ((1 : ℝ) / 6) = 6 * s + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [← hpow]
      exact Real.rpow_le_rpow (by positivity) hN_pow6 (by norm_num)
    have hsq_rpow : ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    calc (m : ℝ) ≤ (6 * s + 1) * (N : ℝ) ^ ((1 : ℝ) / 6) := hm_le
      _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 6)) * (N : ℝ) ^ ((1 : ℝ) / 6) :=
        mul_le_mul_of_nonneg_right hN6_ge (by positivity)
      _ = 1 * (N : ℝ) ^ ((1 : ℝ) / 3) := by rw [one_mul, ← sq, hsq_rpow]
  obtain ⟨𝒮, hS_card, _, hS_ub, hS_occ, _⟩ := hthm N m hN_N₁ hm1 hm_rpow
  refine ⟨𝒮, hS_card, ?_, (Nat.le_ceil u).trans (by exact_mod_cast hS_occ)⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hexp_bound := sparse_prob_exponent_le (c₂ := c₂) (ε := ε) hs hlogN_pos hy1 hlog_y
    hy_12s hy_C hu1 hy3_exp rfl
  have hpow_m : (m : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (m : ℝ)) := by
    rw [← Real.rpow_natCast (m : ℝ) m, Real.rpow_def_of_pos hm_pos, mul_comm]
  have hc₂_eq : c₂ * (m : ℝ) ^ m * (N : ℝ) * Real.log N =
      (N : ℝ) * Real.exp (Real.log c₂ + Real.log (Real.log N) +
        (m : ℝ) * Real.log (m : ℝ)) := by
    rw [hpow_m, Real.exp_add, Real.exp_add, Real.exp_log hc₂, Real.exp_log hlogN_pos]
    ring
  have hN1s : (N : ℝ) ^ (1 + s) = (N : ℝ) * Real.exp (s * Real.log N) := by
    rw [Real.rpow_add hNpos, Real.rpow_one, Real.rpow_def_of_pos hNpos, mul_comm s]
  have hε_eq : ε * (N : ℝ) ^ (1 + s) = (N : ℝ) * Real.exp (Real.log ε + s * Real.log N) := by
    rw [hN1s, Real.exp_add, Real.exp_log hε]
    ring
  calc (𝒮.card : ℝ) ≤ c₂ * (m : ℝ) ^ m * (N : ℝ) * Real.log N := hS_ub
    _ = (N : ℝ) * Real.exp (Real.log c₂ + Real.log (Real.log N) +
          (m : ℝ) * Real.log (m : ℝ)) := hc₂_eq
    _ ≤ (N : ℝ) * Real.exp (Real.log ε + s * Real.log N) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_bound) hNpos.le
    _ = ε * (N : ℝ) ^ (1 + s) := hε_eq.symm

/-! ### Section 2: Deterministic Sub-Block Construction -/

private lemma deterministic_family_core {N m k : ℕ} (hm : 1 ≤ m) (hm2 : m ^ 2 ≤ N)
    (hk_cov : N ^ 2 ≤ k * (m ^ 2 * (N / m))) (hk_pig : k * (m - 1) < N) :
    ∃ 𝒮 : Finset (Finset (Fin (N ^ 2))),
      (∀ S ∈ 𝒮, S.card = N) ∧
      𝒮.card ≤ k * (m ^ 2).choose m ∧
      m ≤ occupancyConstant N 𝒮 := by
  classical
  let b := N / m
  have hb : 1 ≤ b := by
    have : m * m ≤ N := by simpa [sq] using hm2
    exact Nat.div_pos (le_trans (Nat.le_mul_of_pos_left m hm) this) hm
  have hbm : b * m ≤ N := Nat.div_mul_le_self N m
  have hN_sq : N ≤ N ^ 2 := by
    rw [sq]
    exact Nat.le_mul_of_pos_left N (by omega)
  let e : Fin (k * (m ^ 2 * b)) ≃ Fin k × Fin (m ^ 2) × Fin b :=
    finProdFinEquiv.symm.trans (Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm)
  let ι : Fin (N ^ 2) → Fin k × Fin (m ^ 2) × Fin b := fun x ↦ e (Fin.castLE hk_cov x)
  let subBlk : Fin k → Fin (m ^ 2) → Finset (Fin (N ^ 2)) := fun i j ↦
    Finset.univ.filter fun x ↦ (ι x).1 = i ∧ (ι x).2.1 = j
  have hι_inj : Function.Injective ι :=
    e.injective.comp (Fin.castLE_injective hk_cov)
  have hsubBlk_card : ∀ i j, (subBlk i j).card ≤ b := fun i j ↦ by
    let g : Fin (N ^ 2) → Fin b := fun x ↦ (ι x).2.2
    have hg_inj : ((subBlk i j : Set (Fin (N ^ 2)))).InjOn g := by
      intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.mem_filter] at hx hy
      apply hι_inj
      exact Prod.ext (hx.2.1.trans hy.2.1.symm) (Prod.ext (hx.2.2.trans hy.2.2.symm) hxy)
    calc (subBlk i j).card = ((subBlk i j).image g).card :=
          (Finset.card_image_of_injOn hg_inj).symm
      _ ≤ (Finset.univ : Finset (Fin b)).card := Finset.card_le_card (Finset.subset_univ _)
      _ = b := Finset.card_fin b
  have hsubBlk_disj : ∀ i, Set.PairwiseDisjoint (Set.univ : Set (Fin (m ^ 2))) (subBlk i) := by
    intro i j₁ _ j₂ _ hj
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_filter] at hx₁ hx₂
    exact hj (hx₁.2.2.symm.trans hx₂.2.2)
  let rawUnion : Fin k → Finset (Fin (m ^ 2)) → Finset (Fin (N ^ 2)) :=
    fun i I ↦ I.biUnion (subBlk i)
  have hraw_card : ∀ i (I : Finset (Fin (m ^ 2))), I.card = m → (rawUnion i I).card ≤ N := by
    intro i I hIc
    calc (rawUnion i I).card
        = ∑ j ∈ I, (subBlk i j).card :=
          Finset.card_biUnion fun j₁ _ j₂ _ hj ↦
            hsubBlk_disj i (Set.mem_univ j₁) (Set.mem_univ j₂) hj
      _ ≤ ∑ _j ∈ I, b := Finset.sum_le_sum fun j _ ↦ hsubBlk_card i j
      _ = I.card * b := by simp [Finset.sum_const, smul_eq_mul]
      _ = b * m := by rw [hIc, mul_comm]
      _ ≤ N := hbm
  have hpad : ∀ i (I : Finset (Fin (m ^ 2))), I.card = m →
      ∃ T : Finset (Fin (N ^ 2)), T.card = N ∧ rawUnion i I ⊆ T := by
    intro i I hIc
    obtain ⟨T, _, hTc, hsub⟩ := exists_subset_superset_card_eq
      (Finset.subset_univ (rawUnion i I)) (hraw_card i I hIc) (by simpa using hN_sq)
    exact ⟨T, hTc, hsub⟩
  let ℐ : Finset (Finset (Fin (m ^ 2))) := (Finset.univ : Finset (Fin (m ^ 2))).powersetCard m
  let pick : Fin k → Finset (Fin (m ^ 2)) → Finset (Fin (N ^ 2)) := fun i I ↦
    if hI : I.card = m then (hpad i I hI).choose else ∅
  have hpick_spec : ∀ i I, I.card = m → (pick i I).card = N ∧ rawUnion i I ⊆ pick i I := by
    intro i I hIc
    simpa [pick, hIc] using (hpad i I hIc).choose_spec
  let 𝒮 : Finset (Finset (Fin (N ^ 2))) :=
    (Finset.univ : Finset (Fin k)).biUnion fun i ↦ ℐ.image (pick i)
  refine ⟨𝒮, ?_, ?_, ?_⟩
  · intro S hS
    obtain ⟨i, _, hSi⟩ := Finset.mem_biUnion.mp hS
    obtain ⟨I, hI, rfl⟩ := Finset.mem_image.mp hSi
    exact (hpick_spec i I (Finset.mem_powersetCard.mp hI).2).1
  · calc 𝒮.card ≤ ∑ i : Fin k, (ℐ.image (pick i)).card := Finset.card_biUnion_le
      _ ≤ ∑ _i : Fin k, ℐ.card := Finset.sum_le_sum fun _ _ ↦ Finset.card_image_le
      _ = k * (m ^ 2).choose m := by simp [ℐ, Finset.card_powersetCard]
  · refine le_occupancyConstant_of_forall fun S' hS' ↦ ?_
    let blk : Fin k → Finset (Fin (N ^ 2)) := fun i ↦ Finset.univ.filter fun x ↦ (ι x).1 = i
    have hblk_disj : ∀ {i j : Fin k}, i ≠ j → Disjoint (blk i) (blk j) := by
      intro i j hij
      rw [Finset.disjoint_left]
      intro x hxi hxj
      rw [Finset.mem_filter] at hxi hxj
      exact hij (hxi.2.symm.trans hxj.2)
    have hblk_univ : (Finset.univ : Finset (Fin k)).biUnion blk = Finset.univ := by
      ext x
      simp [blk]
    have hex_blk : ∃ i : Fin k, m ≤ (blk i ∩ S').card := by
      by_contra! hlt
      have hle : ∀ i : Fin k, (blk i ∩ S').card ≤ m - 1 := fun i ↦ by
        have := hlt i
        omega
      have hpart :
          S' = (Finset.univ : Finset (Fin k)).biUnion (fun i ↦ blk i ∩ S') := by
        rw [← Finset.biUnion_inter, hblk_univ, Finset.univ_inter]
      have hsum : S'.card = ∑ i : Fin k, (blk i ∩ S').card := by
        conv_lhs => rw [hpart]
        refine Finset.card_biUnion fun i _ j _ hij ↦ ?_
        exact (hblk_disj hij).mono Finset.inter_subset_left Finset.inter_subset_left
      have hcontra : N ≤ k * (m - 1) := by
        calc N = S'.card := hS'.symm
          _ = ∑ i : Fin k, (blk i ∩ S').card := hsum
          _ ≤ ∑ _i : Fin k, (m - 1) := Finset.sum_le_sum fun i _ ↦ hle i
          _ = k * (m - 1) := by simp [Finset.sum_const, smul_eq_mul]
      omega
    obtain ⟨i, hi_card⟩ := hex_blk
    obtain ⟨L, hL_sub, hL_card⟩ := Finset.exists_subset_card_eq hi_card
    let J : Finset (Fin (m ^ 2)) := L.image fun x ↦ (ι x).2.1
    have hJ_card : J.card ≤ m := Finset.card_image_le.trans hL_card.le
    obtain ⟨I, _, hIc, hJI⟩ := exists_subset_superset_card_eq (Finset.subset_univ J) hJ_card
      (by simpa using (by nlinarith : m ≤ m ^ 2))
    have hI_mem : I ∈ ℐ := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ I, hIc⟩
    have hL_raw : L ⊆ rawUnion i I := by
      intro x hx
      refine Finset.mem_biUnion.mpr ⟨(ι x).2.1, hJI (Finset.mem_image_of_mem _ hx), ?_⟩
      have hx_blk : x ∈ blk i := (hL_sub.trans Finset.inter_subset_left) hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx_blk).2, rfl⟩
    have hL_pick : L ⊆ pick i I := hL_raw.trans (hpick_spec i I hIc).2
    refine ⟨pick i I, Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i,
      Finset.mem_image.mpr ⟨I, hI_mem, rfl⟩⟩, ?_⟩
    rw [← hL_card]
    exact Finset.card_le_card
      (Finset.subset_inter hL_pick (hL_sub.trans Finset.inter_subset_right))

/-- Deterministic sub-block construction when `m ∣ N`: splitting `[N^2]` into
`N / m` blocks and each block into `m ^ 2` sub-blocks of size `N / m`, taking unions of `m`
sub-blocks gives a family of `N`-sets of cardinality at most `(N / m) * (m ^ 2).choose m` with
occupancy constant at least `m`. -/
theorem exists_deterministic_family_occupancyConstant_ge_of_dvd {N m : ℕ} (hm : 1 ≤ m)
    (hm2 : m ^ 2 ≤ N) (hdvd : m ∣ N) :
    ∃ 𝒮 : Finset (Finset (Fin (N ^ 2))),
      (∀ S ∈ 𝒮, S.card = N) ∧
      𝒮.card ≤ (N / m) * (m ^ 2).choose m ∧
      m ≤ occupancyConstant N 𝒮 := by
  let b := N / m
  have hbm : b * m = N := Nat.div_mul_cancel hdvd
  have hb : 1 ≤ b := by
    have : m * m ≤ N := by simpa [sq] using hm2
    exact Nat.div_pos (le_trans (Nat.le_mul_of_pos_left m hm) this) hm
  have hcov : N ^ 2 ≤ b * (m ^ 2 * b) := by
    have : b * (m ^ 2 * b) = (b * m) ^ 2 := by ring
    rw [this, hbm]
  have hpig : b * (m - 1) < N := by
    have h1 : b * (m - 1) + b = b * m := by
      rw [Nat.mul_sub_left_distrib, mul_one]
      have hbm_ge : b ≤ b * m := Nat.le_mul_of_pos_right b hm
      omega
    omega
  exact deterministic_family_core hm hm2 hcov hpig

/-- Deterministic sub-block construction for general `N, m` with
`3 * m ^ 2 ≤ N` (without divisibility): produces a family of `N`-sets of cardinality at most
`2 * (N / m) * (m ^ 2).choose m` (and `(N / m + 3) * (m ^ 2).choose m`) with
`m ≤ occupancyConstant N 𝒮`. -/
theorem exists_deterministic_family_occupancyConstant_ge {N m : ℕ} (hm : 1 ≤ m)
    (hm3 : 3 * m ^ 2 ≤ N) :
    ∃ 𝒮 : Finset (Finset (Fin (N ^ 2))),
      (∀ S ∈ 𝒮, S.card = N) ∧
      𝒮.card ≤ (N / m + 3) * (m ^ 2).choose m ∧
      𝒮.card ≤ 2 * (N / m) * (m ^ 2).choose m ∧
      m ≤ occupancyConstant N 𝒮 := by
  have hm2 : m ^ 2 ≤ N := by omega
  let b := N / m
  have h3m_le_b : 3 * m ≤ b := by
    refine (Nat.le_div_iff_mul_le hm).mpr ?_
    simpa [sq, mul_assoc] using hm3
  have hb3 : 3 ≤ b := by omega
  have hcov : N ^ 2 ≤ (b + 3) * (m ^ 2 * b) := by
    have hlt : N < (b + 1) * m := Nat.lt_mul_div_succ N hm |>.trans_eq (by rw [mul_comm])
    have hsq : N ^ 2 < (b + 1) ^ 2 * m ^ 2 := by
      calc N ^ 2 < ((b + 1) * m) ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
        _ = (b + 1) ^ 2 * m ^ 2 := mul_pow _ _ _
    have hbb : (b + 1) ^ 2 ≤ (b + 3) * b := by nlinarith
    calc N ^ 2 ≤ (b + 1) ^ 2 * m ^ 2 := hsq.le
      _ ≤ ((b + 3) * b) * m ^ 2 := Nat.mul_le_mul_right _ hbb
      _ = (b + 3) * (m ^ 2 * b) := by ring
  have hpig : (b + 3) * (m - 1) < N := by
    rcases Nat.eq_or_lt_of_le hm with rfl | hm2'
    · simp only [Nat.sub_self, mul_zero]
      omega
    · have hbm : b * m ≤ N := Nat.div_mul_le_self N m
      have hbm3 : b + 3 ≤ b * m + 3 * m := by nlinarith
      have hmul : (b + 3) * (m - 1) = b * m + 3 * m - (b + 3) := by
        zify [show 1 ≤ m by omega, hbm3]
        ring
      omega
  obtain ⟨𝒮, hcard, hScard, hocc⟩ := deterministic_family_core hm hm2 hcov hpig
  refine ⟨𝒮, hcard, hScard, hScard.trans ?_, hocc⟩
  exact Nat.mul_le_mul_right _ (by omega)

/-- Deterministic sparse family: for every `s > 0` and large `N`,
there is an explicit deterministic family `𝒮` of `N`-subsets of `Fin (N ^ 2)` with
`𝒮.card ≤ 2 * N ^ (1 + s * (1 + 1 / Real.log (Real.log N)))` and
`s * Real.log N / Real.log (Real.log N) ≤ occupancyConstant N 𝒮`. -/
theorem exists_deterministic_sparse_family_occupancyConstant_ge_log (s : ℝ) (hs : 0 < s) :
    ∃ N₀ : ℕ, 3 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∃ 𝒮 : Finset (Finset (Fin (N ^ 2))),
        (∀ S ∈ 𝒮, S.card = N) ∧
        (𝒮.card : ℝ) ≤
          2 * (N : ℝ) ^ (1 + s * (1 + 1 / Real.log (Real.log N))) ∧
        s * Real.log N / Real.log (Real.log N) ≤ (occupancyConstant N 𝒮 : ℝ) := by
  let Y₀ : ℝ := max 1 (max (Real.exp (Real.log s + 1)) (6 / s))
  let K₀ : ℕ :=
    Nat.ceil (max (Real.exp (Real.exp Y₀)) (max 3 ((3 * (6 * s + 1) ^ 2 + 1) ^ 3)))
  have hK₀_ge : 3 ≤ K₀ := by
    have h3 : (3 : ℝ) ≤ (K₀ : ℝ) :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans (Nat.le_ceil _)
    exact_mod_cast h3
  refine ⟨K₀, hK₀_ge, fun N hN ↦ ?_⟩
  have hN3_nat : 3 ≤ N := hK₀_ge.trans hN
  have hN3 : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN3_nat
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hK₀_real :
      max (Real.exp (Real.exp Y₀)) (max 3 ((3 * (6 * s + 1) ^ 2 + 1) ^ 3)) ≤ (N : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hN_exp : Real.exp (Real.exp Y₀) ≤ (N : ℝ) := (le_max_left _ _).trans hK₀_real
  have hN_pow3 : (3 * (6 * s + 1) ^ 2 + 1) ^ 3 ≤ (N : ℝ) :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hK₀_real)
  obtain ⟨hy_ge, hy1, hy2_exp, _⟩ := log_log_setup (le_max_left _ _) hN3_nat hN_exp
  let y : ℝ := Real.log (Real.log N)
  have hy_pos : 0 < y := by linarith
  have hy_exp : Real.exp (Real.log s + 1) ≤ y :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hy_ge)
  have hlog_y : Real.log s + 1 ≤ Real.log y := by
    calc Real.log s + 1 = Real.log (Real.exp (Real.log s + 1)) := (Real.log_exp _).symm
      _ ≤ Real.log y := Real.log_le_log (Real.exp_pos _) hy_exp
  have hy_6s : 6 ≤ s * y :=
    (div_le_iff₀' hs).mp ((le_max_right _ _).trans ((le_max_right _ _).trans hy_ge))
  let u : ℝ := s * Real.log N / y
  have hu3 : 3 ≤ u := by
    have h1 : s * (y ^ 2 / 2) / y ≤ u :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hy2_exp hs.le) hy_pos.le
    have h2 : s / 2 * y = s * (y ^ 2 / 2) / y := by field_simp [hy_pos.ne']
    linarith
  have hu1 : 1 ≤ u := by linarith
  let m : ℕ := Nat.ceil u
  have hm1 : 1 ≤ m := Nat.ceil_pos.mpr (by linarith)
  have hm_lt : (m : ℝ) < u + 1 := Nat.ceil_lt_add_one (by linarith)
  have hm_le_rpow := ceil_div_log_log_le_rpow_sixth hs hN3_nat hy1
  have h3m2 : 3 * m ^ 2 ≤ N := by
    have hN3_ge : 3 * (6 * s + 1) ^ 2 + 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by
      have hpow : ((3 * (6 * s + 1) ^ 2 + 1 : ℝ) ^ 3) ^ ((1 : ℝ) / 3) =
          3 * (6 * s + 1) ^ 2 + 1 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [← hpow]
      exact Real.rpow_le_rpow (by positivity) hN_pow3 (by norm_num)
    have hN13_sq : ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 = (N : ℝ) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    have hN13_pos : 0 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by positivity
    have h3m2_r : 3 * (m : ℝ) ^ 2 ≤ (N : ℝ) := by
      calc 3 * (m : ℝ) ^ 2
          ≤ 3 * ((6 * s + 1) * (N : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by nlinarith [hm_le_rpow]
        _ = (3 * (6 * s + 1) ^ 2) * (N : ℝ) ^ ((1 : ℝ) / 3) := by
            rw [mul_pow, hN13_sq]; ring
        _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) * (N : ℝ) ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_right (by linarith) hN13_pos
        _ ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 := by
            have hN13_1 : 1 ≤ (N : ℝ) ^ ((1 : ℝ) / 3) := by linarith [sq_nonneg (6 * s + 1)]
            nlinarith
        _ = (N : ℝ) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
            norm_num
    exact_mod_cast h3m2_r
  obtain ⟨𝒮, hS_card, _, hS_ub, hS_occ⟩ :=
    exists_deterministic_family_occupancyConstant_ge hm1 h3m2
  refine ⟨𝒮, hS_card, ?_, (Nat.le_ceil u).trans (by exact_mod_cast hS_occ)⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hlogN_pos : 0 < Real.log N := Real.log_pos (by linarith)
  have hchoose_bound : (((m ^ 2).choose m : ℕ) : ℝ) ≤ (m : ℝ) ^ m * Real.exp m := by
    have h1 : (((m ^ 2).choose m : ℕ) : ℝ) * (Nat.factorial m : ℝ) ≤ ((m ^ 2 : ℕ) : ℝ) ^ m := by
      have hdesc : (m ^ 2).choose m * Nat.factorial m = (m ^ 2).descFactorial m :=
        (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose (m ^ 2) m).symm
      have hle := Nat.descFactorial_le_pow (m ^ 2) m
      exact_mod_cast hdesc.symm ▸ hle
    have hfact_pos : (0 : ℝ) < (Nat.factorial m : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
    have h2 : (m : ℝ) ^ m ≤ (Nat.factorial m : ℝ) * Real.exp m := by
      have h := Real.pow_div_factorial_le_exp (x := (m : ℝ)) hm_pos.le m
      calc (m : ℝ) ^ m = ((m : ℝ) ^ m / (Nat.factorial m : ℝ)) * (Nat.factorial m : ℝ) := by
            field_simp [hfact_pos.ne']
        _ ≤ Real.exp m * (Nat.factorial m : ℝ) := mul_le_mul_of_nonneg_right h hfact_pos.le
        _ = (Nat.factorial m : ℝ) * Real.exp m := mul_comm _ _
    have h3 : (((m ^ 2).choose m : ℕ) : ℝ) * (Nat.factorial m : ℝ) ≤
        ((m : ℝ) ^ m * Real.exp m) * (Nat.factorial m : ℝ) := by
      calc (((m ^ 2).choose m : ℕ) : ℝ) * (Nat.factorial m : ℝ)
          ≤ ((m ^ 2 : ℕ) : ℝ) ^ m := h1
        _ = (m : ℝ) ^ m * (m : ℝ) ^ m := by push_cast; ring
        _ ≤ (m : ℝ) ^ m * ((Nat.factorial m : ℝ) * Real.exp m) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = ((m : ℝ) ^ m * Real.exp m) * (Nat.factorial m : ℝ) := by ring
    exact le_of_mul_le_mul_right h3 hfact_pos
  have hdiv_le : ((N / m : ℕ) : ℝ) ≤ (N : ℝ) / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    exact_mod_cast Nat.div_mul_le_self N m
  have hm_log := log_ceil_mul_ceil_le hu1
  have hlog_u : Real.log u = Real.log s + y - Real.log y := by
    dsimp only [u, y]
    rw [Real.log_div (by positivity) hy_pos.ne', Real.log_mul hs.ne' hlogN_pos.ne']
  have hlog_m_ge : Real.log u ≤ Real.log (m : ℝ) := Real.log_le_log (by linarith) (Nat.le_ceil u)
  have hu_y : u * y = s * Real.log N := by dsimp only [u]; field_simp [hy_pos.ne']
  have hu_log_u : u * Real.log u ≤ s * Real.log N - u := by
    have hdiff : Real.log s - Real.log y ≤ -1 := by linarith
    have hmul : u * (Real.log s - Real.log y) ≤ -u := by nlinarith
    have hsplit : u * Real.log u = u * y + u * (Real.log s - Real.log y) := by
      rw [hlog_u]; ring
    linarith
  have hu_sum : s * Real.log N + u = s * Real.log N * (1 + 1 / y) := by
    dsimp only [u]; field_simp [hy_pos.ne']
  have hexp_le : (m : ℝ) * Real.log (m : ℝ) + (m : ℝ) - Real.log (m : ℝ) ≤
      s * Real.log N * (1 + 1 / y) := by
    linarith [hm_lt, hm_log, hlog_m_ge, hu_log_u, hu_sum]
  have hpow_split : (m : ℝ) ^ m * Real.exp (m : ℝ) / (m : ℝ) =
      Real.exp ((m : ℝ) * Real.log (m : ℝ) + (m : ℝ) - Real.log (m : ℝ)) := by
    have hpm : (m : ℝ) ^ m = Real.exp ((m : ℝ) * Real.log (m : ℝ)) := by
      rw [← Real.rpow_natCast (m : ℝ) m, Real.rpow_def_of_pos hm_pos, mul_comm]
    rw [hpm, Real.exp_sub, Real.exp_add, Real.exp_log hm_pos]
  have hN1sy : (N : ℝ) ^ (1 + s * (1 + 1 / y)) =
      (N : ℝ) * Real.exp (s * Real.log N * (1 + 1 / y)) := by
    rw [Real.rpow_add hNpos, Real.rpow_one, Real.rpow_def_of_pos hNpos,
      show Real.log N * (s * (1 + 1 / y)) = s * Real.log N * (1 + 1 / y) by ring]
  calc (𝒮.card : ℝ)
      ≤ 2 * ((N / m : ℕ) : ℝ) * ((m ^ 2).choose m : ℝ) := by exact_mod_cast hS_ub
    _ ≤ 2 * ((N : ℝ) / (m : ℝ)) * ((m : ℝ) ^ m * Real.exp m) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hdiv_le (by norm_num))
          hchoose_bound (by positivity) (by positivity)
    _ = 2 * (N : ℝ) * ((m : ℝ) ^ m * Real.exp (m : ℝ) / (m : ℝ)) := by ring
    _ = 2 * (N : ℝ) * Real.exp ((m : ℝ) * Real.log (m : ℝ) + (m : ℝ) - Real.log (m : ℝ)) := by
        rw [hpow_split]
    _ ≤ 2 * (N : ℝ) * Real.exp (s * Real.log N * (1 + 1 / y)) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp_le) (by positivity)
    _ = 2 * (N : ℝ) ^ (1 + s * (1 + 1 / Real.log (Real.log N))) := by
        change 2 * (N : ℝ) * Real.exp (s * Real.log N * (1 + 1 / y)) =
          2 * (N : ℝ) ^ (1 + s * (1 + 1 / y))
        rw [hN1sy, mul_assoc]

/-! ### Section 3: Self-Similar Square-Grid Bound -/

private def subCoordEquiv (M : ℕ) : Fin M × Fin M ≃ Fin (M ^ 2) where
  toFun p := ⟨p.1.1 * M + p.2.1, by
    have h1 : p.1.1 + 1 ≤ M := p.1.isLt
    have h2 : p.2.1 < M := p.2.isLt
    nlinarith [sq M]⟩
  invFun c :=
    have hM : 0 < M := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · exact absurd c.isLt (by simp)
      · exact hM
    (⟨c.1 / M, Nat.div_lt_of_lt_mul (by simpa [sq] using c.isLt)⟩,
     ⟨c.1 % M, Nat.mod_lt c.1 hM⟩)
  left_inv p := by
    have hM : 0 < M := (Nat.zero_le _).trans_lt p.2.isLt
    ext
    · dsimp only
      rw [Nat.mul_comm p.1.1 M, Nat.mul_add_div hM, Nat.div_eq_of_lt p.2.isLt, add_zero]
    · simp [Nat.mod_eq_of_lt p.2.isLt]
  right_inv c := by
    ext
    simpa [mul_comm] using Nat.div_add_mod' c.1 M

private def gridCombineMidEquiv (M : ℕ) :
    (Fin M × Fin M) × (Fin M × Fin M) ≃ Fin (M ^ 2) × Fin (M ^ 2) where
  toFun p := (subCoordEquiv M (p.1.1, p.2.1), subCoordEquiv M (p.1.2, p.2.2))
  invFun q :=
    let a := (subCoordEquiv M).symm q.1
    let b := (subCoordEquiv M).symm q.2
    ((a.1, b.1), (a.2, b.2))
  left_inv p := by
    rcases p with ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
    simp
  right_inv q := by
    rcases q with ⟨a, b⟩
    simp

private def gridCombine (M : ℕ) : Fin (M ^ 2) × Fin (M ^ 2) ≃ Fin ((M ^ 2) ^ 2) :=
  ((gridEquiv M).prodCongr (gridEquiv M)).trans
    ((gridCombineMidEquiv M).trans (gridEquiv (M ^ 2)).symm)

private lemma mem_gridSquareIdx_gridCombine {M : ℕ} {idx₁ idx₂ : Fin (M ^ 2)}
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridSquareIdx (M ^ 2) (gridCombine M (idx₁, idx₂))) :
    let i₁ := (gridEquiv M idx₁).1
    let j₁ := (gridEquiv M idx₁).2
    let i₂ := (gridEquiv M idx₂).1
    let j₂ := (gridEquiv M idx₂).2
    ((i₁ : ℝ) * M + i₂) / (M * M) ≤ x 0 ∧
      x 0 ≤ ((i₁ : ℝ) * M + i₂ + 1) / (M * M) ∧
      ((j₁ : ℝ) * M + j₂) / (M * M) ≤ x 1 ∧
      x 1 ≤ ((j₁ : ℝ) * M + j₂ + 1) / (M * M) := by
  rw [gridSquareIdx_apply] at hx
  have heq : gridEquiv (M ^ 2) (gridCombine M (idx₁, idx₂)) =
      (subCoordEquiv M ((gridEquiv M idx₁).1, (gridEquiv M idx₂).1),
       subCoordEquiv M ((gridEquiv M idx₁).2, (gridEquiv M idx₂).2)) := by
    simp [gridCombine, gridCombineMidEquiv]
  rw [heq, mem_gridSquare] at hx
  set i₁ := (gridEquiv M idx₁).1
  set j₁ := (gridEquiv M idx₁).2
  set i₂ := (gridEquiv M idx₂).1
  set j₂ := (gridEquiv M idx₂).2
  have hM2_cast : (((M ^ 2 : ℕ) : ℝ)) = (M : ℝ) * (M : ℝ) := by push_cast; ring
  have h0_val : ((subCoordEquiv M (i₁, i₂) : Fin (M ^ 2)) : ℝ) =
      (i₁ : ℝ) * (M : ℝ) + (i₂ : ℝ) := by
    change ((i₁.1 * M + i₂.1 : ℕ) : ℝ) = _
    push_cast; ring
  have h1_val : ((subCoordEquiv M (j₁, j₂) : Fin (M ^ 2)) : ℝ) =
      (j₁ : ℝ) * (M : ℝ) + (j₂ : ℝ) := by
    change ((j₁.1 * M + j₂.1 : ℕ) : ℝ) = _
    push_cast; ring
  rw [h0_val, h1_val, hM2_cast] at hx
  exact hx

private lemma gridSquareIdx_gridCombine_subset {M : ℕ} (idx₁ idx₂ : Fin (M ^ 2)) :
    gridSquareIdx (M ^ 2) (gridCombine M (idx₁, idx₂)) ⊆ gridSquareIdx M idx₁ := by
  intro x hx
  have hx' := mem_gridSquareIdx_gridCombine hx
  rw [gridSquareIdx_apply, mem_gridSquare]
  set i₁ := (gridEquiv M idx₁).1
  set j₁ := (gridEquiv M idx₁).2
  set i₂ := (gridEquiv M idx₂).1
  set j₂ := (gridEquiv M idx₂).2
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt i₁.isLt)
  have hi₂_nonneg : (0 : ℝ) ≤ (i₂ : ℝ) := Nat.cast_nonneg _
  have hi₂_le : (i₂ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast i₂.isLt
  have hj₂_nonneg : (0 : ℝ) ≤ (j₂ : ℝ) := Nat.cast_nonneg _
  have hj₂_le : (j₂ : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast j₂.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hstep : (i₁ : ℝ) / M ≤ ((i₁ : ℝ) * M + i₂) / (M * M) := by
      rw [show (i₁ : ℝ) / M = ((i₁ : ℝ) * M) / (M * M) by field_simp [hMpos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact hstep.trans hx'.1
  · have hstep : ((i₁ : ℝ) * M + i₂ + 1) / (M * M) ≤ ((i₁ : ℝ) + 1) / M := by
      rw [show ((i₁ : ℝ) + 1) / M = ((i₁ : ℝ) * M + M) / (M * M) by field_simp [hMpos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact hx'.2.1.trans hstep
  · have hstep : (j₁ : ℝ) / M ≤ ((j₁ : ℝ) * M + j₂) / (M * M) := by
      rw [show (j₁ : ℝ) / M = ((j₁ : ℝ) * M) / (M * M) by field_simp [hMpos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact hstep.trans hx'.2.2.1
  · have hstep : ((j₁ : ℝ) * M + j₂ + 1) / (M * M) ≤ ((j₁ : ℝ) + 1) / M := by
      rw [show ((j₁ : ℝ) + 1) / M = ((j₁ : ℝ) * M + M) / (M * M) by field_simp [hMpos.ne']]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact hx'.2.2.2.trans hstep

private noncomputable def zoomAffine (M : ℕ) (p : Fin M × Fin M)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![(M : ℝ) * x 0 - (p.1 : ℝ), (M : ℝ) * x 1 - (p.2 : ℝ)]

private lemma zoomAffine_mem_segment {M : ℕ} (p : Fin M × Fin M)
    {a b x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ segment ℝ a b) :
    zoomAffine M p x ∈ segment ℝ (zoomAffine M p a) (zoomAffine M p b) := by
  rw [segment_eq_image] at hx ⊢
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨t, ht, ?_⟩
  ext k
  fin_cases k
  · simp [zoomAffine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  · simp [zoomAffine, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

private lemma zoomAffine_mem_gridSquareIdx {M : ℕ} (idx₁ idx₂ : Fin (M ^ 2))
    {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ gridSquareIdx (M ^ 2) (gridCombine M (idx₁, idx₂))) :
    zoomAffine M (gridEquiv M idx₁) x ∈ gridSquareIdx M idx₂ := by
  have hx' := mem_gridSquareIdx_gridCombine hx
  rw [gridSquareIdx_apply, mem_gridSquare]
  set i₁ := (gridEquiv M idx₁).1
  set j₁ := (gridEquiv M idx₁).2
  set i₂ := (gridEquiv M idx₂).1
  set j₂ := (gridEquiv M idx₂).2
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr ((Nat.zero_le _).trans_lt i₁.isLt)
  have h0_eq : (zoomAffine M (i₁, j₁) x) 0 = (M : ℝ) * x 0 - (i₁ : ℝ) := rfl
  have h1_eq : (zoomAffine M (i₁, j₁) x) 1 = (M : ℝ) * x 1 - (j₁ : ℝ) := rfl
  rw [h0_eq, h1_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hleft : (i₂ : ℝ) / M =
        (M : ℝ) * (((i₁ : ℝ) * M + i₂) / (M * M)) - i₁ := by
      field_simp [hMpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hx'.1 hMpos.le]
  · have hright : ((i₂ : ℝ) + 1) / M =
        (M : ℝ) * (((i₁ : ℝ) * M + i₂ + 1) / (M * M)) - i₁ := by
      field_simp [hMpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hx'.2.1 hMpos.le]
  · have hleft : (j₂ : ℝ) / M =
        (M : ℝ) * (((j₁ : ℝ) * M + j₂) / (M * M)) - j₁ := by
      field_simp [hMpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hx'.2.2.1 hMpos.le]
  · have hright : ((j₂ : ℝ) + 1) / M =
        (M : ℝ) * (((j₁ : ℝ) * M + j₂ + 1) / (M * M)) - j₁ := by
      field_simp [hMpos.ne']; ring
    linarith [mul_le_mul_of_nonneg_left hx'.2.2.2 hMpos.le]

/-- Self-similar square-grid bound: placing a rescaled optimal set for
`tubeOccupancyConstant M` inside each selected square of size `1 / M` gives
`tubeOccupancyConstant (M ^ 2) ≤ (tubeOccupancyConstant M) ^ 2`. -/
theorem tubeOccupancyConstant_sq_le (M : ℕ) :
    tubeOccupancyConstant (M ^ 2) ≤ (tubeOccupancyConstant M) ^ 2 := by
  classical
  obtain ⟨S', hS'_mem, hS'_bound⟩ := exists_nSet_tubeOccupancyConstant M
  have hS'_card : S'.card = M := (Finset.mem_powersetCard.mp hS'_mem).2
  let S'' : Finset (Fin ((M ^ 2) ^ 2)) :=
    (S' ×ˢ S').map (gridCombine M).toEmbedding
  have hS''_card : S''.card = M ^ 2 := by
    rw [Finset.card_map, Finset.card_product, hS'_card, sq]
  refine tubeOccupancyConstant_le_of_forall hS''_card fun a b ↦ ?_
  let A : Finset (Fin ((M ^ 2) ^ 2)) := tubeOfSegment (M ^ 2) a b ∩ S''
  let row : Fin (M ^ 2) → Finset (Fin ((M ^ 2) ^ 2)) := fun idx₁ ↦
    (tubeOfSegment M (zoomAffine M (gridEquiv M idx₁) a)
      (zoomAffine M (gridEquiv M idx₁) b) ∩ S').map
      ⟨fun idx₂ ↦ gridCombine M (idx₁, idx₂), fun _ _ h ↦
        (Prod.ext_iff.mp ((gridCombine M).injective h)).2⟩
  have hA_sub : A ⊆ (tubeOfSegment M a b ∩ S').biUnion row := by
    intro idx hidx
    rw [Finset.mem_inter, Finset.mem_map] at hidx
    obtain ⟨hidx_tube, ⟨⟨idx₁, idx₂⟩, hprod, rfl⟩⟩ := hidx
    obtain ⟨hidx₁_S', hidx₂_S'⟩ := Finset.mem_product.mp hprod
    obtain ⟨x, hx_sq, hx_seg⟩ := mem_tubeOfSegment.mp hidx_tube
    have hidx₁_tube : idx₁ ∈ tubeOfSegment M a b :=
      mem_tubeOfSegment.mpr ⟨x, gridSquareIdx_gridCombine_subset idx₁ idx₂ hx_sq, hx_seg⟩
    have hidx₂_tube : idx₂ ∈ tubeOfSegment M (zoomAffine M (gridEquiv M idx₁) a)
        (zoomAffine M (gridEquiv M idx₁) b) :=
      mem_tubeOfSegment.mpr ⟨zoomAffine M (gridEquiv M idx₁) x,
        zoomAffine_mem_gridSquareIdx idx₁ idx₂ hx_sq,
        zoomAffine_mem_segment (gridEquiv M idx₁) hx_seg⟩
    refine Finset.mem_biUnion.mpr ⟨idx₁, Finset.mem_inter.mpr ⟨hidx₁_tube, hidx₁_S'⟩, ?_⟩
    exact Finset.mem_map.mpr ⟨idx₂, Finset.mem_inter.mpr ⟨hidx₂_tube, hidx₂_S'⟩, rfl⟩
  calc (tubeOfSegment (M ^ 2) a b ∩ S'').card = A.card := rfl
    _ ≤ ((tubeOfSegment M a b ∩ S').biUnion row).card := Finset.card_le_card hA_sub
    _ ≤ ∑ idx₁ ∈ tubeOfSegment M a b ∩ S', (row idx₁).card := Finset.card_biUnion_le
    _ ≤ ∑ _idx₁ ∈ tubeOfSegment M a b ∩ S', tubeOccupancyConstant M := by
        refine Finset.sum_le_sum fun idx₁ _ ↦ ?_
        rw [Finset.card_map]
        exact hS'_bound _ _
    _ = (tubeOfSegment M a b ∩ S').card * tubeOccupancyConstant M := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ tubeOccupancyConstant M * tubeOccupancyConstant M :=
        Nat.mul_le_mul_right _ (hS'_bound a b)
    _ = (tubeOccupancyConstant M) ^ 2 := (sq _).symm

/-- Iterated self-similar bound: for every `M` and `k`,
`tubeOccupancyConstant (M ^ (2 ^ k)) ≤ (tubeOccupancyConstant M) ^ (2 ^ k)`. -/
theorem tubeOccupancyConstant_pow_two_pow_le (M k : ℕ) :
    tubeOccupancyConstant (M ^ (2 ^ k)) ≤ (tubeOccupancyConstant M) ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow : M ^ (2 ^ (k + 1)) = (M ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    have hpow_rhs : (tubeOccupancyConstant M) ^ (2 ^ (k + 1)) =
        ((tubeOccupancyConstant M) ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow, hpow_rhs]
    exact (tubeOccupancyConstant_sq_le (M ^ (2 ^ k))).trans (Nat.pow_le_pow_left ih 2)

/-- Iterated self-similar comparison: for `m ≤ n`,
`tubeOccupancyConstant (M ^ (2 ^ n)) ≤ (tubeOccupancyConstant (M ^ (2 ^ m))) ^ (2 ^ (n - m))`. -/
theorem tubeOccupancyConstant_pow_two_pow_le_of_le {M m n : ℕ} (hmn : m ≤ n) :
    tubeOccupancyConstant (M ^ (2 ^ n)) ≤
      (tubeOccupancyConstant (M ^ (2 ^ m))) ^ (2 ^ (n - m)) := by
  have hadd : 2 ^ n = 2 ^ m * 2 ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_of_le hmn]
  rw [hadd, pow_mul]
  exact tubeOccupancyConstant_pow_two_pow_le (M ^ (2 ^ m)) (n - m)

/-- Real-valued self-similar exponent propagation: if
`tubeOccupancyConstant (2 ^ (2 ^ m)) ≤ 2 ^ (ε * 2 ^ m)` at scale `m`, then the same `N ^ ε`
bound propagates to all scales `N = 2 ^ (2 ^ n)` with `m ≤ n`. -/
theorem tubeOccupancyConstant_pow_two_pow_le_rpow {m n : ℕ} {ε : ℝ} (hmn : m ≤ n)
    (hm : (tubeOccupancyConstant (2 ^ (2 ^ m)) : ℝ) ≤ (2 : ℝ) ^ (ε * (2 ^ m : ℕ))) :
    (tubeOccupancyConstant (2 ^ (2 ^ n)) : ℝ) ≤ ((2 ^ (2 ^ n) : ℕ) : ℝ) ^ ε := by
  have hiter : (tubeOccupancyConstant (2 ^ (2 ^ n)) : ℝ) ≤
      ((tubeOccupancyConstant (2 ^ (2 ^ m)) : ℝ)) ^ (2 ^ (n - m)) := by
    exact_mod_cast tubeOccupancyConstant_pow_two_pow_le_of_le (M := 2) hmn
  have hpow_le := pow_le_pow_left₀ (Nat.cast_nonneg _) hm (2 ^ (n - m))
  have h2pow : (((2 : ℝ) ^ (ε * (2 ^ m : ℕ))) ^ (2 ^ (n - m))) =
      ((2 ^ (2 ^ n) : ℕ) : ℝ) ^ ε := by
    rw [← Real.rpow_natCast ((2 : ℝ) ^ (ε * (2 ^ m : ℕ))) (2 ^ (n - m)),
      ← Real.rpow_mul (by norm_num)]
    have hmul : ε * (2 ^ m : ℕ) * (2 ^ (n - m) : ℕ) = (2 ^ n : ℕ) * ε := by
      have hnat : (2 ^ m : ℕ) * (2 ^ (n - m) : ℕ) = 2 ^ n := by
        rw [← pow_add, Nat.add_sub_of_le hmn]
      calc ε * (2 ^ m : ℕ) * (2 ^ (n - m) : ℕ)
          = ((2 ^ m * 2 ^ (n - m) : ℕ) : ℝ) * ε := by push_cast; ring
        _ = (2 ^ n : ℕ) * ε := by rw [hnat]
    rw [hmul, Real.rpow_mul (by norm_num), Real.rpow_natCast]
    push_cast
    rfl
  exact hiter.trans (hpow_le.trans h2pow.le)

/-- Explicit `O(√N)` example: choosing one `1 / M ^ 2`-square inside each
`1 / M`-square yields `tubeOccupancyConstant (M ^ 2) ≤ 4 * M` for `1 ≤ M`. -/
theorem tubeOccupancyConstant_sq_le_four_mul {M : ℕ} (hM : 1 ≤ M) :
    tubeOccupancyConstant (M ^ 2) ≤ 4 * M := by
  classical
  have hM2 : 0 < M ^ 2 := by positivity
  let z₀ : Fin (M ^ 2) := ⟨0, hM2⟩
  let f : Fin (M ^ 2) ↪ Fin ((M ^ 2) ^ 2) :=
    ⟨fun idx₁ ↦ gridCombine M (idx₁, z₀), fun _ _ h ↦
      (Prod.ext_iff.mp ((gridCombine M).injective h)).1⟩
  let S'' : Finset (Fin ((M ^ 2) ^ 2)) := Finset.univ.map f
  have hS''_card : S''.card = M ^ 2 := by simp [S'']
  refine tubeOccupancyConstant_le_of_forall hS''_card fun a b ↦ ?_
  let A : Finset (Fin ((M ^ 2) ^ 2)) := tubeOfSegment (M ^ 2) a b ∩ S''
  have hA_sub : A ⊆ (tubeOfSegment M a b).map f := by
    intro idx hidx
    rw [Finset.mem_inter, Finset.mem_map] at hidx
    obtain ⟨hidx_tube, ⟨idx₁, _, rfl⟩⟩ := hidx
    obtain ⟨x, hx_sq, hx_seg⟩ := mem_tubeOfSegment.mp hidx_tube
    have hidx₁_tube : idx₁ ∈ tubeOfSegment M a b :=
      mem_tubeOfSegment.mpr ⟨x, gridSquareIdx_gridCombine_subset idx₁ z₀ hx_sq, hx_seg⟩
    exact Finset.mem_map.mpr ⟨idx₁, hidx₁_tube, rfl⟩
  calc (tubeOfSegment (M ^ 2) a b ∩ S'').card = A.card := rfl
    _ ≤ ((tubeOfSegment M a b).map f).card := Finset.card_le_card hA_sub
    _ = (tubeOfSegment M a b).card := Finset.card_map _
    _ ≤ 4 * M := card_tubeOfSegment_le M hM a b

end Papers.arxiv_2403_10678
