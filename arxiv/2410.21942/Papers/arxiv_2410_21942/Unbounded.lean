module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karl Bringmann, Nick Fischer, Vasileios
   Nakos, "Beating Bellman's Algorithm for Subset Sum", arXiv:2410.21942,
   https://arxiv.org/abs/2410.21942. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_21942.Defs
public import Papers.arxiv_2410_21942.Additive
public import Papers.arxiv_2410_21942.PrefixSumset
public import Papers.arxiv_2410_21942.ColorCoding
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Unbounded Subset Sum (`thm:unbounded-high-dim`, `thm:unbounded`)

Formalizes Section 5 (`sec:unbounded`, `main.tex:709-768`) and Theorem 1.2 (`thm:unbounded`,
`main.tex:306-308`):
- **Counterexample (`unbounded_small_items_unclipped_counterexample`)**: disproves the literal
  unclipped equality $Z = \mathcal{S}^*(X_S, t)$ in Claim `thm:unbounded-high-dim:clm:small-items`
  (`main.tex:752`) under all standing and local hypotheses ($d = 1$, $K = 20$, $t = 20^5$,
  $X_S = \{1\}$).
- **Repaired Claim `thm:unbounded-high-dim:clm:small-items` (`unbounded_smallItems_claim`)**:
  proves $Z \cap [0 \dots t]^d = \mathcal{S}^*(X_S, t)$ using `exists_smallItems_partition`
  applied to the multiplicity-expanded multiset (avoiding the binary-doubling hypothesis
  violation at `main.tex:755`).
- **Algorithm 4 (`alg:unbounded`, `fastUnboundedRec`, `main.tex:712-738`)** with the repaired
  clipping $Z \gets Z \cap [0 \dots t]^d$, repaired $K = \lceil 100 d (\log(t + 2) + 1) +
  \log(d + 2) \rceil + 4$, and repaired large-item update $Z \gets (Z + (X_L \cup \{0\})) \cap
  [0 \dots t]^d$.
- **Theorem 5.1 (`thm:unbounded-high-dim`, `unbounded_highDim_theorem`)** and **Theorem 1.2
  (`thm:unbounded`, `unbounded_1d_theorem`)**: deterministic exact computation in time
  $O((|X| + (|\mathcal{S}^*(X, t)| + 1)(|X| + 1)^{1 - 1/(d+1)}) (\log(t + 2))^{p + 2d + 6})$.
-/

public section

namespace Papers.arxiv_2410_21942

open scoped Pointwise

/-! ### Counterexample and repair for Claim `thm:unbounded-high-dim:clm:small-items` -/

/-- Counterexample to the literal unclipped statement $Z = \mathcal{S}^*(X_S, t)$ in Claim
`thm:unbounded-high-dim:clm:small-items` (`main.tex:752`): for $d = 1$, $K = 20$, $t = 20^5$,
and $X_S = [1]$, all hypotheses ($X_S \subseteq [0 .. t/K^5]^d$ and
$K > \log |\mathcal{S}^*(X_S, t)| + \log d$) hold, yet the unclipped $K$-fold sumset
$Z = K \cdot \mathcal{S}^*(X_S, \lfloor(1 + 1/K)(t/K)\rfloor)$ strictly exceeds $[0 .. t]^d$. -/
theorem unbounded_small_items_unclipped_counterexample :
    let d : ℕ := 1
    let K : ℕ := 20
    let t : ℕ := 20 ^ 5
    let X_S : List (Fin 1 → ℕ) := [vec1Equiv.symm 1]
    let Z₀ := unboundedSubsetSumsUpTo d (X_S : Multiset (Fin 1 → ℕ)) (smallTarget K t)
    (∀ x ∈ X_S, x ∈ box d (t / K ^ 5)) ∧
    Real.log ((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin 1 → ℕ)) t).card : ℝ) +
      Real.log (d : ℝ) < (K : ℝ) ∧
    (∑ _k : Fin K, Z₀) ≠ unboundedSubsetSumsUpTo d (X_S : Multiset (Fin 1 → ℕ)) t := by
  dsimp only
  set X_S : List (Fin 1 → ℕ) := [vec1Equiv.symm 1]
  set Z₀ := unboundedSubsetSumsUpTo 1 (X_S : Multiset (Fin 1 → ℕ)) (smallTarget 20 (20 ^ 5))
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    have hxeq : x = vec1Equiv.symm 1 := List.mem_singleton.1 hx
    subst hxeq
    exact mem_box_iff.2 fun i ↦ by simp
  · have hcard_le : (unboundedSubsetSumsUpTo 1 (X_S : Multiset (Fin 1 → ℕ)) (20 ^ 5)).card ≤
        20 ^ 5 + 1 := by
      calc
        (unboundedSubsetSumsUpTo 1 (X_S : Multiset (Fin 1 → ℕ)) (20 ^ 5)).card
          ≤ (box 1 (20 ^ 5)).card := Finset.card_le_card (unboundedSubsetSumsUpTo_subset_box ..)
        _ = 20 ^ 5 + 1 := by simp
    have hexp1 : (5 / 2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num) 3
      simp [Finset.sum_range_succ, Nat.factorial] at h
      linarith
    have hexp20 : ((20 ^ 5 + 1 : ℕ) : ℝ) < Real.exp (20 : ℝ) := by
      have hpow : (5 / 2 : ℝ) ^ 20 ≤ Real.exp (20 : ℝ) := by
        have h1 : (5 / 2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 :=
          pow_le_pow_left₀ (by norm_num) hexp1 20
        rwa [← Real.exp_nat_mul, mul_one] at h1
      have hnum : ((20 ^ 5 + 1 : ℕ) : ℝ) < (5 / 2 : ℝ) ^ 20 := by norm_num
      exact lt_of_lt_of_le hnum hpow
    have hpos : (0 : ℝ) < ((unboundedSubsetSumsUpTo 1 (X_S : Multiset (Fin 1 → ℕ))
        (20 ^ 5)).card : ℝ) :=
      Nat.cast_pos.2 (unboundedSubsetSumsUpTo_nonempty ..).card_pos
    have hlt : ((unboundedSubsetSumsUpTo 1 (X_S : Multiset (Fin 1 → ℕ)) (20 ^ 5)).card : ℝ) <
        Real.exp (20 : ℝ) := lt_of_le_of_lt (by exact_mod_cast hcard_le) hexp20
    have hlog := (Real.log_lt_iff_lt_exp hpos).2 hlt
    simp only [Nat.cast_one, Real.log_one, add_zero]
    exact hlog
  · intro heq
    have h168 : vec1Equiv.symm 168000 ∈ Z₀ := by
      refine mem_unboundedSubsetSumsUpTo_iff.2 ⟨?_, ?_⟩
      · rw [mem_unboundedSubsetSums_iff]
        have hgen : vec1Equiv.symm 1 ∈
            AddSubmonoid.closure {x : Fin 1 → ℕ | x ∈ (X_S : Multiset (Fin 1 → ℕ))} :=
          AddSubmonoid.subset_closure (by simp [X_S])
        have hns : (168000 : ℕ) • vec1Equiv.symm 1 ∈
            AddSubmonoid.closure {x : Fin 1 → ℕ | x ∈ (X_S : Multiset (Fin 1 → ℕ))} :=
          nsmul_mem hgen 168000
        have heqv : (168000 : ℕ) • vec1Equiv.symm 1 = vec1Equiv.symm 168000 := by
          ext i; simp
        rwa [heqv] at hns
      · refine mem_box_iff.2 fun i ↦ ?_
        rw [vec1Equiv_symm_apply]
        exact le_smallTarget_of_mul_le (by omega) (by norm_num)
    have hsum_mem : ∑ _k : Fin 20, vec1Equiv.symm 168000 ∈ ∑ _k : Fin 20, Z₀ :=
      sum_mem_finset_sum fun _ _ ↦ h168
    rw [heq] at hsum_mem
    have hbox := (mem_unboundedSubsetSumsUpTo_iff.1 hsum_mem).2
    have h0 := mem_box_iff.1 hbox 0
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      Pi.smul_apply, vec1Equiv_symm_apply] at h0
    norm_num at h0

private theorem multiset_sum_mem_unbounded {d : ℕ} {X : Multiset (Fin d → ℕ)}
    {Y : Multiset (Fin d → ℕ)} (hY : ∀ y ∈ Y, y ∈ X) :
    Y.sum ∈ unboundedSubsetSums X := by
  rw [mem_unboundedSubsetSums_iff]
  induction Y using Multiset.induction with
  | empty => exact AddSubmonoid.zero_mem _
  | cons a s ih =>
    rw [Multiset.sum_cons]
    exact AddSubmonoid.add_mem _ (AddSubmonoid.subset_closure (hY a (Multiset.mem_cons_self a s)))
      (ih fun y hy ↦ hY y (Multiset.mem_cons_of_mem hy))

/-- **Repaired Claim `thm:unbounded-high-dim:clm:small-items` (`main.tex:751-763`)**:
For `K ≥ 1`, `X_S ⊆ [0 .. t / K^5]^d`, and `exp(-K) * |S*(X_S, t)| * d < 1`, the clipped
`K`-fold sumset `(∑ k : Fin K, S*(X_S, smallTarget K t)) ∩ [0 .. t]^d` equals `S*(X_S, t)`. -/
theorem unbounded_smallItems_claim {d K t : ℕ} (hK : 1 ≤ K)
    (X_S : List (Fin d → ℕ))
    (hXS : ∀ x ∈ X_S, x ∈ box d (t / K ^ 5))
    (hprob : Real.exp (-(K : ℝ)) *
      ((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) * (d : ℝ) < 1) :
    (∑ _k : Fin K, unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) (smallTarget K t)) ∩
        box d t =
      unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t := by
  refine Finset.Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨hsum, hbox⟩ := Finset.mem_inter.1 hz
    refine mem_unboundedSubsetSumsUpTo_iff.2 ⟨?_, hbox⟩
    have hcl : ∀ s : Finset (Fin K), ∀ x ∈
        ∑ _k ∈ s, unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) (smallTarget K t),
          x ∈ unboundedSubsetSums (X_S : Multiset (Fin d → ℕ)) := by
      intro s
      induction s using Finset.induction with
      | empty =>
        intro x hx
        rw [Finset.sum_empty] at hx
        have hx0 : x = 0 := Finset.mem_singleton.1 hx
        subst hx0
        rw [mem_unboundedSubsetSums_iff]
        exact AddSubmonoid.zero_mem _
      | insert a s ha ih =>
        intro x hx
        rw [Finset.sum_insert ha] at hx
        obtain ⟨u, hu, v, hv, rfl⟩ := Finset.mem_add.1 hx
        rw [mem_unboundedSubsetSums_iff]
        exact AddSubmonoid.add_mem _
          (mem_unboundedSubsetSums_iff.1 (mem_unboundedSubsetSumsUpTo_iff.1 hu).1)
          (mem_unboundedSubsetSums_iff.1 (ih v hv))
    exact hcl Finset.univ z hsum
  · set X_exp : List (Fin d → ℕ) :=
      (X_S : Multiset (Fin d → ℕ)).toFinset.toList.flatMap fun x ↦ List.replicate t x
    have hX_exp_coe : (X_exp : Multiset (Fin d → ℕ)) =
        (X_S : Multiset (Fin d → ℕ)).toFinset.val.bind fun x ↦ Multiset.replicate t x := by
      simp only [X_exp]
      have h1 : (((X_S : Multiset (Fin d → ℕ)).toFinset.toList.flatMap
          fun x ↦ List.replicate t x : List (Fin d → ℕ)) : Multiset (Fin d → ℕ)) =
          (((X_S : Multiset (Fin d → ℕ)).toFinset.toList : Multiset (Fin d → ℕ)).bind
            fun x ↦ ((List.replicate t x : List (Fin d → ℕ)) : Multiset (Fin d → ℕ))) := by
        induction ((X_S : Multiset (Fin d → ℕ)).toFinset.toList) with
        | nil => simp
        | cons y ys _ => simp [List.flatMap_cons]
      rw [h1]
      have h2 : (((X_S : Multiset (Fin d → ℕ)).toFinset.toList : Multiset (Fin d → ℕ))) =
          (X_S : Multiset (Fin d → ℕ)).toFinset.val := Finset.coe_toList _
      rw [h2]
      rfl
    have hS_eq : subsetSumsUpTo d (X_exp : Multiset (Fin d → ℕ)) t =
        unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t := by
      rw [hX_exp_coe, unboundedSubsetSumsUpTo_eq_subsetSumsUpTo_bind]
    have hX_exp_small : ∀ y ∈ X_exp, y ∈ box d (t / K ^ 5) := by
      intro y hy
      rw [List.mem_flatMap] at hy
      obtain ⟨x, hx, hyx⟩ := hy
      have hyeq : y = x := List.eq_of_mem_replicate hyx
      subst hyeq
      have hx_mem : y ∈ X_S := by
        have := (Finset.mem_toList.1 hx)
        simpa using this
      exact hXS y hx_mem
    have hprob' : Real.exp (-(K : ℝ)) *
        ((subsetSumsUpTo d (X_exp : Multiset (Fin d → ℕ)) t).card : ℝ) * (d : ℝ) < 1 := by
      rwa [hS_eq]
    obtain ⟨f, hf⟩ := exists_smallItems_partition hK X_exp t hX_exp_small hprob'
    rw [← hS_eq, hf]
    refine Finset.inter_subset_inter_right ?_
    refine sum_finset_subset_sum fun k _ ↦ ?_
    intro z hz
    obtain ⟨hzs, hzbox⟩ := mem_subsetSumsUpTo_iff.1 hz
    refine mem_unboundedSubsetSumsUpTo_iff.2 ⟨?_, mem_box_iff.2 hzbox⟩
    obtain ⟨Y, hYle, rfl⟩ := mem_subsetSums_iff.1 hzs
    have hYmem : ∀ y ∈ Y, y ∈ X_S := by
      intro y hy
      have hy_part : y ∈ partitionPart X_exp f k := Multiset.mem_of_le hYle hy
      have hy_exp : y ∈ X_exp := mem_of_mem_partitionPart hy_part
      rw [List.mem_flatMap] at hy_exp
      obtain ⟨x, hx, hyx⟩ := hy_exp
      have hyeq : y = x := List.eq_of_mem_replicate hyx
      subst hyeq
      have := Finset.mem_toList.1 hx
      simpa using this
    exact multiset_sum_mem_unbounded hYmem

/-- Log-form corollary of Claim `thm:unbounded-high-dim:clm:small-items` (`main.tex:752`):
`K > log |S*(X_S, t)| + log d` with `d ≥ 1` implies `Z ∩ [0 .. t]^d = S*(X_S, t)`. -/
theorem unbounded_smallItems_claim_of_log {d K t : ℕ} (hd : 1 ≤ d) (hK : 1 ≤ K)
    (X_S : List (Fin d → ℕ))
    (hXS : ∀ x ∈ X_S, x ∈ box d (t / K ^ 5))
    (hlog : Real.log ((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) +
      Real.log (d : ℝ) < (K : ℝ)) :
    (∑ _k : Fin K, unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) (smallTarget K t)) ∩
        box d t =
      unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t := by
  refine unbounded_smallItems_claim hK X_S hXS ?_
  have hSpos : (0 : ℝ) < ((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) :=
    Nat.cast_pos.2 (unboundedSubsetSumsUpTo_nonempty ..).card_pos
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 hd
  have hprod : ((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) * (d : ℝ) <
      Real.exp (K : ℝ) := by
    rw [← Real.log_lt_iff_lt_exp (mul_pos hSpos hdpos), Real.log_mul hSpos.ne' hdpos.ne']
    exact hlog
  have h1 := mul_lt_mul_of_pos_left hprod (Real.exp_pos (-(K : ℝ)))
  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← mul_assoc] at h1

/-! ### Algorithm 4 (`alg:unbounded`, `main.tex:712-738`) -/

/-- Parameter `K = ⌈100 d (log(t + 2) + 1) + log(d + 2)⌉ + 4` for Algorithm 4 (`main.tex:720`,
scaled by `d` so `K > log |S*(X_S, t)| + log d` for all dimensions `d ≥ 1`). -/
@[expose]
noncomputable def unboundedK (d t : ℕ) : ℕ :=
  ⌈100 * (d : ℝ) * (Real.log ((t : ℝ) + 2) + 1) + Real.log ((d : ℝ) + 2)⌉₊ + 4

theorem unboundedK_ge_four (d t : ℕ) : 4 ≤ unboundedK d t :=
  Nat.le_add_left 4 _

theorem smallTarget_unboundedK_le_half (d t : ℕ) :
    smallTarget (unboundedK d t) t ≤ t / 2 :=
  smallTarget_le_half_of_ge_four (unboundedK_ge_four d t)

private theorem unboundedK_real_le (d t : ℕ) :
    (unboundedK d t : ℝ) ≤ (102 * (d : ℝ) + 8) * (Real.log ((t : ℝ) + 2) + 1) := by
  unfold unboundedK
  have hlogt : 0 ≤ Real.log ((t : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
  have hlogd : Real.log ((d : ℝ) + 2) ≤ (d : ℝ) + 2 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < (d : ℝ) + 2 by positivity)
    linarith
  have harg_nn : 0 ≤ 100 * (d : ℝ) * (Real.log ((t : ℝ) + 2) + 1) + Real.log ((d : ℝ) + 2) := by
    have : 0 ≤ Real.log ((d : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
    positivity
  have hceil : (⌈100 * (d : ℝ) * (Real.log ((t : ℝ) + 2) + 1) + Real.log ((d : ℝ) + 2)⌉₊ : ℝ) ≤
      100 * (d : ℝ) * (Real.log ((t : ℝ) + 2) + 1) + Real.log ((d : ℝ) + 2) + 1 :=
    (Nat.ceil_lt_add_one harg_nn).le
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

private theorem unboundedK_log_bound (d t : ℕ) (X : Multiset (Fin d → ℕ)) :
    Real.log ((unboundedSubsetSumsUpTo d X t).card : ℝ) + Real.log ((d : ℝ) + 1) + 1 ≤
      (unboundedK d t : ℝ) := by
  have hcard : (unboundedSubsetSumsUpTo d X t).card ≤ (t + 2) ^ d := by
    calc
      (unboundedSubsetSumsUpTo d X t).card ≤ (box d t).card :=
        Finset.card_le_card (unboundedSubsetSumsUpTo_subset_box ..)
      _ = (t + 1) ^ d := card_box d t
      _ ≤ (t + 2) ^ d := Nat.pow_le_pow_left (by omega) d
  have hSpos : (0 : ℝ) < ((unboundedSubsetSumsUpTo d X t).card : ℝ) :=
    Nat.cast_pos.2 (unboundedSubsetSumsUpTo_nonempty ..).card_pos
  have hlogS : Real.log ((unboundedSubsetSumsUpTo d X t).card : ℝ) ≤
      (d : ℝ) * Real.log ((t : ℝ) + 2) := by
    have h1 : ((unboundedSubsetSumsUpTo d X t).card : ℝ) ≤ ((t : ℝ) + 2) ^ d := by
      exact_mod_cast hcard
    calc
      Real.log ((unboundedSubsetSumsUpTo d X t).card : ℝ) ≤ Real.log (((t : ℝ) + 2) ^ d) :=
        Real.log_le_log hSpos h1
      _ = (d : ℝ) * Real.log ((t : ℝ) + 2) := Real.log_pow _ d
  have hlogd : Real.log ((d : ℝ) + 1) ≤ Real.log ((d : ℝ) + 2) :=
    Real.log_le_log (by positivity) (by linarith)
  have hceil : 100 * (d : ℝ) * (Real.log ((t : ℝ) + 2) + 1) + Real.log ((d : ℝ) + 2) ≤
      (⌈100 * (d : ℝ) * (Real.log ((t : ℝ) + 2) + 1) + Real.log ((d : ℝ) + 2)⌉₊ : ℝ) :=
    Nat.le_ceil _
  have hlogt : 0 ≤ Real.log ((t : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
  unfold unboundedK
  push_cast
  nlinarith [Nat.cast_nonneg (α := ℝ) d]

/-- Deterministic `K`-fold sparse convolution loop in Algorithm 4 (`main.tex:726-728`), charging
`detConvCost C_conv p` per step. -/
noncomputable def kFoldConvLoop {d : ℕ} (C_conv : ℝ) (p : ℕ) (Z₀ : Finset (Fin d → ℕ)) (t : ℕ) :
    ℕ → Finset (Fin d → ℕ) × ℝ
  | 0 => ({0}, 0)
  | m + 1 =>
      let prev := kFoldConvLoop C_conv p Z₀ t m
      (prev.1 + Z₀, prev.2 + detConvCost C_conv p prev.1 Z₀ t)

private theorem kFoldConvLoop_fst {d : ℕ} (C_conv : ℝ) (p : ℕ) (Z₀ : Finset (Fin d → ℕ))
    (t m : ℕ) :
    (kFoldConvLoop C_conv p Z₀ t m).1 = ∑ _k : Fin m, Z₀ := by
  induction m with
  | zero =>
    ext x
    simp [kFoldConvLoop]
  | succ m ih =>
    simp only [kFoldConvLoop, ih, Fin.sum_univ_castSucc]

private theorem kFoldConvLoop_snd_le {d : ℕ} {C_conv : ℝ} (hC : 0 ≤ C_conv) (p : ℕ)
    (Z₀ : Finset (Fin d → ℕ)) (h0 : (0 : Fin d → ℕ) ∈ Z₀) (t : ℕ) :
    ∀ m K : ℕ, m ≤ K →
      (kFoldConvLoop C_conv p Z₀ t m).2 ≤
        (m : ℝ) * C_conv * ((((∑ _k : Fin K, Z₀).card + 1 : ℕ) : ℝ)) *
          (Real.log ((t : ℝ) + 2)) ^ p := by
  intro m
  induction m with
  | zero => intro K _; simp [kFoldConvLoop]
  | succ m ih =>
    intro K hmK
    simp only [kFoldConvLoop, kFoldConvLoop_fst]
    have hsub : (∑ _k : Fin m, Z₀) + Z₀ ⊆ ∑ _k : Fin K, Z₀ := by
      have h1 : (∑ _k : Fin m, Z₀) + Z₀ = ∑ _k : Fin (m + 1), Z₀ :=
        (Fin.sum_univ_castSucc (fun _ : Fin (m + 1) ↦ Z₀)).symm
      rw [h1]
      have hmono : ∀ a b : ℕ, a ≤ b → ∑ _k : Fin a, Z₀ ⊆ ∑ _k : Fin b, Z₀ := by
        intro a b hab
        induction hab with
        | refl => exact Finset.Subset.rfl
        | @step b' _ ih' =>
          intro z hz
          rw [Fin.sum_univ_castSucc (fun _ : Fin (b' + 1) ↦ Z₀)]
          simpa using Finset.add_mem_add (ih' hz) h0
      exact hmono (m + 1) K hmK
    set A := ∑ _k : Fin m, Z₀
    set B := ∑ _k : Fin K, Z₀
    have hcard : (A + Z₀).card ≤ B.card := Finset.card_le_card hsub
    have hstep : detConvCost C_conv p A Z₀ t ≤
        C_conv * (((B.card + 1 : ℕ) : ℝ)) * (Real.log ((t : ℝ) + 2)) ^ p :=
      detConvCost_le_of_card_le hC p hcard t
    have hprev : (kFoldConvLoop C_conv p Z₀ t m).2 ≤
        (m : ℝ) * C_conv * (((B.card + 1 : ℕ) : ℝ)) * (Real.log ((t : ℝ) + 2)) ^ p :=
      ih K (Nat.le_of_succ_le hmK)
    change (kFoldConvLoop C_conv p Z₀ t m).2 + detConvCost C_conv p A Z₀ t ≤
      ((m + 1 : ℕ) : ℝ) * C_conv * (((B.card + 1 : ℕ) : ℝ)) * (Real.log ((t : ℝ) + 2)) ^ p
    push_cast at hprev hstep ⊢
    linarith

/-- Repeated deterministic prefix-restricted sumset loop for large items in Algorithm 4
(`main.tex:732-734`, repaired to add `insert 0 X_L` so `Z` never shrinks). -/
noncomputable def largeRepeatLoop {d : ℕ} (C_conv : ℝ) (p : ℕ)
    (B : Finset (Fin d → ℕ)) (t : ℕ) (Z : Finset (Fin d → ℕ)) :
    ℕ → Finset (Fin d → ℕ) × ℝ
  | 0 => (Z, 0)
  | m + 1 =>
      let prev := largeRepeatLoop C_conv p B t Z m
      let r := prefixSumsetDetExec d C_conv p prev.1 B t
      (r.1.getD ∅, prev.2 + r.2)

/-- **Algorithm 4 (`alg:unbounded`, `main.tex:712-738`)**: deterministic recursive algorithm for
high-dimensional Unbounded Subset Sum using `kFoldConvLoop` (`detConvCost`) and `largeRepeatLoop`
(`prefixSumsetDetExec`). Terminates unconditionally by well-founded recursion on `t`. -/
noncomputable def fastUnboundedRec (d : ℕ) (C_conv : ℝ) (p : ℕ)
    (X : List (Fin d → ℕ)) (t : ℕ) : Finset (Fin d → ℕ) × ℝ :=
  if t = 0 then
    ({0}, 1)
  else if t = 1 then
    let X1 := (X.filter fun x ↦ decide (x ∈ box d 1)).toFinset.toList
    let prog := bellmanAlg d X1 1
    (evalProg prog, ((X.length + 1 : ℕ) : ℝ) +
      costProg (sumsetWeightOf (detConvCost C_conv p)) prog)
  else
    let K := unboundedK d t
    let X_S := X.filter fun x ↦ decide (x ∈ box d (t / K ^ 5))
    let X_L := X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5))
    let recRes := fastUnboundedRec d C_conv p X_S (smallTarget K t)
    let convRes := kFoldConvLoop C_conv p recRes.1 t K
    let Z_small := convRes.1 ∩ box d t
    let clipCost : ℝ := ((convRes.1.card + 1 : ℕ) : ℝ)
    let B_L := insert (0 : Fin d → ℕ) X_L.toFinset
    let largeRes := largeRepeatLoop C_conv p B_L t Z_small (K ^ 5 * d)
    (largeRes.1, ((X.length + 1 : ℕ) : ℝ) + recRes.2 + convRes.2 + clipCost + largeRes.2)
termination_by t
decreasing_by
  have h1 := smallTarget_unboundedK_le_half d t
  omega

private theorem unboundedSubsetSumsUpTo_zero (d : ℕ) (X : Multiset (Fin d → ℕ)) :
    unboundedSubsetSumsUpTo d X 0 = {0} := by
  ext z
  simp only [mem_unboundedSubsetSumsUpTo_iff, Finset.mem_singleton, mem_box_iff]
  constructor
  · rintro ⟨_, hbox⟩
    ext i; exact Nat.eq_zero_of_le_zero (hbox i)
  · rintro rfl
    exact ⟨mem_unboundedSubsetSums_iff.2 (AddSubmonoid.zero_mem _), fun _ ↦ le_rfl⟩

private theorem unboundedSubsetSumsUpTo_one_eq_subsetSums (d : ℕ) (X : List (Fin d → ℕ)) :
    let X1 := (X.filter fun x ↦ decide (x ∈ box d 1)).toFinset.toList
    subsetSumsUpTo d (X1 : Multiset (Fin d → ℕ)) 1 =
      unboundedSubsetSumsUpTo d (X : Multiset (Fin d → ℕ)) 1 := by
  dsimp only
  set X1 := (X.filter fun x ↦ decide (x ∈ box d 1)).toFinset.toList
  have hX1_coe : (X1 : Multiset (Fin d → ℕ)) =
      (X.filter fun x ↦ decide (x ∈ box d 1)).toFinset.val := Finset.coe_toList _
  have hX1_sub : ∀ y ∈ X1, y ∈ X := fun y hy ↦ by
    have h1 : y ∈ (X.filter fun x ↦ decide (x ∈ box d 1)).toFinset := Finset.mem_toList.1 hy
    exact (List.mem_filter.1 (List.mem_toFinset.1 h1)).1
  refine Finset.Subset.antisymm ?_ ?_
  · intro z hz
    obtain ⟨hzs, hbox⟩ := mem_subsetSumsUpTo_iff.1 hz
    refine mem_unboundedSubsetSumsUpTo_iff.2 ⟨?_, mem_box_iff.2 hbox⟩
    obtain ⟨Y, hYle, rfl⟩ := mem_subsetSums_iff.1 hzs
    exact multiset_sum_mem_unbounded fun y hy ↦ hX1_sub y (Multiset.mem_of_le hYle hy)
  · intro z hz
    obtain ⟨hzs, hbox⟩ := mem_unboundedSubsetSumsUpTo_iff.1 hz
    refine mem_subsetSumsUpTo_iff.2 ⟨?_, mem_box_iff.1 hbox⟩
    have hmem_def : z ∈ subsetSumsUpTo d
        ((X : Multiset (Fin d → ℕ)).toFinset.val.bind fun x ↦ Multiset.replicate 1 x) 1 := by
      rwa [← unboundedSubsetSumsUpTo_eq_subsetSumsUpTo_bind]
    obtain ⟨Y, hYle, rfl⟩ := mem_subsetSums_iff.1 (mem_subsetSumsUpTo_iff.1 hmem_def).1
    have hY_nd_sub : Y ≤ (X1 : Multiset (Fin d → ℕ)) := by
      rw [hX1_coe, Multiset.le_iff_count]
      intro y
      by_cases hyY : y ∈ Y
      · have hy_bind : y ∈ ((X : Multiset (Fin d → ℕ)).toFinset.val.bind
            fun x ↦ Multiset.replicate 1 x) := Multiset.mem_of_le hYle hyY
        have hbind_eq : ((X : Multiset (Fin d → ℕ)).toFinset.val.bind
            fun x ↦ Multiset.replicate 1 x) = (X : Multiset (Fin d → ℕ)).toFinset.val := by
          have hr : (fun x : Fin d → ℕ ↦ Multiset.replicate 1 x) = (fun x ↦ {id x}) := by
            funext x; exact Multiset.replicate_one x
          rw [hr, Multiset.bind_singleton, Multiset.map_id]
        have hcnt_le1 : Y.count y ≤ 1 := by
          have h1 := Multiset.le_iff_count.1 hYle y
          rw [hbind_eq] at h1
          exact h1.trans
            (Multiset.nodup_iff_count_le_one.1 (X : Multiset (Fin d → ℕ)).toFinset.nodup y)
        have hyX : y ∈ X := by
          rw [hbind_eq] at hy_bind
          simpa using hy_bind
        have hy_box : y ∈ box d 1 := by
          refine mem_box_iff.2 fun i ↦ ?_
          have hle : y i ≤ Y.sum i := by
            obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hyY
            rw [hR, Multiset.sum_cons, Pi.add_apply]
            exact Nat.le_add_right _ _
          exact hle.trans (mem_box_iff.1 hbox i)
        have hy_in : y ∈ (X.filter fun x ↦ decide (x ∈ box d 1)).toFinset.val := by
          rw [Finset.mem_val, List.mem_toFinset, List.mem_filter]
          exact ⟨hyX, decide_eq_true hy_box⟩
        have hpos : 1 ≤ ((X.filter fun x ↦ decide (x ∈ box d 1)).toFinset.val).count y :=
          Multiset.count_pos.2 hy_in
        exact hcnt_le1.trans hpos
      · rw [Multiset.count_eq_zero.2 hyY]; exact Nat.zero_le _
    exact mem_subsetSums_iff.2 ⟨Y, hY_nd_sub, rfl⟩

private theorem largeRepeatLoop_fst {d : ℕ} {C_conv : ℝ} (hC : 0 ≤ C_conv) (p : ℕ)
    {B : Finset (Fin d → ℕ)} {t : ℕ} (hB : B ⊆ box d t)
    {Z : Finset (Fin d → ℕ)} (hZ : Z ⊆ box d t) :
    ∀ m : ℕ,
      (largeRepeatLoop C_conv p B t Z m).1 ⊆ box d t ∧
      (∀ z ∈ Z, ∀ L : List (Fin d → ℕ), L.length ≤ m → (∀ x ∈ L, x ∈ B) →
        z + L.sum ∈ box d t → (0 : Fin d → ℕ) ∈ B →
        z + L.sum ∈ (largeRepeatLoop C_conv p B t Z m).1) ∧
      (∀ x ∈ (largeRepeatLoop C_conv p B t Z m).1,
        ∃ z ∈ Z, ∃ L : List (Fin d → ℕ), L.length = m ∧ (∀ y ∈ L, y ∈ B) ∧ x = z + L.sum) := by
  intro m
  induction m with
  | zero =>
    refine ⟨hZ, ?_, ?_⟩
    · intro z hz L hlen _ _ _
      have hL : L = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hlen)
      subst hL; simpa [largeRepeatLoop] using hz
    · intro x hx
      exact ⟨x, hx, [], rfl, by simp, by simp⟩
  | succ m ih =>
    obtain ⟨ih_box, ih_mem, ih_sub⟩ := ih
    simp only [largeRepeatLoop]
    have hdet := (prefixSumset_det_theorem d C_conv hC p
      (largeRepeatLoop C_conv p B t Z m).1 B t ih_box hB).1
    rw [hdet, Option.getD_some]
    refine ⟨Finset.inter_subset_right, ?_, ?_⟩
    · intro z hz L hlen hLB hbox h0B
      cases L with
      | nil =>
        refine Finset.mem_inter.2 ⟨?_, hbox⟩
        have hprev := ih_mem z hz [] (Nat.zero_le m) (by simp) hbox h0B
        simpa using Finset.add_mem_add hprev h0B
      | cons y ys =>
        have hylen : ys.length ≤ m := by simp at hlen; omega
        have hyB : y ∈ B := hLB y (List.mem_cons_self ..)
        have hysB : ∀ w ∈ ys, w ∈ B := fun w hw ↦ hLB w (List.mem_cons_of_mem y hw)
        have hbox_ys : z + ys.sum ∈ box d t := by
          refine mem_box_iff.2 fun i ↦ ?_
          have h := mem_box_iff.1 hbox i
          simp only [List.sum_cons, Pi.add_apply] at h ⊢
          omega
        have hprev := ih_mem z hz ys hylen hysB hbox_ys h0B
        refine Finset.mem_inter.2 ⟨?_, hbox⟩
        have heq : z + (y :: ys).sum = (z + ys.sum) + y := by simp [List.sum_cons]; abel
        rw [heq]
        exact Finset.add_mem_add hprev hyB
    · intro x hx
      obtain ⟨hadd, _⟩ := Finset.mem_inter.1 hx
      obtain ⟨u, hu, y, hy, rfl⟩ := Finset.mem_add.1 hadd
      obtain ⟨z, hz, L, hlen, hLB, rfl⟩ := ih_sub u hu
      refine ⟨z, hz, y :: L, by simp [hlen], fun w hw ↦ ?_, by simp [List.sum_cons]; abel⟩
      rcases List.mem_cons.1 hw with rfl | hwL
      · exact hy
      · exact hLB w hwL

/-- Exact correctness of Algorithm 4 (`fastUnboundedRec`, `main.tex:741-766`): for any
`C_conv ≥ 0`, `X : List (Fin d → ℕ)`, and `t : ℕ`, `fastUnboundedRec` computes
`unboundedSubsetSumsUpTo d X t` exactly. -/
theorem fastUnboundedRec_correct (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv) (p : ℕ)
    (X : List (Fin d → ℕ)) (t : ℕ) :
    (fastUnboundedRec d C_conv p X t).1 =
      unboundedSubsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t := by
  induction t using Nat.strong_induction_on generalizing X with
  | ind t ih =>
    rw [fastUnboundedRec]
    by_cases ht0 : t = 0
    · subst ht0; simp [unboundedSubsetSumsUpTo_zero]
    · simp only [ht0, ↓reduceIte]
      by_cases ht1 : t = 1
      · subst ht1
        simp only [↓reduceIte, bellmanAlg_eval]
        exact unboundedSubsetSumsUpTo_one_eq_subsetSums d X
      · simp only [ht1, ↓reduceIte]
        set K := unboundedK d t
        set X_S := X.filter fun x ↦ decide (x ∈ box d (t / K ^ 5))
        set X_L := X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5))
        have ht_lt : smallTarget K t < t := by
          have h : smallTarget K t ≤ t / 2 := smallTarget_unboundedK_le_half d t
          omega
        have hrec := ih (smallTarget K t) ht_lt X_S
        set Z₀ := (fastUnboundedRec d C_conv p X_S (smallTarget K t)).1
        have hZ₀_eq : Z₀ = unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ))
            (smallTarget K t) := hrec
        have hXS_small : ∀ x ∈ X_S, x ∈ box d (t / K ^ 5) := fun x hx ↦
          of_decide_eq_true (List.mem_filter.1 hx).2
        have hprob_XS : Real.exp (-(K : ℝ)) *
            ((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d →
              ℕ)) t).card : ℝ) * (d : ℝ) < 1 := by
          have hlog := unboundedK_log_bound d t (X_S : Multiset (Fin d → ℕ))
          by_cases hd0 : d = 0
          · subst hd0; simp
          · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
            have hSpos : (0 : ℝ) < ((unboundedSubsetSumsUpTo d
                (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) :=
              Nat.cast_pos.2 (unboundedSubsetSumsUpTo_nonempty ..).card_pos
            have hlogd : Real.log (d : ℝ) ≤ Real.log ((d : ℝ) + 1) :=
              Real.log_le_log hd_pos (by linarith)
            have hlt : Real.log ((unboundedSubsetSumsUpTo d
                (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) + Real.log (d : ℝ) < (K : ℝ) := by
              linarith
            have hprod : ((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) *
                (d : ℝ) < Real.exp (K : ℝ) := by
              rw [← Real.log_lt_iff_lt_exp (mul_pos hSpos hd_pos),
                Real.log_mul hSpos.ne' hd_pos.ne']
              exact hlt
            have h1 := mul_lt_mul_of_pos_left hprod (Real.exp_pos (-(K : ℝ)))
            rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← mul_assoc] at h1
        have hZ_small_eq : (kFoldConvLoop C_conv p Z₀ t K).1 ∩ box d t =
            unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t := by
          rw [kFoldConvLoop_fst, hZ₀_eq]
          exact unbounded_smallItems_claim (by have := unboundedK_ge_four d t; omega) X_S
            hXS_small hprob_XS
        set Z_small := (kFoldConvLoop C_conv p Z₀ t K).1 ∩ box d t
        set B_L := insert (0 : Fin d → ℕ) X_L.toFinset
        have hBL_box : B_L ⊆ box d t := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact zero_mem_box d t
          · exact (of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hx')).2).1
        have hloop := largeRepeatLoop_fst hC p hBL_box (Z := Z_small) Finset.inter_subset_right
          (K ^ 5 * d)
        refine Finset.Subset.antisymm ?_ ?_
        · intro x hx
          have hbox := hloop.1 hx
          obtain ⟨z, hz, L, _, hLB, rfl⟩ := hloop.2.2 x hx
          rw [hZ_small_eq] at hz
          refine mem_unboundedSubsetSumsUpTo_iff.2 ⟨?_, hbox⟩
          rw [mem_unboundedSubsetSums_iff]
          have hz_mem : z ∈ AddSubmonoid.closure {y : Fin d → ℕ | y ∈ (X : Multiset (Fin d → ℕ))} :=
            AddSubmonoid.closure_mono (fun y hy ↦ (List.mem_filter.1 hy).1)
              (mem_unboundedSubsetSums_iff.1 (mem_unboundedSubsetSumsUpTo_iff.1 hz).1)
          have hL_mem : L.sum ∈
              AddSubmonoid.closure {y : Fin d → ℕ | y ∈ (X : Multiset (Fin d → ℕ))} := by
            have haux : ∀ L' : List (Fin d → ℕ), (∀ w ∈ L', w ∈ B_L) →
                L'.sum ∈ AddSubmonoid.closure {y : Fin d → ℕ | y ∈ (X : Multiset (Fin d → ℕ))} := by
              intro L'
              induction L' with
              | nil => intro _; exact AddSubmonoid.zero_mem _
              | cons y ys ihL =>
                intro hLB'
                rw [List.sum_cons]
                refine AddSubmonoid.add_mem _ ?_
                  (ihL fun w hw ↦ hLB' w (List.mem_cons_of_mem y hw))
                rcases Finset.mem_insert.1 (hLB' y (List.mem_cons_self ..)) with rfl | hy'
                · exact AddSubmonoid.zero_mem _
                · exact AddSubmonoid.subset_closure
                    (List.mem_filter.1 (List.mem_toFinset.1 hy')).1
            exact haux L hLB
          exact AddSubmonoid.add_mem _ hz_mem hL_mem
        · intro z hz
          obtain ⟨hzs, hzbox⟩ := mem_unboundedSubsetSumsUpTo_iff.1 hz
          -- Decompose `z` as `s_S + L.sum` with `s_S ∈ S*(X_S, t)` and `L ⊆ X_L`
          have hdecomp : ∃ s_S ∈ unboundedSubsetSums (X_S : Multiset (Fin d → ℕ)),
              ∃ L : List (Fin d → ℕ), (∀ y ∈ L, y ∈ X_L) ∧ z = s_S + L.sum := by
            have hmem_box_sub : ∀ y ∈ X, (y ∈ box d t → y ∈ X_S ∨ y ∈ X_L) := by
              intro y hy hyb
              by_cases hs : y ∈ box d (t / K ^ 5)
              · exact Or.inl (List.mem_filter.2 ⟨hy, decide_eq_true hs⟩)
              · exact Or.inr (List.mem_filter.2 ⟨hy, decide_eq_true ⟨hyb, hs⟩⟩)
            have hex : ∃ Y : Multiset (Fin d → ℕ), (∀ y ∈ Y, y ∈ X) ∧ Y.sum = z := by
              rw [mem_unboundedSubsetSums_iff] at hzs
              refine AddSubmonoid.closure_induction ?_ ?_ ?_ hzs
              · intro x hx; exact ⟨{x}, fun y hy ↦ by rw [Multiset.mem_singleton.1 hy]; exact hx,
                  Multiset.sum_singleton x⟩
              · exact ⟨0, by simp, rfl⟩
              · rintro a b _ _ ⟨Y₁, hY₁, rfl⟩ ⟨Y₂, hY₂, rfl⟩
                exact ⟨Y₁ + Y₂, fun y hy ↦ by
                  rcases Multiset.mem_add.1 hy with h1 | h2
                  · exact hY₁ y h1
                  · exact hY₂ y h2, Multiset.sum_add Y₁ Y₂⟩
            obtain ⟨Y, hYX, hYsum⟩ := hex
            have hY_box : ∀ y ∈ Y, y ∈ box d t := by
              intro y hy
              refine mem_box_iff.2 fun i ↦ ?_
              obtain ⟨R, hR⟩ := Multiset.exists_cons_of_mem hy
              have hle : y i ≤ Y.sum i := by
                rw [hR, Multiset.sum_cons, Pi.add_apply]; exact Nat.le_add_right _ _
              rw [hYsum] at hle
              exact hle.trans (mem_box_iff.1 hzbox i)
            let YS := Y.filter fun y ↦ decide (y ∈ box d (t / K ^ 5))
            let YL := Y.filter fun y ↦ !decide (y ∈ box d (t / K ^ 5))
            have hsplit : Y = YS + YL := by
              symm
              simpa [YS, YL] using
                Multiset.filter_add_not (fun y ↦ decide (y ∈ box d (t / K ^ 5))) Y
            have hYS_mem : YS.sum ∈ unboundedSubsetSums (X_S : Multiset (Fin d → ℕ)) :=
              multiset_sum_mem_unbounded fun y hy ↦ by
                have hy1 := Multiset.mem_filter.1 hy
                exact List.mem_filter.2 ⟨hYX y hy1.1, hy1.2⟩
            obtain ⟨L, hL⟩ := Quotient.exists_rep YL
            have hL_sum : L.sum = YL.sum := by
              rw [← hL]; rfl
            refine ⟨YS.sum, hYS_mem, L, ?_, ?_⟩
            · intro y hy
              have hyYL : y ∈ YL := by rw [← hL]; exact hy
              have hy1 := Multiset.mem_filter.1 hyYL
              refine List.mem_filter.2 ⟨hYX y hy1.1, decide_eq_true ⟨hY_box y hy1.1, ?_⟩⟩
              intro hsm
              have htrue : decide (y ∈ box d (t / K ^ 5)) = true := decide_eq_true hsm
              simp [htrue] at hy1
            · rw [← hYsum, hsplit, Multiset.sum_add, hL_sum]
          obtain ⟨s_S, hsS, L, hLXL, rfl⟩ := hdecomp
          have hsS_box : s_S ∈ box d t := mem_box_iff.2 fun i ↦
            (Nat.le_add_right _ _).trans (mem_box_iff.1 hzbox i)
          have hsS_mem : s_S ∈ Z_small := by
            rw [hZ_small_eq]
            exact mem_unboundedSubsetSumsUpTo_iff.2 ⟨hsS, hsS_box⟩
          -- Bound `L.length ≤ K ^ 5 * d`
          have hL_len : L.length ≤ K ^ 5 * d := by
            have hitem : ∀ y ∈ L, t / K ^ 5 + 1 ≤ ∑ i : Fin d, y i := by
              intro y hy
              have hnot : y ∉ box d (t / K ^ 5) :=
                (of_decide_eq_true (List.mem_filter.1 (hLXL y hy)).2).2
              have hex_i : ∃ i : Fin d, t / K ^ 5 < y i := by
                by_contra h
                push Not at h
                exact hnot (mem_box_iff.2 h)
              obtain ⟨i, hi⟩ := hex_i
              exact hi.trans_le
                (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
            have hsum_L : L.length * (t / K ^ 5 + 1) ≤ ∑ i : Fin d, L.sum i := by
              have haux : ∀ L' : List (Fin d → ℕ),
                  (∀ y ∈ L', t / K ^ 5 + 1 ≤ ∑ i : Fin d, y i) →
                  L'.length * (t / K ^ 5 + 1) ≤ ∑ i : Fin d, L'.sum i := by
                intro L'
                induction L' with
                | nil => intro _; simp
                | cons y ys ihL =>
                  intro hitem'
                  simp only [List.length_cons, List.sum_cons, Pi.add_apply, Finset.sum_add_distrib,
                    Nat.add_mul, one_mul]
                  have h1 := hitem' y (List.mem_cons_self ..)
                  have h2 := ihL fun w hw ↦ hitem' w (List.mem_cons_of_mem y hw)
                  omega
              exact haux L hitem
            have hsum_le_dt : ∑ i : Fin d, L.sum i ≤ d * t := by
              calc
                ∑ i : Fin d, L.sum i ≤ ∑ _i : Fin d, t := Finset.sum_le_sum fun i _ ↦
                  (Nat.le_add_left _ _).trans (mem_box_iff.1 hzbox i)
                _ = d * t := by simp
            have hK5_pos : 0 < K ^ 5 := pow_pos (by have := unboundedK_ge_four d t; omega) 5
            have hdiv : t < (t / K ^ 5 + 1) * K ^ 5 := by
              have := Nat.lt_div_mul_add (a := t) (b := K ^ 5) hK5_pos
              nlinarith
            have hmul : L.length * (t / K ^ 5 + 1) * K ^ 5 ≤ d * t * K ^ 5 :=
              Nat.mul_le_mul_right _ (hsum_L.trans hsum_le_dt)
            have hmul2 : d * t * K ^ 5 ≤ d * ((t / K ^ 5 + 1) * K ^ 5) * K ^ 5 :=
              Nat.mul_le_mul_right _ (Nat.mul_le_mul_left d hdiv.le)
            have hpos : 0 < (t / K ^ 5 + 1) * K ^ 5 := by positivity
            have hcmp : L.length * ((t / K ^ 5 + 1) * K ^ 5) ≤
                (K ^ 5 * d) * ((t / K ^ 5 + 1) * K ^ 5) := by
              have hrew1 : L.length * ((t / K ^ 5 + 1) * K ^ 5) =
                  L.length * (t / K ^ 5 + 1) * K ^ 5 := by ring
              have hrew2 : (K ^ 5 * d) * ((t / K ^ 5 + 1) * K ^ 5) =
                  d * ((t / K ^ 5 + 1) * K ^ 5) * K ^ 5 := by ring
              rw [hrew1, hrew2]; exact hmul.trans hmul2
            exact Nat.le_of_mul_le_mul_right hcmp hpos
          exact hloop.2.1 s_S hsS_mem L hL_len
            (fun y hy ↦ Finset.mem_insert_of_mem (List.mem_toFinset.2 (hLXL y hy)))
            hzbox (Finset.mem_insert_self ..)

/-! ### Running-time analysis: Theorem 5.1 (`thm:unbounded-high-dim`) and Theorem 1.2 -/

/-- Explicit constant for the deterministic Theorem 5.1 running-time bound. -/
@[expose]
noncomputable def unboundedDetConst (d : ℕ) (C_conv : ℝ) : ℝ :=
  (6 * (d : ℝ) + 6) * ((102 * (d : ℝ) + 8) ^ 5 * (detPrefixConst d C_conv + C_conv + 1) +
    (2 : ℝ) ^ d + 16)

private theorem largeRepeatLoop_cost_le {d : ℕ} {C_conv : ℝ} (hC : 0 ≤ C_conv) (p : ℕ)
    {B Z S : Finset (Fin d → ℕ)} {t n : ℕ}
    (hB : B ⊆ box d t) (hZ : Z ⊆ S) (hSbox : S ⊆ box d t)
    (hclosed : ∀ A, A ⊆ S → (A + B) ∩ box d t ⊆ S)
    (hBn : B.card ≤ n + 1) :
    ∀ m : ℕ,
      (largeRepeatLoop C_conv p B t Z m).1 ⊆ S ∧
      (largeRepeatLoop C_conv p B t Z m).2 ≤
        (m : ℝ) * detPrefixConst d C_conv *
          ((n : ℝ) + 3 * ((S.card : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
          (Real.log ((t : ℝ) + 2) + 1) ^ (p + 2 * d) := by
  intro m
  induction m with
  | zero => exact ⟨hZ, by simp [largeRepeatLoop]⟩
  | succ m ih =>
    obtain ⟨ih_sub, ih_cost⟩ := ih
    simp only [largeRepeatLoop]
    have hdet := prefixSumset_det_theorem d C_conv hC p
      (largeRepeatLoop C_conv p B t Z m).1 B t (ih_sub.trans hSbox) hB
    rw [hdet.1, Option.getD_some]
    have hnext_sub : ((largeRepeatLoop C_conv p B t Z m).1 + B) ∩ box d t ⊆ S :=
      hclosed _ ih_sub
    refine ⟨hnext_sub, ?_⟩
    have hphi : prefixPhi d (largeRepeatLoop C_conv p B t Z m).1.card B.card
          (((largeRepeatLoop C_conv p B t Z m).1 + B) ∩ box d t).card ≤
        (n : ℝ) + 3 * ((S.card : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) := by
      have h1 := prefixPhi_mono (k := d) (Finset.card_le_card ih_sub) hBn
        (Finset.card_le_card hnext_sub)
      exact h1.trans (prefixPhi_large_step_le d S.card n n le_rfl)
    have hdp_nn : 0 ≤ detPrefixConst d C_conv :=
      le_trans zero_le_one (detPrefixConst_ge_one d C_conv)
    have hlog_nn : 0 ≤ (Real.log ((t : ℝ) + 2) + 1) ^ (p + 2 * d) :=
      pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (t : ℝ) + 2 by
        linarith [Nat.cast_nonneg (α := ℝ) t])]) _
    have hstep : (prefixSumsetDetExec d C_conv p (largeRepeatLoop C_conv p B t Z m).1 B t).2 ≤
        detPrefixConst d C_conv *
          ((n : ℝ) + 3 * ((S.card : ℝ) + 1) * ((n : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
          (Real.log ((t : ℝ) + 2) + 1) ^ (p + 2 * d) :=
      hdet.2.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hphi hdp_nn) hlog_nn)
    push_cast
    linarith

private def unboundedDepth (t : ℕ) : ℕ :=
  if t = 0 then 1 else Nat.log 2 t + 2

private theorem unboundedDepth_pos (t : ℕ) : 1 ≤ unboundedDepth t := by
  unfold unboundedDepth; split_ifs <;> omega

private theorem unboundedDepth_drop {t t' : ℕ} (ht : 2 ≤ t) (ht' : t' ≤ t / 2) :
    unboundedDepth t' + 1 ≤ unboundedDepth t := by
  unfold unboundedDepth
  have ht0 : t ≠ 0 := by omega
  simp only [ht0, ↓reduceIte]
  by_cases ht'0 : t' = 0
  · simp only [ht'0, ↓reduceIte]
    have h1 : 1 ≤ Nat.log 2 t := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  · simp only [ht'0, ↓reduceIte]
    have hpow : 2 ^ (Nat.log 2 t' + 1) ≤ t := by
      rw [pow_succ']
      have hle := Nat.pow_log_le_self 2 ht'0
      omega
    have hlog : Nat.log 2 t' + 1 ≤ Nat.log 2 t :=
      Nat.le_log_of_pow_le (by norm_num) hpow
    omega

private theorem unboundedDepth_le_two_mul_log (t : ℕ) :
    (unboundedDepth t : ℝ) ≤ 2 * (Real.log ((t : ℝ) + 2) + 1) := by
  have hlog2 := natLog2_le_two_mul_realLog t
  have hlog_nn : 0 ≤ Real.log ((t : ℝ) + 2) :=
    Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
  unfold unboundedDepth
  split_ifs with ht0
  · push_cast; linarith
  · have hmono : Nat.log 2 t ≤ Nat.log 2 (t + 2) := Nat.log_mono_right (by omega)
    have hmono_r : (Nat.log 2 t : ℝ) ≤ (Nat.log 2 (t + 2) : ℝ) := Nat.cast_le.2 hmono
    push_cast; linarith

private theorem real_exp_one_le_three : Real.exp 1 ≤ 3 := by
  have h1 : (7 / 8 : ℝ) ≤ (Real.exp ((1 : ℝ) / 8))⁻¹ := by
    rw [← Real.exp_neg]
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 8)]
  have h2 : Real.exp ((1 : ℝ) / 8) ≤ 8 / 7 := by
    have hpos : 0 < Real.exp ((1 : ℝ) / 8) := Real.exp_pos _
    have hmul := mul_le_mul_of_nonneg_right h1 hpos.le
    rw [inv_mul_cancel₀ hpos.ne'] at hmul
    linarith
  have h3 : (Real.exp ((1 : ℝ) / 8)) ^ 8 ≤ (8 / 7 : ℝ) ^ 8 :=
    pow_le_pow_left₀ (Real.exp_pos _).le h2 8
  rw [← Real.exp_nat_mul] at h3
  norm_num at h3
  linarith

private theorem unbounded_level_combine {d p : ℕ}
    {C_conv dp Q Llog c_filt c_conv c_clip c_large : ℝ}
    (hC : 0 ≤ C_conv) (hdp : 0 ≤ dp) (hQ : 0 ≤ Q) (hLlog1 : 1 ≤ Llog)
    (hfilt : c_filt ≤ 2 * Q)
    (hconv : c_conv ≤ (102 * (d : ℝ) + 8) * (4 * C_conv) * Q * Llog ^ (p + 1))
    (hclip : c_clip ≤ 4 * Q)
    (hlarge : c_large ≤ (3 * (d : ℝ)) * (102 * (d : ℝ) + 8) ^ 5 * dp * Q * Llog ^ (p + 2 * d + 5)) :
    c_filt + c_conv + c_clip + c_large ≤
      ((3 * (d : ℝ) + 3) * (102 * (d : ℝ) + 8) ^ 5 * (dp + C_conv + 1) + (2 : ℝ) ^ d + 16) *
        Q * Llog ^ (p + 2 * d + 5) := by
  set B : ℝ := 102 * (d : ℝ) + 8
  set P : ℝ := Llog ^ (p + 2 * d + 5)
  have hB8 : (8 : ℝ) ≤ B := by dsimp only [B]; linarith [Nat.cast_nonneg (α := ℝ) d]
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ hLlog1
  have hpow1 : Llog ^ (p + 1) ≤ P := pow_le_pow_right₀ hLlog1 (by omega)
  have hB4 : (4 : ℝ) ≤ 3 * B ^ 4 := by
    have : (8 : ℝ) ^ 4 ≤ B ^ 4 := pow_le_pow_left₀ (by norm_num) hB8 4
    nlinarith
  have hc1 : B * 4 ≤ 3 * B ^ 5 := by
    have : B * 4 ≤ B * (3 * B ^ 4) := mul_le_mul_of_nonneg_left hB4 (by linarith)
    linarith [show B * (3 * B ^ 4) = 3 * B ^ 5 by ring]
  have hconv' : c_conv ≤ 3 * B ^ 5 * C_conv * Q * P := by
    refine hconv.trans ?_
    calc
      B * (4 * C_conv) * Q * Llog ^ (p + 1)
        = (B * 4) * (C_conv * Q * Llog ^ (p + 1)) := by ring
      _ ≤ (3 * B ^ 5) * (C_conv * Q * P) :=
          mul_le_mul hc1 (mul_le_mul_of_nonneg_left hpow1 (by positivity))
            (by positivity) (by positivity)
      _ = 3 * B ^ 5 * C_conv * Q * P := by ring
  have hfc : c_filt + c_clip ≤ 16 * Q * P := by
    have h1 : c_filt + c_clip ≤ 6 * Q := by linarith
    have h2 : 6 * Q ≤ 16 * Q * P := by nlinarith
    exact h1.trans h2
  have hcomb : 16 + 3 * B ^ 5 * C_conv + 3 * (d : ℝ) * B ^ 5 * dp ≤
      (3 * (d : ℝ) + 3) * B ^ 5 * (dp + C_conv + 1) + (2 : ℝ) ^ d + 16 := by
    have hdiff : (3 * (d : ℝ) + 3) * B ^ 5 * (dp + C_conv + 1) -
        (3 * B ^ 5 * C_conv + 3 * (d : ℝ) * B ^ 5 * dp) =
        B ^ 5 * (3 * dp + 3 * (d : ℝ) * C_conv + 3 * (d : ℝ) + 3) := by ring
    have hpos : 0 ≤ B ^ 5 * (3 * dp + 3 * (d : ℝ) * C_conv + 3 * (d : ℝ) + 3) := by positivity
    have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    linarith
  have hmul := mul_le_mul_of_nonneg_right hcomb (show 0 ≤ Q * P by positivity)
  linarith [show (16 + 3 * B ^ 5 * C_conv + 3 * (d : ℝ) * B ^ 5 * dp) * (Q * P) =
    16 * Q * P + 3 * B ^ 5 * C_conv * Q * P + 3 * (d : ℝ) * B ^ 5 * dp * Q * P by ring,
    show ((3 * (d : ℝ) + 3) * B ^ 5 * (dp + C_conv + 1) + (2 : ℝ) ^ d + 16) * (Q * P) =
    ((3 * (d : ℝ) + 3) * B ^ 5 * (dp + C_conv + 1) + (2 : ℝ) ^ d + 16) * Q * P by ring]

private theorem fastUnboundedRec_cost_aux (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv) (p : ℕ)
    (X : List (Fin d → ℕ)) (t : ℕ) :
    let S := unboundedSubsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
    let stepConst := (3 * (d : ℝ) + 3) * (102 * (d : ℝ) + 8) ^ 5 *
      (detPrefixConst d C_conv + C_conv + 1) + (2 : ℝ) ^ d + 16
    (fastUnboundedRec d C_conv p X t).2 ≤
      (unboundedDepth t : ℝ) * stepConst *
        ((X.length : ℝ) + ((S.card : ℝ) + 1) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
        (Real.log ((t : ℝ) + 2) + 1) ^ (p + 2 * d + 5) := by
  induction t using Nat.strong_induction_on generalizing X with
  | ind t ih =>
    dsimp only
    set S := unboundedSubsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
    set stepConst : ℝ := (3 * (d : ℝ) + 3) * (102 * (d : ℝ) + 8) ^ 5 *
      (detPrefixConst d C_conv + C_conv + 1) + (2 : ℝ) ^ d + 16
    set Q : ℝ := (X.length : ℝ) +
      ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))
    set Llog : ℝ := Real.log ((t : ℝ) + 2) + 1
    have hlog_nn : 0 ≤ Real.log ((t : ℝ) + 2) :=
      Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hLlog1 : 1 ≤ Llog := by dsimp only [Llog]; linarith
    have hp_nn_exp : 0 ≤ 1 - 1 / ((d : ℝ) + 1) := by
      have : 1 / ((d : ℝ) + 1) ≤ 1 :=
        div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) d]) (by positivity)
      linarith
    have hXpow1 : (1 : ℝ) ≤ ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
      Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) X.length]) hp_nn_exp
    have hS1_le_Q : (S.card : ℝ) + 1 ≤ Q := by
      dsimp only [Q]
      have h1 : (S.card : ℝ) + 1 ≤ ((S.card : ℝ) + 1) *
          ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
        le_mul_of_one_le_right (by positivity) hXpow1
      linarith [Nat.cast_nonneg (α := ℝ) X.length]
    have hQ1 : 1 ≤ Q := by linarith [Nat.cast_nonneg (α := ℝ) S.card]
    have hdp_nn : 0 ≤ detPrefixConst d C_conv :=
      le_trans zero_le_one (detPrefixConst_ge_one d C_conv)
    have hsc_ge : (2 : ℝ) ^ d + 16 ≤ stepConst := by
      dsimp only [stepConst]
      have : 0 ≤ (3 * (d : ℝ) + 3) * (102 * (d : ℝ) + 8) ^ 5 *
          (detPrefixConst d C_conv + C_conv + 1) := by positivity
      linarith
    have hlogt1 : (1 : ℝ) ≤ (unboundedDepth t : ℝ) := by
      exact_mod_cast unboundedDepth_pos t
    have hLpow1 : 1 ≤ Llog ^ (p + 2 * d + 5) := one_le_pow₀ hLlog1
    rw [fastUnboundedRec]
    by_cases ht0 : t = 0
    · simp only [ht0, ↓reduceIte]
      have h1 : (1 : ℝ) ≤ stepConst := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ d := one_le_pow₀ (by norm_num)
        linarith
      rw [ht0] at hlogt1
      have h2 := one_le_mul_of_one_le_of_one_le hlogt1 h1
      have h3 := one_le_mul_of_one_le_of_one_le h2 hQ1
      exact one_le_mul_of_one_le_of_one_le h3 hLpow1
    · simp only [ht0, ↓reduceIte]
      by_cases ht1 : t = 1
      · simp only [ht1, ↓reduceIte]
        set X1 := (X.filter fun x ↦ decide (x ∈ box d 1)).toFinset.toList
        have hbell := bellmanAlg_cost_le d (detConvCost C_conv p) X1 1
        have hX1_sub_box : (X.filter fun x ↦ decide (x ∈ box d 1)).toFinset ⊆ box d 1 := by
          intro x hx
          exact of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hx)).2
        have hX1_len : X1.length ≤ 2 ^ d := by
          have h1 : X1.length = (X.filter fun x ↦ decide (x ∈ box d 1)).toFinset.card :=
            Finset.length_toList _
          rw [h1]
          exact (Finset.card_le_card hX1_sub_box).trans_eq (by simp [card_box])
        have hS1_eq : subsetSumsUpTo d (X1 : Multiset (Fin d → ℕ)) 1 = S := by
          have h := unboundedSubsetSumsUpTo_one_eq_subsetSums d X
          dsimp only at h
          dsimp only [S]
          rw [ht1]
          exact h
        rw [hS1_eq] at hbell
        have hbell_le : (((S.card + 1) * X1.length : ℕ) : ℝ) ≤
            (2 : ℝ) ^ d * Q := by
          have h1 : ((X1.length : ℕ) : ℝ) ≤ (2 : ℝ) ^ d := by exact_mod_cast hX1_len
          push_cast
          calc
            ((S.card : ℝ) + 1) * (X1.length : ℝ) ≤ Q * (2 : ℝ) ^ d :=
              mul_le_mul hS1_le_Q h1 (Nat.cast_nonneg _) (by linarith)
            _ = (2 : ℝ) ^ d * Q := mul_comm _ _
        have hX1_le : ((X.length + 1 : ℕ) : ℝ) ≤ 2 * Q := by
          push_cast
          have : (X.length : ℝ) ≤ Q := by
            dsimp only [Q]; linarith [show (0 : ℝ) ≤ ((S.card : ℝ) + 1) *
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) by positivity]
          linarith
        have htot : ((X.length + 1 : ℕ) : ℝ) +
            costProg (sumsetWeightOf (detConvCost C_conv p)) (bellmanAlg d X1 1) ≤
            stepConst * Q := by
          have hsum : ((X.length + 1 : ℕ) : ℝ) + (((S.card + 1) * X1.length : ℕ) : ℝ) ≤
              ((2 : ℝ) ^ d + 2) * Q := by linarith
          refine (add_le_add le_rfl hbell).trans (hsum.trans ?_)
          exact mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        have hscale : stepConst * Q ≤
            (unboundedDepth t : ℝ) * stepConst * Q * Llog ^ (p + 2 * d + 5) := by
          have hsc_nn : 0 ≤ stepConst := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
            linarith
          have h1 : stepConst * Q ≤ (unboundedDepth t : ℝ) * (stepConst * Q) :=
            le_mul_of_one_le_left (by positivity) hlogt1
          have h2 : (unboundedDepth t : ℝ) * (stepConst * Q) ≤
              (unboundedDepth t : ℝ) * (stepConst * Q) * Llog ^ (p + 2 * d + 5) :=
            le_mul_of_one_le_right (by positivity) hLpow1
          linarith [show (unboundedDepth t : ℝ) * (stepConst * Q) * Llog ^ (p + 2 * d + 5) =
            (unboundedDepth t : ℝ) * stepConst * Q * Llog ^ (p + 2 * d + 5) by ring]
        rw [ht1] at hscale
        exact htot.trans hscale
      · simp only [ht1, ↓reduceIte]
        set K := unboundedK d t
        set X_S := X.filter fun x ↦ decide (x ∈ box d (t / K ^ 5))
        set X_L := X.filter fun x ↦ decide (x ∈ box d t ∧ x ∉ box d (t / K ^ 5))
        set t' := smallTarget K t
        have ht'_le_half : t' ≤ t / 2 := smallTarget_unboundedK_le_half d t
        have ht'_lt : t' < t := by omega
        -- Bound recursive call cost using IH
        have hrec_ih := ih t' ht'_lt X_S
        have hlog_drop : unboundedDepth t' + 1 ≤ unboundedDepth t :=
          unboundedDepth_drop (by omega) ht'_le_half
        -- Bound `Z₀`, `convRes`, `clipCost`, `largeRes`
        have hXS_len : X_S.length ≤ X.length := List.length_filter_le _ _
        have hXS_le_X : (X_S : Multiset (Fin d → ℕ)) ≤ (X : Multiset (Fin d → ℕ)) :=
          Multiset.coe_le.2 (List.filter_sublist.subperm)
        have hS'_sub : unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t' ⊆ S :=
          (unboundedSubsetSumsUpTo_mono hXS_le_X).trans
            (unboundedSubsetSumsUpTo_mono_target ht'_lt.le)
        have hQ'_le : (X_S.length : ℝ) +
            (((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t').card : ℝ) + 1) *
              ((X_S.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤ Q := by
          have h1 : (X_S.length : ℝ) ≤ (X.length : ℝ) := Nat.cast_le.2 hXS_len
          have h2 : ((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t').card : ℝ) + 1 ≤
              (S.card : ℝ) + 1 := by
            have := Nat.cast_le (α := ℝ).2 (Finset.card_le_card hS'_sub); linarith
          have h3 : ((X_S.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) :=
            Real.rpow_le_rpow (by positivity) (by linarith) hp_nn_exp
          dsimp only [Q]
          linarith [mul_le_mul h2 h3 (by positivity) (by positivity)]
        have hL'_le : Real.log ((t' : ℝ) + 2) + 1 ≤ Llog := by
          dsimp only [Llog]
          linarith [Real.log_le_log (by positivity) (show (t' : ℝ) + 2 ≤ (t : ℝ) + 2 by
            have := Nat.cast_le (α := ℝ).2 ht'_lt.le; linarith)]
        have hLpow'_le : (Real.log ((t' : ℝ) + 2) + 1) ^ (p + 2 * d + 5) ≤
            Llog ^ (p + 2 * d + 5) :=
          pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (t' : ℝ) + 2 by
            linarith [Nat.cast_nonneg (α := ℝ) t'])]) hL'_le _
        have hrec_le : (fastUnboundedRec d C_conv p X_S t').2 ≤
            ((unboundedDepth t - 1 : ℕ) : ℝ) * stepConst * Q * Llog ^ (p + 2 * d + 5) := by
          have hsc_nn : 0 ≤ stepConst := by
            have : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
            linarith
          have hlog_r : (unboundedDepth t' : ℝ) ≤ ((unboundedDepth t - 1 : ℕ) : ℝ) :=
            Nat.cast_le.2 (by omega)
          refine hrec_ih.trans ?_
          have h1 : (unboundedDepth t' : ℝ) * stepConst ≤
              ((unboundedDepth t - 1 : ℕ) : ℝ) * stepConst :=
            mul_le_mul_of_nonneg_right hlog_r hsc_nn
          have h1_nn : 0 ≤ ((unboundedDepth t - 1 : ℕ) : ℝ) * stepConst :=
            mul_nonneg (Nat.cast_nonneg _) hsc_nn
          have hQ_nn : 0 ≤ Q := by linarith
          have hL'_nn : 0 ≤ (Real.log ((t' : ℝ) + 2) + 1) ^ (p + 2 * d + 5) :=
            pow_nonneg (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (t' : ℝ) + 2 by
              linarith [Nat.cast_nonneg (α := ℝ) t'])]) _
          exact mul_le_mul (mul_le_mul h1 hQ'_le (by positivity) h1_nn) hLpow'_le hL'_nn
            (mul_nonneg h1_nn hQ_nn)
        -- Now bound this level's work (`≤ stepConst * Q * Llog ^ (p + 2 * d + 5)`)
        have hZ₀_eq : (fastUnboundedRec d C_conv p X_S t').1 =
            unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t' :=
          fastUnboundedRec_correct d C_conv hC p X_S t'
        have hK4 : 4 ≤ K := unboundedK_ge_four d t
        have hcard_kfold : ((∑ _k : Fin K, unboundedSubsetSumsUpTo d
              (X_S : Multiset (Fin d → ℕ)) t').card : ℝ) ≤ 3 * (S.card : ℝ) := by
          have h1 := card_k_fold_unbounded_le (d := d) (by omega : 2 ≤ K)
            (X_S : Multiset (Fin d → ℕ)) t
          have hSxs_le : (unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card ≤ S.card :=
            Finset.card_le_card (unboundedSubsetSumsUpTo_mono hXS_le_X)
          have hS_pos : (0 : ℝ) < (S.card : ℝ) :=
            Nat.cast_pos.2 (unboundedSubsetSumsUpTo_nonempty ..).card_pos
          have h2 : ((unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) ^
              (1 + 1 / ((K - 1 : ℕ) : ℝ)) ≤ (S.card : ℝ) ^ (1 + 1 / ((K - 1 : ℕ) : ℝ)) :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) (Nat.cast_le.2 hSxs_le) (by positivity)
          have hlogS_le : Real.log (S.card : ℝ) ≤ ((K - 1 : ℕ) : ℝ) := by
            have hb := unboundedK_log_bound d t (X : Multiset (Fin d → ℕ))
            have hld : 0 ≤ Real.log ((d : ℝ) + 1) :=
              Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) d])
            rw [Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
            linarith
          have hKm1_pos : (0 : ℝ) < ((K - 1 : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
          have hS_rpow : (S.card : ℝ) ^ (1 / ((K - 1 : ℕ) : ℝ)) ≤ Real.exp 1 := by
            rw [Real.rpow_def_of_pos hS_pos]
            refine Real.exp_le_exp.2 ?_
            have : Real.log (S.card : ℝ) / ((K - 1 : ℕ) : ℝ) ≤ 1 :=
              (div_le_one hKm1_pos).2 hlogS_le
            linarith [show Real.log (S.card : ℝ) * (1 / ((K - 1 : ℕ) : ℝ)) =
              Real.log (S.card : ℝ) / ((K - 1 : ℕ) : ℝ) by ring]
          have hexp_le3 : Real.exp 1 ≤ 3 := real_exp_one_le_three
          calc
            ((∑ _k : Fin K, unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t').card : ℝ)
              ≤ (S.card : ℝ) ^ (1 + 1 / ((K - 1 : ℕ) : ℝ)) := h1.trans h2
            _ = (S.card : ℝ) * (S.card : ℝ) ^ (1 / ((K - 1 : ℕ) : ℝ)) := by
                rw [Real.rpow_add hS_pos, Real.rpow_one]
            _ ≤ (S.card : ℝ) * Real.exp 1 := mul_le_mul_of_nonneg_left hS_rpow hS_pos.le
            _ ≤ (S.card : ℝ) * 3 := mul_le_mul_of_nonneg_left hexp_le3 hS_pos.le
            _ = 3 * (S.card : ℝ) := mul_comm _ _
        -- Bound `kFoldConvLoop` cost and `clipCost`
        have hK_le : (K : ℝ) ≤ (102 * (d : ℝ) + 8) * Llog := unboundedK_real_le d t
        have hconv_cost : (kFoldConvLoop C_conv p
              (fastUnboundedRec d C_conv p X_S t').1 t K).2 ≤
            (102 * (d : ℝ) + 8) * (4 * C_conv) * Q * Llog ^ (p + 1) := by
          rw [hZ₀_eq]
          have h1 := kFoldConvLoop_snd_le hC p
            (unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t')
            (zero_mem_unboundedSubsetSumsUpTo ..) t K K le_rfl
          have hlog_pow : (Real.log ((t : ℝ) + 2)) ^ p ≤ Llog ^ p :=
            pow_le_pow_left₀ hlog_nn (by dsimp only [Llog]; linarith) p
          have hcard4 : ((((∑ _k : Fin K, unboundedSubsetSumsUpTo d
                (X_S : Multiset (Fin d → ℕ)) t').card + 1 : ℕ) : ℝ)) ≤ 4 * Q := by
            push_cast; linarith
          have hmul1 : (K : ℝ) * C_conv ≤ (102 * (d : ℝ) + 8) * Llog * C_conv :=
            mul_le_mul_of_nonneg_right hK_le hC
          calc
            (kFoldConvLoop C_conv p _ t K).2
              ≤ ((K : ℝ) * C_conv) *
                  ((((∑ _k : Fin K, unboundedSubsetSumsUpTo d
                    (X_S : Multiset (Fin d → ℕ)) t').card + 1 : ℕ) : ℝ)) *
                  (Real.log ((t : ℝ) + 2)) ^ p := h1
            _ ≤ ((102 * (d : ℝ) + 8) * Llog * C_conv) * (4 * Q) * Llog ^ p :=
                mul_le_mul (mul_le_mul hmul1 hcard4 (Nat.cast_nonneg _) (by positivity))
                  hlog_pow (by positivity) (by positivity)
            _ = (102 * (d : ℝ) + 8) * (4 * C_conv) * Q * (Llog ^ p * Llog) := by ring
            _ = (102 * (d : ℝ) + 8) * (4 * C_conv) * Q * Llog ^ (p + 1) := by rw [pow_succ]
        have hclip_le : ((((kFoldConvLoop C_conv p
              (fastUnboundedRec d C_conv p X_S t').1 t K).1.card + 1 : ℕ) : ℝ)) ≤ 4 * Q := by
          rw [kFoldConvLoop_fst, hZ₀_eq]; push_cast; linarith
        -- Bound `largeRepeatLoop` cost
        set Z_small := (kFoldConvLoop C_conv p (fastUnboundedRec d C_conv p X_S t').1 t K).1 ∩
          box d t
        set B_L := insert (0 : Fin d → ℕ) X_L.toFinset
        have hBL_box : B_L ⊆ box d t := by
          intro x hx
          rcases Finset.mem_insert.1 hx with rfl | hx'
          · exact zero_mem_box d t
          · exact (of_decide_eq_true (List.mem_filter.1 (List.mem_toFinset.1 hx')).2).1
        have hBL_card : B_L.card ≤ X.length + 1 :=
          (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((List.toFinset_card_le X_L).trans (List.length_filter_le _ _)) 1)
        have hZsmall_sub : Z_small ⊆ S := by
          intro z hz
          obtain ⟨hsum, hbox⟩ := Finset.mem_inter.1 hz
          rw [kFoldConvLoop_fst, hZ₀_eq] at hsum
          have hmem : z ∈ unboundedSubsetSumsUpTo d (X_S : Multiset (Fin d → ℕ)) t := by
            have h1 := (unbounded_smallItems_claim (by omega : 1 ≤ K) X_S
              (fun x hx ↦ of_decide_eq_true (List.mem_filter.1 hx).2) (by
                have hb := unboundedK_log_bound d t (X_S : Multiset (Fin d → ℕ))
                by_cases hd0 : d = 0
                · subst hd0; simp
                · have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.2 (Nat.pos_of_ne_zero hd0)
                  have hSp : (0 : ℝ) < ((unboundedSubsetSumsUpTo d
                      (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) :=
                    Nat.cast_pos.2 (unboundedSubsetSumsUpTo_nonempty ..).card_pos
                  have hld : Real.log (d : ℝ) ≤ Real.log ((d : ℝ) + 1) :=
                    Real.log_le_log hd_pos (by linarith)
                  have hprod : ((unboundedSubsetSumsUpTo d
                      (X_S : Multiset (Fin d → ℕ)) t).card : ℝ) * (d : ℝ) < Real.exp (K : ℝ) := by
                    rw [← Real.log_lt_iff_lt_exp (mul_pos hSp hd_pos),
                      Real.log_mul hSp.ne' hd_pos.ne']
                    linarith
                  have h2 := mul_lt_mul_of_pos_left hprod (Real.exp_pos (-(K : ℝ)))
                  rwa [← Real.exp_add, neg_add_cancel, Real.exp_zero, ← mul_assoc] at h2))
            rw [← h1]; exact Finset.mem_inter.2 ⟨hsum, hbox⟩
          exact unboundedSubsetSumsUpTo_mono hXS_le_X hmem
        have hclosed : ∀ A, A ⊆ S → (A + B_L) ∩ box d t ⊆ S := by
          intro A hAS z hz
          obtain ⟨hadd, hbox⟩ := Finset.mem_inter.1 hz
          obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.1 hadd
          refine mem_unboundedSubsetSumsUpTo_iff.2 ⟨mem_unboundedSubsetSums_iff.2
            (AddSubmonoid.add_mem _
              (mem_unboundedSubsetSums_iff.1 (mem_unboundedSubsetSumsUpTo_iff.1 (hAS ha)).1) ?_),
            hbox⟩
          rcases Finset.mem_insert.1 hb with rfl | hb'
          · exact AddSubmonoid.zero_mem _
          · exact AddSubmonoid.subset_closure
              (List.mem_filter.1 (List.mem_toFinset.1 hb')).1
        have hlarge := (largeRepeatLoop_cost_le hC p hBL_box hZsmall_sub
          (unboundedSubsetSumsUpTo_subset_box ..) hclosed hBL_card (K ^ 5 * d)).2
        have hK5d : ((K ^ 5 * d : ℕ) : ℝ) ≤
            (d : ℝ) * (102 * (d : ℝ) + 8) ^ 5 * Llog ^ 5 := by
          have h1 : (K : ℝ) ^ 5 ≤ ((102 * (d : ℝ) + 8) * Llog) ^ 5 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hK_le 5
          push_cast
          calc
            (K : ℝ) ^ 5 * (d : ℝ) ≤ ((102 * (d : ℝ) + 8) * Llog) ^ 5 * (d : ℝ) :=
              mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
            _ = (d : ℝ) * (102 * (d : ℝ) + 8) ^ 5 * Llog ^ 5 := by rw [mul_pow]; ring
        have h3Q : (X.length : ℝ) + 3 * ((S.card : ℝ) + 1) *
            ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) ≤ 3 * Q := by
          dsimp only [Q]; linarith [Nat.cast_nonneg (α := ℝ) X.length]
        have hlarge_le : (largeRepeatLoop C_conv p B_L t Z_small (K ^ 5 * d)).2 ≤
            (3 * (d : ℝ)) * (102 * (d : ℝ) + 8) ^ 5 * detPrefixConst d C_conv * Q *
              Llog ^ (p + 2 * d + 5) := by
          refine hlarge.trans ?_
          calc
            ((K ^ 5 * d : ℕ) : ℝ) * detPrefixConst d C_conv *
                ((X.length : ℝ) + 3 * ((S.card : ℝ) + 1) *
                  ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) * Llog ^ (p + 2 * d)
              ≤ ((d : ℝ) * (102 * (d : ℝ) + 8) ^ 5 * Llog ^ 5) * detPrefixConst d C_conv *
                  (3 * Q) * Llog ^ (p + 2 * d) :=
                mul_le_mul_of_nonneg_right
                  (mul_le_mul (mul_le_mul_of_nonneg_right hK5d hdp_nn) h3Q
                    (by positivity) (by positivity))
                  (by positivity)
            _ = (3 * (d : ℝ)) * (102 * (d : ℝ) + 8) ^ 5 * detPrefixConst d C_conv * Q *
                  (Llog ^ (p + 2 * d) * Llog ^ 5) := by ring
            _ = _ := by rw [← pow_add]
        -- Combine this level's 4 terms ≤ `stepConst * Q * Llog ^ (p + 2 * d + 5)`
        have hfilt : ((X.length + 1 : ℕ) : ℝ) ≤ 2 * Q := by
          push_cast
          have : (X.length : ℝ) ≤ Q := by
            dsimp only [Q]; linarith [show (0 : ℝ) ≤ ((S.card : ℝ) + 1) *
              ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1)) by positivity]
          linarith
        have hlevel_le : ((X.length + 1 : ℕ) : ℝ) +
            (kFoldConvLoop C_conv p (fastUnboundedRec d C_conv p X_S t').1 t K).2 +
            ((((kFoldConvLoop C_conv p (fastUnboundedRec d C_conv p X_S t').1 t K).1.card + 1 :
              ℕ) : ℝ)) +
            (largeRepeatLoop C_conv p B_L t Z_small (K ^ 5 * d)).2 ≤
            stepConst * Q * Llog ^ (p + 2 * d + 5) :=
          unbounded_level_combine hC hdp_nn (by linarith) hLlog1 hfilt hconv_cost hclip_le hlarge_le
        rw [Nat.cast_sub (unboundedDepth_pos t), Nat.cast_one] at hrec_le
        have hcombine_depth : ((unboundedDepth t : ℝ) - 1) * stepConst * Q * Llog ^ (p + 2 * d +
          5) +
            stepConst * Q * Llog ^ (p + 2 * d + 5) =
            (unboundedDepth t : ℝ) * stepConst * Q * Llog ^ (p + 2 * d + 5) := by ring
        linarith

/-- **Theorem 5.1 (`thm:unbounded-high-dim`, `main.tex:741-768`)**:
Deterministic high-dimensional Unbounded Subset Sum algorithm (`fastUnboundedRec`) computing
`S*(X, t)` exactly in time
`O((|X| + (|S*(X, t)| + 1) * (|X| + 1)^(1 - 1/(d+1))) * (log(t + 2))^(p + 2d + 6))`. -/
theorem unbounded_highDim_theorem (d : ℕ) (C_conv : ℝ) (hC : 0 ≤ C_conv) (p : ℕ)
    (X : List (Fin d → ℕ)) (t : ℕ) :
    let res := fastUnboundedRec d C_conv p X t
    let S := unboundedSubsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
    res.1 = S ∧
    res.2 ≤ unboundedDetConst d C_conv *
      ((X.length : ℝ) + ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))) *
      (Real.log ((t : ℝ) + 2) + 1) ^ (p + 2 * d + 6) := by
  dsimp only
  refine ⟨fastUnboundedRec_correct d C_conv hC p X t, ?_⟩
  have haux := fastUnboundedRec_cost_aux d C_conv hC p X t
  dsimp only at haux
  refine haux.trans ?_
  set S := unboundedSubsetSumsUpTo d (X : Multiset (Fin d → ℕ)) t
  set Q : ℝ := (X.length : ℝ) +
    ((S.card : ℝ) + 1) * ((X.length : ℝ) + 1) ^ (1 - 1 / ((d : ℝ) + 1))
  set Llog : ℝ := Real.log ((t : ℝ) + 2) + 1
  have hlog2 : (unboundedDepth t : ℝ) ≤ 2 * Llog := unboundedDepth_le_two_mul_log t
  have hdp_nn : 0 ≤ detPrefixConst d C_conv :=
    le_trans zero_le_one (detPrefixConst_ge_one d C_conv)
  have hconst : 2 * ((3 * (d : ℝ) + 3) * (102 * (d : ℝ) + 8) ^ 5 *
        (detPrefixConst d C_conv + C_conv + 1) + (2 : ℝ) ^ d + 16) ≤
      unboundedDetConst d C_conv := by
    unfold unboundedDetConst
    have hK5 : (0 : ℝ) ≤ (102 * (d : ℝ) + 8) ^ 5 * (detPrefixConst d C_conv + C_conv + 1) := by
      positivity
    have h2d : (0 : ℝ) ≤ (2 : ℝ) ^ d := by positivity
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  have hQ_nn : 0 ≤ Q := by dsimp only [Q]; positivity
  have hLlog_nn : 0 ≤ Llog := by
    dsimp only [Llog]
    linarith [Real.log_nonneg (show (1 : ℝ) ≤ (t : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) t])]
  calc
    (unboundedDepth t : ℝ) *
        ((3 * (d : ℝ) + 3) * (102 * (d : ℝ) + 8) ^ 5 *
          (detPrefixConst d C_conv + C_conv + 1) + (2 : ℝ) ^ d + 16) * Q *
        Llog ^ (p + 2 * d + 5)
      ≤ (2 * Llog) *
          ((3 * (d : ℝ) + 3) * (102 * (d : ℝ) + 8) ^ 5 *
            (detPrefixConst d C_conv + C_conv + 1) + (2 : ℝ) ^ d + 16) * Q *
          Llog ^ (p + 2 * d + 5) :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hlog2 (by positivity)) hQ_nn) (by positivity)
    _ = (2 * ((3 * (d : ℝ) + 3) * (102 * (d : ℝ) + 8) ^ 5 *
          (detPrefixConst d C_conv + C_conv + 1) + (2 : ℝ) ^ d + 16)) * Q *
          (Llog ^ (p + 2 * d + 5) * Llog) := by ring
    _ = (2 * ((3 * (d : ℝ) + 3) * (102 * (d : ℝ) + 8) ^ 5 *
          (detPrefixConst d C_conv + C_conv + 1) + (2 : ℝ) ^ d + 16)) * Q *
          Llog ^ (p + 2 * d + 6) := by
        rw [pow_succ Llog (p + 2 * d + 5)]
    _ ≤ unboundedDetConst d C_conv * Q * Llog ^ (p + 2 * d + 6) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hconst hQ_nn) (by positivity)

/-- One-dimensional deterministic Unbounded Subset Sum algorithm (`thm:unbounded`,
`main.tex:306-308`), lifting `X : List ℕ` into dimension `1` via `vec1Equiv`. -/
noncomputable def fastUnbounded1DExec (C_conv : ℝ) (p : ℕ) (X : List ℕ) (t : ℕ) :
    Finset ℕ × ℝ :=
  let res := fastUnboundedRec 1 C_conv p (X.map vec1Equiv.symm) t
  (res.1.image vec1Equiv, res.2)

/-- **Theorem 1.2 (`thm:unbounded`, `main.tex:306-308`)**:
Deterministic 1D Unbounded Subset Sum algorithm computing `S*(X, t)` exactly in time
`O((|X| + (|S*(X, t)| + 1) * sqrt(|X| + 1)) * (log(t + 2))^(p + 8))`. -/
theorem unbounded_1d_theorem (C_conv : ℝ) (hC : 0 ≤ C_conv) (p : ℕ)
    (X : List ℕ) (t : ℕ) :
    let res := fastUnbounded1DExec C_conv p X t
    let S := unboundedSubsetSumsUpTo1D (X : Multiset ℕ) t
    res.1 = S ∧
    res.2 ≤ unboundedDetConst 1 C_conv *
      ((X.length : ℝ) + ((S.card : ℝ) + 1) * Real.sqrt ((X.length : ℝ) + 1)) *
      (Real.log ((t : ℝ) + 2) + 1) ^ (p + 8) := by
  dsimp only
  set X1 := X.map vec1Equiv.symm
  have hbase := unbounded_highDim_theorem 1 C_conv hC p X1 t
  have hS_eq : (unboundedSubsetSumsUpTo 1 (X1 : Multiset (Fin 1 → ℕ)) t).image vec1Equiv =
      unboundedSubsetSumsUpTo1D (X : Multiset ℕ) t := by
    have hcoe : (X1 : Multiset (Fin 1 → ℕ)) = (X : Multiset ℕ).map vec1Equiv.symm := by simp [X1]
    rw [hcoe]
    exact unboundedSubsetSumsUpTo_one_equiv (X : Multiset ℕ) t
  have hcard : (unboundedSubsetSumsUpTo 1 (X1 : Multiset (Fin 1 → ℕ)) t).card =
      (unboundedSubsetSumsUpTo1D (X : Multiset ℕ) t).card := by
    rw [← hS_eq]
    exact (Finset.card_image_of_injective _ vec1Equiv.injective).symm
  have hlen : X1.length = X.length := List.length_map _
  have hsqrt : ((X.length : ℝ) + 1) ^ (1 - 1 / ((1 : ℝ) + 1)) =
      Real.sqrt ((X.length : ℝ) + 1) := by
    rw [Real.sqrt_eq_rpow]; congr 1; norm_num
  refine ⟨by rw [fastUnbounded1DExec, hbase.1, hS_eq], ?_⟩
  have h2 := hbase.2
  rw [hcard, hlen] at h2
  simpa only [fastUnbounded1DExec, Nat.cast_one, hsqrt] using h2

end Papers.arxiv_2410_21942
