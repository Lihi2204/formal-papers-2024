module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wonjun Lee, Hyukjoon Kwon, Gil Young Cho,
   "Fast pseudothermalization", arXiv:2411.03974, https://arxiv.org/abs/2411.03974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Crypto.Negligible
public import Papers.arxiv_2411_03974.ConjunctionRank
public import Papers.arxiv_2411_03974.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2411_03974.CircuitCoupling
import Papers.arxiv_2411_03974.RankNegligibility

/-!
# Counterexamples to Literal Boundary Statements of Theorems 5 and 6 (`arXiv:2411.03974`, Sec. IV)

This module proves compiling counterexamples showing that two literal boundary regimes in
Section IV of *Fast pseudothermalization* (`arXiv:2411.03974`) do not achieve negligible failure
probability:

* `thm5_literal_counterexample`: at the literal boundary `t = n`, `p = n`, `m = 1`, `L = 1`
  (`main.tex:379-384`), the depth-1 Pauli-Z activation matrix on `n` distinct random `n`-bit
  strings fails to have full rank with probability `\ge 1/5` for every `n \ge 1`.
* `thm6_literal_counterexample`: at the literal regime `t = 1`, `m = \lceil \log_2 n \rceil`,
  `p = \lfloor n / m \rfloor`, `L = \lceil \alpha t / p \rceil = 1` (`main.tex:388-393`), the
  activation matrix fails to have rank `1` with probability
  `\ge 1 - 1 / \lceil \log_2 n \rceil \ge 1/2` for all `n \ge 4`, with an explicit superlogarithmic
  witness `\alpha(n) = \lceil \log_2(n + 2) \rceil^2 \le p(n)`.

The corresponding sharp repairs are proved in `Papers.arxiv_2411_03974.SignThermalization`.
-/

public section

namespace Papers.arxiv_2411_03974

open scoped BigOperators NNReal ENNReal
open Filter Cslib.Probability Matrix

private theorem rank_submatrix_col_equiv' {α β : Type*} [Fintype α] [Fintype β] {t : ℕ}
    (M : Matrix (Fin t) α (ZMod 2)) (e : β ≃ α) : (M.submatrix id e).rank = M.rank := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  change Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin (M.submatrix id e))) =
    Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin M))
  refine congrArg (fun S : Submodule (ZMod 2) (Fin t → ZMod 2) => Module.finrank (ZMod 2) S) ?_
  ext v; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨w ∘ e.symm, funext fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact (Fintype.sum_equiv e _ _ fun b => by simp).symm
  · rintro ⟨w, rfl⟩
    refine ⟨w ∘ e, funext fun i => ?_⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq, Function.comp_apply]
    exact Fintype.sum_equiv e _ _ fun b => rfl

private theorem two_le_clog_two' {n : ℕ} (hn : 4 ≤ n) : 2 ≤ Nat.clog 2 n := by
  by_contra h
  have h1 : Nat.clog 2 n ≤ 1 := by omega
  have h2 := Nat.le_pow_clog (by norm_num : 1 < 2) n
  have h3 : 2 ^ Nat.clog 2 n ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) h1
  omega

private theorem card_fullRank_sq_zmod2_le {n : ℕ} (hn : 1 ≤ n) :
    2 * (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank = n).card ≤
      (2 ^ n) ^ n := by
  classical
  let i0 : Fin n := ⟨0, by omega⟩
  let Rest := { i : Fin n // i ≠ i0 } → (Fin n → ZMod 2)
  let eSplit : Matrix (Fin n) (Fin n) (ZMod 2) ≃ (Fin n → ZMod 2) × Rest :=
    { toFun := fun M => (M i0, fun i => M i.1)
      invFun := fun p i => if h : i = i0 then p.1 else p.2 ⟨i, h⟩
      left_inv := fun M => by ext i j; by_cases h : i = i0 <;> simp [h]
      right_inv := fun ⟨r0, rest⟩ => by
        refine Prod.ext (by funext j; simp) (funext fun ⟨i, hi⟩ => by funext j; simp [hi]) }
  have hcard_sub : Fintype.card { i : Fin n // i ≠ i0 } = n - 1 := by
    have h1 : Fintype.card { i : Fin n // i = i0 } = 1 := Fintype.card_unique
    rw [Fintype.card_subtype_compl, h1, Fintype.card_fin]
  have hfiber : ∀ rest : Rest,
      2 * (Finset.univ.filter fun r0 : Fin n → ZMod 2 => (eSplit.symm (r0, rest)).rank = n).card ≤
        2 ^ n := by
    intro rest
    let W : Submodule (ZMod 2) (Fin n → ZMod 2) := Submodule.span (ZMod 2) (Set.range rest)
    have hdisj_sub : ∀ r0 : Fin n → ZMod 2,
        (eSplit.symm (r0, rest)).rank = n → r0 ∉ W ∧ Module.finrank (ZMod 2) W = n - 1 := by
      intro r0 hrank
      let M := eSplit.symm (r0, rest)
      have hspan_le : Module.finrank (ZMod 2) W ≤ n - 1 := by
        have h1 : Module.finrank (ZMod 2) W ≤ Fintype.card { i : Fin n // i ≠ i0 } := by
          have htop : W = LinearMap.range (Fintype.linearCombination (ZMod 2) rest) := by
            rw [Fintype.range_linearCombination]
          rw [htop]
          calc
            Module.finrank (ZMod 2) (LinearMap.range (Fintype.linearCombination (ZMod 2) rest))
              ≤ Module.finrank (ZMod 2) ({ i : Fin n // i ≠ i0 } → ZMod 2) :=
                LinearMap.finrank_range_le _
            _ = Fintype.card { i : Fin n // i ≠ i0 } :=
                Module.finrank_fintype_fun_eq_card (ZMod 2)
        omega
      have hM_range : LinearMap.range (Matrix.mulVecLin Mᵀ) ≤ Submodule.span (ZMod 2) {r0} ⊔ W := by
        rintro _ ⟨v, rfl⟩
        have hcomb : Matrix.mulVecLin Mᵀ v = v i0 • r0 +
            ∑ i : { i : Fin n // i ≠ i0 }, v i.1 • rest i := by
          funext j
          rw [Matrix.mulVecLin_apply, Matrix.mulVec_transpose, vecMul, dotProduct]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
          have hM0 : M i0 j = r0 j := by
            change (if h : i0 = i0 then r0 else rest ⟨i0, h⟩) j = r0 j
            simp
          have hMne : ∀ i : { i : Fin n // i ≠ i0 }, M i.1 j = rest i j := fun i => by
            change (if h : i.1 = i0 then r0 else rest ⟨i.1, h⟩) j = rest i j
            simp [i.2]
          refine congrArg₂ (· + ·) (by rw [hM0]) ?_
          rw [Finset.sum_subtype (Finset.univ.erase i0) (p := fun i => i ≠ i0)
            (fun i => by simp) (fun x => v x * M x j)]
          refine Finset.sum_congr rfl fun i _ => by rw [hMne i]
        rw [hcomb]
        refine Submodule.add_mem _ (Submodule.mem_sup_left (Submodule.smul_mem _ _
          (Submodule.subset_span (Set.mem_singleton r0)))) (Submodule.mem_sup_right ?_)
        refine Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨i, rfl⟩)
      have hrank_eq : Module.finrank (ZMod 2) (LinearMap.range (Matrix.mulVecLin Mᵀ)) = n := by
        change Mᵀ.rank = n; rwa [Matrix.rank_transpose]
      have hnotmem : r0 ∉ W := by
        intro hmem
        have hsup : Submodule.span (ZMod 2) {r0} ⊔ W = W :=
          sup_eq_right.mpr (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        rw [hsup] at hM_range
        have hle := Submodule.finrank_mono hM_range
        omega
      have hdim_sup : Module.finrank (ZMod 2)
            ↥(Submodule.span (ZMod 2) {r0} ⊔ W : Submodule (ZMod 2) (Fin n → ZMod 2)) ≤
          1 + Module.finrank (ZMod 2) W := by
        have hmod := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span (ZMod 2) {r0}) W
        have h1 : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) {r0}) ≤ 1 := by
          have := finrank_span_le_card (R := ZMod 2) ({r0} : Set (Fin n → ZMod 2))
          simpa using this
        omega
      have hle_sup := Submodule.finrank_mono hM_range
      exact ⟨hnotmem, by omega⟩
    by_cases hdim : Module.finrank (ZMod 2) W = n - 1
    · have hcardW : Fintype.card W = 2 ^ (n - 1) := by
        rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := W), ZMod.card, hdim]
      have hW_fin : (Finset.univ.filter fun r0 : Fin n → ZMod 2 => r0 ∈ W).card = 2 ^ (n - 1) := by
        rw [← Fintype.card_coe]; convert hcardW using 1
        refine Fintype.card_congr
          { toFun := fun ⟨x, hx⟩ => ⟨x, (Finset.mem_filter.mp hx).2⟩
            invFun := fun ⟨x, hx⟩ => ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
            left_inv := fun _ => rfl
            right_inv := fun _ => rfl }
      have hsub : (Finset.univ.filter fun r0 : Fin n → ZMod 2 =>
          (eSplit.symm (r0, rest)).rank = n) ⊆
          Finset.univ.filter fun r0 : Fin n → ZMod 2 => r0 ∉ W := fun r0 hr =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hdisj_sub r0 (Finset.mem_filter.mp hr).2).1⟩
      have hcompl : (Finset.univ.filter fun r0 : Fin n → ZMod 2 => r0 ∉ W).card +
          (Finset.univ.filter fun r0 : Fin n → ZMod 2 => r0 ∈ W).card = 2 ^ n := by
        have hcf := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun r0 : Fin n → ZMod 2 => r0 ∉ W)
        simp only [not_not, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hcf
        exact hcf
      have hpow : 2 * 2 ^ (n - 1) = 2 ^ n := by
        conv_rhs => rw [← Nat.sub_add_cancel hn, pow_succ']
      have hle := Finset.card_le_card hsub
      omega
    · have hempty : (Finset.univ.filter fun r0 : Fin n → ZMod 2 =>
          (eSplit.symm (r0, rest)).rank = n) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro r0 _ hrank
        exact hdim (hdisj_sub r0 hrank).2
      rw [hempty, Finset.card_empty, mul_zero]
      exact Nat.zero_le _
  have hbij : (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank = n).card =
      ∑ rest : Rest,
        (Finset.univ.filter fun r0 : Fin n → ZMod 2 => (eSplit.symm (r0, rest)).rank = n).card := by
    have h1 : (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank = n).card =
        (Finset.univ.filter fun p : (Fin n → ZMod 2) × Rest => (eSplit.symm p).rank = n).card := by
      refine Finset.card_bij (fun M _ => eSplit M) ?_ ?_ ?_
      · intro M hM
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [eSplit.symm_apply_apply]; exact (Finset.mem_filter.mp hM).2
      · intro M₁ _ M₂ _ h; exact eSplit.injective h
      · intro p hp
        exact ⟨eSplit.symm p,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
          eSplit.apply_symm_apply p⟩
    rw [h1, Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun rest _ => ?_
    rw [Finset.card_filter]
  have hcard_rest : Fintype.card Rest = (2 ^ n) ^ (n - 1) := by
    rw [Fintype.card_fun, hcard_sub, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  calc
    2 * (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank = n).card
      = ∑ rest : Rest, 2 * (Finset.univ.filter fun r0 : Fin n → ZMod 2 =>
          (eSplit.symm (r0, rest)).rank = n).card := by rw [hbij, Finset.mul_sum]
    _ ≤ ∑ _rest : Rest, 2 ^ n := Finset.sum_le_sum fun rest _ => hfiber rest
    _ = Fintype.card Rest * 2 ^ n := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    _ = (2 ^ n) ^ (n - 1) * 2 ^ n := by rw [hcard_rest]
    _ = (2 ^ n) ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]

private theorem descFactorial_two_pow_ge_five_eighths {n : ℕ} (hn : 1 ≤ n) :
    (5 / 8 : ℝ) * ((2 : ℝ) ^ n) ^ n ≤ (Nat.descFactorial (2 ^ n) n : ℝ) := by
  by_cases h4 : 4 ≤ n
  · let N : ℕ := 2 ^ n
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have htn : n ≤ N := (Nat.lt_two_pow_self (n := n)).le
    have hprod : (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n =
        ∏ r ∈ Finset.range n, (1 - (r : ℝ) / (N : ℝ)) := by
      rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
      have hpow : (N : ℝ) ^ n = ∏ _r ∈ Finset.range n, (N : ℝ) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hpow, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun r hr => ?_
      have hrN : r ≤ N := (Finset.mem_range.mp hr).le.trans htn
      rw [Nat.cast_sub hrN]
      field_simp [hNpos.ne']
    have h1sub : ∀ k ≤ n, 1 - ∏ r ∈ Finset.range k, (1 - (r : ℝ) / (N : ℝ)) ≤
        ∑ r ∈ Finset.range k, (r : ℝ) / (N : ℝ) := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Finset.prod_range_succ, Finset.sum_range_succ]
        have hih := ih (Nat.le_of_succ_le hk)
        have hle1 : ∏ r ∈ Finset.range k, (1 - (r : ℝ) / (N : ℝ)) ≤ 1 :=
          Finset.prod_le_one₀
            (fun r hr => by
              have hrN : r ≤ N := (Finset.mem_range.mp hr).le.trans (by omega)
              have hle : (r : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hNpos).mpr (by exact_mod_cast hrN)
              linarith)
            (fun r _ => by linarith [show (0 : ℝ) ≤ (r : ℝ) / (N : ℝ) by positivity])
        have hk0 : 0 ≤ (k : ℝ) / (N : ℝ) := by positivity
        nlinarith
    have hsum_tri : 2 * ∑ r ∈ Finset.range n, (r : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      have hnat : 2 * ∑ r ∈ Finset.range n, r = n * (n - 1) := by
        simpa [mul_comm] using Finset.sum_range_id_mul_two n
      have hr : (2 * ∑ r ∈ Finset.range n, (r : ℝ)) = ((n * (n - 1) : ℕ) : ℝ) := by
        rw [← hnat]; push_cast; rfl
      rw [hr, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    have hind4 : ∀ m, 4 ≤ m → 4 * (m * (m - 1)) ≤ 3 * 2 ^ m := by
      intro m hm
      induction m with
      | zero => omega
      | succ j ih =>
        by_cases hj : j = 3
        · subst hj; norm_num
        · have hj4 : 4 ≤ j := by omega
          have hih := ih hj4
          rw [pow_succ' 2 j]
          have hstep : (j + 1) * j ≤ 2 * (j * (j - 1)) := by
            have : j + 1 ≤ 2 * (j - 1) := by omega
            nlinarith
          simp only [Nat.add_sub_cancel]
          nlinarith
    have h4n : 4 * ((n : ℝ) * ((n : ℝ) - 1)) ≤ 3 * (N : ℝ) := by
      have hr : ((4 * (n * (n - 1)) : ℕ) : ℝ) ≤ ((3 * N : ℕ) : ℝ) := by
        exact_mod_cast hind4 n h4
      rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one] at hr
      simpa using hr
    have hsum_le : ∑ r ∈ Finset.range n, (r : ℝ) / (N : ℝ) ≤ 3 / 8 := by
      rw [← Finset.sum_div, div_le_iff₀ hNpos]
      linarith
    have hratio : (5 / 8 : ℝ) ≤ (Nat.descFactorial N n : ℝ) / (N : ℝ) ^ n := by
      rw [hprod]; linarith [h1sub n le_rfl]
    have hNpow_pos : (0 : ℝ) < (N : ℝ) ^ n := by positivity
    have hmul := (le_div_iff₀ hNpow_pos).mp hratio
    simpa [N] using hmul
  · interval_cases n <;> norm_num [Nat.descFactorial]

/-- **Compiling Counterexample to Literal Theorem 5 (`main.tex:379-384`)**:
At the literal boundary `t = n, p = n, m = 1, L = 1`, the depth-1 Pauli-Z activation matrix on `n`
distinct random `n`-bit strings fails to have full rank with probability at least `1 / 5` for every
`n ≥ 1`, so the failure probability is **not** `Cslib.Crypto.Negligible`. -/
theorem thm5_literal_counterexample :
    (∀ n, 1 ≤ n → (1 / 5 : ℝ) ≤ prmcRankFailProbDistinct n n 1 n 1 (by omega)) ∧
    ¬ Cslib.Crypto.Negligible (fun n =>
      Real.toNNReal (prmcRankFailProbDistinct n n 1 n 1 (by omega))) := by
  have hge : ∀ n, 1 ≤ n → (1 / 5 : ℝ) ≤ prmcRankFailProbDistinct n n 1 n 1 (by omega) := by
    intro n hn
    classical
    have hpm : n * 1 ≤ n := by omega
    have htn : n ≤ 2 ^ n := (Nat.lt_two_pow_self (n := n)).le
    let _ : Nonempty (Fin n ↪ (Fin n → Bool)) := nonempty_emb_bitStrings htn
    let _ : Nonempty (ParallelControlLayer n n 1) := nonemptyParallelControlLayer hpm
    have hper_L : ∀ L : ParallelControlLayer n n 1,
        (1 / 5 : ℝ) ≤ ((Fintype.card (Fin n ↪ (Fin n → Bool)) : ℝ))⁻¹ *
          ∑ xs : Fin n ↪ (Fin n → Bool),
            if (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank ≠ n then (1 : ℝ) else 0 := by
      intro L
      let fW : Fin n → Fin n := fun j => L.wires (j, 0)
      have hfW_inj : Function.Injective fW := fun j₁ j₂ h =>
        (Prod.mk.inj (L.wires.injective h)).1
      let σW : Equiv.Perm (Fin n) :=
        Equiv.ofBijective fW (Finite.injective_iff_bijective.mp hfW_inj)
      let matOf : (Fin n → Fin n → Bool) → Matrix (Fin n) (Fin n) (ZMod 2) :=
        fun xs => Matrix.of fun i j => if (L.cond j).matches (xs i) then 1 else 0
      have hmat_inj : Function.Injective matOf := by
        intro xs₁ xs₂ heq
        funext i w
        let j := σW.symm w
        have hjw : L.wires (j, 0) = w := σW.apply_symm_apply w
        have hentry : (if (L.cond j).matches (xs₁ i) then (1 : ZMod 2) else 0) =
            if (L.cond j).matches (xs₂ i) then 1 else 0 :=
          congrFun (congrFun heq i) j
        have hmatch_eq : (L.cond j).matches (xs₁ i) = (L.cond j).matches (xs₂ i) := by
          cases h1 : (L.cond j).matches (xs₁ i) <;> cases h2 : (L.cond j).matches (xs₂ i) <;>
            simp_all
        have hiff1 : ((L.cond j).matches (xs₁ i) = true) ↔ xs₁ i w = L.pat j 0 := by
          rw [ControlCond.matches_eq_true_iff]
          constructor
          · intro h; simpa [ParallelControlLayer.cond_wires, ParallelControlLayer.cond_pat, hjw]
              using h 0
          · intro h k; rw [Subsingleton.elim k 0]
            simpa [ParallelControlLayer.cond_wires, ParallelControlLayer.cond_pat, hjw] using h
        have hiff2 : ((L.cond j).matches (xs₂ i) = true) ↔ xs₂ i w = L.pat j 0 := by
          rw [ControlCond.matches_eq_true_iff]
          constructor
          · intro h; simpa [ParallelControlLayer.cond_wires, ParallelControlLayer.cond_pat, hjw]
              using h 0
          · intro h k; rw [Subsingleton.elim k 0]
            simpa [ParallelControlLayer.cond_wires, ParallelControlLayer.cond_pat, hjw] using h
        have hiff : xs₁ i w = L.pat j 0 ↔ xs₂ i w = L.pat j 0 := by
          rw [← hiff1, ← hiff2, hmatch_eq]
        cases ha : xs₁ i w <;> cases hb : xs₂ i w <;> cases hc : L.pat j 0 <;> simp_all
      have hrank_eq : ∀ xs : Fin n → Fin n → Bool,
          (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = (matOf xs).rank := by
        intro xs
        let eCol : (Fin 1 × Fin n) ≃ Fin n := Equiv.uniqueProd (Fin n) (Fin 1)
        have hsub : parallelActivationMatrix xs (fun _ : Fin 1 => L) =
            (matOf xs).submatrix id eCol := by
          ext i ⟨r, j⟩
          simp [parallelActivationMatrix_apply, matOf, eCol]
        rw [hsub]
        exact rank_submatrix_col_equiv' (matOf xs) eCol
      have hcard_full : (Finset.univ.filter fun xs : Fin n ↪ (Fin n → Bool) =>
          (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = n).card ≤
          (Finset.univ.filter fun M : Matrix (Fin n) (Fin n) (ZMod 2) => M.rank = n).card := by
        refine Finset.card_le_card_of_injOn (fun xs : Fin n ↪ (Fin n → Bool) => matOf xs) ?_ ?_
        · intro xs hxs
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← hrank_eq xs]; exact (Finset.mem_filter.mp hxs).2
        · intro xs₁ _ xs₂ _ h
          exact DFunLike.coe_injective (hmat_inj h)
      have hcard_emb : Fintype.card (Fin n ↪ (Fin n → Bool)) = Nat.descFactorial (2 ^ n) n := by
        rw [Fintype.card_embedding_eq, Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      have hcompl : (Finset.univ.filter fun xs : Fin n ↪ (Fin n → Bool) =>
            (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank ≠ n).card +
          (Finset.univ.filter fun xs : Fin n ↪ (Fin n → Bool) =>
            (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = n).card =
          Nat.descFactorial (2 ^ n) n := by
        have hcf := Finset.card_filter_add_card_filter_not (s := Finset.univ)
          (p := fun xs : Fin n ↪ (Fin n → Bool) =>
            (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank ≠ n)
        simp only [not_not, Finset.card_univ, hcard_emb] at hcf
        exact hcf
      have h2full : 2 * (Finset.univ.filter fun xs : Fin n ↪ (Fin n → Bool) =>
          (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = n).card ≤ (2 ^ n) ^ n :=
        (Nat.mul_le_mul_left 2 hcard_full).trans (card_fullRank_sq_zmod2_le hn)
      have hfull_r : ((Finset.univ.filter fun xs : Fin n ↪ (Fin n → Bool) =>
          (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = n).card : ℝ) ≤
          (4 / 5 : ℝ) * (Nat.descFactorial (2 ^ n) n : ℝ) := by
        have h1 : 2 * ((Finset.univ.filter fun xs : Fin n ↪ (Fin n → Bool) =>
            (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = n).card : ℝ) ≤
            ((2 : ℝ) ^ n) ^ n := by exact_mod_cast h2full
        linarith [descFactorial_two_pow_ge_five_eighths hn]
      have hfail_r : (1 / 5 : ℝ) * (Nat.descFactorial (2 ^ n) n : ℝ) ≤
          ((Finset.univ.filter fun xs : Fin n ↪ (Fin n → Bool) =>
            (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank ≠ n).card : ℝ) := by
        have hsum_r : ((Finset.univ.filter fun xs : Fin n ↪ (Fin n → Bool) =>
              (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank ≠ n).card : ℝ) +
            ((Finset.univ.filter fun xs : Fin n ↪ (Fin n → Bool) =>
              (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = n).card : ℝ) =
            (Nat.descFactorial (2 ^ n) n : ℝ) := by exact_mod_cast hcompl
        linarith
      have hpos_card : (0 : ℝ) < (Fintype.card (Fin n ↪ (Fin n → Bool)) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      rw [Finset.sum_boole, ← div_eq_inv_mul, le_div_iff₀ hpos_card, hcard_emb]
      exact hfail_r
    rw [prmcRankFailProbDistinct_eq_sum]
    let e1 : (Fin 1 → ParallelControlLayer n n 1) ≃ ParallelControlLayer n n 1 :=
      Equiv.funUnique (Fin 1) (ParallelControlLayer n n 1)
    have hrew : ((Fintype.card (Fin n ↪ (Fin n → Bool)) : ℝ))⁻¹ *
        ∑ xs : Fin n ↪ (Fin n → Bool),
          ∑ Ls : Fin 1 → ParallelControlLayer n n 1,
            (if (parallelActivationMatrix xs Ls).rank ≠ n then
              (prmcLayersPMF hpm 1 Ls).toReal else 0) =
        ∑ L : ParallelControlLayer n n 1, (parallelLayerPMF hpm L).toReal *
          (((Fintype.card (Fin n ↪ (Fin n → Bool)) : ℝ))⁻¹ *
            ∑ xs : Fin n ↪ (Fin n → Bool),
              if (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank ≠ n then (1 : ℝ)
              else 0) := by
      rw [Finset.sum_comm, Finset.mul_sum]
      rw [← Fintype.sum_equiv e1.symm _ _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun L _ => ?_
      have hpmf1 : (prmcLayersPMF hpm 1 (e1.symm L)).toReal = (parallelLayerPMF hpm L).toReal := by
        simp [prmcLayersPMF_apply, e1]
      have hfun : (e1.symm L) = fun _ : Fin 1 => L := rfl
      rw [hfun]
      simp_rw [← hfun, hpmf1]
      rw [hfun, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun xs _ => ?_
      split_ifs <;> ring
    have hsum1 : ∑ L : ParallelControlLayer n n 1, (parallelLayerPMF hpm L).toReal = 1 := by
      have hne : ∀ L ∈ (Finset.univ : Finset (ParallelControlLayer n n 1)),
          parallelLayerPMF hpm L ≠ ⊤ := fun L _ => PMF.apply_ne_top _ L
      rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
        PMF.tsum_coe, ENNReal.toReal_one]
    rw [hrew]
    calc
      (1 / 5 : ℝ) =
          ∑ L : ParallelControlLayer n n 1, (parallelLayerPMF hpm L).toReal * (1 / 5) := by
        rw [← Finset.sum_mul, hsum1, one_mul]
      _ ≤ _ := Finset.sum_le_sum fun L _ =>
        mul_le_mul_of_nonneg_left (hper_L L) ENNReal.toReal_nonneg
  refine ⟨hge, fun hneg => ?_⟩
  rcases (Cslib.Crypto.negligible_iff _).mp hneg 0 (Real.toNNReal (1 / 5))
    (Real.toNNReal_pos.mpr (by norm_num)) with ⟨N, hN⟩
  have hlt := hN (max N 1) (le_max_left N 1)
  simp only [pow_zero, one_mul] at hlt
  have hlt_r : (Real.toNNReal (prmcRankFailProbDistinct (max N 1) (max N 1) 1 (max N 1) 1
      (by omega)) : ℝ) < (Real.toNNReal (1 / 5) : ℝ) := by exact_mod_cast hlt
  have hge1 := hge (max N 1) (le_max_right N 1)
  rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by norm_num)] at hlt_r
  linarith

/-- **Compiling Counterexample to Literal Theorem 6 (`main.tex:388-393`)**:
For `t = 1`, `m = \lceil \log_2 n \rceil`, `p = \lfloor n / m \rfloor`, and `L = 1` (the exact
value of `\lceil \alpha t / p \rceil` whenever `\alpha \le p`, e.g.
`\alpha(n) = \lceil \log_2(n+2)\rceil^2`), Algorithm 5 fails to achieve rank `1` with probability
at least `1 - 1 / \lceil \log_2 n \rceil \ge 1/2` for all `n \ge 4`, which is **not**
`Cslib.Crypto.Negligible`. -/
theorem thm6_literal_counterexample :
    (∀ n, 4 ≤ n →
      1 - 1 / (Nat.clog 2 n : ℝ) ≤
        prmcRankFailProbDistinct n (n / Nat.clog 2 n) (Nat.clog 2 n) 1 1
          (Nat.div_mul_le_self n (Nat.clog 2 n))) ∧
    (¬ Cslib.Crypto.Negligible (fun n =>
      Real.toNNReal (prmcRankFailProbDistinct n (n / Nat.clog 2 n) (Nat.clog 2 n) 1 1
        (Nat.div_mul_le_self n (Nat.clog 2 n))))) ∧
    ∃ α : ℕ → ℕ, SuperLog α ∧ ∀ᶠ n in atTop, α n ≤ n / Nat.clog 2 n := by
  have hge : ∀ n, 4 ≤ n → 1 - 1 / (Nat.clog 2 n : ℝ) ≤
      prmcRankFailProbDistinct n (n / Nat.clog 2 n) (Nat.clog 2 n) 1 1
        (Nat.div_mul_le_self n (Nat.clog 2 n)) := by
    intro n hn4
    classical
    let m := Nat.clog 2 n
    let p := n / m
    have hm2 : 2 ≤ m := two_le_clog_two' hn4
    have hpm : p * m ≤ n := Nat.div_mul_le_self n m
    have hmn : m ≤ n := by
      have hpred : 2 ^ (m - 1) < n := Nat.pow_pred_clog_lt_self (b := 2) (by omega : 1 < n)
      have hm_le : m - 1 < 2 ^ (m - 1) := Nat.lt_two_pow_self
      omega
    have h1n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    let _ : Nonempty (Fin 1 ↪ (Fin n → Bool)) := nonempty_emb_bitStrings h1n
    let _ : Nonempty (ParallelControlLayer n p m) := nonemptyParallelControlLayer hpm
    let _ : Nonempty (ControlCond n m) := nonemptyControlCond hmn
    have hmatch_prob : ∀ (x : Fin n → Bool),
        (∑ c : ControlCond n m,
          if c.matches x then (controlCondPMF hmn c).toReal else 0) = ((2 : ℝ) ^ m)⁻¹ := by
      intro x
      let eC := controlCondEquiv n m
      have hcard_match : (Finset.univ.filter fun c : ControlCond n m => c.matches x = true).card =
          Fintype.card (Fin m ↪ Fin n) := by
        refine Finset.card_bij (fun c _ => c.wires) ?_ ?_ ?_
        · intro c _; exact Finset.mem_univ _
        · intro c₁ hc₁ c₂ hc₂ hw
          apply ControlCond.ext hw
          funext i
          have h1 := (ControlCond.matches_eq_true_iff c₁ x).mp (Finset.mem_filter.mp hc₁).2 i
          have h2 := (ControlCond.matches_eq_true_iff c₂ x).mp (Finset.mem_filter.mp hc₂).2 i
          rw [← h1, ← h2, hw]
        · intro w _
          refine ⟨⟨w, fun i => x (w i)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
          rw [ControlCond.matches_eq_true_iff]; intro i; rfl
      have hcard_tot : Fintype.card (ControlCond n m) = Fintype.card (Fin m ↪ Fin n) * 2 ^ m := by
        rw [Fintype.card_congr eC, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin]
      have hpos_w : (0 : ℝ) < (Fintype.card (Fin m ↪ Fin n) : ℝ) := by
        have : Nonempty (Fin m ↪ Fin n) := ⟨Fin.castLEEmb hmn⟩
        exact_mod_cast Fintype.card_pos
      trans ((Finset.univ.filter fun c : ControlCond n m => c.matches x = true).card : ℝ) *
          ((Fintype.card (ControlCond n m) : ℝ))⁻¹
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hconst : ∀ c : ControlCond n m, (controlCondPMF hmn c).toReal =
            ((Fintype.card (ControlCond n m) : ℝ))⁻¹ := fun c => by
          rw [controlCondPMF_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast]
        simp_rw [hconst, Finset.sum_const, nsmul_eq_mul]
      · rw [hcard_match, hcard_tot, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
        field_simp [hpos_w.ne']
    have hper_xs : ∀ xs : Fin 1 ↪ (Fin n → Bool),
        1 - 1 / (m : ℝ) ≤ ∑ Ls : Fin 1 → ParallelControlLayer n p m,
          if (parallelActivationMatrix xs Ls).rank ≠ 1 then
            (prmcLayersPMF hpm 1 Ls).toReal else 0 := by
      intro xs
      let e1 : (Fin 1 → ParallelControlLayer n p m) ≃ ParallelControlLayer n p m :=
        Equiv.funUnique (Fin 1) (ParallelControlLayer n p m)
      have hsum1 : ∑ L : ParallelControlLayer n p m, (parallelLayerPMF hpm L).toReal = 1 := by
        have hne : ∀ L ∈ (Finset.univ : Finset (ParallelControlLayer n p m)),
            parallelLayerPMF hpm L ≠ ⊤ := fun L _ => PMF.apply_ne_top _ L
        rw [← ENNReal.toReal_sum hne, ← tsum_fintype (L := SummationFilter.unconditional _),
          PMF.tsum_coe, ENNReal.toReal_one]
      have hsucc_le : (∑ L : ParallelControlLayer n p m,
            if (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = 1 then
              (parallelLayerPMF hpm L).toReal else 0) ≤ (p : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
        have hpt : ∀ L : ParallelControlLayer n p m,
            (if (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = 1 then
              (parallelLayerPMF hpm L).toReal else 0) ≤
            ∑ j : Fin p,
              if (L.cond j).matches (xs 0) then (parallelLayerPMF hpm L).toReal else 0 := by
          intro L
          by_cases hr : (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = 1
          · simp only [hr, ↓reduceIte]
            have hex : ∃ j : Fin p, (L.cond j).matches (xs 0) = true := by
              by_contra hnone
              push Not at hnone
              have hzero : parallelActivationMatrix xs (fun _ : Fin 1 => L) = 0 := by
                ext i ⟨r, j⟩
                have hi : i = 0 := Subsingleton.elim i 0
                subst hi
                simp [parallelActivationMatrix_apply, hnone j]
              rw [hzero, Matrix.rank_zero] at hr
              omega
            rcases hex with ⟨j₀, hj₀⟩
            have hle_j0 := Finset.single_le_sum
              (f := fun j : Fin p =>
                if (L.cond j).matches (xs 0) then (parallelLayerPMF hpm L).toReal else 0)
              (fun j _ => by split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl])
              (Finset.mem_univ j₀)
            simpa [hj₀] using hle_j0
          · simp only [hr, ↓reduceIte]
            exact Finset.sum_nonneg fun j _ => by
              split_ifs <;> [exact ENNReal.toReal_nonneg; exact le_rfl]
        have hper_j : ∀ j : Fin p,
            (∑ L : ParallelControlLayer n p m,
              if (L.cond j).matches (xs 0) then (parallelLayerPMF hpm L).toReal else 0) =
            ((2 : ℝ) ^ m)⁻¹ := by
          intro j
          rw [← hmatch_prob (xs 0)]
          have hmarg := prmc_marginal_eq_rmc hpm j
          have hsum_eq : (∑ c : ControlCond n m,
              if c.matches (xs 0) then (controlCondPMF hmn c).toReal else 0) =
              ∑ c : ControlCond n m,
                if c.matches (xs 0) then ((parallelLayerPMF hpm).map (fun L => L.cond j) c).toReal
                else 0 := by
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [hmarg]
          rw [hsum_eq]
          have hfiber : ∀ c : ControlCond n m,
              ((parallelLayerPMF hpm).map (fun L => L.cond j) c).toReal =
              ∑ L : ParallelControlLayer n p m,
                if c = L.cond j then (parallelLayerPMF hpm L).toReal else 0 := by
            intro c
            rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum (fun L _ => by
              split_ifs <;> [exact PMF.apply_ne_top _ _; exact ENNReal.zero_ne_top])]
            refine Finset.sum_congr rfl fun L _ => by split_ifs <;> simp
          simp_rw [hfiber]
          have hpush : ∀ c : ControlCond n m,
              (if c.matches (xs 0) then
                ∑ L : ParallelControlLayer n p m,
                  if c = L.cond j then (parallelLayerPMF hpm L).toReal else 0
              else 0) =
              ∑ L : ParallelControlLayer n p m,
                if c = L.cond j ∧ (L.cond j).matches (xs 0) then (parallelLayerPMF hpm L).toReal
                else 0 := fun c => by
            by_cases hc : c.matches (xs 0) = true
            · simp only [hc, ↓reduceIte]
              refine Finset.sum_congr rfl fun L _ => ?_
              by_cases hEq : c = L.cond j
              · subst hEq; simp [hc]
              · simp [hEq]
            · simp only [hc]
              refine (Finset.sum_eq_zero fun L _ => ?_).symm
              by_cases hEq : c = L.cond j
              · subst hEq; simp [hc]
              · simp [hEq]
          simp_rw [hpush]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun L _ => ?_
          rw [Finset.sum_eq_single (L.cond j)]
          · simp
          · intro c _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ (L.cond j)) h
        calc
          (∑ L : ParallelControlLayer n p m,
              if (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = 1 then
                (parallelLayerPMF hpm L).toReal else 0)
            ≤ ∑ L : ParallelControlLayer n p m, ∑ j : Fin p,
                if (L.cond j).matches (xs 0) then (parallelLayerPMF hpm L).toReal else 0 :=
              Finset.sum_le_sum fun L _ => hpt L
          _ = ∑ j : Fin p, ∑ L : ParallelControlLayer n p m,
                if (L.cond j).matches (xs 0) then (parallelLayerPMF hpm L).toReal else 0 :=
              Finset.sum_comm
          _ = ∑ _j : Fin p, ((2 : ℝ) ^ m)⁻¹ := Finset.sum_congr rfl fun j _ => hper_j j
          _ = (p : ℝ) * ((2 : ℝ) ^ m)⁻¹ := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hdiv_le : (p : ℝ) * ((2 : ℝ) ^ m)⁻¹ ≤ 1 / (m : ℝ) := by
        have hmpos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 0 < m)
        have hn_le_2m : (n : ℝ) ≤ (2 : ℝ) ^ m := by
          exact_mod_cast Nat.le_pow_clog (by norm_num) n
        have hpm_r : (p : ℝ) * (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hpm
        rw [one_div, ← div_eq_mul_inv, div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)]
        have h1 : (p : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ m := hpm_r.trans hn_le_2m
        rw [inv_mul_eq_div, le_div_iff₀ hmpos]
        exact h1
      have hrew_e1 : (∑ Ls : Fin 1 → ParallelControlLayer n p m,
            if (parallelActivationMatrix xs Ls).rank ≠ 1 then
              (prmcLayersPMF hpm 1 Ls).toReal else 0) =
          ∑ L : ParallelControlLayer n p m,
            if (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank ≠ 1 then
              (parallelLayerPMF hpm L).toReal else 0 := by
        rw [← Fintype.sum_equiv e1.symm _ _ (fun _ => rfl)]
        refine Finset.sum_congr rfl fun L _ => ?_
        have hpmf1 :
            (prmcLayersPMF hpm 1 (e1.symm L)).toReal = (parallelLayerPMF hpm L).toReal := by
          simp [prmcLayersPMF_apply, e1]
        have hfun : (e1.symm L) = fun _ : Fin 1 => L := rfl
        rw [hpmf1, hfun]
      have hsplit : (∑ L : ParallelControlLayer n p m,
            if (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank ≠ 1 then
              (parallelLayerPMF hpm L).toReal else 0) +
          (∑ L : ParallelControlLayer n p m,
            if (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = 1 then
              (parallelLayerPMF hpm L).toReal else 0) = 1 := by
        rw [← Finset.sum_add_distrib, ← hsum1]
        refine Finset.sum_congr rfl fun L _ => by
          by_cases h : (parallelActivationMatrix xs (fun _ : Fin 1 => L)).rank = 1 <;> simp [h]
      rw [hrew_e1]; linarith
    rw [prmcRankFailProbDistinct_eq_sum]
    have hpos_card : (0 : ℝ) < (Fintype.card (Fin 1 ↪ (Fin n → Bool)) : ℝ) := by
      exact_mod_cast Fintype.card_pos
    calc
      1 - 1 / (m : ℝ)
        = ((Fintype.card (Fin 1 ↪ (Fin n → Bool)) : ℝ))⁻¹ *
            ∑ _xs : Fin 1 ↪ (Fin n → Bool), (1 - 1 / (m : ℝ)) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_mul_cancel_left₀ hpos_card.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun xs _ => hper_xs xs) (by positivity)
  refine ⟨hge, ?_, ?_⟩
  · intro hneg
    rcases (Cslib.Crypto.negligible_iff _).mp hneg 0 (Real.toNNReal (1 / 2))
      (Real.toNNReal_pos.mpr (by norm_num)) with ⟨N, hN⟩
    let n₀ := max N 4
    have hlt := hN n₀ (le_max_left N 4)
    simp only [pow_zero, one_mul] at hlt
    have hlt_r : (Real.toNNReal (prmcRankFailProbDistinct n₀ (n₀ / Nat.clog 2 n₀)
        (Nat.clog 2 n₀) 1 1 (Nat.div_mul_le_self n₀ (Nat.clog 2 n₀))) : ℝ) <
        (Real.toNNReal (1 / 2) : ℝ) := by exact_mod_cast hlt
    have hn4 : 4 ≤ n₀ := le_max_right N 4
    have hm2 : (2 : ℝ) ≤ (Nat.clog 2 n₀ : ℝ) := by exact_mod_cast two_le_clog_two' hn4
    have h12 : (1 / 2 : ℝ) ≤ 1 - 1 / (Nat.clog 2 n₀ : ℝ) := by
      have : 1 / (Nat.clog 2 n₀ : ℝ) ≤ 1 / 2 :=
        one_div_le_one_div_of_le (by norm_num) hm2
      linarith
    have hge1 := h12.trans (hge n₀ hn4)
    rw [Real.coe_toNNReal _ (by linarith), Real.coe_toNNReal _ (by norm_num)] at hlt_r
    linarith
  · refine ⟨fun n => (Nat.clog 2 (n + 2)) ^ 2, ?_, ?_⟩
    · refine superLog_of_superLogReal ?_
      rw [superLogReal_iff_tendsto]
      have hlog_ge : ∀ᶠ (n : ℕ) in atTop,
          Real.log (n : ℝ) ≤ (Nat.clog 2 (n + 2) : ℝ) := by
        filter_upwards [eventually_ge_atTop 2] with n hn2
        have h1 : (n : ℝ) ≤ (2 : ℝ) ^ Nat.clog 2 (n + 2) := by
          have : n ≤ n + 2 := by omega
          exact_mod_cast this.trans (Nat.le_pow_clog (by norm_num) (n + 2))
        calc
          Real.log (n : ℝ) ≤ Real.log ((2 : ℝ) ^ Nat.clog 2 (n + 2)) :=
            Real.log_le_log (by positivity) h1
          _ = (Nat.clog 2 (n + 2) : ℝ) * Real.log 2 := by rw [Real.log_pow]
          _ ≤ (Nat.clog 2 (n + 2) : ℝ) := by
            have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
            have hl2 : Real.log 2 ≤ 1 := by
              calc Real.log 2 ≤ Real.log (Real.exp 1) := Real.log_le_log (by norm_num) h2e
                _ = 1 := Real.log_exp 1
            nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 (n + 2))]
      have htend : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
        Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
      refine tendsto_atTop_mono' atTop ?_ htend
      filter_upwards [hlog_ge, eventually_ge_atTop 4] with n hln hn4
      have hlog_pos : (0 : ℝ) < Real.log (n : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      rw [le_div_iff₀ hlog_pos]
      have hsq : Real.log (n : ℝ) * Real.log (n : ℝ) ≤
          (Nat.clog 2 (n + 2) : ℝ) * (Nat.clog 2 (n + 2) : ℝ) :=
        mul_le_mul hln hln hlog_pos.le (Nat.cast_nonneg _)
      simpa [Nat.cast_pow, sq] using hsq
    · have hpoly_n2 : Cslib.PolynomiallyBounded (fun n => n + 2) := by
        rw [Cslib.polynomiallyBounded_iff_le]
        exact ⟨2, 1, fun n => by simp only [pow_one]; omega⟩
      rcases eventually_clog_two_le_mul_log hpoly_n2 with ⟨C, hC, hcl⟩
      have hsuper3 : SuperLogReal (fun n => ((n : ℝ) ^ (1 / 3 : ℝ))) := by
        rw [superLogReal_iff_tendsto]
        have h1 : Tendsto (fun x : ℝ => Real.log x / x ^ (1 / 3 : ℝ)) atTop (nhds 0) :=
          (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).tendsto_div_nhds_zero
        have h2 : Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ (1 / 3 : ℝ))⁻¹)
            atTop atTop := by
          refine Tendsto.inv_tendsto_nhdsGT_zero ?_
          rw [tendsto_nhdsWithin_iff]
          refine ⟨h1.comp tendsto_natCast_atTop_atTop, ?_⟩
          filter_upwards [eventually_ge_atTop 2] with n hn2
          have hpos1 : (0 : ℝ) < Real.log (n : ℝ) :=
            Real.log_pos (by exact_mod_cast (by omega : 1 < n))
          have hpos2 : (0 : ℝ) < (n : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
          exact div_pos hpos1 hpos2
        refine h2.congr' ?_
        filter_upwards [eventually_ge_atTop 2] with n hn2
        rw [inv_div]
      filter_upwards [hsuper3.eventually_mul_log_le (C + 1), hcl, eventually_ge_atTop 4] with
        n hn_r hcln hn4
      have hm_pos : 0 < Nat.clog 2 n := Nat.clog_pos (by norm_num) (by omega)
      rw [Nat.le_div_iff_mul_le hm_pos]
      have hmono : Nat.clog 2 n ≤ Nat.clog 2 (n + 2) := Nat.clog_mono_right 2 (by omega)
      have hlog_ge1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
        have h4 : Real.exp 1 ≤ (n : ℝ) := by
          have := Real.exp_one_lt_d9
          have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
          linarith
        calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
          _ ≤ Real.log (n : ℝ) := Real.log_le_log (Real.exp_pos 1) h4
      have hcl_le : (Nat.clog 2 (n + 2) : ℝ) ≤ (n : ℝ) ^ (1 / 3 : ℝ) := by nlinarith
      have hcube : ((Nat.clog 2 (n + 2) : ℝ)) ^ 3 ≤ (n : ℝ) := by
        calc
          ((Nat.clog 2 (n + 2) : ℝ)) ^ 3 ≤ ((n : ℝ) ^ (1 / 3 : ℝ)) ^ 3 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) hcl_le 3
          _ = (n : ℝ) ^ ((1 / 3 : ℝ) * (3 : ℕ)) :=
              (Real.rpow_mul_natCast (Nat.cast_nonneg n) _ 3).symm
          _ = (n : ℝ) := by norm_num
      have hnat_cube : (Nat.clog 2 (n + 2)) ^ 3 ≤ n := by exact_mod_cast hcube
      calc
        (Nat.clog 2 (n + 2)) ^ 2 * Nat.clog 2 n
          ≤ (Nat.clog 2 (n + 2)) ^ 2 * Nat.clog 2 (n + 2) := Nat.mul_le_mul_left _ hmono
        _ = (Nat.clog 2 (n + 2)) ^ 3 := by ring
        _ ≤ n := hnat_cube

end Papers.arxiv_2411_03974

end
