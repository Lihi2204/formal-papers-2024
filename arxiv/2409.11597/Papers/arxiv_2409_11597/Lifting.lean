module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guy Blanc, Alexandre Hayderi, Caleb Koch,
   Li-Yang Tan, "The Sample Complexity of Smooth Boosting and the Tightness of the Hardcore
   Theorem", arXiv:2409.11597, https://arxiv.org/abs/2409.11597. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Computability.Circuit.Boolean.Basic
public import Cslib.Computability.Circuit.Boolean.Complexity
public import Papers.arxiv_2409_11597.Defs
public import Papers.arxiv_2409_11597.Juntas
public import Papers.arxiv_2409_11597.MiddleLayer

import Cslib.Computability.Circuit.Boolean.Lupanov
import Cslib.Computability.Circuit.Composition
import CslibFrontier.Computability.Circuit.Boolean.CountingBound
import CslibFrontier.Foundations.BooleanAnalysis.Fourier
import CslibFrontier.Foundations.Data.BitString.Parity
import CslibFrontier.Foundations.Data.BitString.Weight
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lifting Junta Complexity to Circuit Covering Number and Circuit Complexity (Section 5)

Formalization of Section 5 (`Lifting.tex`) and the lifting theorem of Section 3
(`ProofOverview.tex`)
of `arXiv:2409.11597`:
* Induced distributions preserve density (`prop_induce`).
* Uniform Lupanov upper bound on De Morgan circuit complexity (`fact_lupanov`).
* Circuit upper bound from junta complexity (`claim_circuit_upper_bound`).
* Soft junta complexity lower bounds balanced inner-function correlation (`prop_soft_junta_error`),
  per-circuit covering probability (`lem_each_circuit_covers_few_F_soft`), and circuit-size
  lower bounds (`lem_lower_bound_from_soft`, `thm_lift_formal`, `thm_lift_overview`).

## Main results

* `prop_induce`, `fact_lupanov`, `claim_circuit_upper_bound`
* `prop_soft_junta_error`, `lem_each_circuit_covers_few_F_soft`, `lem_lower_bound_from_soft`
* `thm_lift_formal`, `thm_lift_overview`
-/

public section

namespace Papers.arxiv_2409_11597

open Finset Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Cslib.Probability Cslib.Probability.PMF PaperLib.BooleanFunction
open scoped BigOperators ENNReal

/-! ### Induced distributions and Lupanov's upper bound (`prop:induce`, `fact:lupanov`) -/

/-- **Proposition 5.1 (`prop:induce`)**: if `f_1, ..., f_k : BooleanFunction n` (`n ≥ 1`) are
balanced and `H` is a density-`c` distribution over `BitString (k * n)`, then the induced
distribution `Ind(H)` over `BitString k` also has density `c`. -/
theorem prop_induce {k n : ℕ} (hn : 1 ≤ n) (f : Fin k → BooleanFunction n)
    (hf : ∀ i, IsBalanced (f i)) {c : ℝ} (H : PMF (BitString (k * n))) (hH : HasDensity c H) :
    HasDensity c (inducedDist f H) := by
  classical
  refine ⟨hH.1, fun y => ?_⟩
  have hc : 0 < c := hH.1
  simp only [inducedDist_eq_map]
  rw [PMF.map_apply, tsum_fintype,
    ENNReal.toReal_sum (fun X _ => by split_ifs <;> simp [PMF.apply_ne_top])]
  have hfiber (i : Fin k) (b : Bool) :
      ((Finset.univ.filter fun x : BitString n => f i x = b).card : ℝ) = (2 : ℝ) ^ (n - 1) := by
    have hbal := hf i
    rw [isBalanced_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hbal
    have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by rw [← pow_succ', Nat.sub_add_cancel hn]
    cases b
    · have hfalse := card_filter_eq_false_eq_card_sub_weight (f i)
      rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at hfalse
      have hcard : #{x : BitString n | f i x = false} = 2 ^ (n - 1) := by omega
      exact_mod_cast hcard
    · have hcard : #{x : BitString n | f i x = true} = 2 ^ (n - 1) := by
        change weight (f i) = 2 ^ (n - 1); omega
      exact_mod_cast hcard
  have hcount :
      ((Finset.univ.filter fun X : BitString (k * n) => y = fun i => f i (blockOf X i)).card : ℝ) =
        ((2 : ℝ) ^ (n - 1)) ^ k := by
    have hbij :
        (Finset.univ.filter fun X : BitString (k * n) => y = fun i => f i (blockOf X i)).card =
          (Finset.univ.filter fun B : Fin k → BitString n => ∀ i, f i (B i) = y i).card := by
      refine Finset.card_bij (fun X _ => (blockEquiv k n).symm X) ?_ ?_ ?_
      · intro X hX
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩
        exact (congrFun (Finset.mem_filter.mp hX).2 i).symm
      · intro X₁ _ X₂ _ hEq
        exact (blockEquiv k n).symm.injective hEq
      · intro B hB
        refine ⟨blockEquiv k n B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
          (blockEquiv k n).symm_apply_apply B⟩
        funext i
        simp [blockOf_eq, (Finset.mem_filter.mp hB).2 i]
    rw [hbij]
    have hpi :
        (Finset.univ.filter fun B : Fin k → BitString n => ∀ i, f i (B i) = y i) =
          Fintype.piFinset (fun i : Fin k => Finset.univ.filter fun x : BitString n => f i x =
            y i) := by
      ext B; simp [Fintype.mem_piFinset]
    rw [hpi, Fintype.card_piFinset, Nat.cast_prod]
    simp only [hfiber, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hle :
      (∑ X : BitString (k * n), if y = (fun i => f i (blockOf X i)) then (H X).toReal else 0) ≤
        ((Finset.univ.filter fun X : BitString (k * n) => y =
          fun i => f i (blockOf X i)).card : ℝ) *
          (1 / (c * (2 : ℝ) ^ (k * n))) := by
    rw [← Finset.sum_filter]
    calc (∑ X ∈ Finset.univ.filter (fun X : BitString (k * n) => y = fun i => f i (blockOf X i)),
            (H X).toReal)
        ≤ ∑ _X ∈ Finset.univ.filter (fun X : BitString (k * n) => y = fun i => f i (blockOf X i)),
            (1 / (c * (2 : ℝ) ^ (k * n))) := by
          refine Finset.sum_le_sum fun X _ => ?_
          have hDX := hH.2 X
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow,
            Nat.cast_ofNat] at hDX
          exact hDX
      _ = ((Finset.univ.filter fun X : BitString (k * n) => y =
        fun i => f i (blockOf X i)).card : ℝ) *
            (1 / (c * (2 : ℝ) ^ (k * n))) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  refine ((Finset.sum_congr rfl fun X _ => by
    by_cases h : y = fun i => f i (blockOf X i) <;> simp [h]).trans_le hle).trans_eq ?_
  rw [hcount, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : ((2 : ℝ) ^ (n - 1)) ^ k * (2 : ℝ) ^ k = (2 : ℝ) ^ (k * n) := by
    rw [← mul_pow, ← pow_succ, Nat.sub_add_cancel hn, ← pow_mul, mul_comm]
  have h2kn : (2 : ℝ) ^ (k * n) ≠ 0 := by positivity
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hcne : c ≠ 0 := hc.ne'
  field_simp
  exact hpow

/-- **Fact 5.1 (`fact:lupanov`)**: uniform De Morgan circuit complexity upper bound: there exists a
universal constant `C_lup ≥ 1` such that every Boolean function on `n ≥ 1` inputs has De Morgan
circuit complexity at most `C_lup * (2 ^ n / n)` (and at most `1` when `n = 0`). -/
theorem fact_lupanov :
    ∃ C_lup : ℕ, 1 ≤ C_lup ∧
      (∀ n : ℕ, 1 ≤ n → ∀ f : BooleanFunction n,
        (complexity interpretation (single f) : ℝ) ≤ (C_lup : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) ∧
      (∀ f : BooleanFunction 0, complexity interpretation (single f) ≤ 1) := by
  obtain ⟨m₀, hm₀⟩ := Lupanov.complexity_le 1 (by norm_num)
  have hsmall :
      ∃ B : ℕ, ∀ n : ℕ, 1 ≤ n → n < m₀ → ∀ f : BooleanFunction n,
        complexity interpretation (single f) ≤ B := by
    let boundOf (n : ℕ) : ℕ :=
      Finset.univ.sup (fun f : BooleanFunction n => complexity interpretation (single f))
    refine ⟨(Finset.range m₀).sup boundOf, fun n _ hnm f => ?_⟩
    exact (Finset.le_sup (f := fun g : BooleanFunction n => complexity interpretation (single g))
      (Finset.mem_univ f)).trans (Finset.le_sup (f := boundOf) (Finset.mem_range.mpr hnm))
  obtain ⟨B, hB⟩ := hsmall
  refine ⟨max 2 (B * m₀), by omega, fun n hn f => ?_, fun f => ?_⟩
  · by_cases hnm : m₀ ≤ n
    · have hL := hm₀ n hnm f
      have h2 : (1 + 1 : ℝ) ≤ (max 2 (B * m₀) : ℕ) := by exact_mod_cast (le_max_left 2 (B * m₀))
      refine hL.trans ?_
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ n := by positivity
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h2 h2n) hn0.le
    · push Not at hnm
      have hcomp : (complexity interpretation (single f) : ℝ) ≤ (B : ℝ) := by
        exact_mod_cast hB n hn hnm f
      have h2n : (n : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self.le
      have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) := (one_le_div hn0).mpr h2n
      have hC : (B : ℝ) ≤ (max 2 (B * m₀) : ℕ) := by
        have hBm : B ≤ B * m₀ := Nat.le_mul_of_pos_right B (by omega)
        exact_mod_cast hBm.trans (le_max_right 2 (B * m₀))
      calc (complexity interpretation (single f) : ℝ)
          ≤ (B : ℝ) := hcomp
        _ ≤ (max 2 (B * m₀) : ℕ) * 1 := by linarith
        _ ≤ (max 2 (B * m₀) : ℕ) * ((2 : ℝ) ^ n / (n : ℝ)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (max 2 (B * m₀) : ℕ) * (2 : ℝ) ^ n / (n : ℝ) := by ring
  · let c : Circuit signature 0 1 :=
      ⟨Program.gate .empty ⟨Op.const (f Fin.elim0), Fin.elim0⟩, fun _ => .gate ⟨0, by norm_num⟩⟩
    have hc : c.Computes interpretation (single f) := by
      intro x; funext o
      have hx : x = Fin.elim0 := funext fun i => i.elim0
      subst hx
      fin_cases o; rfl
    exact (complexity_le_of_computes c hc).trans (by simp [c])

/-- Helper: computing `h' (f (idx 0) (blockOf X (idx 0)), ..., f (idx (r-1)) (blockOf X (idx
(r-1))))` costs at most `complexity h' + ∑ j, complexity (f (idx j))`. -/
private theorem complexity_junta_lift_le {k n : ℕ} (f : Fin k → BooleanFunction n) :
    ∀ {r : ℕ} (idx : Fin r → Fin k) (h' : BooleanFunction r),
      complexity interpretation
        (single (fun X : BitString (k * n) => h' (fun j => f (idx j) (blockOf X (idx j))))) ≤
      complexity interpretation (single h') +
        ∑ j : Fin r, complexity interpretation (single (f (idx j))) := by
  intro r idx h'
  -- Build a circuit `C_in : Circuit signature (k * n) r` computing `X ↦ fun j => f (idx j) (blockOf
  -- X (idx j))`.
  have hinner : ∀ (m : ℕ) (sel : Fin m → Fin k),
      ∃ C_in : Circuit signature (k * n) m,
        C_in.Computes interpretation (fun X j => f (sel j) (blockOf X (sel j))) ∧
        C_in.size ≤ ∑ j : Fin m, complexity interpretation (single (f (sel j))) := by
    intro m
    induction m with
    | zero =>
      intro sel
      refine ⟨Circuit.wiring signature Fin.elim0, fun X => funext fun j => j.elim0, by simp⟩
    | succ m ih =>
      intro sel
      obtain ⟨C₀, hC₀, hS₀⟩ := ih (fun j : Fin m => sel j.castSucc)
      obtain ⟨C₁, hC₁, hS₁⟩ := exists_computes_size_eq_complexity (I := interpretation)
        (f := single (f (sel (Fin.last m))))
      have hwire (X : BitString (k * n)) :
          (Circuit.wiring signature (fun b : Fin n => finProdFinEquiv (sel (Fin.last m), b))).eval
            interpretation X = blockOf X (sel (Fin.last m)) := by
        funext b
        simp [Circuit.eval_wiring, blockOf_eq, blockEquiv_eq]
      let C_last : Circuit signature (k * n) 1 :=
        C₁.comp (Circuit.wiring signature (fun b : Fin n => finProdFinEquiv (sel (Fin.last m), b)))
      refine ⟨C₀.append C_last, fun X => ?_, ?_⟩
      · funext j
        rw [Circuit.eval_append]
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · have hlast : Fin.last m = Fin.natAdd m (0 : Fin 1) := by ext; simp
          rw [hlast, Fin.append_right]
          simp only [C_last, Circuit.eval_comp, hwire, ← hlast]
          exact congrFun (hC₁ (blockOf X (sel (Fin.last m)))) 0
        · have hcs : j'.castSucc = Fin.castAdd 1 j' := by ext; simp
          rw [hcs, Fin.append_left, hC₀]
          simp only [hcs]
      · rw [Circuit.size_append, Circuit.size_comp, Circuit.size_wiring, zero_add, hS₁,
          Fin.sum_univ_castSucc]
        exact Nat.add_le_add_right hS₀ _
  obtain ⟨C_in, hC_in, hS_in⟩ := hinner r idx
  obtain ⟨C_h, hC_h, hS_h⟩ :=
    exists_computes_size_eq_complexity (I := interpretation) (f := single h')
  refine (complexity_le_of_computes (C_h.comp C_in) (hC_in.comp hC_h)).trans ?_
  rw [Circuit.size_comp, hS_h, add_comm]
  exact Nat.add_le_add_left hS_in _

/-- **Claim 5.1 (`claim:circuit-upper-bound`)**: if for every density-`c` distribution `H_g` on
`BitString k` we have `J_{H_g}(g, 1/2 - γ) ≤ r`, then for every `F ∈ Lift_n(g)` (`n ≥ 1`) and
every density-`c` distribution `H_F` on `BitString (k * n)`, there is a Boolean function `C_F`
agreeing with `F` on at least `1 / 2 + γ` of `H_F` whose De Morgan circuit complexity is
`O(r * 2^n / n + 2^r / r + 1)`. -/
theorem claim_circuit_upper_bound :
    ∃ C_lup : ℕ, 1 ≤ C_lup ∧
      ∀ {k n r : ℕ}, 1 ≤ n → ∀ (g : BooleanFunction k) {c γ : ℝ},
        γ ≤ 1 / 2 →
        (∀ H_g : PMF (BitString k), HasDensity c H_g →
          juntaComplexityOn H_g g (1 / 2 - γ) ≤ r) →
        ∀ F ∈ liftedClass g,
        ∀ H_F : PMF (BitString (k * n)), HasDensity c H_F →
        ∃ C_F : BooleanFunction (k * n),
          1 / 2 + γ ≤ agreement H_F F C_F ∧
          (complexity interpretation (single C_F) : ℝ) ≤
            (C_lup : ℝ) * ((r : ℝ) * (2 : ℝ) ^ n / (n : ℝ) +
              (if r = 0 then 1 else (2 : ℝ) ^ r / (r : ℝ))) := by
  obtain ⟨C_lup, hClup1, hLup, hLup0⟩ := fact_lupanov
  refine ⟨C_lup, hClup1, fun {k n r} hn g {c γ} hγ hjunta F hF H_F hHF => ?_⟩
  obtain ⟨f, hf_bal, rfl⟩ := hF
  have hInd : HasDensity c (inducedDist f H_F) := prop_induce hn f hf_bal H_F hHF
  have hJle : juntaComplexityOn (inducedDist f H_F) g (1 / 2 - γ) ≤ r := hjunta _ hInd
  -- Extract a junta attaining `juntaComplexityOn`.
  have hne : {s : ℕ | ∃ h : BooleanFunction k, IsJunta s h ∧
    distPMF (inducedDist f H_F) g h ≤ 1 / 2 - γ}.Nonempty := by
    refine ⟨k, g, ⟨Finset.univ, by simp, fun x y hxy => ?_⟩, ?_⟩
    · have : x = y := funext fun i => hxy i (Finset.mem_coe.mpr (Finset.mem_univ i))
      rw [this]
    · have hd0 : distPMF (inducedDist f H_F) g g = 0 := by
        simp only [distPMF_eq_pmfProb, pmfProb_eq_sum]; simp
      linarith
  obtain ⟨h, ⟨J, hJcard, hh_dep⟩, hdist⟩ := Nat.sInf_mem hne
  have hJle_r : J.card ≤ r := hJcard.trans hJle
  -- Write `h y = h' (fun j => y (eJ j))` using `eJ : Fin J.card ≃ J`.
  let eJ : Fin J.card ≃ J := (Fintype.equivFinOfCardEq (Fintype.card_coe J)).symm
  let h' : BooleanFunction J.card := fun v =>
    h (fun i => if hi : i ∈ J then v (eJ.symm ⟨i, hi⟩) else false)
  have hh_eq (y : BitString k) : h y = h' (fun j => y (eJ j).1) :=
    hh_dep fun i hi => by
      have hi' : i ∈ J := Finset.mem_coe.mp hi
      simp [hi']
  let C_F : BooleanFunction (k * n) := fun X => h' (fun j => f (eJ j).1 (blockOf X (eJ j).1))
  refine ⟨C_F, ?_, ?_⟩
  · -- Agreement under `H_F` equals agreement of `g` and `h` under `inducedDist f H_F`.
    have hCF (X : BitString (k * n)) : C_F X = h (fun i => f i (blockOf X i)) :=
      (hh_eq (fun i => f i (blockOf X i))).symm
    have hagr_eq : agreement H_F (liftedFun g f) C_F = agreement (inducedDist f H_F) g h := by
      simp only [agreement_eq_pmfProb, inducedDist_eq_map, pmfProb_eq_sum]
      rw [sum_map_mul]
      refine Finset.sum_congr rfl fun X _ => ?_
      simp only [hCF X, liftedFun_apply, eq_comm]
    rw [hagr_eq]
    linarith [agreement_add_distPMF (inducedDist f H_F) g h]
  · -- Circuit size bound via `complexity_junta_lift_le` and `fact_lupanov`.
    have hcomp := complexity_junta_lift_le f (fun j : Fin J.card => (eJ j).1) h'
    have hcompR : (complexity interpretation (single C_F) : ℝ) ≤
        (complexity interpretation (single h') : ℝ) +
          ∑ j : Fin J.card, (complexity interpretation (single (f (eJ j).1)) : ℝ) := by
      exact_mod_cast hcomp
    have hsum_f :
        ∑ j : Fin J.card, (complexity interpretation (single (f (eJ j).1)) : ℝ) ≤
          (J.card : ℝ) * ((C_lup : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) := by
      calc ∑ j : Fin J.card, (complexity interpretation (single (f (eJ j).1)) : ℝ)
          ≤ ∑ _j : Fin J.card, ((C_lup : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) :=
            Finset.sum_le_sum fun j _ => hLup n hn (f (eJ j).1)
        _ = (J.card : ℝ) * ((C_lup : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hJ_r : (J.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast hJle_r
    have h_f_bound :
        (J.card : ℝ) * ((C_lup : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) ≤
          (C_lup : ℝ) * ((r : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) := by
      have : (J.card : ℝ) * ((C_lup : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) =
          (C_lup : ℝ) * ((J.card : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) := by ring
      rw [this]; gcongr
    have h_h'_bound :
        (complexity interpretation (single h') : ℝ) ≤
          (C_lup : ℝ) * (if r = 0 then 1 else (2 : ℝ) ^ r / (r : ℝ)) := by
      by_cases hJ0 : J.card = 0
      · have hc1 : (complexity interpretation (single h') : ℝ) ≤ 1 := by
          -- Transport `h'` along `Fin J.card ≃ Fin 0`.
          let e0 : Fin J.card ≃ Fin 0 := finCongr hJ0
          let h0 : BooleanFunction 0 := fun x => h' (fun j => x (e0 j))
          obtain ⟨c0, hc0, hs0⟩ := exists_computes_size_eq_complexity (I :=
            interpretation) (f := single h0)
          have hc' :
              (c0.comp (Circuit.wiring signature e0.symm)).Computes interpretation (single h') := by
            intro x; funext o
            rw [Circuit.eval_comp, Circuit.eval_wiring, hc0, single_apply, single_apply]
            dsimp only [h0, Function.comp_apply]
            congr 1
          have hle1 : complexity interpretation (single h') ≤ 1 :=
            (complexity_le_of_computes _ hc').trans
              (by rw [Circuit.size_comp, Circuit.size_wiring, zero_add, hs0]; exact hLup0 h0)
          exact_mod_cast hle1
        split_ifs with hr0
        · have : (1 : ℝ) ≤ (C_lup : ℝ) := by exact_mod_cast hClup1
          linarith
        · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
          have h2r : (1 : ℝ) ≤ (2 : ℝ) ^ r / (r : ℝ) :=
            (one_le_div (by positivity)).mpr (by exact_mod_cast Nat.lt_two_pow_self.le)
          have hCl : (1 : ℝ) ≤ (C_lup : ℝ) := by exact_mod_cast hClup1
          nlinarith
      · have hJpos : 1 ≤ J.card := Nat.pos_of_ne_zero hJ0
        have hr0 : r ≠ 0 := by omega
        simp only [hr0, ↓reduceIte]
        refine (hLup J.card hJpos h').trans ?_
        -- Monotonicity of `m ↦ 2^m / m` for `1 ≤ m`: `2^a / a ≤ 2^b / b` when `1 ≤ a ≤ b`.
        have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (2 : ℝ) ^ a / (a : ℝ) ≤ (2 : ℝ) ^ b / (b : ℝ) := by
          intro a b ha hab
          induction b, hab using Nat.le_induction with
          | base => exact le_rfl
          | succ b hba ih =>
            refine ih.trans ?_
            have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha.trans hba)
            rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
            push_cast
            nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) b]
        have hstep := hmono J.card r hJpos hJle_r
        have h1 : (C_lup : ℝ) * (2 : ℝ) ^ J.card / (J.card : ℝ) =
            (C_lup : ℝ) * ((2 : ℝ) ^ J.card / (J.card : ℝ)) := by ring
        rw [h1]
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    linarith

/-! ### Soft junta complexity lower bounds (`prop:soft-junta-error` – `thm:lift-proof-overview`) -/

/-- **Proposition 5.2 (`prop:soft-junta-error`)**: for any `g : BooleanFunction k` and balanced
`f, f' : Fin k → BooleanFunction n`, setting `F = g(f)` and `F' = g(f')`, if
`unifDist F F' ≤ δ` then `softJuntaComplexity g δ ≤ ∑ i, (𝔼_x[f_i(x) f'_i(x)])²`. -/
theorem prop_soft_junta_error {k n : ℕ} (g : BooleanFunction k)
    (f f' : Fin k → BooleanFunction n) (hf : ∀ i, IsBalanced (f i)) (hf' : ∀ i, IsBalanced (f' i))
    {δ : ℝ} (hdist : unifDist (liftedFun g f) (liftedFun g f') ≤ δ) :
    softJuntaComplexity g δ ≤
      ∑ i : Fin k, (𝔼 x : BitString n, signVal (f i x) * signVal (f' i x)) ^ 2 := by
  let α : Fin k → ℝ := fun i => 𝔼 x : BitString n, signVal (f i x) * signVal (f' i x)
  have hα : ∀ i, α i ∈ Set.Icc (-1 : ℝ) 1 := fun i => by
    have h1 : |α i| ≤ 1 := by
      refine (Finset.abs_expect_le _ _).trans ?_
      refine Finset.expect_le Finset.univ_nonempty fun x _ => ?_
      rw [abs_mul, abs_signVal, abs_signVal, mul_one]
    exact abs_le.mp h1
  -- Show `unifDist (liftedFun g f) (liftedFun g f') = corrPairError g g α`.
  have heq_dist : unifDist (liftedFun g f) (liftedFun g f') = corrPairError g g α := by
    -- Express both sides as `∑_{y, y'} Pr[(y, y')] * 1_{g y ≠ g y'}` via product factorization!
    -- For each `i` and `(b, b')`, `Pr_x[f i x = b ∧ f' i x = b'] = (1/2) * ((1 + signVal b *
    -- signVal b' * α i) / 2)`.
    have hpair_prob (i : Fin k) (b b' : Bool) :
        (𝔼 x : BitString n, if f i x = b ∧ f' i x = b' then (1 : ℝ) else 0) =
          (1 / 2 : ℝ) * (if b' = b then (1 + α i) / 2 else (1 - α i) / 2) := by
      have hbal_f : (𝔼 x : BitString n, signVal (f i x)) = 0 := by
        rw [Finset.expect_eq_sum_div_card, (hf i).sum_signVal_eq_zero, zero_div]
      have hbal_f' : (𝔼 x : BitString n, signVal (f' i x)) = 0 := by
        rw [Finset.expect_eq_sum_div_card, (hf' i).sum_signVal_eq_zero, zero_div]
      have hpt (x : BitString n) :
          (if f i x = b ∧ f' i x = b' then (1 : ℝ) else 0) =
            ((1 + signVal b * signVal (f i x)) / 2) * ((1 +
              signVal b' * signVal (f' i x)) / 2) := by
        cases f i x <;> cases f' i x <;> cases b <;> cases b' <;> norm_num [signVal]
      simp_rw [hpt]
      have hexp :
          (𝔼 x : BitString n, ((1 + signVal b * signVal (f i x)) / 2) *
            ((1 + signVal b' * signVal (f' i x)) / 2)) =
          (1 + signVal b * (𝔼 x : BitString n, signVal (f i x)) +
            signVal b' * (𝔼 x : BitString n, signVal (f' i x)) +
            (signVal b * signVal b') * α i) / 4 := by
        dsimp [α]
        have hlin (x : BitString n) :
            ((1 + signVal b * signVal (f i x)) / 2) * ((1 + signVal b' * signVal (f' i x)) / 2) =
              1 / 4 + (signVal b / 4) * signVal (f i x) + (signVal b' / 4) * signVal (f' i x) +
                (signVal b * signVal b' / 4) * (signVal (f i x) * signVal (f' i x)) := by ring
        simp_rw [hlin, Finset.expect_add_distrib, Fintype.expect_const, ← Finset.mul_expect]
        ring
      rw [hexp, hbal_f, hbal_f']
      cases b <;> cases b' <;> simp [signVal] <;> ring
    -- Factor `unifDist (liftedFun g f) (liftedFun g f')` over `k` independent blocks via
    -- `blockEquiv`.
    have hL :
        unifDist (liftedFun g f) (liftedFun g f') =
          ∑ y : BitString k, ∑ y' : BitString k,
            (∏ i : Fin k, (1 / 2 : ℝ) * (if y' i = y i then (1 + α i) / 2 else (1 - α i) / 2)) *
              (if g y = g y' then 0 else 1) := by
      have h1 : unifDist (liftedFun g f) (liftedFun g f') =
          𝔼 X : BitString (k * n), if liftedFun g f X = liftedFun g f' X then (0 : ℝ) else 1 := by
        simp only [unifDist_eq_hammingDist]; unfold hammingDist
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        congr 1
        rw [← Finset.sum_boole]
        refine Finset.sum_congr rfl fun X _ => ?_
        by_cases hX : liftedFun g f X = liftedFun g f' X <;> simp [hX]
      rw [h1]
      -- Reindex `X` by `blockEquiv k n : (Fin k → BitString n) ≃ BitString (k * n)`.
      have h2 :
          (𝔼 X : BitString (k * n), if liftedFun g f X = liftedFun g f' X then (0 : ℝ) else 1) =
          𝔼 B : Fin k → BitString n,
            if g (fun i => f i (B i)) = g (fun i => f' i (B i)) then (0 : ℝ) else 1 := by
        refine (Fintype.expect_equiv (blockEquiv k n) _ _ fun B => ?_).symm
        simp [liftedFun_apply, blockOf_eq]
      rw [h2]
      -- Partition `B` by `(y, y') = (fun i => f i (B i), fun i => f' i (B i))`.
      have h3 (B : Fin k → BitString n) :
          (if g (fun i => f i (B i)) = g (fun i => f' i (B i)) then (0 : ℝ) else 1) =
          ∑ y : BitString k, ∑ y' : BitString k,
            (∏ i : Fin k, if f i (B i) = y i ∧ f' i (B i) = y' i then (1 : ℝ) else 0) *
              (if g y = g y' then 0 else 1) := by
        rw [Finset.sum_eq_single (fun i => f i (B i))]
        · rw [Finset.sum_eq_single (fun i => f' i (B i))]
          · simp
          · intro y' _ hy'
            have hex : ∃ i, f' i (B i) ≠ y' i := by
              by_contra hall; push Not at hall; exact hy' (funext hall).symm
            obtain ⟨i, hi⟩ := hex
            rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro y _ hy
          refine Finset.sum_eq_zero fun y' _ => ?_
          have hex : ∃ i, f i (B i) ≠ y i := by
            by_contra hall; push Not at hall; exact hy (funext hall).symm
          obtain ⟨i, hi⟩ := hex
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h3, Finset.expect_sum_comm, ← Finset.expect_mul]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun y' _ => ?_
      congr 1
      -- `𝔼_B ∏_i 1_{f i (B i) = y i ∧ f' i (B i) = y' i} = ∏_i 𝔼_x 1_{...}`.
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_pow,
        Nat.cast_ofNat, ← Fintype.prod_sum (fun (i : Fin k) (x : BitString n) =>
          if f i x = y i ∧ f' i x = y' i then (1 : ℝ) else 0),
        show ((2 : ℝ) ^ n) ^ k = ∏ _i : Fin k, (2 : ℝ) ^ n by simp, ← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← hpair_prob i (y i) (y' i), Finset.expect_eq_sum_div_card, Finset.card_univ,
        Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    -- Now expand `corrPairError g g α` into the exact same sum over `(y, y')`!
    have hR :
        corrPairError g g α =
          ∑ y : BitString k, ∑ y' : BitString k,
            (∏ i : Fin k, (1 / 2 : ℝ) * (if y' i = y i then (1 + α i) / 2 else (1 - α i) / 2)) *
              (if g y = g y' then 0 else 1) := by
      simp only [corrPairError_eq_expect_bernoulliAverageVec, bernoulliAverageVec_eq_sum,
        bernoulliWeightVec_eq_prod]
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      -- Reindex `P` by `y' = y + P` (`Equiv.addLeft y`).
      have hre :
          (∑ P : BitString k, (∏ i : Fin k, if P i then (1 - α i) / 2 else 1 - (1 - α i) / 2) *
            (if g (y + P) = g y then (0 : ℝ) else 1)) / (2 : ℝ) ^ k =
          ∑ y' : BitString k,
            (∏ i : Fin k, (1 / 2 : ℝ) * (if y' i = y i then (1 + α i) / 2 else (1 - α i) / 2)) *
              (if g y = g y' then 0 else 1) := by
        rw [Finset.sum_div]
        refine Fintype.sum_equiv (Equiv.addLeft y) _ _ fun P => ?_
        have hprod :
            (∏ i : Fin k, if P i then (1 - α i) / 2 else 1 - (1 - α i) / 2) / (2 : ℝ) ^ k =
              ∏ i : Fin k, (1 / 2 : ℝ) * (if (y + P) i =
                y i then (1 + α i) / 2 else (1 - α i) / 2) := by
          rw [show (2 : ℝ) ^ k = ∏ _i : Fin k, (2 : ℝ) by simp, ← Finset.prod_div_distrib]
          refine Finset.prod_congr rfl fun i _ => ?_
          simp only [Pi.add_apply, Bool.add_eq_xor]
          by_cases hP : P i = true
          · simp only [hP, Bool.xor_true, Bool.not_eq_self, ↓reduceIte]; ring
          · have hPf : P i = false := Bool.eq_false_iff.mpr hP
            simp only [hPf, Bool.false_eq_true, Bool.xor_false, ↓reduceIte]; ring
        rw [div_eq_mul_inv, mul_right_comm, ← div_eq_mul_inv, hprod]
        congr 1
        by_cases h : g y = g (y + P) <;> simp [h, eq_comm]
      exact hre
    rw [hL, hR]
  have herr : corrError g α ≤ δ := (corrError_le_corrPairError g g α).trans (heq_dist ▸ hdist)
  have hbdd : BddBelow {t : ℝ | ∃ α : Fin k → ℝ,
      (∀ i, α i ∈ Set.Icc (-1 : ℝ) 1) ∧ corrError g α ≤ δ ∧ t = ∑ i, α i ^ 2} :=
    ⟨0, by rintro t ⟨α', -, -, rfl⟩; exact Finset.sum_nonneg fun i _ => sq_nonneg _⟩
  exact csInf_le hbdd ⟨α, hα, herr, rfl⟩

/-- **Lemma 3.3 (`lem:each-circuit-covers-few-F-soft`)**: for `n ≥ 1`, any `g : BooleanFunction k`,
any `δ ≥ 0`, and any fixed function `C : BooleanFunction (k * n)`, under independent uniform
balanced inner functions `f_1, ..., f_k`,
`Pr_f[dist(C, g(f)) ≤ δ] ≤ exp(-(J̃(g, 2 δ) * 2^n / 36 - k))`. -/
theorem lem_each_circuit_covers_few_F_soft {k n : ℕ} (hn : 1 ≤ n) (g : BooleanFunction k)
    (C : BooleanFunction (k * n)) {δ : ℝ} :
    let h := 2 ^ (n - 1)
    have hN : 2 ^ n = 2 * h := by rw [← pow_succ', Nat.sub_add_cancel hn]
    let e : BitString n ≃ Fin (2 * h) := Fintype.equivFinOfCardEq (by simp [hN])
    let P_bal : PMF (BitString (2 * h)) :=
      PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)
    let toFun (w : BitString (2 * h)) : BooleanFunction n := fun x => w (e x)
    ((Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal)).toOuterMeasure
      {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ}).toReal ≤
      Real.exp (-(softJuntaComplexity g (2 * δ) * (2 : ℝ) ^ n / 36 - (k : ℝ))) := by
  intro h hN e P_bal toFun
  classical
  set P := Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal)
  -- Helper: `toFun w` is balanced whenever `w ∈ P_bal.support`.
  have hbal (w : BitString (2 * h)) (hw : w ∈ P_bal.support) : IsBalanced (toFun w) := by
    rw [PMF.mem_support_uniformOfFinset_iff] at hw
    rw [isBalanced_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hN]
    have hwt : weight (toFun w) = weight w := by
      unfold weight toFun
      exact Finset.card_bij (fun x _ => e x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun j hj => ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩)
    rw [hwt, (Finset.mem_filter.mp hw).2]
  by_cases hex : ∃ w₀ ∈ P.support, unifDist C (liftedFun g (fun i => toFun (w₀ i))) ≤ δ
  · obtain ⟨w₀, hw₀, hC0⟩ := hex
    have hbal0 : ∀ i, IsBalanced (toFun (w₀ i)) := fun i =>
      hbal (w₀ i) ((mem_support_pi_iff _ w₀).mp hw₀ i)
    -- Triangle inequality: `dist(C, F) ≤ δ` implies `dist(F₀, F) ≤ 2 δ`, hence `∑ α_i² ≥ J̃(g, 2
    -- δ)`.
    have hsub :
        ({w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ} ∩ P.support) ⊆
          {w | softJuntaComplexity g (2 * δ) ≤
            ∑ i : Fin k, ((∑ j : Fin (2 * h),
              signVal (toFun (w₀ i) (e.symm j)) * signVal (w i j)) / (2 ^ n : ℝ)) ^ 2} := by
      rintro w ⟨hwC, hwS⟩
      simp only [Set.mem_ofPred_eq] at hwC ⊢
      have hbalw : ∀ i, IsBalanced (toFun (w i)) := fun i =>
        hbal (w i) ((mem_support_pi_iff _ w).mp hwS i)
      have htri : unifDist (liftedFun g (fun i => toFun (w₀ i)))
        (liftedFun g (fun i => toFun (w i))) ≤ 2 * δ := by
        simp only [unifDist_eq_hammingDist] at hwC hC0 ⊢
        rw [Fintype.card_fin] at hwC hC0 ⊢
        have ht : (hammingDist (liftedFun g (fun i => toFun (w₀ i)))
          (liftedFun g (fun i => toFun (w i))) : ℝ) ≤
            (hammingDist C (liftedFun g (fun i => toFun (w₀ i))) : ℝ) +
              (hammingDist C (liftedFun g (fun i => toFun (w i))) : ℝ) := by
          rw [hammingDist_comm C (liftedFun g (fun i => toFun (w₀ i)))]
          exact_mod_cast hammingDist_triangle _ C _
        have hpos : (0 : ℝ) < (2 : ℝ) ^ (k * n) := by positivity
        rw [div_le_iff₀ hpos] at hwC hC0 ⊢
        linarith
      have hsoft := prop_soft_junta_error g (fun i => toFun (w₀ i)) (fun i => toFun (w i))
        hbal0 hbalw htri
      refine hsoft.trans_eq ?_
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
      congr 1
      exact (Fintype.sum_equiv e.symm _ _ fun j => by simp [toFun]).symm
    have hmeas_le :
        (P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ}).toReal ≤
          (P.toOuterMeasure {w | softJuntaComplexity g (2 * δ) ≤
            ∑ i : Fin k, ((∑ j : Fin (2 * h),
              signVal (toFun (w₀ i) (e.symm j)) * signVal (w i j)) / (2 ^ n : ℝ)) ^ 2}).toReal := by
      have h1 : P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ} =
          P.toOuterMeasure ({w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤
            δ} ∩ P.support) := by
        exact P.toOuterMeasure_apply_eq_of_inter_support_eq (by ext x; simp)
      rw [h1]
      exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
        (P.toOuterMeasure.mono hsub)
    exact hmeas_le.trans
      (lem_concentration_alphas hn (fun i => toFun (w₀ i)) (softJuntaComplexity g (2 * δ)))
  · push Not at hex
    have hzero : (P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤
      δ}).toReal = 0 := by
      have h1 : P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff]
        exact Set.disjoint_left.mpr fun w hw hle => not_lt_of_ge hle (hex w hw)
      rw [h1, ENNReal.toReal_zero]
    rw [hzero]
    exact (Real.exp_pos _).le

/-- Helper for `r_large = 1`: for any `g` with `1 ≤ juntaComplexity g δ`,
`9 / 16 ≤ J̃(g, δ / 4)`. -/
theorem nine_sixteenths_le_softJuntaComplexity_of_one_le {k : ℕ} (g : BooleanFunction k) {δ : ℝ}
    (hδ : 0 ≤ δ) (hg : 1 ≤ juntaComplexity g δ) :
    (9 / 16 : ℝ) ≤ softJuntaComplexity g (δ / 4) := by
  -- First, `g` is not `δ`-close to any constant, so `δ < p := dist(g, const) ≤ 1 / 2`.
  have hp_gt : ∀ b : Bool, δ < unifDist g (fun _ => b) := by
    intro b
    by_contra hle
    push Not at hle
    have h0 : juntaComplexity g δ ≤ 0 :=
      Nat.sInf_le ⟨∅, fun _ => b, by simp, fun _ _ _ => rfl, hle⟩
    omega
  set p : ℝ := min (unifDist g (fun _ => false)) (unifDist g (fun _ => true))
  have hδp : δ < p := lt_min (hp_gt false) (hp_gt true)
  have hp_half : p ≤ 1 / 2 := by
    have hsum : unifDist g (fun _ => false) + unifDist g (fun _ => true) = 1 := by
      have h1 := agreement_add_distPMF (PMF.uniformOfFintype (BitString k)) g (fun _ => false)
      rw [distPMF_uniform_eq_unifDist] at h1
      have h2 : agreement (PMF.uniformOfFintype (BitString k)) g (fun _ => false) =
          unifDist g (fun _ => true) := by
        rw [← distPMF_uniform_eq_unifDist]
        simp only [agreement_eq_pmfProb, distPMF_eq_pmfProb, pmfProb_eq_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        cases g x <;> simp
      linarith
    have := min_le_left (unifDist g (fun _ => false)) (unifDist g (fun _ => true))
    have := min_le_right (unifDist g (fun _ => false)) (unifDist g (fun _ => true))
    linarith
  have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδp hp_half
  -- `corrVar g 0 = 4 * p * (1 - p) ≥ 4 * δ * (1 - δ)`.
  have hcv0 : 4 * p * (1 - p) ≤ corrVar g 0 := by
    have hmean : |𝔼 x : BitString k, signVal (g x)| = 1 - 2 * p := by
      have h1 : (𝔼 x : BitString k, signVal (g x)) = 1 - 2 * unifDist g (fun _ => false) := by
        have := agreement_eq_half_mul_one_add_advantage
          (PMF.uniformOfFintype (BitString k)) g (fun _ => false)
        have h2 := agreement_add_distPMF (PMF.uniformOfFintype (BitString k)) g (fun _ => false)
        rw [distPMF_uniform_eq_unifDist] at h2
        have hadv : advantage (PMF.uniformOfFintype (BitString k)) g (fun _ => false) =
            𝔼 x : BitString k, signVal (g x) := by
          simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
          rw [Finset.expect_eq_sum_div_card]
          simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            signVal_false, one_mul, Finset.card_univ, inv_mul_eq_div, Finset.sum_div]
        linarith
      have h2 : (𝔼 x : BitString k, signVal (g x)) = 2 * unifDist g (fun _ => true) - 1 := by
        have := agreement_eq_half_mul_one_add_advantage
          (PMF.uniformOfFintype (BitString k)) g (fun _ => true)
        have h2' := agreement_add_distPMF (PMF.uniformOfFintype (BitString k)) g (fun _ => true)
        rw [distPMF_uniform_eq_unifDist] at h2'
        have hadv : advantage (PMF.uniformOfFintype (BitString k)) g (fun _ => true) =
            -(𝔼 x : BitString k, signVal (g x)) := by
          simp only [advantage_eq_pmfExpect, pmfExpect_eq_sum]
          rw [Finset.expect_eq_sum_div_card, ← neg_div, ← Finset.sum_neg_distrib]
          simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
            signVal_true, neg_one_mul, Finset.card_univ, inv_mul_eq_div, Finset.sum_div]
        linarith
      rcases le_total (unifDist g (fun _ => false)) (unifDist g (fun _ => true)) with hle | hle
      · have hp_eq : p = unifDist g (fun _ => false) := min_eq_left hle
        rw [hp_eq, h1, abs_of_nonneg (by linarith)]
      · have hp_eq : p = unifDist g (fun _ => true) := min_eq_right hle
        rw [hp_eq, h2, abs_of_nonpos (by linarith)]; ring
    have hcv0_eq : corrVar g 0 = 1 - (𝔼 x : BitString k, signVal (g x)) ^ 2 := by
      simp only [corrVar_eq_one_sub]
      have hn0 (x : BitString k) : noiseOpVec (0 : Fin k → ℝ) (fun y => signVal (g y)) x =
          𝔼 y : BitString k, signVal (g y) := by
        change noiseOpVec (fun _ => (0 : ℝ)) (fun y => signVal (g y)) x = _
        have := noiseOpVec_indicator_eq_expect_piecewise (fun y => signVal (g y)) ∅ x
        simpa [Finset.piecewise_empty] using this
      simp_rw [hn0, Fintype.expect_const]
    rw [hcv0_eq, ← sq_abs, hmean]
    nlinarith
  apply le_csInf (softJuntaComplexity_set_nonempty g (by positivity))
  rintro t ⟨α, hα, herr, rfl⟩
  set S : ℝ := ∑ i : Fin k, α i ^ 2
  by_cases hS1 : 1 ≤ S
  · linarith
  · -- Cauchy–Schwarz: `corrVar g α = 1 - 𝔼[|T_α G|²] ≤ 1 - (1 - δ/2)² = δ - δ²/4`.
    have hcs : corrVar g α ≤ δ - δ ^ 2 / 4 := by
      have h1 : 1 - δ / 2 ≤ 𝔼 x : BitString k, |noiseOpVec α (fun y => signVal (g y)) x| := by
        simp only [corrError_eq_expect] at herr
        rw [← Finset.expect_div, Finset.expect_sub_distrib, Fintype.expect_const] at herr
        linarith
      have hsq : (𝔼 x : BitString k, |noiseOpVec α (fun y => signVal (g y)) x|) ^ 2 ≤
          𝔼 x : BitString k, noiseOpVec α (fun y => signVal (g y)) x ^ 2 := by
        have hvar : 0 ≤ 𝔼 x : BitString k,
            (|noiseOpVec α (fun y => signVal (g y)) x| -
              𝔼 y : BitString k, |noiseOpVec α (fun z => signVal (g z)) y|) ^ 2 :=
          Finset.expect_nonneg fun _ _ => sq_nonneg _
        set μ := 𝔼 y : BitString k, |noiseOpVec α (fun z => signVal (g z)) y|
        have hexp :
            (𝔼 x : BitString k, (|noiseOpVec α (fun y => signVal (g y)) x| - μ) ^ 2) =
              (𝔼 x : BitString k, noiseOpVec α (fun y => signVal (g y)) x ^ 2) - μ ^ 2 := by
          have hpt (x : BitString k) :
              (|noiseOpVec α (fun y => signVal (g y)) x| - μ) ^ 2 =
                noiseOpVec α (fun y => signVal (g y)) x ^ 2 -
                  2 * μ * |noiseOpVec α (fun y => signVal (g y)) x| + μ ^ 2 := by
            rw [sub_sq, sq_abs]; ring
          simp_rw [hpt, Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const,
            ← Finset.mul_expect]
          change (𝔼 x : BitString k, noiseOpVec α (fun y => signVal (g y)) x ^ 2) - 2 * μ * μ +
            μ ^ 2 = _
          ring
        linarith
      have hpos : 0 ≤ 1 - δ / 2 := by linarith
      have hsq2 : (1 - δ / 2) ^ 2 ≤
        (𝔼 x : BitString k, |noiseOpVec α (fun y => signVal (g y)) x|) ^ 2 :=
        pow_le_pow_left₀ hpos h1 2
      simp only [corrVar_eq_one_sub]
      nlinarith
    -- On the empty mask `P = 0`, `bernoulliWeightVec p 0 = ∏ (1 - α_i²) ≥ 1 - S`.
    have hw0 : 1 - S ≤ bernoulliWeightVec (fun i => α i ^ 2) (fun _ => false) := by
      simp only [bernoulliWeightVec_eq_prod]
      simp only [Bool.false_eq_true, ↓reduceIte]
      -- Induction over `Finset` via `Finset.one_sub_sum_le_prod` (elementary 3-line proof!).
      suffices hgen : ∀ A : Finset (Fin k),
          1 - ∑ i ∈ A, α i ^ 2 ≤ ∏ i ∈ A, (1 - α i ^ 2) from hgen Finset.univ
      intro A
      induction A using Finset.induction_on with
      | empty => simp
      | insert a A ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        have ha1 : 0 ≤ α a ^ 2 ∧ α a ^ 2 ≤ 1 := ⟨sq_nonneg _, by nlinarith [(hα a).1, (hα a).2]⟩
        have hprod_nn : 0 ≤ ∏ i ∈ A, (1 - α i ^ 2) :=
          Finset.prod_nonneg fun i _ => by nlinarith [(hα i).1, (hα i).2]
        nlinarith [mul_le_mul_of_nonneg_left ih (show 0 ≤ 1 - α a ^ 2 by linarith),
          Finset.sum_nonneg (fun i (_ : i ∈ A) => sq_nonneg (α i))]
    -- `corrVar g α = 𝔼_P[corrVar g (1_P)] ≥ w(0) * corrVar g 0 ≥ (1 - S) * 4 * δ * (1 - δ)`.
    have hlb : (1 - S) * (4 * δ * (1 - δ)) ≤ corrVar g α := by
      rw [← bernoulliAverageVec_corrVar_eq α g]
      simp only [bernoulliAverageVec_eq_sum]
      have hterm :
          bernoulliWeightVec (fun i => α i ^ 2) (fun _ => false) * corrVar g 0 ≤
            ∑ P : BitString k, bernoulliWeightVec (fun i => α i ^ 2) P *
              corrVar g (fun i => if P i then 1 else 0) := by
        have h0eq : (fun i : Fin k => if (fun _ : Fin k => false) i then (1 : ℝ) else 0) = 0 := rfl
        rw [← h0eq]
        refine Finset.single_le_sum
          (f := fun P : BitString k =>
            bernoulliWeightVec (fun i => α i ^ 2) P * corrVar g (fun i => if P i then 1 else 0))
          (fun P _ => mul_nonneg
            (bernoulliWeightVec_nonneg
              (fun i => ⟨sq_nonneg _, by nlinarith [(hα i).1, (hα i).2]⟩) P)
            (corrVar_nonneg (fun i => by split_ifs <;> norm_num) g))
          (Finset.mem_univ (fun _ => false))
      have h4δ : 4 * δ * (1 - δ) ≤ 4 * p * (1 - p) := by nlinarith
      have h4δ_nn : 0 ≤ 4 * δ * (1 - δ) := by nlinarith
      have h1S_nn : 0 ≤ 1 - S := by linarith
      calc (1 - S) * (4 * δ * (1 - δ))
          ≤ bernoulliWeightVec (fun i => α i ^ 2) (fun _ => false) * (4 * δ * (1 - δ)) :=
            mul_le_mul_of_nonneg_right hw0 h4δ_nn
        _ ≤ bernoulliWeightVec (fun i => α i ^ 2) (fun _ => false) * corrVar g 0 :=
            mul_le_mul_of_nonneg_left (h4δ.trans hcv0)
              (bernoulliWeightVec_nonneg (fun i => ⟨sq_nonneg _, by nlinarith [(hα i).1,
                (hα i).2]⟩) _)
        _ ≤ _ := hterm
    by_cases hδ0 : δ = 0
    · -- If `δ = 0`, `corrVar g α = 0`, so `1 - S ≤ 0` (`S ≥ 1`) since `corrVar g 0 > 0`.
      have hcv0_pos : 0 < corrVar g 0 := by nlinarith
      have hcv_zero : corrVar g α = 0 := le_antisymm (by nlinarith) (corrVar_nonneg hα g)
      rw [← bernoulliAverageVec_corrVar_eq α g] at hcv_zero
      have hterm0 : bernoulliWeightVec (fun i => α i ^ 2) (fun _ => false) * corrVar g 0 = 0 :=
        Finset.sum_eq_zero_iff_of_nonneg (fun P _ => mul_nonneg
          (bernoulliWeightVec_nonneg (fun i => ⟨sq_nonneg _, by nlinarith [(hα i).1, (hα i).2]⟩) P)
          (corrVar_nonneg (fun i => by split_ifs <;> norm_num) g))
            |>.mp hcv_zero _ (Finset.mem_univ _)
      have hw0_zero : bernoulliWeightVec (fun i => α i ^ 2) (fun _ => false) = 0 :=
        (mul_eq_zero.mp hterm0).resolve_right hcv0_pos.ne'
      linarith
    · have hδpos : 0 < δ := lt_of_le_of_ne hδ (Ne.symm hδ0)
      by_contra hS_lt
      push Not at hS_lt
      have h1 : (7 / 16 : ℝ) * (4 * δ * (1 - δ)) < (1 - S) * (4 * δ * (1 - δ)) := by
        have : 0 < 4 * δ * (1 - δ) := by nlinarith
        nlinarith
      nlinarith

/-- **Lemma 3.2 (`lem:lower-bound-from-soft`)**: for `n ≥ 2`, `k ≤ 2^(n - 1)`, `s ≥ 1`, and
`g : BooleanFunction k` with `J̃(g, 2 δ) ≥ 9 / 16` (for `n ≥ 4`) or `≥ 1` (for `n ≥ 2`), there is
`F ∈ Lift_n(g)` such that every De Morgan circuit of size at most
`s ≤ (1 / 10^9) * J̃(g, 2 δ) * (2^n / n)` agrees with `F` on at most `1 -
  δ` of `BitString (k * n)`. -/
theorem lem_lower_bound_from_soft {k n : ℕ} (hn : 2 ≤ n) (hk : k ≤ 2 ^ (n - 1))
    (g : BooleanFunction k) {δ : ℝ} (hδ : 0 ≤ δ)
    (hJ : (4 ≤ n ∧ 9 / 16 ≤ softJuntaComplexity g (2 * δ)) ∨ 1 ≤ softJuntaComplexity g (2 * δ))
    {s : ℕ} (hs1 : 1 ≤ s)
    (hs : (s : ℝ) ≤ softJuntaComplexity g (2 * δ) * ((2 : ℝ) ^ n / (n : ℝ)) / 1000000000) :
    ∃ F ∈ liftedClass g, ∀ C : BooleanFunction (k * n),
      complexity interpretation (single C) ≤ s → unifAgree F C ≤ 1 - δ := by
  classical
  set Jt := softJuntaComplexity g (2 * δ)
  have hJt_pos : (9 / 16 : ℝ) ≤ Jt := by rcases hJ with ⟨_, h⟩ | h <;> linarith
  have hn1 : 1 ≤ n := by omega
  set h := 2 ^ (n - 1)
  have hN : 2 ^ n = 2 * h := by rw [← pow_succ', Nat.sub_add_cancel hn1]
  let e : BitString n ≃ Fin (2 * h) := Fintype.equivFinOfCardEq (by simp [hN])
  let P_bal : PMF (BitString (2 * h)) :=
    PMF.uniformOfFinset (middleLayer h) (middleLayer_nonempty h)
  let toFun (w : BitString (2 * h)) : BooleanFunction n := fun x => w (e x)
  let P := Cslib.Probability.PMF.pi (fun _ : Fin k => P_bal)
  -- Per-circuit sharp covering bound: `Pr_w[unifDist C F ≤ δ] ≤ exp(-Jt * 2^n / 30000000)`.
  have hcover (C : BooleanFunction (k * n)) :
      (P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ}).toReal ≤
        Real.exp (-(Jt * (2 : ℝ) ^ n / 30000000)) := by
    have hbal (w : BitString (2 * h)) (hw : w ∈ P_bal.support) : IsBalanced (toFun w) := by
      rw [PMF.mem_support_uniformOfFinset_iff] at hw
      rw [isBalanced_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hN]
      have hwt : weight (toFun w) = weight w := by
        unfold weight toFun
        exact Finset.card_bij (fun x _ => e x)
          (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
          (fun _ _ _ _ h => e.injective h)
          (fun j hj => ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩)
      rw [hwt, (Finset.mem_filter.mp hw).2]
    by_cases hex : ∃ w₀ ∈ P.support, unifDist C (liftedFun g (fun i => toFun (w₀ i))) ≤ δ
    · obtain ⟨w₀, hw₀, hC0⟩ := hex
      have hbal0 : ∀ i, IsBalanced (toFun (w₀ i)) := fun i =>
        hbal (w₀ i) ((mem_support_pi_iff _ w₀).mp hw₀ i)
      have hsub :
          ({w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ} ∩ P.support) ⊆
            {w | Jt ≤ ∑ i : Fin k, ((∑ j : Fin (2 * h),
              signVal (toFun (w₀ i) (e.symm j)) * signVal (w i j)) / (2 ^ n : ℝ)) ^ 2} := by
        rintro w ⟨hwC, hwS⟩
        simp only [Set.mem_ofPred_eq] at hwC ⊢
        have hbalw : ∀ i, IsBalanced (toFun (w i)) := fun i =>
          hbal (w i) ((mem_support_pi_iff _ w).mp hwS i)
        have htri : unifDist (liftedFun g (fun i => toFun (w₀ i)))
          (liftedFun g (fun i => toFun (w i))) ≤ 2 * δ := by
          simp only [unifDist_eq_hammingDist] at hwC hC0 ⊢
          rw [Fintype.card_fin] at hwC hC0 ⊢
          have ht : (hammingDist (liftedFun g (fun i => toFun (w₀ i)))
            (liftedFun g (fun i => toFun (w i))) : ℝ) ≤
              (hammingDist C (liftedFun g (fun i => toFun (w₀ i))) : ℝ) +
                (hammingDist C (liftedFun g (fun i => toFun (w i))) : ℝ) := by
            rw [hammingDist_comm C _]; exact_mod_cast hammingDist_triangle _ C _
          rw [div_le_iff₀ (by positivity)] at hwC hC0 ⊢; linarith
        refine (prop_soft_junta_error g _ _ hbal0 hbalw htri).trans_eq ?_
        refine Finset.sum_congr rfl fun i _ => ?_
        congr 1
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        congr 1; exact (Fintype.sum_equiv e.symm _ _ fun j => by simp [toFun]).symm
      have hmeas_le :
          (P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ}).toReal ≤
            (P.toOuterMeasure {w | Jt ≤
              ∑ i : Fin k, ((∑ j : Fin (2 * h),
                signVal (toFun (w₀ i)
                  (e.symm j)) * signVal (w i j)) / (2 ^ n : ℝ)) ^ 2}).toReal := by
        have h1 := P.toOuterMeasure_apply_eq_of_inter_support_eq
          (s := {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ})
          (t := {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ} ∩ P.support)
          (by ext x; simp)
        rw [h1]
        exact ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)
          (P.toOuterMeasure.mono hsub)
      exact hmeas_le.trans (lem_concentration_alphas_sharp hn hk (fun i => toFun (w₀ i)) hbal0 hJ)
    · push Not at hex
      have h1 : P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ} = 0 := by
        rw [PMF.toOuterMeasure_apply_eq_zero_iff]
        exact Set.disjoint_left.mpr fun w hw hle => not_lt_of_ge hle (hex w hw)
      rw [h1, ENNReal.toReal_zero]; exact (Real.exp_pos _).le
  -- Union bound over `G := (computableFunctions (k * n) s).toFinite.toFinset`.
  have hfin := (computableFunctions (k * n) s).toFinite
  let G := hfin.toFinset
  have hcount : ((G.card : ℝ) * Real.exp (-(Jt * (2 : ℝ) ^ n / 30000000))) < 1 := by
    have hcard_le : (G.card : ℝ) ≤ (2 : ℝ) ^ computableFunctionsLogBound (k * n) s := by
      rw [← Set.ncard_eq_toFinset_card _ hfin]
      exact_mod_cast card_computableFunctions_le_two_pow (k * n) s
    -- Show `computableFunctionsLogBound (k * n) s * log 2 < Jt * 2^n / 30000000`.
    have hlog2 : Real.log 2 < 1 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      linarith [Real.exp_one_gt_d9]
    have hL : Nat.clog 2 (k * n + s + 1) ≤ 3 * n := by
      -- Since `k ≤ 2^(n-1)` and `s ≤ Jt * 2^n / n ≤ k * 2^n ≤ 2^(2n)`, `k * n + s + 1 ≤ 2^(3 n)`.
      have hJt_le_k : Jt ≤ (k : ℝ) :=
        (softJuntaComplexity_le_juntaComplexity g (by positivity)).trans
          (by exact_mod_cast
            (juntaComplexity_le_card g (by positivity)).trans_eq (Fintype.card_fin k))
      have hs_le : s ≤ 2 ^ (2 * n) := by
        have hk2n : (k : ℝ) ≤ (2 : ℝ) ^ n := by
          have : k ≤ 2 ^ n := hk.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
          exact_mod_cast this
        have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
        have h1 : (s : ℝ) ≤ (2 : ℝ) ^ (2 * n) := by
          calc (s : ℝ) ≤ Jt * ((2 : ℝ) ^ n / (n : ℝ)) / 1000000000 := hs
            _ ≤ (k : ℝ) * ((2 : ℝ) ^ n / 1) / 1 := by
                have hdiv : (2 : ℝ) ^ n / (n : ℝ) ≤ (2 : ℝ) ^ n / 1 := by gcongr
                have hmul : Jt * ((2 : ℝ) ^ n / (n : ℝ)) ≤ (k : ℝ) * ((2 : ℝ) ^ n / 1) :=
                  mul_le_mul hJt_le_k hdiv (by positivity) (by positivity)
                linarith
            _ ≤ (2 : ℝ) ^ n * (2 : ℝ) ^ n := by nlinarith
            _ = (2 : ℝ) ^ (2 * n) := by rw [← pow_add, two_mul]
        exact_mod_cast h1
      have hkn : k * n ≤ 2 ^ (2 * n) := by
        have hk2 : k ≤ 2 ^ n := hk.trans (Nat.pow_le_pow_right (by norm_num) (by omega))
        have hn2 : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
        calc k * n ≤ 2 ^ n * 2 ^ n := Nat.mul_le_mul hk2 hn2
          _ = 2 ^ (2 * n) := by rw [← pow_add, two_mul]
      have hsum_le : k * n + s + 1 ≤ 2 ^ (3 * n) := by
        have h4 : 2 ^ (2 * n) + 2 ^ (2 * n) + 1 ≤ 2 ^ (3 * n) := by
          have h2n : 1 ≤ 2 ^ (2 * n) := Nat.one_le_pow _ _ (by norm_num)
          have h3 : 2 ^ (2 * n) * 4 ≤ 2 ^ (3 * n) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
            exact Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        omega
      exact (Nat.clog_le_iff_le_pow (by norm_num)).mpr hsum_le
    -- For `s ≥ 1`: `(s + 1) ≤ 2 * s`, `2 * L + 3 ≤ 6 * n + 3 ≤ 9 * n`, so `(s + 1) * (2 * L + 3) ≤
    -- 18 * s * n ≤ (18 / 10^9) * Jt * 2^n < Jt * 2^n / 30000000`.
    have hbound_log :
        (computableFunctionsLogBound (k * n) s : ℝ) < Jt * (2 : ℝ) ^ n / 30000000 := by
      have hclogR : (Nat.clog 2 (k * n + s + 1) : ℝ) ≤ 3 * (n : ℝ) := by exact_mod_cast hL
      have hs1R : (s : ℝ) + 1 ≤ 2 * (s : ℝ) := by
        have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        linarith
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
      have h9n : 2 * (Nat.clog 2 (k * n + s + 1) : ℝ) + 3 ≤ 9 * (n : ℝ) := by linarith
      have hprod : (computableFunctionsLogBound (k * n) s : ℝ) ≤ 18 * (s : ℝ) * (n : ℝ) := by
        unfold computableFunctionsLogBound
        push_cast
        nlinarith
      have hsn : (s : ℝ) * (n : ℝ) ≤ Jt * (2 : ℝ) ^ n / 1000000000 := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
        have := mul_le_mul_of_nonneg_right hs hn_pos.le
        refine this.trans_eq ?_
        field_simp
      have hJt2n_pos : 0 < Jt * (2 : ℝ) ^ n := by positivity
      linarith
    calc (G.card : ℝ) * Real.exp (-(Jt * (2 : ℝ) ^ n / 30000000))
        ≤ (2 : ℝ) ^ computableFunctionsLogBound (k * n) s *
            Real.exp (-(Jt * (2 : ℝ) ^ n / 30000000)) :=
          mul_le_mul_of_nonneg_right hcard_le (Real.exp_pos _).le
      _ = Real.exp ((computableFunctionsLogBound (k * n) s : ℝ) * Real.log 2 -
            Jt * (2 : ℝ) ^ n / 30000000) := by
          rw [Real.exp_sub, ← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num),
            mul_comm (Real.log 2), Real.exp_neg, ← div_eq_mul_inv]
      _ < Real.exp 0 := by
          refine Real.exp_lt_exp.mpr ?_
          have hnn : (0 : ℝ) ≤ (computableFunctionsLogBound (k * n) s : ℝ) := Nat.cast_nonneg _
          have hmul : (computableFunctionsLogBound (k * n) s : ℝ) * Real.log 2 ≤
              (computableFunctionsLogBound (k * n) s : ℝ) := by
            nlinarith
          linarith
      _ = 1 := Real.exp_zero
  -- By union bound, some `w ∈ P.support` avoids all `C ∈ G`!
  have hunion :
      (P.toOuterMeasure (⋃ C ∈ G, {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤
        δ})).toReal < 1 := by
    have hle :
        (P.toOuterMeasure (⋃ C ∈ G, {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤
          δ})).toReal ≤
          ∑ C ∈ G, (P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤
            δ}).toReal := by
      have hbi := MeasureTheory.measure_biUnion_finset_le (μ := P.toOuterMeasure) G
        (fun C => {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ})
      have htop : (∑ C ∈ G, P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤
        δ}) ≠ ⊤ :=
        ENNReal.sum_ne_top.mpr fun C _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
      rw [← ENNReal.toReal_sum (fun C _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _)]
      exact ENNReal.toReal_mono htop hbi
    calc (P.toOuterMeasure (⋃ C ∈ G, {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤
      δ})).toReal
        ≤ ∑ C ∈ G, (P.toOuterMeasure {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤
          δ}).toReal := hle
      _ ≤ ∑ _C ∈ G, Real.exp (-(Jt * (2 : ℝ) ^ n / 30000000)) :=
          Finset.sum_le_sum fun C _ => hcover C
      _ = (G.card : ℝ) * Real.exp (-(Jt * (2 : ℝ) ^ n / 30000000)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ < 1 := hcount
  obtain ⟨w, hw_supp, hw_good⟩ :
      ∃ w ∈ P.support, w ∉ ⋃ C ∈ G, {w | unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ} := by
    by_contra! hall
    rw [(PMF.toOuterMeasure_apply_eq_one_iff P _).mpr hall, ENNReal.toReal_one] at hunion
    exact lt_irrefl _ hunion
  have hbal_w : ∀ i, IsBalanced (toFun (w i)) := fun i => by
    have hmem := (mem_support_pi_iff _ w).mp hw_supp i
    rw [PMF.mem_support_uniformOfFinset_iff] at hmem
    rw [isBalanced_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, hN]
    have hwt : weight (toFun (w i)) = weight (w i) := by
      unfold weight toFun
      exact Finset.card_bij (fun x _ => e x)
        (fun x hx => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩)
        (fun _ _ _ _ h => e.injective h)
        (fun j hj => ⟨e.symm j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          simpa using (Finset.mem_filter.mp hj).2⟩, e.apply_symm_apply j⟩)
    rw [hwt, (Finset.mem_filter.mp hmem).2]
  refine ⟨liftedFun g (fun i => toFun (w i)), ⟨fun i => toFun (w i), hbal_w, rfl⟩, fun C hC => ?_⟩
  have hCG : C ∈ G :=
    hfin.mem_toFinset.mpr
      (Cslib.Circuits.Boolean.mem_computableFunctions.mpr (complexity_le_iff.mp hC))
  have hnot : ¬ unifDist C (liftedFun g (fun i => toFun (w i))) ≤ δ := by
    intro hle
    exact hw_good (Set.mem_biUnion hCG hle)
  have hgt : δ < unifDist (liftedFun g (fun i => toFun (w i))) C := by
    rw [show unifDist (liftedFun g (fun i => toFun (w i))) C =
      unifDist C (liftedFun g (fun i => toFun (w i))) by
      simp only [unifDist_eq_hammingDist]; rw [hammingDist_comm]]
    exact not_le.mp hnot
  simp only [unifAgree_eq_one_sub]
  linarith

/-- Helper: parity on `n ≥ 1` bits is balanced, and for `n ≥ 2` every single input bit is
uncorrelated with any function lifted through parity, so every size-`0` circuit (a projection)
agrees on exactly `1 / 2`. -/
private theorem exists_lifted_size_zero_hard {k n : ℕ} (hn : 1 ≤ n) (hk : k ≤ 2 ^ (n - 1))
    (g : BooleanFunction k) {δ : ℝ} (hδ : 0 ≤ δ) (hg : 1 ≤ juntaComplexity g δ) :
    ∃ F ∈ liftedClass g, ∀ C : BooleanFunction (k * n),
      complexity interpretation (single C) ≤ 0 → unifAgree F C ≤ 1 - δ / 8 := by
  -- First note `δ < 1 / 2`, so `1 / 2 ≤ 1 - δ / 8`.
  have hδ_lt : δ < 1 / 2 := by
    by_contra hge
    push Not at hge
    have hsum : unifDist g (fun _ => false) + unifDist g (fun _ => true) = 1 := by
      have h1 := agreement_add_distPMF (PMF.uniformOfFintype (BitString k)) g (fun _ => false)
      rw [distPMF_uniform_eq_unifDist] at h1
      have h2 : agreement (PMF.uniformOfFintype (BitString k)) g (fun _ => false) =
          unifDist g (fun _ => true) := by
        rw [← distPMF_uniform_eq_unifDist]
        simp only [agreement_eq_pmfProb, distPMF_eq_pmfProb, pmfProb_eq_sum]
        refine Finset.sum_congr rfl fun x _ => by cases g x <;> simp
      linarith
    have hmin : min (unifDist g (fun _ => false)) (unifDist g (fun _ => true)) ≤ 1 / 2 := by
      have := min_le_left (unifDist g (fun _ => false)) (unifDist g (fun _ => true))
      have := min_le_right (unifDist g (fun _ => false)) (unifDist g (fun _ => true))
      linarith
    rcases le_total (unifDist g (fun _ => false)) (unifDist g (fun _ => true)) with hle | hle
    · have h1 : unifDist g (fun _ => false) ≤ δ := by linarith [min_eq_left hle]
      have h0 : juntaComplexity g δ ≤ 0 :=
        Nat.sInf_le ⟨∅, fun _ => false, by simp, fun _ _ _ => rfl, h1⟩
      omega
    · have h1 : unifDist g (fun _ => true) ≤ δ := by linarith [min_eq_right hle]
      have h0 : juntaComplexity g δ ≤ 0 :=
        Nat.sInf_le ⟨∅, fun _ => true, by simp, fun _ _ _ => rfl, h1⟩
      omega
  -- Every size-`0` De Morgan circuit computes a projection `X ↦ X p`.
  have hsize0 : ∀ C : BooleanFunction (k * n), complexity interpretation (single C) ≤ 0 →
      ∃ p : Fin (k * n), C = fun X => X p := by
    intro C hC
    obtain ⟨c, hc, hcs⟩ := exists_computes_size_eq_complexity (I := interpretation) (f := single C)
    have hcs0 : c.size = 0 := by omega
    -- `c.outputs 0` is a `Wire (k * n) c.size`; since `c.size = 0`, it must be `.input p`.
    cases hout : c.outputs 0 with
    | input p =>
      refine ⟨p, funext fun X => ?_⟩
      have hev := congrFun (hc X) 0
      simp only [Circuit.eval, Function.comp_apply, hout, single_apply, Program.trace_input] at hev
      exact hev.symm
    | gate j =>
      have hlt := j.isLt
      omega
  by_cases hn2 : 2 ≤ n
  · -- For `n ≥ 2`, take `f_i = parityOn univ` (balanced, and flipping another bit in block `i`
    -- negates `f_i` while preserving `X p`).
    let par : BooleanFunction n := fun x => parityOn Finset.univ x
    have hpar_bal : IsBalanced par := by
      -- Flipping bit `0` is a bijection swapping `par = false` and `par = true`.
      let i₀ : Fin n := ⟨0, by omega⟩
      let flipBit (x : BitString n) : BitString n := Function.update x i₀ (!x i₀)
      have hflip_invol : Function.Involutive flipBit := fun x => by
        ext j; dsimp [flipBit]; by_cases hj : j = i₀ <;> simp [hj]
      let eFlip : BitString n ≃ BitString n :=
        { toFun := flipBit, invFun := flipBit, left_inv := hflip_invol, right_inv := hflip_invol }
      have heFlip (x : BitString n) : eFlip x = Function.update x i₀ (!x i₀) := rfl
      have hflip (x : BitString n) : par (eFlip x) = !par x := by
        dsimp [par]
        rw [heFlip, ← Finset.insert_erase (Finset.mem_univ i₀),
          parityOn_insert (Finset.notMem_erase _ _), parityOn_insert (Finset.notMem_erase _ _)]
        have hrest : parityOn (Finset.univ.erase i₀) (Function.update x i₀ (!x i₀)) =
            parityOn (Finset.univ.erase i₀) x := by
          have hchi : chi ℝ (Finset.univ.erase i₀) (Function.update x i₀ (!x i₀)) =
              chi ℝ (Finset.univ.erase i₀) x := by
            unfold chi
            refine Finset.prod_congr rfl fun j hj => by
              rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
          rw [chi_eq_neg_one_pow_parityOn, chi_eq_neg_one_pow_parityOn] at hchi
          cases h1 : parityOn (Finset.univ.erase i₀) (Function.update x i₀ (!x i₀)) <;>
            cases h2 : parityOn (Finset.univ.erase i₀) x <;>
            simp [h1, h2] at hchi ⊢ <;> norm_num at hchi
        rw [Function.update_self, hrest]
        cases x i₀ <;> cases parityOn (Finset.univ.erase i₀) x <;> rfl
      rw [isBalanced_iff_card_filter]
      refine Finset.card_bij (fun x _ => eFlip x) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        rw [hflip, hx]; rfl
      · intro x₁ _ x₂ _ hEq; exact eFlip.injective hEq
      · intro y hy
        refine ⟨eFlip y, ?_, eFlip.apply_symm_apply y⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        have : par (eFlip y) = !par y := hflip y
        rw [this, hy]; rfl
    refine ⟨liftedFun g (fun _ => par), ⟨fun _ => par, fun _ => hpar_bal, rfl⟩, fun C hC => ?_⟩
    obtain ⟨p, rfl⟩ := hsize0 C hC
    -- Show `unifAgree (liftedFun g (fun _ => par)) (fun X => X p) = 1 / 2` by flipping another bit
    -- `q` in the same block!
    rcases hpair : finProdFinEquiv.symm p with ⟨ib, jb⟩
    have hfp : finProdFinEquiv (ib, jb) = p := by rw [← hpair, Equiv.apply_symm_apply]
    let jb' : Fin n := ⟨(jb.val + 1) % n, Nat.mod_lt _ (by omega)⟩
    have hjb_ne : jb' ≠ jb := by
      intro heq
      have hv : (jb.val + 1) % n = jb.val := congrArg Fin.val heq
      have hlt := jb.isLt
      by_cases hlast : jb.val + 1 < n
      · rw [Nat.mod_eq_of_lt hlast] at hv; omega
      · have hEq : jb.val + 1 = n := by omega
        rw [hEq, Nat.mod_self] at hv; omega
    let q : Fin (k * n) := finProdFinEquiv (ib, jb')
    have hpq : q ≠ p := by
      intro heq
      have h1 : (ib, jb') = (ib, jb) := finProdFinEquiv.injective (heq.trans hfp.symm)
      exact hjb_ne (congrArg Prod.snd h1)
    let flipPQ (X : BitString (k * n)) : BitString (k * n) :=
      Function.update (Function.update X p (!X p)) q (!X q)
    have hflipPQ_invol : Function.Involutive flipPQ := fun X => by
      ext r
      dsimp [flipPQ]
      by_cases hrq : r = q
      · subst hrq; simp
      · by_cases hrp : r = p
        · subst hrp; simp [hpq.symm]
        · simp [hrq, hrp]
    let ePQ : BitString (k * n) ≃ BitString (k * n) :=
      { toFun := flipPQ, invFun := flipPQ, left_inv := hflipPQ_invol, right_inv := hflipPQ_invol }
    have hePQ (X : BitString (k * n)) :
        ePQ X = Function.update (Function.update X p (!X p)) q (!X q) := rfl
    have hblock (Y : BitString (k * n)) (i : Fin k) (j : Fin n) :
        blockOf Y i j = Y (finProdFinEquiv (i, j)) := rfl
    have hF_pres (X : BitString (k * n)) : liftedFun g (fun _ => par) (ePQ X) =
      liftedFun g (fun _ => par) X := by
      simp only [liftedFun_apply]
      congr 1; funext i
      have hchi : chi ℝ Finset.univ (blockOf (ePQ X) i) = chi ℝ Finset.univ (blockOf X i) := by
        unfold chi
        by_cases hi : i = ib
        · subst hi
          have hmem_p : jb ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ _
          have hmem_q : jb' ∈ (Finset.univ.erase jb) :=
            Finset.mem_erase.mpr ⟨hjb_ne, Finset.mem_univ _⟩
          rw [← Finset.mul_prod_erase _ _ hmem_p, ← Finset.mul_prod_erase _ _ hmem_p,
            ← Finset.mul_prod_erase _ _ hmem_q, ← Finset.mul_prod_erase _ _ hmem_q]
          have hp_block : blockOf (ePQ X) i jb = !(blockOf X i jb) := by
            rw [hblock, hblock, hePQ, hfp, Function.update_of_ne hpq.symm, Function.update_self]
          have hq_block : blockOf (ePQ X) i jb' = !(blockOf X i jb') := by
            rw [hblock, hblock, hePQ]
            change Function.update (Function.update X p (!X p)) q (!X q) q = !(X q)
            rw [Function.update_self]
          have hrest :
              (∏ x ∈ (Finset.univ.erase jb).erase jb', ((-1 : ℝ) ^ (blockOf (ePQ X) i x).toNat)) =
                ∏ x ∈ (Finset.univ.erase jb).erase jb', ((-1 : ℝ) ^ (blockOf X i x).toNat) := by
            refine Finset.prod_congr rfl fun x hx => ?_
            have hxj : x ≠ jb := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
            have hxj' : x ≠ jb' := (Finset.mem_erase.mp hx).1
            have hne_p : finProdFinEquiv (i, x) ≠ p := fun heq =>
              hxj (congrArg Prod.snd (finProdFinEquiv.injective (heq.trans hfp.symm)))
            have hne_q : finProdFinEquiv (i, x) ≠ q := fun heq =>
              hxj' (congrArg Prod.snd (finProdFinEquiv.injective heq))
            rw [hblock, hblock, hePQ, Function.update_of_ne hne_q, Function.update_of_ne hne_p]
          rw [hp_block, hq_block, hrest]
          cases blockOf X i jb <;> cases blockOf X i jb' <;> simp
        · refine Finset.prod_congr rfl fun x _ => ?_
          have hne_p : finProdFinEquiv (i, x) ≠ p := fun heq =>
            hi (congrArg Prod.fst (finProdFinEquiv.injective (heq.trans hfp.symm)))
          have hne_q : finProdFinEquiv (i, x) ≠ q := fun heq =>
            hi (congrArg Prod.fst (finProdFinEquiv.injective heq))
          rw [hblock, hblock, hePQ, Function.update_of_ne hne_q, Function.update_of_ne hne_p]
      rw [chi_eq_neg_one_pow_parityOn, chi_eq_neg_one_pow_parityOn] at hchi
      dsimp [par]
      cases h1 : parityOn Finset.univ (blockOf (ePQ X) i) <;>
        cases h2 : parityOn Finset.univ (blockOf X i) <;>
        simp [h1, h2] at hchi ⊢ <;> norm_num at hchi
    have hp_flip (X : BitString (k * n)) : ePQ X p = !(X p) := by
      rw [hePQ, Function.update_of_ne hpq.symm, Function.update_self]
    have hhalf : unifDist (liftedFun g (fun _ => par)) (fun X => X p) = 1 / 2 := by
      have h1 : unifDist (liftedFun g (fun _ => par)) (fun X => X p) =
          𝔼 X : BitString (k * n), if liftedFun g (fun _ => par) X = X p then (0 : ℝ) else 1 := by
        simp only [unifDist_eq_hammingDist]; unfold hammingDist
        rw [Finset.expect_eq_sum_div_card, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        congr 1; simp [Finset.sum_ite]
      have h2 : unifDist (liftedFun g (fun _ => par)) (fun X => X p) =
          𝔼 X : BitString (k * n), if liftedFun g (fun _ => par) (ePQ X) =
            ePQ X p then (0 : ℝ) else 1 := by
        rw [h1]; exact (Fintype.expect_equiv ePQ _ _ fun _ => rfl).symm
      have hsum :
          (𝔼 X : BitString (k * n), if liftedFun g (fun _ => par) X = X p then (0 : ℝ) else 1) +
          (𝔼 X : BitString (k * n), if liftedFun g (fun _ => par) (ePQ X) =
            ePQ X p then (0 : ℝ) else 1) = 1 := by
        have h1c : (1 : ℝ) = 𝔼 _X : BitString (k * n), (1 : ℝ) :=
          (Fintype.expect_const (1 : ℝ)).symm
        rw [← Finset.expect_add_distrib, h1c]
        refine Finset.expect_congr rfl fun X _ => ?_
        rw [hF_pres X, hp_flip X]
        cases liftedFun g (fun _ => par) X <;> cases X p <;> simp
      linarith
    simp only [unifAgree_eq_one_sub]
    linarith
  · -- For `n = 1`, `k ≤ 1` and `1 ≤ J(g, δ)` force `k = 1` and `g` nonconstant on `1` bit.
    have hn1 : n = 1 := by omega
    have hk1 : k = 1 := by
      have hk_le : k ≤ 1 := by simpa [hn1] using hk
      by_contra hne
      have hk0 : k = 0 := by omega
      subst hk0
      have h0 : juntaComplexity g δ ≤ 0 := Nat.sInf_le ⟨∅, g, by simp, fun x y _ => by
        have : x = y := funext fun i => i.elim0; rw [this], by simp [hammingDist_self, hδ]⟩
      omega
    subst hn1; subst hk1
    -- `g : BitString 1 → Bool` is nonconstant, so either `g = fun x => x 0` or `g = fun x => !x 0`.
    have hg_nc : g (fun _ => false) ≠ g (fun _ => true) := by
      intro heq
      have hconst : g = fun _ => g (fun _ => false) := funext fun x => by
        have hx : x = fun _ => x 0 := funext fun i => by fin_cases i; rfl
        rw [hx]; cases x 0 <;> simp [heq]
      have h0 : juntaComplexity g δ ≤ 0 := Nat.sInf_le ⟨∅, fun _ => g (fun _ => false), by simp,
        fun _ _ _ => rfl, by rw [← hconst, hammingDist_self]; simpa using hδ⟩
      omega
    have hgt : g (fun _ => true) = !g (fun _ => false) := by
      cases h1 : g (fun _ => false) <;> cases h2 : g (fun _ => true) <;> simp_all
    -- Pick `f₀` balanced (`fun x => x 0` or `fun x => !x 0`) so that `liftedFun g (fun _ => f₀) =
    -- fun X => !X 0`.
    let f₀ : BooleanFunction 1 :=
      if g (fun _ => false) = true then (fun x => x 0) else (fun x => !x 0)
    have hf₀_bal : IsBalanced f₀ := by
      rw [isBalanced_iff, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      dsimp [f₀]; split_ifs <;> decide
    have hF_eq : liftedFun g (fun _ => f₀) = fun X : BitString (1 * 1) => !X 0 := by
      funext X
      have hX : blockOf X 0 0 = X 0 := by
        simp [blockOf_eq, blockEquiv_eq, finProdFinEquiv]
      have harg : (fun i : Fin 1 => f₀ (blockOf X i)) = fun _ => f₀ (blockOf X 0) := by
        funext i; fin_cases i; rfl
      simp only [liftedFun_apply]
      rw [harg]
      dsimp [f₀]
      cases hgf : g (fun _ => false) <;> cases hX0 : X 0 <;> simp [hX, hX0, hgf, hgt]
    refine ⟨liftedFun g (fun _ => f₀), ⟨fun _ => f₀, fun _ => hf₀_bal, rfl⟩, fun C hC => ?_⟩
    obtain ⟨p, rfl⟩ := hsize0 C hC
    have hp0 : p = 0 := by fin_cases p; rfl
    rw [hp0, hF_eq]
    have hdist1 : unifDist (fun X : BitString (1 * 1) => !X 0) (fun X => X 0) = 1 := by
      simp only [unifDist_eq_hammingDist]; unfold hammingDist
      have hcard : (Finset.univ.filter fun X : BitString (1 * 1) => (!X 0) ≠ X 0).card = 2 := by
        decide
      rw [Fintype.card_fin]
      change ((Finset.univ.filter fun X : BitString (1 * 1) => (!X 0) ≠ X 0).card : ℝ) /
        (2 : ℝ) ^ (1 * 1) = 1
      rw [hcard]; norm_num
    simp only [unifAgree_eq_one_sub]
    rw [hdist1]
    linarith

/-- **Theorem 5.1 (`thm:lift-proof-formal`)**: there exists an absolute constant `c₀ > 0`
(explicitly `c₀ = 1 / (2 * 10^9)`) such that for all `n ≥ 1`, `k ≤ 2^(n - 1)`, `δ ≥ 0`,
`r_large ≥ 1`, and `g : BooleanFunction k` with `J(g, δ) ≥ r_large`, there exists `F ∈ Lift_n(g)`
such that every De Morgan circuit of size at most `c₀ * r_large * 2^n / n` agrees with `F` on at
most `1 - δ / 8` of `BitString (k * n)`. -/
theorem thm_lift_formal :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      ∀ {k n r_large : ℕ}, 1 ≤ n → k ≤ 2 ^ (n - 1) → 1 ≤ r_large →
        ∀ (g : BooleanFunction k) {δ : ℝ}, 0 ≤ δ → r_large ≤ juntaComplexity g δ →
        ∃ F ∈ liftedClass g, ∀ C : BooleanFunction (k * n),
          (complexity interpretation (single C) : ℝ) ≤ c₀ * (r_large : ℝ) * (2 : ℝ) ^ n / (n : ℝ) →
          unifAgree F C ≤ 1 - δ / 8 := by
  refine ⟨1 / 2000000000, by norm_num, fun {k n r_large} hn hk hr g {δ} hδ hg => ?_⟩
  set s : ℕ := ⌊(1 / 2000000000 : ℝ) * (r_large : ℝ) * (2 : ℝ) ^ n / (n : ℝ)⌋₊
  have hs_iff : ∀ C : BooleanFunction (k * n),
      (complexity interpretation (single C) : ℝ) ≤
        (1 / 2000000000 : ℝ) * (r_large : ℝ) * (2 : ℝ) ^ n / (n : ℝ) ↔
        complexity interpretation (single C) ≤ s := fun C =>
    ⟨fun h => Nat.le_floor h, fun h => (Nat.cast_le.mpr h).trans (Nat.floor_le (by positivity))⟩
  by_cases hs0 : s = 0
  · obtain ⟨F, hF, hhard⟩ := exists_lifted_size_zero_hard hn hk g hδ (hr.trans hg)
    exact ⟨F, hF, fun C hC => hhard C ((hs_iff C).mp hC |> fun h => hs0 ▸ h)⟩
  · have hs1 : 1 ≤ s := Nat.pos_of_ne_zero hs0
    have hJt_ge : (r_large : ℝ) / 2 ≤ softJuntaComplexity g (δ / 4) := by
      have h1 := half_juntaComplexity_four_mul_le_softJuntaComplexity g (show 0 ≤
        δ / 4 by positivity)
      rw [show 4 * (δ / 4) = δ by ring] at h1
      have h2 : (r_large : ℝ) ≤ (juntaComplexity g δ : ℝ) := by exact_mod_cast hg
      linarith
    have hJt_sharp : (4 ≤ n ∧ 9 / 16 ≤ softJuntaComplexity g (2 * (δ / 8))) ∨
        1 ≤ softJuntaComplexity g (2 * (δ / 8)) := by
      rw [show 2 * (δ / 8) = δ / 4 by ring]
      by_cases hr2 : 2 ≤ r_large
      · right
        have : (2 : ℝ) ≤ (r_large : ℝ) := by exact_mod_cast hr2
        linarith
      · have hr1 : r_large = 1 := by omega
        -- Since `s ≥ 1`, `2^n / n ≥ 2 * 10^8`, forcing `n ≥ 4`!
        left
        have hn4 : 4 ≤ n := by
          by_contra hn_lt
          have hle8 : (2 : ℝ) ^ n / (n : ℝ) ≤ 8 := by
            have hn_cases : n = 1 ∨ n = 2 ∨ n = 3 := by omega
            rcases hn_cases with rfl | rfl | rfl <;> norm_num
          have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
          have h2 := (Nat.floor_le (by positivity)).trans' h1
          rw [hr1, Nat.cast_one,
            show (1 / 2000000000 : ℝ) * 1 * (2 : ℝ) ^ n / (n : ℝ) =
              (1 / 2000000000 : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) by ring] at h2
          linarith
        exact ⟨hn4, nine_sixteenths_le_softJuntaComplexity_of_one_le g hδ (hr.trans hg)⟩
    have hn2 : 2 ≤ n := by
      rcases hJt_sharp with ⟨hn4, _⟩ | _
      · omega
      · -- `s ≥ 1` with `r_large ≤ k ≤ 2^(n-1)` implies `n ≥ 2`.
        by_contra hn_lt
        have hn1 : n = 1 := by omega
        have hk_le : k ≤ 1 := by simpa [hn1] using hk
        have hr_le : r_large ≤ 1 :=
          hg.trans ((juntaComplexity_le_card g hδ).trans (by simp [hk_le]))
        have h1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
        have h2 := (Nat.floor_le (by positivity)).trans' h1
        have hrR : (r_large : ℝ) ≤ 1 := by exact_mod_cast hr_le
        rw [hn1] at h2; norm_num at h2; nlinarith
    have hs_bound : (s : ℝ) ≤
      softJuntaComplexity g (2 * (δ / 8)) * ((2 : ℝ) ^ n / (n : ℝ)) / 1000000000 := by
      have hfl : (s : ℝ) ≤ (1 / 2000000000 : ℝ) * (r_large : ℝ) * (2 : ℝ) ^ n / (n : ℝ) :=
        Nat.floor_le (by positivity)
      rw [show 2 * (δ / 8) = δ / 4 by ring]
      have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) := by positivity
      have hmul := mul_le_mul_of_nonneg_right hJt_ge h2n_nn
      have hrew : (1 / 2000000000 : ℝ) * (r_large : ℝ) * (2 : ℝ) ^ n / (n : ℝ) =
          ((r_large : ℝ) / 2 * ((2 : ℝ) ^ n / (n : ℝ))) / 1000000000 := by ring
      linarith
    obtain ⟨F, hF, hhard⟩ := lem_lower_bound_from_soft hn2 hk g (show 0 ≤ δ / 8 by positivity)
      hJt_sharp hs1 hs_bound
    exact ⟨F, hF, fun C hC => hhard C ((hs_iff C).mp hC)⟩

/-- **Theorem 3.1 (`thm:lift-proof-overview`)**: combined upper and lower lifting theorem for
`n ≥ k` (with `k ≥ 1`, `r_small ≥ 1`, `r_large ≥ 1`). -/
theorem thm_lift_overview :
    ∃ (C_up : ℕ) (c_lo : ℝ), 1 ≤ C_up ∧ 0 < c_lo ∧
      ∀ {k n r_small r_large : ℕ}, 1 ≤ k → k ≤ n → 1 ≤ r_small → 1 ≤ r_large →
        ∀ (g : BooleanFunction k) {c γ δ : ℝ}, γ ≤ 1 / 2 → 0 ≤ δ →
        (∀ H_g : PMF (BitString k), HasDensity c H_g →
          juntaComplexityOn H_g g (1 / 2 - γ) ≤ r_small) →
        r_large ≤ juntaComplexity g δ →
        (∀ F ∈ liftedClass g, ∀ H_F : PMF (BitString (k * n)), HasDensity c H_F →
          ∃ C_F : BooleanFunction (k * n),
            1 / 2 + γ ≤ agreement H_F F C_F ∧
            (complexity interpretation (single C_F) : ℝ) ≤
              (C_up : ℝ) * (r_small : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) ∧
        (∃ F ∈ liftedClass g, ∀ C : BooleanFunction (k * n),
          (complexity interpretation (single C) : ℝ) ≤
            c_lo * (r_large : ℝ) * (2 : ℝ) ^ n / (n : ℝ) →
          unifAgree F C ≤ 1 - δ / 8) := by
  obtain ⟨C_lup, hClup1, hup⟩ := claim_circuit_upper_bound
  obtain ⟨c₀, hc₀, hlo⟩ := thm_lift_formal
  refine ⟨2 * C_lup, c₀, by omega, hc₀,
    fun {k n r_small r_large} hk1 hkn hrs hrl g {c γ δ} hγ hδ hupJ hloJ => ?_⟩
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hk_pow : k ≤ 2 ^ (n - 1) := by
    have : ∀ m : ℕ, 1 ≤ m → m ≤ 2 ^ (m - 1) := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        cases m with
        | zero => omega
        | succ m' =>
          simp only [Nat.add_sub_cancel] at ih ⊢
          rw [pow_succ]
          omega
    exact (this k hk1).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
  refine ⟨fun F hF H_F hHF => ?_, hlo hn1 hk_pow hrl g hδ hloJ⟩
  -- Cap `r_small` at `k`: `J_{H_g}(g, 1/2 - γ) ≤ min r_small k ≤ n`, and `1 ≤ min r_small k`.
  set r' := min r_small k
  have hr'_pos : 1 ≤ r' := le_min hrs hk1
  have hr'_le_n : r' ≤ n := (min_le_right r_small k).trans hkn
  have hupJ' : ∀ H_g : PMF (BitString k), HasDensity c H_g →
      juntaComplexityOn H_g g (1 / 2 - γ) ≤ r' := by
    intro H_g hHg
    refine le_min (hupJ H_g hHg) ?_
    refine Nat.sInf_le ⟨g, ⟨Finset.univ, by simp, fun x y hxy => ?_⟩, ?_⟩
    · have : x = y := funext fun i => hxy i (Finset.mem_coe.mpr (Finset.mem_univ i))
      rw [this]
    · have hd0 : distPMF H_g g g = 0 := by simp [distPMF_eq_pmfProb, pmfProb_eq_sum]
      linarith
  obtain ⟨C_F, hagr, hsz⟩ := hup hn1 g hγ hupJ' F hF H_F hHF
  refine ⟨C_F, hagr, hsz.trans ?_⟩
  have hr'0 : r' ≠ 0 := by omega
  simp only [hr'0, ↓reduceIte]
  have hmono : ∀ a b : ℕ, 1 ≤ a → a ≤ b → (2 : ℝ) ^ a / (a : ℝ) ≤ (2 : ℝ) ^ b / (b : ℝ) := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => exact le_rfl
    | succ b hba ih =>
      refine ih.trans ?_
      have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (ha.trans hba)
      rw [div_le_div_iff₀ (by positivity) (by positivity), pow_succ]
      push_cast
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) b]
  have h2r' : (2 : ℝ) ^ r' / (r' : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) := hmono r' n hr'_pos hr'_le_n
  have hr'1 : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_pos
  have hr'_le_rs : (r' : ℝ) ≤ (r_small : ℝ) := by exact_mod_cast min_le_left r_small k
  have h2n_nn : (0 : ℝ) ≤ (2 : ℝ) ^ n / (n : ℝ) := by positivity
  have hsum_le : (r' : ℝ) * (2 : ℝ) ^ n / (n : ℝ) + (2 : ℝ) ^ r' / (r' : ℝ) ≤
      2 * ((r_small : ℝ) * (2 : ℝ) ^ n / (n : ℝ)) := by
    have h1 : (2 : ℝ) ^ r' / (r' : ℝ) ≤ (r' : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) := by nlinarith
    have h2 : (r' : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) ≤ (r_small : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hr'_le_rs h2n_nn
    have h3 : (r' : ℝ) * (2 : ℝ) ^ n / (n : ℝ) = (r' : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) := by ring
    have h4 : (r_small : ℝ) * (2 : ℝ) ^ n / (n : ℝ) = (r_small : ℝ) * ((2 : ℝ) ^ n / (n : ℝ)) := by
      ring
    linarith
  have hCl : (0 : ℝ) ≤ (C_lup : ℝ) := by positivity
  push_cast
  have hrew : (C_lup : ℝ) * (2 * ((r_small : ℝ) * (2 : ℝ) ^ n / (n : ℝ))) =
      2 * (C_lup : ℝ) * (r_small : ℝ) * (2 : ℝ) ^ n / (n : ℝ) := by ring
  nlinarith

end Papers.arxiv_2409_11597
