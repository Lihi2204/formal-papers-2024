module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.MultilinearExtension
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2403_02543.AffineCubeLDT
public import Papers.arxiv_2403_02543.Defs
public import Papers.arxiv_2403_02543.PDQMAProtocol

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PCPAlgebra

/-!
# Algebraic Completeness and Soundness Core for Fiber-Based Low-Degree PCP Verification

This module proves the distribution-independent i.i.d. consistency tail bound and the pure
algebraic/probabilistic completeness and soundness theorems for punctured affine-fiber low-degree
testing shared by both `NEXP ⊆ PDQMA` and `NEXP ⊆ DQMA`.

## Main definitions

* `Papers.arxiv_2403_02543.natOfBitVec`: exact natural-number inverse of `bitVecOfNat`.
* `Papers.arxiv_2403_02543.FiberConsGood`: deterministic event that the canonical heavy-value
  table on a punctured fiber passes low-degree interpolation and the 2-query PCP verdict.

## Main results

* `Papers.arxiv_2403_02543.iid_wrong_val_prob_le`: distribution-independent `≤ (1 / 2) ^ c₀`
  consistency bound for i.i.d. samples from any finite probability distribution.
* `Papers.arxiv_2403_02543.fiber_honest_completeness`: completeness and fiber cardinality
  identities for multilinear extensions of accepting 2-query PCP proofs.
* `Papers.arxiv_2403_02543.fiber_consGood_soundness`: pointwise-in-`z` soundness bound
  `≤ 66 / 1000` over near-uniform coin bitstrings via 3D affine-cube LDT and Markov line
  self-correction.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Finset MvPolynomial Real
open scoped BigOperators

/-! ### Part 1: Distribution-Independent i.i.d. Consistency Bound -/

/-- **Distribution-independent i.i.d. consistency bound**: for ANY probability distribution `μ` on
a finite type `Ω` and disjoint events `A, B` with `μ(A) ≤ μ(B)`, the probability that `q` i.i.d.
samples from `μ` hit `A` at least `c₀` times while never hitting `B` is at most `(1 / 2) ^ c₀`. -/
theorem iid_wrong_val_prob_le {Ω : Type*} [Fintype Ω] [DecidableEq Ω]
    (μ : Ω → ℝ) (hμ_nn : ∀ ω, 0 ≤ μ ω) (hμ_sum : ∑ ω : Ω, μ ω = 1)
    (A B : Finset Ω) (hdisj : Disjoint A B) (hAB : ∑ ω ∈ A, μ ω ≤ ∑ ω ∈ B, μ ω)
    (q c₀ : ℕ) :
    (∑ s : Fin q → Ω,
      (if c₀ ≤ (Finset.univ.filter fun j : Fin q => s j ∈ A).card ∧
          ∀ j : Fin q, s j ∉ B then (1 : ℝ) else 0) *
        ∏ j : Fin q, μ (s j)) ≤ (1 / 2 : ℝ) ^ c₀ := by
  classical
  set pA : ℝ := ∑ ω ∈ A, μ ω
  set pB : ℝ := ∑ ω ∈ B, μ ω
  set C : Finset Ω := (A ∪ B)ᶜ
  set pC : ℝ := ∑ ω ∈ C, μ ω
  have hpA_nn : 0 ≤ pA := Finset.sum_nonneg fun ω _ => hμ_nn ω
  have hpB_nn : 0 ≤ pB := Finset.sum_nonneg fun ω _ => hμ_nn ω
  have hpC_nn : 0 ≤ pC := Finset.sum_nonneg fun ω _ => hμ_nn ω
  have hp_tot : pA + pB + pC = 1 := by
    have hu : ∑ ω ∈ A ∪ B, μ ω = pA + pB := Finset.sum_union hdisj
    have hcomp := Finset.sum_add_sum_compl (A ∪ B) μ
    linarith
  have hpA_half : pA ≤ (1 / 2 : ℝ) * (pA + pB) := by linarith
  -- Partition good sample tuples by S(s) = {j | s j ∈ A}
  let goodS (S : Finset (Fin q)) : Finset (Fin q → Ω) :=
    Fintype.piFinset fun j : Fin q => if j ∈ S then A else C
  have hfiber_sum (S : Finset (Fin q)) :
      (∑ s ∈ goodS S, ∏ j : Fin q, μ (s j)) = pA ^ S.card * pC ^ (q - S.card) := by
    dsimp only [goodS]
    rw [← Finset.prod_univ_sum (t := fun j : Fin q => if j ∈ S then A else C)
      (f := fun _ ω => μ ω)]
    have hterm (j : Fin q) :
        (∑ ω ∈ (if j ∈ S then A else C), μ ω) = if j ∈ S then pA else pC := by
      split_ifs <;> rfl
    simp_rw [hterm, ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin q => j ∈ S)]
    have hf1 : (Finset.univ.filter fun j : Fin q => j ∈ S) = S := by ext j; simp
    have hf2 : (Finset.univ.filter fun j : Fin q => j ∉ S).card = q - S.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
        (p := fun j => j ∈ S)
      rw [hf1, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [hf1]
    have hp1 : (∏ j ∈ S, if j ∈ S then pA else pC) = pA ^ S.card := by
      calc (∏ j ∈ S, if j ∈ S then pA else pC) = ∏ _j ∈ S, pA :=
            Finset.prod_congr rfl fun j hj => by simp [hj]
        _ = pA ^ S.card := Finset.prod_const _
    have hp2 : (∏ j ∈ Finset.univ.filter (fun j : Fin q => j ∉ S), if j ∈ S then pA else pC) =
        pC ^ (q - S.card) := by
      calc _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin q => j ∉ S), pC :=
            Finset.prod_congr rfl fun j hj => by
              have hjn : j ∉ S := (Finset.mem_filter.mp hj).2
              simp [hjn]
        _ = pC ^ (Finset.univ.filter fun j : Fin q => j ∉ S).card := Finset.prod_const _
        _ = pC ^ (q - S.card) := by rw [hf2]
    rw [hp1, hp2]
  -- Rewrite LHS as sum over subsets S of size ≥ c₀
  let G : Finset (Fin q → Ω) :=
    Finset.univ.filter fun s =>
      c₀ ≤ (Finset.univ.filter fun j : Fin q => s j ∈ A).card ∧ ∀ j : Fin q, s j ∉ B
  have hlhs_eq : (∑ s : Fin q → Ω,
      (if c₀ ≤ (Finset.univ.filter fun j : Fin q => s j ∈ A).card ∧
          ∀ j : Fin q, s j ∉ B then (1 : ℝ) else 0) * ∏ j : Fin q, μ (s j)) =
      ∑ s ∈ G, ∏ j : Fin q, μ (s j) := by
    simp_rw [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter]
  have hmaps : ∀ s ∈ G, (Finset.univ.filter fun j : Fin q => s j ∈ A) ∈
      (Finset.univ.filter fun S : Finset (Fin q) => c₀ ≤ S.card) := fun s hs =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hs).2.1⟩
  have hfib_eq (S : Finset (Fin q)) (hS : c₀ ≤ S.card) :
      G.filter (fun s => (Finset.univ.filter fun j : Fin q => s j ∈ A) = S) = goodS S := by
    ext s
    simp only [G, goodS, Finset.mem_filter, Finset.mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨⟨_, hnoB⟩, hSeq⟩ j
      by_cases hj : j ∈ S
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hj)]
        have : j ∈ Finset.univ.filter fun j : Fin q => s j ∈ A := hSeq.symm ▸ hj
        exact (Finset.mem_filter.mp this).2
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hj)]
        have hnotA : s j ∉ A := by
          intro hA
          apply hj
          rw [← hSeq]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ j, hA⟩
        simp only [C, Finset.mem_compl, Finset.mem_union, not_or]
        exact ⟨hnotA, hnoB j⟩
    · intro hpi
      have hSeq : (Finset.univ.filter fun j : Fin q => s j ∈ A) = S := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hj := hpi j
        by_cases hjm : j ∈ S
        · rw [ite_eq_left_of_eq_true _ _ (eq_true hjm)] at hj
          exact ⟨fun _ => hjm, fun _ => hj⟩
        · rw [ite_eq_right_of_eq_false _ _ (eq_false hjm)] at hj
          simp only [C, Finset.mem_compl, Finset.mem_union, not_or] at hj
          exact ⟨fun hA => absurd hA hj.1, fun h => absurd h hjm⟩
      refine ⟨⟨hSeq ▸ hS, fun j => ?_⟩, hSeq⟩
      have hj := hpi j
      by_cases hjm : j ∈ S
      · rw [ite_eq_left_of_eq_true _ _ (eq_true hjm)] at hj
        exact Finset.disjoint_left.mp hdisj hj
      · rw [ite_eq_right_of_eq_false _ _ (eq_false hjm)] at hj
        simp only [C, Finset.mem_compl, Finset.mem_union, not_or] at hj
        exact hj.2
  -- Sum (pA + pB)^|S| * pC^(q - |S|) over all S : Finset (Fin q) = (pA + pB + pC)^q = 1
  have hbinom_one :
      (∑ S : Finset (Fin q), (pA + pB) ^ S.card * pC ^ (q - S.card)) = 1 := by
    have hprod : (∏ _j : Fin q, (pA + pB + pC)) = 1 := by rw [hp_tot, Finset.prod_const_one]
    rw [← hprod]
    have hexp : (∏ _j : Fin q, (pA + pB + pC)) =
        ∑ f : Fin q → Bool, ∏ j : Fin q, if f j then pA + pB else pC := by
      rw [← Fintype.prod_sum (f := fun (_ : Fin q) (b : Bool) => if b then pA + pB else pC)]
      refine Finset.prod_congr rfl fun _ _ => by simp
    rw [hexp]
    let eqv : Finset (Fin q) ≃ (Fin q → Bool) :=
      { toFun := fun S j => decide (j ∈ S)
        invFun := fun f => Finset.univ.filter fun j => f j = true
        left_inv := fun S => by ext j; simp
        right_inv := fun f => funext fun j => by cases hfj : f j <;> simp [hfj] }
    refine Fintype.sum_equiv eqv _ _ fun S => ?_
    dsimp only [eqv]
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin q => j ∈ S)]
    have hf1 : (Finset.univ.filter fun j : Fin q => j ∈ S) = S := by ext j; simp
    have hf2 : (Finset.univ.filter fun j : Fin q => j ∉ S).card = q - S.card := by
      have hsum := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin q)))
        (p := fun j => j ∈ S)
      rw [hf1, Finset.card_univ, Fintype.card_fin] at hsum
      omega
    rw [hf1]
    congr 1
    · calc (pA + pB) ^ S.card = ∏ _j ∈ S, (pA + pB) := (Finset.prod_const _).symm
        _ = ∏ j ∈ S, if decide (j ∈ S) = true then pA + pB else pC :=
            Finset.prod_congr rfl fun j hj => by simp [hj]
    · calc pC ^ (q - S.card) = pC ^ (Finset.univ.filter fun j : Fin q => j ∉ S).card := by rw [hf2]
        _ = ∏ _j ∈ Finset.univ.filter (fun j : Fin q => j ∉ S), pC := (Finset.prod_const _).symm
        _ = ∏ j ∈ Finset.univ.filter (fun j : Fin q => j ∉ S),
              if decide (j ∈ S) = true then pA + pB else pC :=
            Finset.prod_congr rfl fun j hj => by
              have hjn : j ∉ S := (Finset.mem_filter.mp hj).2
              simp [hjn]
  rw [hlhs_eq, ← Finset.sum_fiberwise_of_maps_to hmaps]
  calc (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin q) => c₀ ≤ S.card),
          ∑ s ∈ G.filter (fun s => (Finset.univ.filter fun j : Fin q => s j ∈ A) = S),
            ∏ j : Fin q, μ (s j))
      = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin q) => c₀ ≤ S.card),
          pA ^ S.card * pC ^ (q - S.card) := by
        refine Finset.sum_congr rfl fun S hS => ?_
        rw [hfib_eq S (Finset.mem_filter.mp hS).2, hfiber_sum S]
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin q) => c₀ ≤ S.card),
          (1 / 2 : ℝ) ^ c₀ * ((pA + pB) ^ S.card * pC ^ (q - S.card)) := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hSc : c₀ ≤ S.card := (Finset.mem_filter.mp hS).2
        have hpow1 : pA ^ S.card ≤ ((1 / 2 : ℝ) * (pA + pB)) ^ S.card :=
          pow_le_pow_left₀ hpA_nn hpA_half S.card
        have hpow2 : (1 / 2 : ℝ) ^ S.card ≤ (1 / 2 : ℝ) ^ c₀ :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hSc
        rw [mul_pow] at hpow1
        have hpow3 : pA ^ S.card ≤ (1 / 2 : ℝ) ^ c₀ * (pA + pB) ^ S.card :=
          hpow1.trans (mul_le_mul_of_nonneg_right hpow2 (pow_nonneg (by linarith) _))
        calc pA ^ S.card * pC ^ (q - S.card)
            ≤ ((1 / 2 : ℝ) ^ c₀ * (pA + pB) ^ S.card) * pC ^ (q - S.card) :=
              mul_le_mul_of_nonneg_right hpow3 (pow_nonneg hpC_nn _)
          _ = (1 / 2 : ℝ) ^ c₀ * ((pA + pB) ^ S.card * pC ^ (q - S.card)) := by ring
    _ = (1 / 2 : ℝ) ^ c₀ *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin q) => c₀ ≤ S.card),
            (pA + pB) ^ S.card * pC ^ (q - S.card) := (Finset.mul_sum _ _ _).symm
    _ ≤ (1 / 2 : ℝ) ^ c₀ * ∑ S : Finset (Fin q), (pA + pB) ^ S.card * pC ^ (q - S.card) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_univ_sum_of_nonneg fun _ =>
            mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg hpC_nn _))
          (by positivity)
    _ = (1 / 2 : ℝ) ^ c₀ := by rw [hbinom_one, mul_one]

/-! ### Part 2: Bit-Vector Conversion and List/Vector Bijection -/

/-- Exact natural-number decoding of a little-endian `Fin N → Bool` vector. -/
@[expose] def natOfBitVec {N : ℕ} (u : Fin N → Bool) : ℕ :=
  ∑ i : Fin N, if u i then 2 ^ i.val else 0

theorem natOfBitVec_bitVecOfNat {N q : ℕ} (hq : q < 2 ^ N) :
    natOfBitVec (bitVecOfNat N q) = q := by
  induction N generalizing q with
  | zero =>
    simp only [pow_zero] at hq
    have hq0 : q = 0 := by omega
    subst hq0; simp [natOfBitVec]
  | succ N ih =>
    unfold natOfBitVec
    rw [Fin.sum_univ_succ]
    have hhead : (if bitVecOfNat (N + 1) q 0 then 2 ^ (0 : Fin (N + 1)).val else 0) = q % 2 := by
      simp only [bitVecOfNat_apply, Fin.val_zero, pow_zero, bits_getD_eq_testBit, Nat.testBit_zero]
      have hmod : q % 2 = 0 ∨ q % 2 = 1 := Nat.mod_two_eq_zero_or_one q
      rcases hmod with h0 | h1
      · simp [h0]
      · simp [h1]
    have htail : (∑ i : Fin N,
        if bitVecOfNat (N + 1) q i.succ then 2 ^ i.succ.val else 0) = 2 * (q / 2) := by
      have hterm (i : Fin N) :
          (if bitVecOfNat (N + 1) q i.succ then 2 ^ i.succ.val else 0) =
            2 * (if bitVecOfNat N (q / 2) i then 2 ^ i.val else 0) := by
        simp only [bitVecOfNat_apply, Fin.val_succ, bits_getD_eq_testBit, Nat.testBit_succ,
          pow_succ']
        split_ifs <;> ring
      simp_rw [hterm, ← Finset.mul_sum]
      congr 1
      exact ih (by rw [pow_succ'] at hq; omega)
    rw [hhead, htail]
    have := Nat.div_add_mod q 2
    omega

theorem listToVec_eq_iff {N p : ℕ} {l₁ l₂ : List ℕ}
    (h1 : l₁.length = N) (h2 : l₂.length = N)
    (hb1 : ∀ a ∈ l₁, a < p) (hb2 : ∀ a ∈ l₂, a < p) :
    l₁ = l₂ ↔ listToVec (N := N) p l₁ = listToVec (N := N) p l₂ := by
  constructor
  · intro h; rw [h]
  · intro hvec
    refine List.ext_getElem (by omega) fun i hi₁ hi₂ => ?_
    have hiN : i < N := by omega
    have hpt := congrFun hvec ⟨i, hiN⟩
    simp only [listToVec_apply] at hpt
    rw [List.getD_eq_getElem _ _ hi₁, List.getD_eq_getElem _ _ hi₂] at hpt
    have hlt1 : l₁[i] < p := hb1 _ (List.getElem_mem hi₁)
    have hlt2 : l₂[i] < p := hb2 _ (List.getElem_mem hi₂)
    have hval := congrArg ZMod.val hpt
    rwa [ZMod.val_natCast_of_lt hlt1, ZMod.val_natCast_of_lt hlt2] at hval

/-! ### Part 3: Affine Pullbacks of Multivariate Polynomials -/

/-- Composing a multivariate polynomial `P` with affine polynomials of total degree `≤ 1` preserves
the total-degree upper bound. -/
theorem totalDegree_eval₂Hom_le_of_le_one {m k : ℕ} {F : Type*} [CommSemiring F]
    (L : Fin m → MvPolynomial (Fin k) F) (hL : ∀ i, (L i).totalDegree ≤ 1)
    (P : MvPolynomial (Fin m) F) :
    (MvPolynomial.eval₂Hom MvPolynomial.C L P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun s hs => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc ∑ i ∈ s.support,
    (MvPolynomial.eval₂Hom MvPolynomial.C L (MvPolynomial.X i ^ s i)).totalDegree
      ≤ ∑ i ∈ s.support, s i := Finset.sum_le_sum fun i _ => by
        rw [map_pow, MvPolynomial.eval₂Hom_X']
        exact (MvPolynomial.totalDegree_pow _ _).trans (by have := hL i; nlinarith)
    _ = s.sum fun _ e => e := rfl
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hs

/-- Evaluation of a polynomial substitution `eval₂Hom C L P` at `x`. -/
theorem eval_eval₂Hom_C {m k : ℕ} {F : Type*} [CommSemiring F]
    (L : Fin m → MvPolynomial (Fin k) F) (P : MvPolynomial (Fin m) F) (x : Fin k → F) :
    MvPolynomial.eval x (MvPolynomial.eval₂Hom MvPolynomial.C L P) =
      MvPolynomial.eval (fun i => MvPolynomial.eval x (L i)) P := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, map_add, map_add, ih₁, ih₂]
  | mul_X q i ih =>
    rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', map_mul, MvPolynomial.eval_X, ih]

/-- Affine polynomial `c₀ + ∑ j, c j * X j` has total degree `≤ 1`. -/
theorem totalDegree_affine_le_one {k : ℕ} {F : Type*} [CommSemiring F] [Nontrivial F]
    (c₀ : F) (c : Fin k → F) :
    (MvPolynomial.C c₀ + ∑ j : Fin k, MvPolynomial.C (c j) * MvPolynomial.X j).totalDegree ≤ 1 := by
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
  refine MvPolynomial.totalDegree_finsetSum_le fun j _ => ?_
  exact (MvPolynomial.totalDegree_mul _ _).trans (by
    rw [MvPolynomial.totalDegree_C, zero_add, MvPolynomial.totalDegree_X])

/-- Univariate line pullback `s ↦ eval (a + s • b) P` of degree `≤ P.totalDegree`. -/
@[expose] noncomputable def linePullback {k : ℕ} {F : Type*} [CommRing F]
    (a b : Fin k → F) (P : MvPolynomial (Fin k) F) : Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.C (a i) +
    Polynomial.C (b i) * Polynomial.X) P

theorem natDegree_linePullback_le {k : ℕ} {F : Type*} [CommRing F]
    (a b : Fin k → F) (P : MvPolynomial (Fin k) F) :
    (linePullback a b P).natDegree ≤ P.totalDegree := by
  classical
  unfold linePullback
  let φ : Fin k → Polynomial F := fun i => Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X
  change (MvPolynomial.eval₂Hom Polynomial.C φ P).natDegree ≤ P.totalDegree
  conv_lhs => rw [P.as_sum, map_sum]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun m hm => ?_
  rw [MvPolynomial.monomial_eq, map_mul, MvPolynomial.eval₂Hom_C, Finsupp.prod, map_prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  have hterm (i : Fin k) : (φ i ^ m i).natDegree ≤ m i := by
    refine Polynomial.natDegree_pow_le.trans ?_
    have hdeg1 : (φ i).natDegree ≤ 1 := by
      dsimp only [φ]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le
    nlinarith
  calc ∑ i ∈ m.support, (MvPolynomial.eval₂Hom Polynomial.C φ (MvPolynomial.X i ^ m i)).natDegree
      ≤ ∑ i ∈ m.support, m i := Finset.sum_le_sum fun i _ => by
        simp only [map_pow, MvPolynomial.eval₂Hom_X']; exact hterm i
    _ = m.sum fun _ e => e := rfl
    _ ≤ P.totalDegree := MvPolynomial.le_totalDegree hm

theorem eval_linePullback {k : ℕ} {F : Type*} [CommRing F]
    (a b : Fin k → F) (P : MvPolynomial (Fin k) F) (s : F) :
    (linePullback a b P).eval s = MvPolynomial.eval (a + s • b) P := by
  unfold linePullback
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p₁ p₂ ih₁ ih₂ => rw [map_add, Polynomial.eval_add, map_add, ih₁, ih₂]
  | mul_X q i ih =>
    rw [map_mul, Polynomial.eval_mul, ih, map_mul, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X]
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-! ### Part 4: Algebraic Fiber Acceptance Predicate `FiberConsGood` -/

/-- Pure algebraic predicate that the punctured table `t ↦ f (pointOfCoords U w e t)` passes
low-degree testing of degree `≤ NN`, its extended values at `w` and `w'` lie in `[0, K)`, and
`V_pcp.verdict` accepts `(x, ρ)` on those extracted answers. -/
@[expose] def FiberConsGood (K : ℕ) (hK : 0 < K) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (p NN : ℕ) [Fact p.Prime] (x ρ : List Bool)
    (v₀ v₁ v₂ v₃ : Fin NN → ZMod p) (f : (Fin NN → ZMod p) → ZMod p) (e : Fin NN → ZMod p) :
    Prop :=
  let qs := V_pcp.queries (x, ρ)
  let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
  let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
  let U := rrefBasis [w' - w, v₀, v₁, v₂, v₃]
  let g : (Fin (U.length + 1) → ZMod p) → ZMod p := fun t => f (pointOfCoords U w e t)
  let valW := (extFromUnits p U.length g 0).val
  let valW' := (extFromUnits p U.length g (coordsOfWPrime U w w')).val
  IsLowDegOnPunctured p U.length NN g ∧
    valW < K ∧ valW' < K ∧
    V_pcp.verdict ((x, ρ), evalTwoFin K hK qs valW valW') = true

theorem fiberConsGood_iff (K : ℕ) (hK : 0 < K) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K))
    (p NN : ℕ) [Fact p.Prime] (x ρ : List Bool)
    (v₀ v₁ v₂ v₃ : Fin NN → ZMod p) (f : (Fin NN → ZMod p) → ZMod p) (e : Fin NN → ZMod p) :
    FiberConsGood K hK V_pcp p NN x ρ v₀ v₁ v₂ v₃ f e ↔
      let qs := V_pcp.queries (x, ρ)
      let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
      let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
      let U := rrefBasis [w' - w, v₀, v₁, v₂, v₃]
      let g : (Fin (U.length + 1) → ZMod p) → ZMod p := fun t => f (pointOfCoords U w e t)
      let valW := (extFromUnits p U.length g 0).val
      let valW' := (extFromUnits p U.length g (coordsOfWPrime U w w')).val
      IsLowDegOnPunctured p U.length NN g ∧
        valW < K ∧ valW' < K ∧
        V_pcp.verdict ((x, ρ), evalTwoFin K hK qs valW valW') = true := Iff.rfl

/-! ### Part 5: Fiber Cardinality and Completeness on Multilinear Extensions -/

/-- Exact cardinality of the bad subspace `A = w + span(U)` (`≤ p ^ 5` when `U.length ≤ 5`). -/
theorem card_canonRep_false_le {N p : ℕ} [Fact p.Prime]
    {U : List (Fin N × (Fin N → ZMod p))} (hU : IsRREF U) (w : Fin N → ZMod p) :
    (Finset.univ.filter fun z : Fin N → ZMod p => (canonRep U w z).1 = false).card =
      p ^ U.length := by
  let φ : (Fin U.length → ZMod p) → (Fin N → ZMod p) :=
    fun c => w + ∑ i : Fin U.length, c i • (U[i]).2
  have hinj : Function.Injective φ := fun c₁ c₂ heq => by
    funext i
    have hsub : (∑ k : Fin U.length, c₁ k • (U[k]).2) = ∑ k : Fin U.length, c₂ k • (U[k]).2 := by
      have := congrArg (fun v => v - w) heq
      simpa [φ] using this
    have hpt := congrFun hsub (U[i]).1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hU.2, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hpt
    exact hpt
  have himg : Finset.univ.image φ =
      Finset.univ.filter fun z : Fin N → ZMod p => (canonRep U w z).1 = false := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨c, rfl⟩
      have hspan : InBasisSpan U (φ c - w) := ⟨c, by simp [φ]⟩
      have hred : reduceByBasis U (φ c - w) = 0 := (inBasisSpan_iff_reduce_zero hU _).mp hspan
      rw [canonRep_eq]
      simp [(firstNonzero_eq_none_iff _).mpr hred]
    · intro hfalse
      rw [canonRep_eq] at hfalse
      dsimp only at hfalse
      cases hfn : firstNonzero (reduceByBasis U (z - w)) with
      | some j => simp [hfn] at hfalse
      | none =>
        have hred : reduceByBasis U (z - w) = 0 := (firstNonzero_eq_none_iff _).mp hfn
        obtain ⟨c, hc⟩ := (inBasisSpan_iff_reduce_zero hU _).mpr hred
        refine ⟨c, ?_⟩
        dsimp only [φ]
        rw [← hc]; abel
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fun,
    Fintype.card_fin, ZMod.card]

/-- Exact bijection between any non-empty fiber `{z' | canonRep U w z' = (true, e)}` and
`(Fin U.length → ZMod p) × {s : ZMod p // s ≠ 0}`, showing its cardinality is `(p - 1) * p^r`. -/
theorem card_fiber_eq {N p : ℕ} [Fact p.Prime]
    {U : List (Fin N × (Fin N → ZMod p))} (hU : IsRREF U) (w z : Fin N → ZMod p)
    {e : Fin N → ZMod p} (hz : canonRep U w z = (true, e)) :
    (Finset.univ.filter fun z' : Fin N → ZMod p => canonRep U w z' = (true, e)).card =
      (p - 1) * p ^ U.length := by
  let S := Finset.univ.filter fun t : Fin (U.length + 1) → ZMod p => t (Fin.last U.length) ≠ 0
  have hcard_S : S.card = (p - 1) * p ^ U.length := by
    let eqv : (Fin (U.length + 1) → ZMod p) ≃ ZMod p × (Fin U.length → ZMod p) :=
      (Fin.snocEquiv fun _ : Fin (U.length + 1) => ZMod p).symm
    have himg : S.image eqv = (Finset.univ.erase (0 : ZMod p)) ×ˢ Finset.univ := by
      ext ⟨s, t'⟩
      simp only [S, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_erase, and_true]
      constructor
      · rintro ⟨t, ht, heq⟩
        have hlast : s = t (Fin.last U.length) := by
          have := congrArg Prod.fst heq; simpa [eqv] using this.symm
        exact hlast ▸ ht
      · intro hs
        refine ⟨eqv.symm (s, t'), ?_, eqv.apply_symm_apply (s, t')⟩
        simpa [eqv] using hs
    rw [← Finset.card_image_of_injective S eqv.injective, himg, Finset.card_product,
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
  rw [← hcard_S]
  symm
  refine Finset.card_bij (fun t _ => pointOfCoords U w e t)
    (fun t ht => Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      canonRep_pointOfCoords hU w z hz t (Finset.mem_filter.mp ht).2⟩)
    (fun t₁ ht₁ t₂ ht₂ heq => by
      have hz₁ := canonRep_pointOfCoords hU w z hz t₁ (Finset.mem_filter.mp ht₁).2
      obtain ⟨t, _, huniq⟩ := existsUnique_pointOfCoords hU w z hz hz₁
      have h1 := huniq t₁ ⟨(Finset.mem_filter.mp ht₁).2, rfl⟩
      have h2 := huniq t₂ ⟨(Finset.mem_filter.mp ht₂).2, heq.symm⟩
      exact h1.trans h2.symm)
    (fun z' hz' => by
      obtain ⟨t, ⟨htne, hpt⟩, _⟩ :=
        existsUnique_pointOfCoords hU w z hz (Finset.mem_filter.mp hz').2
      exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, htne⟩, hpt⟩)

/-- **Completeness of `FiberConsGood`**: on the multilinear extension `P_mle` of an accepting
2-query PCP oracle `pf`, every non-degenerate fiber satisfies `FiberConsGood`. -/
theorem fiber_honest_completeness {K p NN : ℕ} (hK : 0 < K) [Fact p.Prime]
    (hKp : K ≤ p) (hNNp : NN + 1 < p)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (x ρ : List Bool)
    (hqs_len : (V_pcp.queries (x, ρ)).length ≤ 2)
    (hqs_lt : ∀ q ∈ V_pcp.queries (x, ρ), q < 2 ^ NN)
    (pf : ℕ → Fin K) (hacc : V_pcp.accepts x pf ρ = true)
    (v₀ v₁ v₂ v₃ e : Fin NN → ZMod p) :
    let P_mle : MvPolynomial (Fin NN) (ZMod p) :=
      multilinearExtension fun u : Fin NN → Bool => ((pf (natOfBitVec u)).val : ZMod p)
    FiberConsGood K hK V_pcp p NN x ρ v₀ v₁ v₂ v₃ (fun u => MvPolynomial.eval u P_mle) e := by
  dsimp only
  set P_mle : MvPolynomial (Fin NN) (ZMod p) :=
    multilinearExtension fun u : Fin NN → Bool => ((pf (natOfBitVec u)).val : ZMod p)
  set qs := V_pcp.queries (x, ρ)
  set w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
  set w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
  set U := rrefBasis [w' - w, v₀, v₁, v₂, v₃]
  set g : (Fin (U.length + 1) → ZMod p) → ZMod p :=
    fun t => MvPolynomial.eval (pointOfCoords U w e t) P_mle
  have hU_rref : IsRREF U := isRREF_rrefBasis _
  have hP_deg : P_mle.totalDegree ≤ NN := by
    simpa [Fintype.card_fin] using totalDegree_multilinearExtension_le
      (fun u : Fin NN → Bool => ((pf (natOfBitVec u)).val : ZMod p))
  -- Build affine pullback Q : MvPolynomial (Fin (U.length + 1)) (ZMod p)
  let L : Fin NN → MvPolynomial (Fin (U.length + 1)) (ZMod p) := fun j =>
    MvPolynomial.C (w j) +
      ∑ i : Fin (U.length + 1),
        MvPolynomial.C (Fin.snoc (fun a : Fin U.length => (U[a]).2 j) (e j) i) * MvPolynomial.X i
  have hL_eval (t : Fin (U.length + 1) → ZMod p) (j : Fin NN) :
      MvPolynomial.eval t (L j) = pointOfCoords U w e t j := by
    dsimp only [L]; rw [pointOfCoords_eq]
    simp only [map_add, MvPolynomial.eval_C, map_sum, map_mul, MvPolynomial.eval_X,
      Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Pi.add_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    rw [add_assoc]
    congr 1
    congr 1
    · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    · exact mul_comm _ _
  let Q : MvPolynomial (Fin (U.length + 1)) (ZMod p) := MvPolynomial.eval₂Hom MvPolynomial.C L P_mle
  have hQ_deg : Q.totalDegree ≤ NN :=
    (totalDegree_eval₂Hom_le_of_le_one L (fun j => totalDegree_affine_le_one _ _) P_mle).trans
      hP_deg
  have hQ_ev (t : Fin (U.length + 1) → ZMod p) : MvPolynomial.eval t Q = g t := by
    dsimp only [Q, g]
    rw [eval_eval₂Hom_C]
    congr 2; funext j; exact hL_eval t j
  have hext_eq (t : Fin (U.length + 1) → ZMod p) :
      extFromUnits p U.length g t = MvPolynomial.eval t Q :=
    extFromUnits_eq_of_mvPoly hNNp g Q hQ_deg (fun u _ => (hQ_ev u).symm) t
  have hlow : IsLowDegOnPunctured p U.length NN g :=
    (isLowDegOnPunctured_iff hNNp g).mpr ⟨Q, hQ_deg, fun t => (hext_eq t).symm⟩
  -- Compute extFromUnits at 0 (= w) and coordsOfWPrime (= w')
  have h0_pt : pointOfCoords U w e 0 = w := by simp [pointOfCoords_eq]
  have hw'_pt : pointOfCoords U w e (coordsOfWPrime U w w') = w' :=
    pointOfCoords_wPrime_eq hU_rref (mem_inBasisSpan_rrefBasis _ (w' - w) (by simp))
  have hval_eval (qIdx : ℕ) (hq : qIdx < 2 ^ NN) :
      (MvPolynomial.eval (bitPoint (bitVecOfNat NN qIdx)) P_mle).val = (pf qIdx).val := by
    dsimp only [P_mle]
    rw [eval_multilinearExtension, natOfBitVec_bitVecOfNat hq]
    exact ZMod.val_natCast_of_lt (lt_of_lt_of_le (pf qIdx).isLt hKp)
  have hq0_lt : qs.getD 0 0 < 2 ^ NN := by
    by_cases h0 : 0 < qs.length
    · rw [List.getD_eq_getElem _ _ h0]; exact hqs_lt _ (List.getElem_mem h0)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h0)]; exact pow_pos (by norm_num) NN
  have hq1_lt : qs.getD 1 0 < 2 ^ NN := by
    by_cases h1 : 1 < qs.length
    · rw [List.getD_eq_getElem _ _ h1]; exact hqs_lt _ (List.getElem_mem h1)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt h1)]; exact pow_pos (by norm_num) NN
  have hvalW : (extFromUnits p U.length g 0).val = (pf (qs.getD 0 0)).val := by
    rw [hext_eq 0, hQ_ev 0]; dsimp only [g]; rw [h0_pt]
    exact hval_eval _ hq0_lt
  have hvalW' :
      (extFromUnits p U.length g (coordsOfWPrime U w w')).val = (pf (qs.getD 1 0)).val := by
    rw [hext_eq, hQ_ev]; dsimp only [g]; rw [hw'_pt]
    exact hval_eval _ hq1_lt
  refine ⟨hlow, hvalW ▸ (pf _).isLt, hvalW' ▸ (pf _).isLt, ?_⟩
  rw [evalTwoFin_eq_map hK hqs_len pf (fun _ => hvalW) (fun _ => hvalW')]
  exact hacc

/-! ### Part 6: Soundness of `FiberConsGood` over Near-Uniform Coin Bitstrings -/

/-- For fixed `x, ρ, z`, `ok(U, w, z) ∧ FiberConsGood` implies `HasLowDegOn3DCube NN f (z + v₀)
v₁ v₂ v₃`! -/
private theorem hasLowDegOn3DCube_of_fiberConsGood {K p NN : ℕ} (hK : 0 < K) [Fact p.Prime]
    (hNNp : NN + 1 < p) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (x ρ : List Bool)
    (v₀ v₁ v₂ v₃ z : Fin NN → ZMod p) (f : (Fin NN → ZMod p) → ZMod p)
    (hok : (canonRep (rrefBasis [bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 1 0)) -
      bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0)), v₀, v₁, v₂, v₃])
      (bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0))) z).1 = true)
    (hcons : FiberConsGood K hK V_pcp p NN x ρ v₀ v₁ v₂ v₃ f
      (canonRep (rrefBasis [bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 1 0)) -
        bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0)), v₀, v₁, v₂, v₃])
        (bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0))) z).2) :
    HasLowDegOn3DCube NN f (z + v₀) v₁ v₂ v₃ := by
  set qs := V_pcp.queries (x, ρ)
  set w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
  set w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
  set U := rrefBasis [w' - w, v₀, v₁, v₂, v₃]
  set e := (canonRep U w z).2
  have hU_rref : IsRREF U := isRREF_rrefBasis _
  have hz_rep : canonRep U w z = (true, e) := Prod.ext hok rfl
  obtain ⟨Q, hQdeg, hQev⟩ := (isLowDegOnPunctured_iff hNNp _).mp hcons.1
  -- Extract coordinates t_z of z, and basis coordinates c₀, c₁, c₂, c₃ of v₀, v₁, v₂, v₃
  obtain ⟨t_z, ⟨htz_ne, htz_pt⟩, _⟩ := existsUnique_pointOfCoords hU_rref w z hz_rep hz_rep
  obtain ⟨c₀, hc₀⟩ := mem_inBasisSpan_rrefBasis [w' - w, v₀, v₁, v₂, v₃] v₀ (by simp)
  obtain ⟨c₁, hc₁⟩ := mem_inBasisSpan_rrefBasis [w' - w, v₀, v₁, v₂, v₃] v₁ (by simp)
  obtain ⟨c₂, hc₂⟩ := mem_inBasisSpan_rrefBasis [w' - w, v₀, v₁, v₂, v₃] v₂ (by simp)
  obtain ⟨c₃, hc₃⟩ := mem_inBasisSpan_rrefBasis [w' - w, v₀, v₁, v₂, v₃] v₃ (by simp)
  let t0 : Fin (U.length + 1) → ZMod p := Fin.snoc c₀ 0
  let t1 : Fin (U.length + 1) → ZMod p := Fin.snoc c₁ 0
  let t2 : Fin (U.length + 1) → ZMod p := Fin.snoc c₂ 0
  let t3 : Fin (U.length + 1) → ZMod p := Fin.snoc c₃ 0
  let L : Fin (U.length + 1) → MvPolynomial (Fin 3) (ZMod p) := fun i =>
    MvPolynomial.C (t_z i + t0 i) +
      ∑ j : Fin 3, MvPolynomial.C (![t1 i, t2 i, t3 i] j) * MvPolynomial.X j
  refine ⟨MvPolynomial.eval₂Hom MvPolynomial.C L Q,
    (totalDegree_eval₂Hom_le_of_le_one L (fun i => totalDegree_affine_le_one _ _) Q).trans hQdeg,
    fun a b c => ?_⟩
  let tABC : Fin (U.length + 1) → ZMod p := t_z + t0 + a • t1 + b • t2 + c • t3
  have hLeval : (fun i => MvPolynomial.eval ![a, b, c] (L i)) = tABC := by
    funext i
    simp only [L, tABC, map_add, MvPolynomial.eval_C, map_mul, MvPolynomial.eval_X,
      Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hlast_ne : tABC (Fin.last U.length) ≠ 0 := by
    simpa [tABC, t0, t1, t2, t3] using htz_ne
  have hpt_eq : pointOfCoords U w e tABC = z + v₀ + a • v₁ + b • v₂ + c • v₃ := by
    rw [← htz_pt, pointOfCoords_eq, pointOfCoords_eq]
    simp only [tABC, t0, t1, t2, t3, Pi.add_apply, Pi.smul_apply, Fin.snoc_castSucc, Fin.snoc_last,
      add_zero, smul_zero]
    have hsum :
        (∑ i : Fin U.length,
          (t_z i.castSucc + c₀ i + a • c₁ i + b • c₂ i + c • c₃ i) • (U[i]).2) =
        (∑ i : Fin U.length, t_z i.castSucc • (U[i]).2) +
        (∑ i : Fin U.length, c₀ i • (U[i]).2) +
        a • (∑ i : Fin U.length, c₁ i • (U[i]).2) +
        b • (∑ i : Fin U.length, c₂ i • (U[i]).2) +
        c • (∑ i : Fin U.length, c₃ i • (U[i]).2) := by
      simp_rw [Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [add_smul, smul_smul]; rfl
    rw [hsum, ← hc₀, ← hc₁, ← hc₂, ← hc₃]; abel
  rw [eval_eval₂Hom_C, hLeval, hQev tABC, extFromUnits_apply]
  rw [ite_eq_right_of_eq_false _ _ (eq_false hlast_ne)]
  change f (z + v₀ + a • v₁ + b • v₂ + c • v₃) = f (pointOfCoords U w e tABC)
  rw [hpt_eq]

/-- Line self-correction deduction: if `ok ∧ FiberConsGood` holds and BOTH lines `L_w`, `L_{w'}`
through `w` and `w'` agree between `f` and `eval · h` on strictly more than `NN` nonzero points,
then `V_pcp.accepts x pf_h ρ = true`! -/
private theorem accepts_of_fiberConsGood_and_lines {K p NN : ℕ} (hK : 0 < K) [Fact p.Prime]
    (hNNp : NN + 1 < p) (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (x ρ : List Bool)
    (hqs_len : (V_pcp.queries (x, ρ)).length ≤ 2)
    (v₀ v₁ v₂ v₃ z : Fin NN → ZMod p) (f : (Fin NN → ZMod p) → ZMod p)
    (h : MvPolynomial (Fin NN) (ZMod p)) (hh_deg : h.totalDegree ≤ NN)
    (hok : (canonRep (rrefBasis [bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 1 0)) -
      bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0)), v₀, v₁, v₂, v₃])
      (bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0))) z).1 = true)
    (hcons : FiberConsGood K hK V_pcp p NN x ρ v₀ v₁ v₂ v₃ f
      (canonRep (rrefBasis [bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 1 0)) -
        bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0)), v₀, v₁, v₂, v₃])
        (bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0))) z).2)
    (hLw : NN < ((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
      f (bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0)) +
          s • (z + v₀ - bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0)))) =
        MvPolynomial.eval
          (bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0)) +
            s • (z + v₀ - bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 0 0)))) h).card)
    (hLw' : NN < ((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
      f (bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 1 0)) +
          s • (z + v₀ - bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 1 0)))) =
        MvPolynomial.eval
          (bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 1 0)) +
            s • (z + v₀ - bitPoint (bitVecOfNat NN ((V_pcp.queries (x, ρ)).getD 1 0)))) h).card) :
    let pf_h : ℕ → Fin K := fun q =>
      ⟨(MvPolynomial.eval (bitPoint (bitVecOfNat NN q)) h).val % K, Nat.mod_lt _ hK⟩
    V_pcp.accepts x pf_h ρ = true := by
  dsimp only
  set qs := V_pcp.queries (x, ρ)
  set w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
  set w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
  set U := rrefBasis [w' - w, v₀, v₁, v₂, v₃]
  set e := (canonRep U w z).2
  set g : (Fin (U.length + 1) → ZMod p) → ZMod p := fun t => f (pointOfCoords U w e t)
  have hU_rref : IsRREF U := isRREF_rrefBasis _
  have hz_rep : canonRep U w z = (true, e) := Prod.ext hok rfl
  obtain ⟨Q, hQdeg, hQev⟩ := (isLowDegOnPunctured_iff hNNp g).mp hcons.1
  obtain ⟨t_z, ⟨htz_ne, htz_pt⟩, _⟩ := existsUnique_pointOfCoords hU_rref w z hz_rep hz_rep
  obtain ⟨c₀, hc₀⟩ := mem_inBasisSpan_rrefBasis [w' - w, v₀, v₁, v₂, v₃] v₀ (by simp)
  let t0 : Fin (U.length + 1) → ZMod p := Fin.snoc c₀ 0
  have hpt_zv0 : pointOfCoords U w e (t_z + t0) = z + v₀ := by
    rw [← htz_pt, pointOfCoords_eq, pointOfCoords_eq]
    simp only [t0, Pi.add_apply, Fin.snoc_castSucc, Fin.snoc_last, add_zero]
    rw [hc₀]
    have hsum : (∑ i : Fin U.length, (t_z i.castSucc + c₀ i) • (U[i]).2) =
        (∑ i : Fin U.length, t_z i.castSucc • (U[i]).2) +
          ∑ i : Fin U.length, c₀ i • (U[i]).2 := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => add_smul _ _ _
    rw [hsum]; abel
  -- General line identity: for any base coordinate a with a_last = 0 and pointOfCoords U w e a = u,
  -- pointOfCoords U w e (a + s • (t_z + t0 - a)) = u + s • (z + v₀ - u)
  have hline_pt (a : Fin (U.length + 1) → ZMod p) (u : Fin NN → ZMod p)
      (hu : pointOfCoords U w e a = u) (s : ZMod p) :
      pointOfCoords U w e (a + s • (t_z + t0 - a)) = u + s • (z + v₀ - u) := by
    rw [← hu, ← hpt_zv0, pointOfCoords_eq, pointOfCoords_eq, pointOfCoords_eq]
    have hsum :
        (∑ i : Fin U.length, (a i.castSucc + s * (t_z i.castSucc + t0 i.castSucc - a i.castSucc)) •
          (U[i]).2) =
        (∑ i : Fin U.length, a i.castSucc • (U[i]).2) +
          s • ((∑ i : Fin U.length, (t_z + t0) i.castSucc • (U[i]).2) -
            ∑ i : Fin U.length, a i.castSucc • (U[i]).2) := by
      rw [smul_sub, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    rw [hsum]
    ext j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    ring
  -- Deduce extFromUnits ... 0 = eval w h
  have hvalW_eq : extFromUnits p U.length g 0 = MvPolynomial.eval w h := by
    let P₁ := linePullback (0 : Fin (U.length + 1) → ZMod p) (t_z + t0 - 0) Q
    let P₂ := linePullback w (z + v₀ - w) h
    have hP₁_deg : P₁.natDegree ≤ NN := (natDegree_linePullback_le _ _ Q).trans hQdeg
    have hP₂_deg : P₂.natDegree ≤ NN := (natDegree_linePullback_le _ _ h).trans hh_deg
    have h0_pt : pointOfCoords U w e 0 = w := by simp [pointOfCoords_eq]
    have hsub : (Finset.univ.erase (0 : ZMod p)).filter (fun s =>
        f (w + s • (z + v₀ - w)) = MvPolynomial.eval (w + s • (z + v₀ - w)) h) ⊆
        (Finset.univ.erase (0 : ZMod p)).filter (fun s => P₁.eval s = P₂.eval s) := by
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1
      have heq := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, ?_⟩
      rw [eval_linePullback, eval_linePullback, hQev]
      have hne_last : (0 + s • (t_z + t0 - 0)) (Fin.last U.length) ≠ 0 := by
        simp [t0, hs0, htz_ne]
      rw [extFromUnits_apply, ite_eq_right_of_eq_false _ _ (eq_false hne_last)]
      dsimp only [g]
      rw [hline_pt 0 w h0_pt s, heq]
    have hcard := lt_of_lt_of_le hLw (Finset.card_le_card hsub)
    have h0eq := eval_eq_at_origin_of_line_agree P₁ P₂ hP₁_deg hP₂_deg hcard
    rw [eval_linePullback, eval_linePullback, zero_smul, add_zero, zero_smul, add_zero,
      hQev 0] at h0eq
    exact h0eq
  -- Deduce extFromUnits ... (coordsOfWPrime U w w') = eval w' h
  have hvalW'_eq :
      extFromUnits p U.length g (coordsOfWPrime U w w') = MvPolynomial.eval w' h := by
    let a' := coordsOfWPrime U w w'
    let P₁ := linePullback a' (t_z + t0 - a') Q
    let P₂ := linePullback w' (z + v₀ - w') h
    have hP₁_deg : P₁.natDegree ≤ NN := (natDegree_linePullback_le _ _ Q).trans hQdeg
    have hP₂_deg : P₂.natDegree ≤ NN := (natDegree_linePullback_le _ _ h).trans hh_deg
    have ha'_pt : pointOfCoords U w e a' = w' :=
      pointOfCoords_wPrime_eq hU_rref (mem_inBasisSpan_rrefBasis _ (w' - w) (by simp))
    have hsub : (Finset.univ.erase (0 : ZMod p)).filter (fun s =>
        f (w' + s • (z + v₀ - w')) = MvPolynomial.eval (w' + s • (z + v₀ - w')) h) ⊆
        (Finset.univ.erase (0 : ZMod p)).filter (fun s => P₁.eval s = P₂.eval s) := by
      intro s hs
      have hs0 : s ≠ 0 := (Finset.mem_erase.mp (Finset.mem_filter.mp hs).1).1
      have heq := (Finset.mem_filter.mp hs).2
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hs).1, ?_⟩
      rw [eval_linePullback, eval_linePullback, hQev]
      have hne_last : (a' + s • (t_z + t0 - a')) (Fin.last U.length) ≠ 0 := by
        simp [a', coordsOfWPrime_eq, t0, hs0, htz_ne]
      rw [extFromUnits_apply, ite_eq_right_of_eq_false _ _ (eq_false hne_last)]
      dsimp only [g]
      rw [hline_pt a' w' ha'_pt s, heq]
    have hcard := lt_of_lt_of_le hLw' (Finset.card_le_card hsub)
    have h0eq := eval_eq_at_origin_of_line_agree P₁ P₂ hP₁_deg hP₂_deg hcard
    rw [eval_linePullback, eval_linePullback, zero_smul, add_zero, zero_smul, add_zero,
      hQev a'] at h0eq
    exact h0eq
  -- Conclude V_pcp.accepts x pf_h ρ = true
  have hvalW_lt : (extFromUnits p U.length g 0).val < K := hcons.2.1
  have hvalW'_lt : (extFromUnits p U.length g (coordsOfWPrime U w w')).val < K := hcons.2.2.1
  have hverd : V_pcp.verdict ((x, ρ),
      evalTwoFin K hK qs (extFromUnits p U.length g 0).val
        (extFromUnits p U.length g (coordsOfWPrime U w w')).val) = true := hcons.2.2.2
  have hans : evalTwoFin K hK qs (extFromUnits p U.length g 0).val
      (extFromUnits p U.length g (coordsOfWPrime U w w')).val =
      qs.map (fun q => ⟨(MvPolynomial.eval (bitPoint (bitVecOfNat NN q)) h).val % K,
        Nat.mod_lt _ hK⟩) := by
    refine evalTwoFin_eq_map hK hqs_len _ ?_ ?_
    · intro _; dsimp only; rw [hvalW_eq, Nat.mod_eq_of_lt (hvalW_eq ▸ hvalW_lt)]
    · intro _; dsimp only; rw [hvalW'_eq, Nat.mod_eq_of_lt (hvalW'_eq ▸ hvalW'_lt)]
  rw [hans] at hverd
  exact hverd

/-- Exact soundness bound over uniformly random `(ρ, v₀, v₁, v₂, v₃)` for a fixed `z`. -/
theorem fiber_consGood_soundness_uniform {K p NN : ℕ} (hK : 0 < K) [Fact p.Prime]
    (hNN : 1 ≤ NN) (hp_large : 10 ^ 7 ≤ p) (hp_deg : 30000 * NN < p)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (x : List Bool)
    (hqs_len : ∀ ρ : List Bool, ρ.length = V_pcp.coins x → (V_pcp.queries (x, ρ)).length ≤ 2)
    (hsound : ∀ pf : ℕ → Fin K, V_pcp.acceptProb x pf ≤ 1 / 1000)
    (f : (Fin NN → ZMod p) → ZMod p) (z : Fin NN → ZMod p) :
    let Ω := (Fin (V_pcp.coins x) → Bool) ×
      ((Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p))
    (((@Finset.filter Ω (fun ω : Ω =>
      let ρ := List.ofFn ω.1
      let qs := V_pcp.queries (x, ρ)
      let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
      let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
      let U := rrefBasis [w' - w, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2]
      (canonRep U w z).1 = true ∧
        FiberConsGood K hK V_pcp p NN x ρ ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 f
          (canonRep U w z).2)
      (fun _ => @instDecidableAnd _ _ inferInstance (Classical.propDecidable _))
      Finset.univ).card : ℝ) /
      ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4)) ≤ 65 / 1000 := by
  classical
  have hp : p.Prime := Fact.out
  have hNNp : NN + 1 < p := by omega
  set Ω := (Fin (V_pcp.coins x) → Bool) ×
    ((Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p))
  set Good : Finset Ω := Finset.univ.filter fun ω : Ω =>
    let ρ := List.ofFn ω.1
    let qs := V_pcp.queries (x, ρ)
    let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
    let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
    let U := rrefBasis [w' - w, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2]
    (canonRep U w z).1 = true ∧
      FiberConsGood K hK V_pcp p NN x ρ ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 f (canonRep U w z).2
  set C3 := Finset.univ.filter fun quad :
      ((Fin NN → ZMod p) × (Fin NN → ZMod p)) × ((Fin NN → ZMod p) × (Fin NN → ZMod p)) =>
    HasLowDegOn3DCube NN f quad.1.1 quad.2.1 quad.2.2 quad.1.2
  have h2c_pos : (0 : ℝ) < (2 : ℝ) ^ (V_pcp.coins x) := by positivity
  have hpN_pos : (0 : ℝ) < (p : ℝ) ^ NN := by exact_mod_cast pow_pos hp.pos NN
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4 := by positivity
  -- Case split on whether 3D cube pass probability exceeds 2 / 1000
  by_cases hcube : (2 / 1000 : ℝ) < (C3.card : ℝ) / ((p : ℝ) ^ (4 * NN))
  · -- Case 2: Double-Chebyshev LDT gives global degree-≤ NN polynomial h with pointError ≤ 8/1000
    obtain ⟨h, hh_deg, hh_err⟩ := exists_global_poly_of_cube_pass_gt hNN hp_large hp_deg f hcube
    let pf_h : ℕ → Fin K := fun q =>
      ⟨(MvPolynomial.eval (bitPoint (bitVecOfNat NN q)) h).val % K, Nat.mod_lt _ hK⟩
    -- Bad events in Ω: (1) L_w fails, (2) L_{w'} fails, (3) V_pcp accepts pf_h on ρ
    let Bad1 : Finset Ω := Finset.univ.filter fun ω : Ω =>
      let w : Fin NN → ZMod p :=
        bitPoint (bitVecOfNat NN ((V_pcp.queries (x, List.ofFn ω.1)).getD 0 0))
      ((p - 1 : ℕ) : ℝ) / 4 <
        (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
          f (w + s • (z + ω.2.1 - w)) ≠ MvPolynomial.eval (w + s • (z + ω.2.1 - w)) h).card : ℝ)
    let Bad2 : Finset Ω := Finset.univ.filter fun ω : Ω =>
      let w' : Fin NN → ZMod p :=
        bitPoint (bitVecOfNat NN ((V_pcp.queries (x, List.ofFn ω.1)).getD 1 0))
      ((p - 1 : ℕ) : ℝ) / 4 <
        (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
          f (w' + s • (z + ω.2.1 - w')) ≠ MvPolynomial.eval (w' + s • (z + ω.2.1 - w')) h).card : ℝ)
    let Bad3 : Finset Ω := Finset.univ.filter fun ω : Ω =>
      V_pcp.accepts x pf_h (List.ofFn ω.1) = true
    have hGood_sub : Good ⊆ Bad1 ∪ Bad2 ∪ Bad3 := by
      intro ω hω
      have hω' := (Finset.mem_filter.mp hω).2
      by_cases hb1 : ω ∈ Bad1
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ hb1)
      · by_cases hb2 : ω ∈ Bad2
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hb2)
        · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
          have hdis_to_ag (u : Fin NN → ZMod p)
              (hle : (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                f (u + s • (z + ω.2.1 - u)) ≠
                  MvPolynomial.eval (u + s • (z + ω.2.1 - u)) h).card : ℝ) ≤
                ((p - 1 : ℕ) : ℝ) / 4) :
              NN < ((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                f (u + s • (z + ω.2.1 - u)) =
                  MvPolynomial.eval (u + s • (z + ω.2.1 - u)) h).card := by
            have htot :
                ((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                  f (u + s • (z + ω.2.1 - u)) =
                    MvPolynomial.eval (u + s • (z + ω.2.1 - u)) h).card +
                ((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                  f (u + s • (z + ω.2.1 - u)) ≠
                    MvPolynomial.eval (u + s • (z + ω.2.1 - u)) h).card =
                p - 1 := by
              have hc := Finset.card_filter_add_card_filter_not (s :=
                Finset.univ.erase (0 : ZMod p))
                (p := fun s : ZMod p =>
                  f (u + s • (z + ω.2.1 - u)) = MvPolynomial.eval (u + s • (z + ω.2.1 - u)) h)
              rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hc
              exact hc
            have htot_r :
                (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                  f (u + s • (z + ω.2.1 - u)) =
                    MvPolynomial.eval (u + s • (z + ω.2.1 - u)) h).card : ℝ) +
                (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                  f (u + s • (z + ω.2.1 - u)) ≠
                    MvPolynomial.eval (u + s • (z + ω.2.1 - u)) h).card : ℝ) =
                ((p - 1 : ℕ) : ℝ) := by exact_mod_cast htot
            have hNN_lt_r : (NN : ℝ) <
                (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                  f (u + s • (z + ω.2.1 - u)) =
                    MvPolynomial.eval (u + s • (z + ω.2.1 - u)) h).card : ℝ) := by
              have hp1 : (30000 * NN : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by
                exact_mod_cast (by omega : 30000 * NN ≤ p - 1)
              have hNN_pos : (1 : ℝ) ≤ (NN : ℝ) := by exact_mod_cast hNN
              linarith
            exact_mod_cast hNN_lt_r
          simp only [Bad1, Bad2, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hb1 hb2
          exact accepts_of_fiberConsGood_and_lines hK hNNp V_pcp x (List.ofFn ω.1)
            (hqs_len _ (by simp)) ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 z f h hh_deg hω'.1 hω'.2
            (hdis_to_ag _ hb1) (hdis_to_ag _ hb2)
    -- Helper to bound Bad1 and Bad2 by 32 / 1000
    have hBadLine (uFn : (Fin (V_pcp.coins x) → Bool) → Fin NN → ZMod p) :
        ((Finset.univ.filter fun ω : Ω =>
          ((p - 1 : ℕ) : ℝ) / 4 <
            (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
              f (uFn ω.1 + s • (z + ω.2.1 - uFn ω.1)) ≠
                MvPolynomial.eval (uFn ω.1 + s • (z + ω.2.1 - uFn ω.1)) h).card : ℝ)).card : ℝ) /
          ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) ≤ 32 / 1000 := by
      have hcard_eq :
          ((Finset.univ.filter fun ω : Ω =>
            ((p - 1 : ℕ) : ℝ) / 4 <
              (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                f (uFn ω.1 + s • (z + ω.2.1 - uFn ω.1)) ≠
                  MvPolynomial.eval (uFn ω.1 + s • (z + ω.2.1 - uFn ω.1)) h).card : ℝ)).card : ℝ) =
          (∑ ρ : Fin (V_pcp.coins x) → Bool,
            ((Finset.univ.filter fun v0 : Fin NN → ZMod p =>
              ((p - 1 : ℕ) : ℝ) / 4 <
                (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                  f (uFn ρ + s • (z + v0 - uFn ρ)) ≠
                    MvPolynomial.eval (uFn ρ + s • (z + v0 - uFn ρ)) h).card : ℝ)).card : ℝ)) *
            ((p : ℝ) ^ NN) ^ 3 := by
        rw [Finset.card_filter, Fintype.sum_prod_type]
        have hinner (ρ : Fin (V_pcp.coins x) → Bool) :
            (∑ q : (Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p),
              if ((p - 1 : ℕ) : ℝ) / 4 <
                  (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                    f (uFn ρ + s • (z + q.1 - uFn ρ)) ≠
                      MvPolynomial.eval (uFn ρ + s • (z + q.1 - uFn ρ)) h).card : ℝ)
              then (1 : ℕ) else 0) =
            (Finset.univ.filter fun v0 : Fin NN → ZMod p =>
              ((p - 1 : ℕ) : ℝ) / 4 <
                (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                  f (uFn ρ + s • (z + v0 - uFn ρ)) ≠
                    MvPolynomial.eval (uFn ρ + s • (z + v0 - uFn ρ)) h).card : ℝ)).card *
              (p ^ NN) ^ 3 := by
          rw [Fintype.sum_prod_type]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fun,
            Fintype.card_fin, ZMod.card, smul_eq_mul]
          rw [← Finset.mul_sum, ← Finset.card_filter]
          ring
        simp_rw [hinner, ← Finset.sum_mul]
        push_cast; rfl
      rw [hcard_eq]
      have hsum_le :
          (∑ ρ : Fin (V_pcp.coins x) → Bool,
            ((Finset.univ.filter fun v0 : Fin NN → ZMod p =>
              ((p - 1 : ℕ) : ℝ) / 4 <
                (((Finset.univ.erase (0 : ZMod p)).filter fun s : ZMod p =>
                  f (uFn ρ + s • (z + v0 - uFn ρ)) ≠
                    MvPolynomial.eval (uFn ρ + s • (z + v0 - uFn ρ)) h).card : ℝ)).card : ℝ)) ≤
          (2 : ℝ) ^ (V_pcp.coins x) * ((32 / 1000 : ℝ) * (p : ℝ) ^ NN) := by
        calc _ ≤ ∑ _ρ : Fin (V_pcp.coins x) → Bool, (32 / 1000 : ℝ) * (p : ℝ) ^ NN :=
              Finset.sum_le_sum fun ρ _ => by
                have hsc := selfCorrect_line_prob_bound (uFn ρ) z f
                  (fun y => MvPolynomial.eval y h) hh_err
                have h1 := (div_le_iff₀ hpN_pos).mp hsc
                linarith
          _ = (2 : ℝ) ^ (V_pcp.coins x) * ((32 / 1000 : ℝ) * (p : ℝ) ^ NN) := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
                Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
      rw [div_le_iff₀ hden_pos]
      have hmul := mul_le_mul_of_nonneg_right hsum_le (by positivity : (0 : ℝ) ≤ ((p : ℝ) ^ NN) ^ 3)
      have hring : (2 : ℝ) ^ (V_pcp.coins x) * ((32 / 1000 : ℝ) * (p : ℝ) ^ NN) *
          ((p : ℝ) ^ NN) ^ 3 =
          (32 / 1000 : ℝ) * ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) := by ring
      linarith
    have hBad1 : (Bad1.card : ℝ) / ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) ≤ 32 / 1000 :=
      hBadLine fun ρ => bitPoint (bitVecOfNat NN ((V_pcp.queries (x, List.ofFn ρ)).getD 0 0))
    have hBad2 : (Bad2.card : ℝ) / ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) ≤ 32 / 1000 :=
      hBadLine fun ρ => bitPoint (bitVecOfNat NN ((V_pcp.queries (x, List.ofFn ρ)).getD 1 0))
    have hBad3 : (Bad3.card : ℝ) / ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) ≤ 1 / 1000 := by
      have hcard3 : (Bad3.card : ℝ) = (V_pcp.acceptCount x pf_h : ℝ) * ((p : ℝ) ^ NN) ^ 4 := by
        have hnat : Bad3.card = V_pcp.acceptCount x pf_h * (p ^ NN) ^ 4 := by
          rw [Finset.card_filter, Fintype.sum_prod_type]
          have hinner (ρ : Fin (V_pcp.coins x) → Bool) :
              (∑ _ : (Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p) ×
                (Fin NN → ZMod p),
                if V_pcp.accepts x pf_h (List.ofFn ρ) = true then 1 else 0) =
              (if V_pcp.accepts x pf_h (List.ofFn ρ) = true then 1 else 0) * (p ^ NN) ^ 4 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_prod,
              Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, smul_eq_mul]
            ring
          simp_rw [hinner, ← Finset.sum_mul, ← Finset.card_filter]
          congr 1
        exact_mod_cast hnat
      rw [hcard3, mul_div_mul_right _ _ (by positivity)]
      exact hsound pf_h
    have hunion : (Good.card : ℝ) ≤ (Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ) := by
      have h1 : Good.card ≤ (Bad1 ∪ Bad2 ∪ Bad3).card := Finset.card_le_card hGood_sub
      have h2 : (Bad1 ∪ Bad2 ∪ Bad3).card ≤ (Bad1 ∪ Bad2).card + Bad3.card :=
        Finset.card_union_le _ _
      have h3 : (Bad1 ∪ Bad2).card ≤ Bad1.card + Bad2.card := Finset.card_union_le _ _
      exact_mod_cast (h1.trans (h2.trans (Nat.add_le_add_right h3 _)))
    calc (Good.card : ℝ) / ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4)
        ≤ ((Bad1.card : ℝ) + (Bad2.card : ℝ) + (Bad3.card : ℝ)) /
            ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) :=
          div_le_div_of_nonneg_right hunion hden_pos.le
      _ = (Bad1.card : ℝ) / ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) +
          (Bad2.card : ℝ) / ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) +
          (Bad3.card : ℝ) / ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) := by ring
      _ ≤ 65 / 1000 := by linarith
  · -- Case 1: 3D cube pass probability ≤ 2 / 1000
    push Not at hcube
    -- Map Good into (Fin (coins x) → Bool) × C3 via (ρ, v0, v1, v2, v3) ↦ (ρ, ((z+v0, v3), (v1,
    -- v2)))
    let sh : Ω → (Fin (V_pcp.coins x) → Bool) ×
        (((Fin NN → ZMod p) × (Fin NN → ZMod p)) × ((Fin NN → ZMod p) × (Fin NN → ZMod p))) :=
      fun ω => (ω.1, ((z + ω.2.1, ω.2.2.2.2), (ω.2.2.1, ω.2.2.2.1)))
    have hsh_inj : Function.Injective sh := fun ω₁ ω₂ h => by
      simp only [sh, Prod.mk.injEq] at h
      rcases ω₁ with ⟨ρ₁, v0₁, v1₁, v2₁, v3₁⟩
      rcases ω₂ with ⟨ρ₂, v0₂, v1₂, v2₂, v3₂⟩
      simp only at h
      rcases h with ⟨rfl, ⟨hv0, rfl⟩, rfl, rfl⟩
      have : v0₁ = v0₂ := add_left_cancel hv0
      subst this; rfl
    have hcard_le : Good.card ≤ 2 ^ (V_pcp.coins x) * C3.card := by
      have hsub : Good.image sh ⊆ Finset.univ ×ˢ C3 := by
        intro q hq
        obtain ⟨ω, hω, rfl⟩ := Finset.mem_image.mp hq
        have hω' := (Finset.mem_filter.mp hω).2
        refine Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ?_⟩⟩
        exact hasLowDegOn3DCube_of_fiberConsGood hK hNNp V_pcp x (List.ofFn ω.1)
          ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 z f hω'.1 hω'.2
      calc Good.card = (Good.image sh).card := (Finset.card_image_of_injective _ hsh_inj).symm
        _ ≤ (Finset.univ ×ˢ C3).card := Finset.card_le_card hsub
        _ = 2 ^ (V_pcp.coins x) * C3.card := by
            rw [Finset.card_product, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
              Fintype.card_fin]
    have hcard_r : (Good.card : ℝ) ≤ (2 : ℝ) ^ (V_pcp.coins x) * (C3.card : ℝ) := by
      exact_mod_cast hcard_le
    have hp4 : (((p : ℝ) ^ NN) ^ 4) = (p : ℝ) ^ (4 * NN) := by rw [← pow_mul, mul_comm]
    calc (Good.card : ℝ) / ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4)
        ≤ ((2 : ℝ) ^ (V_pcp.coins x) * (C3.card : ℝ)) /
            ((2 : ℝ) ^ (V_pcp.coins x) * ((p : ℝ) ^ NN) ^ 4) :=
          div_le_div_of_nonneg_right hcard_r hden_pos.le
      _ = (C3.card : ℝ) / (((p : ℝ) ^ NN) ^ 4) := mul_div_mul_left _ _ h2c_pos.ne'
      _ = (C3.card : ℝ) / ((p : ℝ) ^ (4 * NN)) := by rw [hp4]
      _ ≤ 2 / 1000 := hcube
      _ ≤ 65 / 1000 := by norm_num

/-- **Near-uniform coin-bitstring soundness bound**: over uniformly random `R = C + 4 * NN * B`
bits (with `B = p.size + NN.size + 30`), for EVERY fixed `z : Fin NN → ZMod p`, the probability
that `ok(r, z) ∧ FiberConsGood` holds is at most `66 / 1000`. -/
theorem fiber_consGood_soundness {K p NN C : ℕ} (hK : 0 < K) [Fact p.Prime]
    (hNN : 1 ≤ NN) (hp_large : 10 ^ 7 ≤ p) (hp_deg : 30000 * NN < p)
    (V_pcp : PCPAlphaVerifier (List Bool) (Fin K)) (x : List Bool)
    (hC : V_pcp.coins x ≤ C)
    (hqs_len : ∀ ρ : List Bool, ρ.length = V_pcp.coins x → (V_pcp.queries (x, ρ)).length ≤ 2)
    (hsound : ∀ pf : ℕ → Fin K, V_pcp.acceptProb x pf ≤ 1 / 1000)
    (f : (Fin NN → ZMod p) → ZMod p) (z : Fin NN → ZMod p) :
    let B := p.size + NN.size + 30
    let R := C + 4 * NN * B
    (((@Finset.filter (Fin R → Bool) (fun r : Fin R → Bool =>
      let rBits := List.ofFn r
      let ρ := rBits.take (V_pcp.coins x)
      let vBits := rBits.drop C
      let dirs := extractDirsNat p B NN vBits
      let v0 := listToVec (N := NN) p dirs.1
      let v1 := listToVec (N := NN) p dirs.2.1
      let v2 := listToVec (N := NN) p dirs.2.2.1
      let v3 := listToVec (N := NN) p dirs.2.2.2
      let qs := V_pcp.queries (x, ρ)
      let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
      let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
      let U := rrefBasis [w' - w, v0, v1, v2, v3]
      (canonRep U w z).1 = true ∧
        FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z).2)
      (fun _ => @instDecidableAnd _ _ inferInstance (Classical.propDecidable _))
      Finset.univ).card : ℝ) /
      ((2 : ℝ) ^ R)) ≤ 66 / 1000 := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  set B := p.size + NN.size + 30
  set R := C + 4 * NN * B
  -- Decompose Fin R → Bool into (ρ : Fin (coins x) → Bool, pad : Fin (C - coins x) → Bool,
  -- chunks : Fin (4 * NN) → Fin (2 ^ B))
  let M := 4 * NN
  let toChunks (r : Fin R → Bool) :
      (Fin (V_pcp.coins x) → Bool) × (Fin (C - V_pcp.coins x) → Bool) × (Fin M → Fin (2 ^ B)) :=
    (fun i => r ⟨i.val, by omega⟩,
     fun i => r ⟨V_pcp.coins x + i.val, by omega⟩,
     fun m =>
       let w : List Bool := List.ofFn fun j : Fin B => r ⟨C + m.val * B + j.val, by
         have hm := m.isLt; have hj := j.isLt
         calc C + m.val * B + j.val < C + m.val * B + B := by omega
           _ = C + (m.val + 1) * B := by ring
           _ ≤ C + M * B := Nat.add_le_add_left (Nat.mul_le_mul_right B hm) C⟩
       ⟨binaryValue w, by
         have hw : w.length = B := List.length_ofFn
         exact hw ▸ binaryValue_lt_two_pow w⟩)
  have htoChunks_bij : Function.Bijective toChunks := by
    refine (Fintype.bijective_iff_injective_and_card toChunks).mpr ⟨?_, ?_⟩
    · intro r₁ r₂ heq
      simp only [toChunks, Prod.mk.injEq] at heq
      rcases heq with ⟨hρ, hpad, hch⟩
      funext idx
      by_cases h1 : idx.val < V_pcp.coins x
      · exact congrFun hρ ⟨idx.val, h1⟩
      · by_cases h2 : idx.val < C
        · have := congrFun hpad ⟨idx.val - V_pcp.coins x, by omega⟩
          have heq_i : (⟨V_pcp.coins x + (idx.val - V_pcp.coins x), by omega⟩ : Fin R) = idx :=
            Fin.ext (by dsimp only; omega)
          simpa [heq_i] using this
        · have hB_pos : 0 < B := by dsimp only [B]; omega
          let mVal := (idx.val - C) / B
          let jVal := (idx.val - C) % B
          have hmLt : mVal < M := by
            dsimp only [mVal]
            rw [Nat.div_lt_iff_lt_mul hB_pos]
            have hlt := idx.isLt
            dsimp only [M, R] at hlt ⊢
            omega
          have hjLt : jVal < B := Nat.mod_lt _ hB_pos
          have hmEq := congrArg Fin.val (congrFun hch ⟨mVal, hmLt⟩)
          dsimp only at hmEq
          have hwordEq := binaryValue_injective_of_length_eq
            (by rw [List.length_ofFn, List.length_ofFn]) hmEq
          have hjEq := congrArg (fun l : List Bool => l.getD jVal false) hwordEq
          simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, hjLt, ↓reduceDIte,
            Option.getD_some] at hjEq
          have hdivmod : mVal * B + jVal = idx.val - C := by
            dsimp only [mVal, jVal]
            rw [mul_comm]
            exact Nat.div_add_mod (idx.val - C) B
          have hidx_eq : (⟨C + mVal * B + jVal, by
              have hlt := idx.isLt; omega⟩ : Fin R) = idx := by
            apply Fin.ext; dsimp only; omega
          simpa [hidx_eq] using hjEq
    · simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, Fintype.card_prod]
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1
      dsimp only [R, M]
      rw [mul_comm B (4 * NN)]
      omega
  -- Helper showing unpackUnaryList on drop C matches chunks mod p
  have hextract_eq (r : Fin R → Bool) :
      let ρ := (List.ofFn r).take (V_pcp.coins x)
      let dirs := extractDirsNat p B NN ((List.ofFn r).drop C)
      let ch := (toChunks r).2.2
      ρ = List.ofFn (toChunks r).1 ∧
      listToVec (N := NN) p dirs.1 = (fun i : Fin NN => ((ch ⟨i.val, by omega⟩).val : ZMod p)) ∧
      listToVec (N :=
        NN) p dirs.2.1 = (fun i : Fin NN => ((ch ⟨NN + i.val, by omega⟩).val : ZMod p)) ∧
      listToVec (N := NN) p dirs.2.2.1 =
        (fun i : Fin NN => ((ch ⟨2 * NN + i.val, by omega⟩).val : ZMod p)) ∧
      listToVec (N := NN) p dirs.2.2.2 =
        (fun i : Fin NN => ((ch ⟨3 * NN + i.val, by omega⟩).val : ZMod p)) := by
    have hchunk (k : ℕ) (hk : k < 4) (i : Fin NN) :
        ((((List.ofFn r).drop C).drop (k * NN * B)).drop (i.val * B)).take B =
          List.ofFn fun j : Fin B => r ⟨C + (k * NN + i.val) * B + j.val, by
            have := i.isLt; have := j.isLt
            calc C + (k * NN + i.val) * B + j.val < C + (k * NN + i.val) * B + B := by omega
              _ = C + (k * NN + i.val + 1) * B := by ring
              _ ≤ C + 4 * NN * B := by
                  have : k * NN + i.val + 1 ≤ 4 * NN := by nlinarith
                  exact Nat.add_le_add_left (Nat.mul_le_mul_right B this) C⟩ := by
      have hlen : (((((List.ofFn r).drop C).drop (k * NN * B)).drop (i.val * B)).take B).length =
          B := by
        simp only [List.length_take, List.length_drop, List.length_ofFn]
        have : C + k * NN * B + i.val * B + B ≤ R := by
          have := i.isLt
          have h1 : k * NN + i.val + 1 ≤ 4 * NN := by nlinarith
          have h2 : (k * NN + i.val + 1) * B ≤ 4 * NN * B := Nat.mul_le_mul_right B h1
          dsimp only [R]; nlinarith
        omega
      refine List.ext_getElem (by rw [hlen, List.length_ofFn]) fun j hj₁ hj₂ => ?_
      simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
      congr 1; apply Fin.ext; dsimp only; ring
    have hunpack (k : ℕ) (hk : k < 4) :
        listToVec (N := NN) p (unpackUnaryList p B NN (((List.ofFn r).drop C).drop (k * NN * B))) =
          fun i : Fin NN => (((toChunks r).2.2 ⟨k * NN + i.val, by
            have := i.isLt; dsimp only [M]; nlinarith⟩).val : ZMod p) := by
      funext i
      simp only [listToVec_apply, unpackUnaryList_eq]
      rw [List.getD_eq_getElem _ _ (by simp [i.isLt])]
      simp only [List.getElem_map, List.getElem_range, modUnary_eq_mod hp_pos, ZMod.natCast_mod]
      rw [hchunk k hk i]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ => ?_
      simp [toChunks]
    · simpa [extractDirsNat_eq] using hunpack 0 (by omega)
    · simpa [extractDirsNat_eq, one_mul] using hunpack 1 (by omega)
    · simpa [extractDirsNat_eq] using hunpack 2 (by omega)
    · simpa [extractDirsNat_eq] using hunpack 3 (by omega)
  -- For each fixed ρ : Fin (coins x) → Bool, apply mod_uniform_le on M = 4 * NN chunks
  let splitVec (y : Fin M → ZMod p) :
      (Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p) :=
    (fun i => y ⟨i.val, by dsimp only [M]; omega⟩,
     fun i => y ⟨NN + i.val, by dsimp only [M]; omega⟩,
     fun i => y ⟨2 * NN + i.val, by dsimp only [M]; omega⟩,
     fun i => y ⟨3 * NN + i.val, by dsimp only [M]; omega⟩)
  have hsplit_bij : Function.Bijective splitVec := by
    refine (Fintype.bijective_iff_injective_and_card splitVec).mpr ⟨?_, ?_⟩
    · intro y₁ y₂ heq
      simp only [splitVec, Prod.mk.injEq] at heq
      rcases heq with ⟨h0, h1, h2, h3⟩
      funext m
      by_cases hm0 : m.val < NN
      · exact congrFun h0 ⟨m.val, hm0⟩
      · by_cases hm1 : m.val < 2 * NN
        · have := congrFun h1 ⟨m.val - NN, by omega⟩
          have he : (⟨NN + (m.val - NN), by dsimp only [M]; omega⟩ : Fin M) = m :=
            Fin.ext (by dsimp only; omega)
          simpa [he] using this
        · by_cases hm2 : m.val < 3 * NN
          · have := congrFun h2 ⟨m.val - 2 * NN, by omega⟩
            have he : (⟨2 * NN + (m.val - 2 * NN), by dsimp only [M]; omega⟩ : Fin M) = m :=
              Fin.ext (by dsimp only; omega)
            simpa [he] using this
          · have hm := m.isLt
            have := congrFun h3 ⟨m.val - 3 * NN, by dsimp only [M] at hm; omega⟩
            have he : (⟨3 * NN + (m.val - 3 * NN), by dsimp only [M] at hm ⊢; omega⟩ : Fin M) = m :=
              Fin.ext (by dsimp only; omega)
            simpa [he] using this
    · simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_prod, ZMod.card]
      dsimp only [M]; ring
  let E_ρ (ρ : Fin (V_pcp.coins x) → Bool) : Finset (Fin M → ZMod p) :=
    Finset.univ.filter fun y =>
      let q := splitVec y
      let ρL := List.ofFn ρ
      let qs := V_pcp.queries (x, ρL)
      let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
      let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
      let U := rrefBasis [w' - w, q.1, q.2.1, q.2.2.1, q.2.2.2]
      (canonRep U w z).1 = true ∧
        FiberConsGood K hK V_pcp p NN x ρL q.1 q.2.1 q.2.2.1 q.2.2.2 f (canonRep U w z).2
  -- Rewrite LHS card via toChunks bijection
  have hlhs_card :
      ((Finset.univ.filter fun r : Fin R → Bool =>
        let rBits := List.ofFn r
        let ρ := rBits.take (V_pcp.coins x)
        let vBits := rBits.drop C
        let dirs := extractDirsNat p B NN vBits
        let v0 := listToVec (N := NN) p dirs.1
        let v1 := listToVec (N := NN) p dirs.2.1
        let v2 := listToVec (N := NN) p dirs.2.2.1
        let v3 := listToVec (N := NN) p dirs.2.2.2
        let qs := V_pcp.queries (x, ρ)
        let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
        let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
        let U := rrefBasis [w' - w, v0, v1, v2, v3]
        (canonRep U w z).1 = true ∧
          FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z).2).card : ℝ) /
        ((2 : ℝ) ^ R) =
      (1 / (2 : ℝ) ^ (V_pcp.coins x)) *
        ∑ ρ : Fin (V_pcp.coins x) → Bool,
          ((Finset.univ.filter fun ch : Fin M → Fin (2 ^ B) =>
            (fun i => ((ch i).val : ZMod p)) ∈ E_ρ ρ).card : ℝ) / ((2 ^ B : ℝ) ^ M) := by
    have hcard_nat :
        (Finset.univ.filter fun r : Fin R → Bool =>
          let rBits := List.ofFn r
          let ρ := rBits.take (V_pcp.coins x)
          let vBits := rBits.drop C
          let dirs := extractDirsNat p B NN vBits
          let v0 := listToVec (N := NN) p dirs.1
          let v1 := listToVec (N := NN) p dirs.2.1
          let v2 := listToVec (N := NN) p dirs.2.2.1
          let v3 := listToVec (N := NN) p dirs.2.2.2
          let qs := V_pcp.queries (x, ρ)
          let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
          let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
          let U := rrefBasis [w' - w, v0, v1, v2, v3]
          (canonRep U w z).1 = true ∧
            FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z).2).card =
        2 ^ (C - V_pcp.coins x) *
          ∑ ρ : Fin (V_pcp.coins x) → Bool,
            (Finset.univ.filter fun ch : Fin M → Fin (2 ^ B) =>
              (fun i => ((ch i).val : ZMod p)) ∈ E_ρ ρ).card := by
      let eqv := Equiv.ofBijective toChunks htoChunks_bij
      have h1 : (Finset.univ.filter fun r : Fin R → Bool =>
            let rBits := List.ofFn r
            let ρ := rBits.take (V_pcp.coins x)
            let vBits := rBits.drop C
            let dirs := extractDirsNat p B NN vBits
            let v0 := listToVec (N := NN) p dirs.1
            let v1 := listToVec (N := NN) p dirs.2.1
            let v2 := listToVec (N := NN) p dirs.2.2.1
            let v3 := listToVec (N := NN) p dirs.2.2.2
            let qs := V_pcp.queries (x, ρ)
            let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
            let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
            let U := rrefBasis [w' - w, v0, v1, v2, v3]
            (canonRep U w z).1 = true ∧
              FiberConsGood K hK V_pcp p NN x ρ v0 v1 v2 v3 f (canonRep U w z).2).card =
          (Finset.univ.filter fun tup :
              (Fin (V_pcp.coins x) → Bool) × (Fin (C - V_pcp.coins x) → Bool) ×
                (Fin M → Fin (2 ^ B)) =>
            (fun i => ((tup.2.2 i).val : ZMod p)) ∈ E_ρ tup.1).card := by
        refine Finset.card_bij (fun r _ => eqv r) (fun r hr => ?_)
          (fun _ _ _ _ h => eqv.injective h)
          (fun tup htup => ⟨eqv.symm tup, ?_, eqv.apply_symm_apply tup⟩)
        · have hr' := (Finset.mem_filter.mp hr).2
          obtain ⟨hρ, hv0, hv1, hv2, hv3⟩ := hextract_eq r
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [E_ρ, Finset.mem_filter, Finset.mem_univ, true_and, splitVec, eqv,
            Equiv.ofBijective_apply]
          simpa only [hρ, hv0, hv1, hv2, hv3] using hr'
        · have ht' := (Finset.mem_filter.mp htup).2
          obtain ⟨hρ, hv0, hv1, hv2, hv3⟩ := hextract_eq (eqv.symm tup)
          have hback : toChunks (eqv.symm tup) = tup := eqv.apply_symm_apply tup
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          simp only [E_ρ, Finset.mem_filter, Finset.mem_univ, true_and, splitVec] at ht'
          dsimp only
          rw [hρ, hv0, hv1, hv2, hv3, hback]
          exact ht'
      rw [h1, Finset.card_filter, Fintype.sum_prod_type]
      have hinner (ρ : Fin (V_pcp.coins x) → Bool) :
          (∑ p' : (Fin (C - V_pcp.coins x) → Bool) × (Fin M → Fin (2 ^ B)),
            if (fun i => ((p'.2 i).val : ZMod p)) ∈ E_ρ ρ then 1 else 0) =
          2 ^ (C - V_pcp.coins x) *
            (Finset.univ.filter fun ch : Fin M → Fin (2 ^ B) =>
              (fun i => ((ch i).val : ZMod p)) ∈ E_ρ ρ).card := by
        trans (∑ _x : Fin (C - V_pcp.coins x) → Bool,
          ∑ ch : Fin M → Fin (2 ^ B),
            if (fun i => ((ch i).val : ZMod p)) ∈ E_ρ ρ then 1 else 0)
        · rw [Fintype.sum_prod_type]
        · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun,
            Fintype.card_bool, Fintype.card_fin, smul_eq_mul, Finset.card_filter]
      simp_rw [hinner, ← Finset.mul_sum]
    have hpowR : (2 : ℝ) ^ R =
        (2 : ℝ) ^ (C - V_pcp.coins x) * ((2 : ℝ) ^ (V_pcp.coins x) * ((2 ^ B : ℝ) ^ M)) := by
      rw [← pow_mul, ← pow_add, ← pow_add]
      congr 1; dsimp only [R, M]; rw [mul_comm B (4 * NN)]; omega
    rw [show ((Finset.univ.filter _).card : ℝ) = ((2 ^ (C - V_pcp.coins x) : ℕ) : ℝ) *
        ∑ ρ : Fin (V_pcp.coins x) → Bool,
          ((Finset.univ.filter fun ch : Fin M → Fin (2 ^ B) =>
            (fun i => ((ch i).val : ZMod p)) ∈ E_ρ ρ).card : ℝ) by exact_mod_cast hcard_nat]
    rw [hpowR, Nat.cast_pow, Nat.cast_ofNat, mul_div_mul_left _ _ (by positivity),
      ← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm ((2 ^ B : ℝ) ^ M)]
  -- Bound each term by mod_uniform_le and sum over ρ
  have hModErr : (M : ℝ) * (p : ℝ) / (2 ^ B : ℝ) ≤ 1 / 1000 := by
    have hp_lt : p < 2 ^ p.size := Nat.lt_size_self p
    have hN_lt : NN < 2 ^ NN.size := Nat.lt_size_self NN
    have hprod_lt : M * p < 4 * 2 ^ (p.size + NN.size) := by
      dsimp only [M]; rw [pow_add]
      have : NN * p < 2 ^ NN.size * 2 ^ p.size := Nat.mul_lt_mul'' hN_lt hp_lt
      nlinarith
    have h2B : (2 : ℝ) ^ B = (2 : ℝ) ^ (p.size + NN.size) * (2 : ℝ) ^ 30 := by
      dsimp only [B]; rw [pow_add]
    have hprod_r : (M : ℝ) * (p : ℝ) ≤ 4 * (2 : ℝ) ^ (p.size + NN.size) := by
      exact_mod_cast hprod_lt.le
    rw [div_le_iff₀ (by positivity), h2B]
    have hpos : (0 : ℝ) < (2 : ℝ) ^ (p.size + NN.size) := by positivity
    have h230 : (4000 : ℝ) ≤ (2 : ℝ) ^ 30 := by norm_num
    nlinarith
  have hsum_E :
      (1 / (2 : ℝ) ^ (V_pcp.coins x)) *
        ∑ ρ : Fin (V_pcp.coins x) → Bool, ((E_ρ ρ).card : ℝ) / ((p : ℝ) ^ M) ≤ 65 / 1000 := by
    have hunif := fiber_consGood_soundness_uniform hK hNN hp_large hp_deg V_pcp x hqs_len hsound f z
    have hEq : (∑ ρ : Fin (V_pcp.coins x) → Bool, (E_ρ ρ).card) =
        (Finset.univ.filter fun ω : (Fin (V_pcp.coins x) → Bool) ×
          ((Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p) × (Fin NN → ZMod p)) =>
          let ρ := List.ofFn ω.1
          let qs := V_pcp.queries (x, ρ)
          let w : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 0 0))
          let w' : Fin NN → ZMod p := bitPoint (bitVecOfNat NN (qs.getD 1 0))
          let U := rrefBasis [w' - w, ω.2.1, ω.2.2.1, ω.2.2.2.1, ω.2.2.2.2]
          (canonRep U w z).1 = true ∧
            FiberConsGood K hK V_pcp p NN x ρ ω.2.1 ω.2.2.1 ω.2.2.2.1 ω.2.2.2.2 f
              (canonRep U w z).2).card := by
      rw [Finset.card_filter, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      rw [← Finset.card_filter]
      let eqvS := Equiv.ofBijective splitVec hsplit_bij
      refine Finset.card_bij (fun y _ => eqvS y)
        (fun y hy => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hy).2⟩)
        (fun _ _ _ _ h => eqvS.injective h)
        (fun q hq => ⟨eqvS.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          have hback : splitVec (eqvS.symm q) = q := eqvS.apply_symm_apply q
          simpa only [hback] using (Finset.mem_filter.mp hq).2⟩, eqvS.apply_symm_apply q⟩)
    have hpM : (p : ℝ) ^ M = ((p : ℝ) ^ NN) ^ 4 := by
      dsimp only [M]; rw [← pow_mul, mul_comm]
    rw [← Finset.sum_div, one_div_mul_eq_div, div_div, mul_comm ((p : ℝ) ^ M), hpM]
    simpa [← Nat.cast_sum, hEq] using hunif
  dsimp only
  rw [hlhs_card]
  calc (1 / (2 : ℝ) ^ (V_pcp.coins x)) *
        ∑ ρ : Fin (V_pcp.coins x) → Bool,
          ((Finset.univ.filter fun ch : Fin M → Fin (2 ^ B) =>
            (fun i => ((ch i).val : ZMod p)) ∈ E_ρ ρ).card : ℝ) / ((2 ^ B : ℝ) ^ M)
      ≤ (1 / (2 : ℝ) ^ (V_pcp.coins x)) *
        ∑ ρ : Fin (V_pcp.coins x) → Bool,
          (((E_ρ ρ).card : ℝ) / ((p : ℝ) ^ M) + (M : ℝ) * (p : ℝ) / (2 ^ B : ℝ)) := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun ρ _ => ?_) (by positivity)
        exact mod_uniform_le (p := p) (k := B) (M := M) hp_pos (E_ρ ρ)
    _ = (1 / (2 : ℝ) ^ (V_pcp.coins x)) *
          ∑ ρ : Fin (V_pcp.coins x) → Bool, ((E_ρ ρ).card : ℝ) / ((p : ℝ) ^ M) +
        (M : ℝ) * (p : ℝ) / (2 ^ B : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
          Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_add]
        congr 1
        rw [Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc, one_div_mul_cancel (by positivity), one_mul]
    _ ≤ 66 / 1000 := by linarith

end Papers.arxiv_2403_02543
