module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mika Göös, Tom Gur, Siddhartha Jain, Jiawei
   Li, "Quantum Communication Advantage in TFNP", arXiv:2411.03296,
   https://arxiv.org/abs/2411.03296. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_03296.BiNCClassicalLB
public import Papers.arxiv_2411_03296.DirectProductTheorem
public import Papers.arxiv_2411_03296.TotalQuantumEasiness

import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Average-Case Classical Lower Bound for `T-BiNC` and Main TFNP Separation (`thm:main`)

This module proves the average-case classical two-way randomized communication lower bound for
`T-BiNC` (`main.tex:1031-1042`) by combining the single-instance `BiNC` lower bound
(`thm_binc_lb_codeParams`), the communication direct product theorem (`thm_direct_product`), and a
union bound over the polynomial hash key space `HashKey P`. It then packages the full exponential
separation between quantum SMP (without shared randomness or entanglement) and classical two-way
randomized communication for a total, classically verifiable (TFNP) search problem (`thm:main`,
`main.tex:210-218`) of *Quantum Communication Advantage in TFNP* (`arXiv:2411.03296`).

## Main definitions

* `Papers.arxiv_2411_03296.tbincUniformDist`: uniform bipartite 6-bit oracle distribution for
  `T-BiNC`.
* `Papers.arxiv_2411_03296.tbincHalfBits`, `Papers.arxiv_2411_03296.tbincBitRel`: symmetric
  bit-string encoding `S ⊆ {0, 1}^N × {0, 1}^N × Q` of `T-BiNC` with equal input length `N` for
  Alice and Bob.
* `Papers.arxiv_2411_03296.totalBiNCVerify`: classical deterministic verifier for `T-BiNC`.

## Main results

* `Papers.arxiv_2411_03296.lem_classical_lb_tbinc`: over the uniform distribution, any classical
  two-way randomized protocol of depth at most `⌊2^{n^{0.8}} / 10^21⌋` solves `T-BiNC` with
  probability at most `2^{-n}`.
* `Papers.arxiv_2411_03296.totalBiNCVerify_eq_true_iff` and
  `Papers.arxiv_2411_03296.tbincBitRel_local_verifiable`: classical NP / poly-query verifiability
  of `T-BiNC`.
* `Papers.arxiv_2411_03296.thm_main`: full exponential separation between quantum SMP and
  classical two-way randomized communication in TFNP (`main.tex:210-218`), together with
  unconditional non-degenerate witnesses.
-/

public section

noncomputable section

namespace Papers.arxiv_2411_03296

open Finset
open Cslib.Communication Cslib.Probability
open scoped BigOperators ENNReal

/-! ### 1. Posterior 6-bit expansion and local protocol precomposition -/

section PosteriorExpansion

/-- Uniform bipartite distribution over Alice's and Bob's `t` tuples of 6-bit oracles. -/
@[expose] def tbincUniformDist (P : CodeParams) :
    PMF ((Fin (tbincInstances P) → Alice6Oracle P) × (Fin (tbincInstances P) → Bob6Oracle P)) :=
  pairProdDist
    (PMF.uniformOfFintype (Fin (tbincInstances P) → Alice6Oracle P))
    (PMF.uniformOfFintype (Fin (tbincInstances P) → Bob6Oracle P))

/-- Bijection between `Fin 63` and the 63 six-bit strings distinct from `1^6`. -/
def nonAllOnesEquiv : Fin 63 ≃ {b : Fin 6 → Bool // b ≠ fun _ => true} :=
  have hcard : Fintype.card {b : Fin 6 → Bool // b ≠ fun _ => true} = 63 := by
    have hsub := Fintype.card_subtype_compl (fun b : Fin 6 → Bool => b = fun _ => true)
    have h1 : Fintype.card {b : Fin 6 → Bool // b = fun _ => true} = 1 :=
      Fintype.card_unique
    have h64 : Fintype.card (Fin 6 → Bool) = 64 := by simp
    change Fintype.card {b : Fin 6 → Bool // ¬(b = fun _ => true)} = 63
    omega
  (finCongr hcard.symm).trans (Fintype.equivFin _).symm

/-- Expand a 1-bit oracle value `b` using a uniform seed `r : Fin 63` into a 6-bit string whose
conjunction equals `b`: `true ↦ 1^6`, `false ↦ nonAllOnesEquiv r`. -/
@[expose] def expandBit (b : Bool) (r : Fin 63) : Fin 6 → Bool :=
  if b then fun _ => true else (nonAllOnesEquiv r).1

theorem and6_expandBit (b : Bool) (r : Fin 63) : and6 (expandBit b r) = b := by
  cases b with
  | true =>
    change and6 (fun _ : Fin 6 => true) = true
    decide
  | false =>
    change and6 (nonAllOnesEquiv r).1 = false
    simp only [and6_eq, decide_eq_false_iff_not, not_forall]
    by_contra hall
    push Not at hall
    exact (nonAllOnesEquiv r).2 (funext hall)

/-- Posterior expansion identity: sampling `b ~ pBiasedBit (1 / 64)` and independent
`r ~ uniform(Fin 63)` produces `expandBit b r ~ uniform(Fin 6 → Bool)`. -/
theorem map_expandBit_eq_uniform :
    (pairProdDist (pBiasedBit (1 / 64) (by norm_num)) (PMF.uniformOfFintype (Fin 63))).map
        (fun br => expandBit br.1 br.2) =
      PMF.uniformOfFintype (Fin 6 → Bool) := by
  classical
  ext x
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Fintype.sum_bool,
    Cslib.Probability.PMF.uniformOfFintype_apply]
  have hcard6 : (Fintype.card (Fin 6 → Bool) : ℝ≥0∞) = 64 := by norm_num
  have hcard63 : (Fintype.card (Fin 63) : ℝ≥0∞) = 63 := by norm_num
  rw [hcard6]
  have htrue_p : pBiasedBit (1 / 64) (by norm_num) true = (64 : ℝ≥0∞)⁻¹ := by
    simp only [pBiasedBit_apply, ↓reduceIte, one_div]
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hfalse_p : pBiasedBit (1 / 64) (by norm_num) false = (63 : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ := by
    simp only [pBiasedBit_apply, Bool.false_eq_true, ↓reduceIte, one_div]
    rw [ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have h1 : (1 : ℝ≥0∞) = (64 : ℝ≥0∞) * (64 : ℝ≥0∞)⁻¹ :=
      (ENNReal.mul_inv_cancel (by norm_num) (by norm_num)).symm
    rw [h1, show (64 : ℝ≥0∞) = 63 + 1 by norm_num, add_mul, one_mul,
      ENNReal.add_sub_cancel_right (by norm_num)]
  by_cases hx : x = fun _ => true
  · subst hx
    have hsum_t : ∑ r : Fin 63,
        (if (fun _ : Fin 6 => true) = expandBit true r then
          pairProdDist (pBiasedBit (1 / 64) (by norm_num)) (PMF.uniformOfFintype (Fin 63)) (true, r)
        else 0) = (64 : ℝ≥0∞)⁻¹ := by
      simp only [expandBit, ↓reduceIte, pairProdDist_apply, htrue_p,
        Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      rw [← mul_assoc, mul_comm (63 : ℝ≥0∞) ((64 : ℝ≥0∞)⁻¹), mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num : (63 : ℝ≥0∞) ≠ 0) (by norm_num), mul_one]
    have hsum_f : ∑ r : Fin 63,
        (if (fun _ : Fin 6 => true) = expandBit false r then
          pairProdDist (pBiasedBit (1 / 64) (by norm_num)) (PMF.uniformOfFintype (Fin 63)) (false,
            r)
        else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by
        have hne : (fun _ : Fin 6 => true) ≠ expandBit false r := fun h =>
          (nonAllOnesEquiv r).2 h.symm
        simp [hne]
    dsimp only
    exact (congrArg₂ (· + ·) (by convert hsum_t) (by convert hsum_f)).trans (add_zero _)
  · have hsum_t : ∑ r : Fin 63,
        (if x = expandBit true r then
          pairProdDist (pBiasedBit (1 / 64) (by norm_num)) (PMF.uniformOfFintype (Fin 63)) (true, r)
        else 0) = 0 :=
      Finset.sum_eq_zero fun r _ => by simp [expandBit, hx]
    let r₀ : Fin 63 := nonAllOnesEquiv.symm ⟨x, hx⟩
    have hr₀ : expandBit false r₀ = x := by
      simp [expandBit, r₀]
    have hsum_f : ∑ r : Fin 63,
        (if x = expandBit false r then
          pairProdDist (pBiasedBit (1 / 64) (by norm_num)) (PMF.uniformOfFintype (Fin 63)) (false,
            r)
        else 0) = (64 : ℝ≥0∞)⁻¹ := by
      rw [Finset.sum_eq_single r₀]
      · simp only [hr₀, ↓reduceIte, pairProdDist_apply, hfalse_p,
          Cslib.Probability.PMF.uniformOfFintype_apply, hcard63]
        rw [mul_assoc, mul_comm ((64 : ℝ≥0∞)⁻¹) ((63 : ℝ≥0∞)⁻¹), ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num : (63 : ℝ≥0∞) ≠ 0) (by norm_num), one_mul]
      · intro r _ hne
        have : x ≠ expandBit false r := fun h => by
          apply hne
          have hsub : (⟨x, hx⟩ : {b : Fin 6 → Bool // b ≠ fun _ => true}) = nonAllOnesEquiv r :=
            Subtype.ext h
          simpa [r₀] using congrArg nonAllOnesEquiv.symm hsub.symm
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    dsimp only
    exact (congrArg₂ (· + ·) (by convert hsum_t) (by convert hsum_f)).trans (zero_add _)

/-- Coordinatewise `pairProdDist` lift across a finite index type `ι`. -/
private theorem map_pairProdDist_pi {ι α β γ : Type*} [Fintype ι] [Finite α] [Finite β] [Finite γ]
    (P : ι → PMF α) (Q : ι → PMF β) (f : ι → α → β → γ) :
    (pairProdDist (PMF.pi P) (PMF.pi Q)).map (fun ab i => f i (ab.1 i) (ab.2 i)) =
      PMF.pi fun i => (pairProdDist (P i) (Q i)).map fun pq => f i pq.1 pq.2 := by
  classical
  have : Fintype α := Fintype.ofFinite α
  have : Fintype β := Fintype.ofFinite β
  have : Fintype γ := Fintype.ofFinite γ
  ext z
  rw [PMF.map_apply, tsum_fintype, Cslib.Probability.PMF.pi_apply]
  have hprod : ∏ i : ι, ((pairProdDist (P i) (Q i)).map fun pq => f i pq.1 pq.2) (z i) =
      ∏ i : ι, ∑ pq : α × β, if z i = f i pq.1 pq.2 then P i pq.1 * Q i pq.2 else 0 := by
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [PMF.map_apply, tsum_fintype]
    refine Finset.sum_congr rfl fun pq _ => by rw [pairProdDist_apply]
  rw [hprod, Fintype.prod_sum]
  let e : (ι → α × β) ≃ (ι → α) × (ι → β) :=
    { toFun := fun g => (fun i => (g i).1, fun i => (g i).2)
      invFun := fun ab i => (ab.1 i, ab.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  symm
  refine Fintype.sum_equiv e _ _ fun g => ?_
  by_cases hEq : z = fun i => f i (g i).1 (g i).2
  · simp only [e, Equiv.coe_fn_mk, hEq, ↓reduceIte, pairProdDist_apply,
      Cslib.Probability.PMF.pi_apply, Finset.prod_mul_distrib]
  · simp only [e, Equiv.coe_fn_mk, hEq, ↓reduceIte]
    have hex : ∃ i : ι, z i ≠ f i (g i).1 (g i).2 := by
      by_contra hall; push Not at hall; exact hEq (funext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])

/-- Precomposing a deterministic two-way `Protocol` with local input maps `fA`, `fB` and
postcomposing the output with `fOut` preserves exact protocol depth. -/
def protocolComap {X Y Z X' Y' Z' : Type*} (p : Protocol X' Y' Z')
    (fA : X → X') (fB : Y → Y') (fOut : Z' → Z) : Protocol X Y Z :=
  match p with
  | .output z => .output (fOut z)
  | .alice s p₀ p₁ => .alice (s ∘ fA) (protocolComap p₀ fA fB fOut) (protocolComap p₁ fA fB fOut)
  | .bob s p₀ p₁ => .bob (s ∘ fB) (protocolComap p₀ fA fB fOut) (protocolComap p₁ fA fB fOut)

theorem protocolComap_run {X Y Z X' Y' Z' : Type*} (p : Protocol X' Y' Z')
    (fA : X → X') (fB : Y → Y') (fOut : Z' → Z) (x : X) (y : Y) :
    (protocolComap p fA fB fOut).run x y = fOut (p.run (fA x) (fB y)) := by
  induction p with
  | output _ => rfl
  | alice s p₀ p₁ ih₀ ih₁ =>
    simp only [protocolComap, Protocol.run, Function.comp_apply]
    cases s (fA x) <;> simp [ih₀, ih₁]
  | bob s p₀ p₁ ih₀ ih₁ =>
    simp only [protocolComap, Protocol.run, Function.comp_apply]
    cases s (fB y) <;> simp [ih₀, ih₁]

theorem protocolComap_depth {X Y Z X' Y' Z' : Type*} (p : Protocol X' Y' Z')
    (fA : X → X') (fB : Y → Y') (fOut : Z' → Z) :
    (protocolComap p fA fB fOut).depth = p.depth := by
  induction p with
  | output _ => rfl
  | alice _ _ _ ih₀ ih₁ => simp [protocolComap, Protocol.depth, ih₀, ih₁]
  | bob _ _ _ ih₀ ih₁ => simp [protocolComap, Protocol.depth, ih₀, ih₁]

end PosteriorExpansion

/-! ### 2. Average-case classical two-way lower bound for `T-BiNC` (`main.tex:1031-1042`) -/

section ClassicalLowerBoundTBNC

/-- Local posterior expansion on Alice's `t` instances for fixed hash key `k`. -/
private def expandAlice (P : CodeParams) (k : HashKey P)
    (gA : Fin (tbincInstances P) → Fin (P.n / 2) → P.Alphabet → Bool)
    (rA : Fin (tbincInstances P) → Fin (P.n / 2) → P.Alphabet → Fin 63) :
    Fin (tbincInstances P) → Alice6Oracle P :=
  fun i j a => xorBits (expandBit (gA i j a) (rA i j a)) (hashEval P k ⟨j, by omega⟩ a)

/-- Local posterior expansion on Bob's `t` instances for fixed hash key `k`. -/
private def expandBob (P : CodeParams) (k : HashKey P)
    (gB : Fin (tbincInstances P) → Fin (P.n - P.n / 2) → P.Alphabet → Bool)
    (rB : Fin (tbincInstances P) → Fin (P.n - P.n / 2) → P.Alphabet → Fin 63) :
    Fin (tbincInstances P) → Bob6Oracle P :=
  fun i j a => xorBits (expandBit (gB i j a) (rB i j a)) (hashEval P k ⟨P.n / 2 + j, by omega⟩ a)

private theorem and6_xor_combine_expand (P : CodeParams) (k : HashKey P)
    (gA : Fin (tbincInstances P) → Fin (P.n / 2) → P.Alphabet → Bool)
    (rA : Fin (tbincInstances P) → Fin (P.n / 2) → P.Alphabet → Fin 63)
    (gB : Fin (tbincInstances P) → Fin (P.n - P.n / 2) → P.Alphabet → Bool)
    (rB : Fin (tbincInstances P) → Fin (P.n - P.n / 2) → P.Alphabet → Fin 63)
    (i : Fin (tbincInstances P)) :
    and6Oracle (xorOracle (combine6Oracles (expandAlice P k gA rA i) (expandBob P k gB rB i))
        (hashEval P k)) =
      combineOracles (gA i) (gB i) := by
  funext j a
  rw [and6Oracle_apply, xorOracle_apply, combine6Oracles_apply, combineOracles_apply]
  split_ifs with hj
  · simp only [expandAlice, xorBits_right_involutive, and6_expandBit]
  · have hidx : (⟨P.n / 2 + ((j : ℕ) - P.n / 2), by omega⟩ : Fin P.n) = j := by
      ext; dsimp; omega
    simp only [expandBob, hidx, xorBits_right_involutive, and6_expandBit]

private theorem map_expand_side_eq_uniform {t m : ℕ} {Alpha : Type*} [Fintype Alpha]
    [DecidableEq Alpha] (shift : Fin m → Alpha → (Fin 6 → Bool)) :
    (pairProdDist
        (PMF.pi fun _ : Fin t => pBiasedOracle m Alpha (1 / 64) (by norm_num))
        (PMF.uniformOfFintype (Fin t → Fin m → Alpha → Fin 63))).map
      (fun gr i j a => xorBits (expandBit (gr.1 i j a) (gr.2 i j a)) (shift j a)) =
    PMF.uniformOfFintype (Fin t → Fin m → Alpha → (Fin 6 → Bool)) := by
  classical
  have h1 : ∀ (j : Fin m) (a : Alpha),
      (pairProdDist (pBiasedBit (1 / 64) (by norm_num)) (PMF.uniformOfFintype (Fin 63))).map
          (fun pq => xorBits (expandBit pq.1 pq.2) (shift j a)) =
        PMF.uniformOfFintype (Fin 6 → Bool) := fun j a => by
    let eShift : (Fin 6 → Bool) ≃ (Fin 6 → Bool) :=
      { toFun := fun v => xorBits v (shift j a)
        invFun := fun v => xorBits v (shift j a)
        left_inv := fun v => xorBits_right_involutive v (shift j a)
        right_inv := fun v => xorBits_right_involutive v (shift j a) }
    have hcomp : (fun pq : Bool × Fin 63 => xorBits (expandBit pq.1 pq.2) (shift j a)) =
        eShift ∘ (fun pq => expandBit pq.1 pq.2) := rfl
    rw [hcomp, ← PMF.map_comp, map_expandBit_eq_uniform,
      Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  have h2 : ∀ j : Fin m,
      (pairProdDist (pBiasedSingleOracle Alpha (1 / 64) (by norm_num))
          (PMF.uniformOfFintype (Alpha → Fin 63))).map
        (fun pq a => xorBits (expandBit (pq.1 a) (pq.2 a)) (shift j a)) =
      PMF.uniformOfFintype (Alpha → (Fin 6 → Bool)) := fun j => by
    rw [uniformOfFintype_pi (ι := Alpha) (α := Fin 63), uniformOfFintype_pi (ι := Alpha)]
    rw [pBiasedSingleOracle_eq_pi]
    rw [map_pairProdDist_pi (f := fun a b r => xorBits (expandBit b r) (shift j a))]
    congr 1; funext a; exact h1 j a
  have h3 :
      (pairProdDist (pBiasedOracle m Alpha (1 / 64) (by norm_num))
          (PMF.uniformOfFintype (Fin m → Alpha → Fin 63))).map
        (fun pq j a => xorBits (expandBit (pq.1 j a) (pq.2 j a)) (shift j a)) =
      PMF.uniformOfFintype (Fin m → Alpha → (Fin 6 → Bool)) := by
    rw [uniformOfFintype_pi (ι := Fin m) (α := Alpha → Fin 63), uniformOfFintype_pi (ι := Fin m)]
    rw [pBiasedOracle_eq_pi]
    rw [map_pairProdDist_pi
      (f := fun j (x : Alpha → Bool) (y : Alpha → Fin 63) a =>
        xorBits (expandBit (x a) (y a)) (shift j a))]
    congr 1; funext j; exact h2 j
  rw [uniformOfFintype_pi (ι := Fin t) (α := Fin m → Alpha → Fin 63),
    uniformOfFintype_pi (ι := Fin t)]
  rw [map_pairProdDist_pi (f := fun _ (x : Fin m → Alpha → Bool) (y : Fin m → Alpha → Fin 63) j a =>
    xorBits (expandBit (x j a) (y j a)) (shift j a))]
  congr 1; funext _; exact h3

/-- **Average-case classical two-way lower bound for `T-BiNC`** (`main.tex:1031-1042`): for every
`P : CodeParams` with `P.t ≥ 2000` and every communication budget
`T_bits ≤ 2 ^ (P.n ^ 0.8) / 10 ^ 21`, the maximum success probability of any classical two-way
randomized communication protocol solving `TotalBiNCRel P` over the uniform distribution is at most
`2 ^ (-P.n)`. -/
theorem lem_classical_lb_tbinc (P : CodeParams) (ht : 2000 ≤ P.t) {T_bits : ℕ}
    (hT : (T_bits : ℝ) ≤ (2 : ℝ) ^ ((P.n : ℝ) ^ (0.8 : ℝ)) / (10 : ℝ) ^ 21) :
    maxSuccessProb (TotalBiNCRel P) (tbincUniformDist P) T_bits ≤ (2 : ℝ) ^ (-(P.n : ℝ)) := by
  classical
  set t : ℕ := tbincInstances P
  set nR : ℝ := (P.n : ℝ)
  have ht_pos : 0 < t := Nat.mul_pos P.n_pos (by
    rw [keyBits_eq, hashDegree_eq, hashFieldDeg_eq]
    have := P.n_pos; positivity)
  have hn_large : (10 : ℝ) ^ 50 ≤ nR := by
    have h2 : (10 : ℝ) ^ 50 + 1 ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num
    have h2t : (2 : ℝ) ^ (200 : ℕ) ≤ (2 : ℝ) ^ P.t :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ P.t - 1 = nR := by
      dsimp only [nR]; rw [CodeParams.n_eq]
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      simp
    linarith
  have hn_pos : (0 : ℝ) < nR := by linarith
  -- Step 1: single-instance `BiNC` lower bound at budget `C_bits = ⌊2^{n^{0.8}} / 10^7⌋`.
  set μA : PMF (Fin (P.n / 2) → P.Alphabet → Bool) :=
    pBiasedOracle (P.n / 2) P.Alphabet (1 / 64) (by norm_num)
  set μB : PMF (Fin (P.n - P.n / 2) → P.Alphabet → Bool) :=
    pBiasedOracle (P.n - P.n / 2) P.Alphabet (1 / 64) (by norm_num)
  set C_bits : ℕ := ⌊(2 : ℝ) ^ (nR ^ (0.8 : ℝ)) / (10 : ℝ) ^ 7⌋₊
  have hsingle : maxSuccessProb (BipartiteNullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)))
      (pairProdDist μA μB) C_bits ≤ 2 / 3 := by
    have h1 := thm_binc_lb_codeParams P ht (C_bits := C_bits) (Nat.floor_le (by positivity))
    have h26 : (((2 : ℝ) ^ (6 : ℕ))⁻¹ : ℝ) = 1 / 64 := by norm_num
    convert h1 using 2
    ext ⟨a, b⟩
    simp only [pairProdDist_eq_bind, μA, μB, pBiasedBipartiteOracle_eq_bind, h26]
  -- Step 2: check direct-product communication budget `T_bits * (log₂ (T_bits + 2))^2 ≤ 10^{-13} t
  -- C`.
  have h2pow_big : (10 : ℝ) ^ 30 ≤ (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) := by
    have h08 : (10 : ℝ) ^ 40 ≤ nR ^ (0.8 : ℝ) := by
      calc (10 : ℝ) ^ 40 = ((10 : ℝ) ^ 50) ^ (0.8 : ℝ) := by
            rw [← Real.rpow_natCast (10 : ℝ) 50, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ nR ^ (0.8 : ℝ) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
    calc (10 : ℝ) ^ 30 ≤ (2 : ℝ) ^ (100 : ℝ) := by norm_num
      _ ≤ (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have hbudget : (T_bits : ℝ) * (Real.logb 2 ((T_bits : ℝ) + 2)) ^ 2 ≤
      (1 / (10 : ℝ) ^ 13) * (t : ℝ) * (C_bits : ℝ) := by
    have hT2_le : (T_bits : ℝ) + 2 ≤ (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) := by linarith
    have hlog_le : Real.logb 2 ((T_bits : ℝ) + 2) ≤ nR ^ (0.8 : ℝ) := by
      calc Real.logb 2 ((T_bits : ℝ) + 2)
          ≤ Real.logb 2 ((2 : ℝ) ^ (nR ^ (0.8 : ℝ))) :=
            Real.logb_le_logb_of_le (by norm_num) (by positivity) hT2_le
        _ = nR ^ (0.8 : ℝ) := by
            rw [Real.logb_rpow (by norm_num) (by norm_num)]
    have hlog_nn : 0 ≤ Real.logb 2 ((T_bits : ℝ) + 2) :=
      Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) T_bits])
    have hlog_sq : (Real.logb 2 ((T_bits : ℝ) + 2)) ^ 2 ≤ nR ^ 2 := by
      calc (Real.logb 2 ((T_bits : ℝ) + 2)) ^ 2
          ≤ (nR ^ (0.8 : ℝ)) ^ 2 := pow_le_pow_left₀ hlog_nn hlog_le 2
        _ = nR ^ (1.6 : ℝ) := by
            rw [← Real.rpow_natCast (nR ^ (0.8 : ℝ)) 2, ← Real.rpow_mul hn_pos.le]; norm_num
        _ ≤ nR ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
        _ = nR ^ 2 := Real.rpow_natCast nR 2
    have ht_ge : nR ^ 3 ≤ (t : ℝ) := by
      have h1 : P.n ^ 3 ≤ t := by
        dsimp only [t]; rw [tbincInstances_eq, keyBits_eq, hashDegree_eq, hashFieldDeg_eq]
        have : 1 ≤ 2 * P.t * P.m + P.t + 6 := by omega
        calc P.n ^ 3 = P.n * (P.n ^ 2 * 1) := by ring
          _ ≤ P.n * (P.n ^ 2 * (2 * P.t * P.m + P.t + 6)) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ this)
      dsimp only [nR]; exact_mod_cast h1
    have hC_ge : (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) / (2 * (10 : ℝ) ^ 7) ≤ (C_bits : ℝ) := by
      have hfl := Nat.lt_floor_add_one ((2 : ℝ) ^ (nR ^ (0.8 : ℝ)) / (10 : ℝ) ^ 7)
      dsimp only [C_bits]; linarith
    calc (T_bits : ℝ) * (Real.logb 2 ((T_bits : ℝ) + 2)) ^ 2
        ≤ ((2 : ℝ) ^ (nR ^ (0.8 : ℝ)) / (10 : ℝ) ^ 21) * nR ^ 2 :=
          mul_le_mul hT hlog_sq (sq_nonneg _) (by positivity)
      _ ≤ (1 / (10 : ℝ) ^ 13) * nR ^ 3 * ((2 : ℝ) ^ (nR ^ (0.8 : ℝ)) / (2 * (10 : ℝ) ^ 7)) := by
          have hpos2 : (0 : ℝ) < (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) := by positivity
          have hfac : nR ^ 2 / (10 : ℝ) ^ 21 ≤
            (1 / (10 : ℝ) ^ 13) * nR ^ 3 / (2 * (10 : ℝ) ^ 7) := by
            have hn2 : (0 : ℝ) ≤ nR ^ 2 := sq_nonneg nR
            have : (2 : ℝ) ≤ 10 * nR := by linarith
            nlinarith
          calc ((2 : ℝ) ^ (nR ^ (0.8 : ℝ)) / (10 : ℝ) ^ 21) * nR ^ 2
              = (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) * (nR ^ 2 / (10 : ℝ) ^ 21) := by ring
            _ ≤ (2 : ℝ) ^ (nR ^ (0.8 : ℝ)) *
                  ((1 / (10 : ℝ) ^ 13) * nR ^ 3 / (2 * (10 : ℝ) ^ 7)) :=
                mul_le_mul_of_nonneg_left hfac hpos2.le
            _ = _ := by ring
      _ ≤ (1 / (10 : ℝ) ^ 13) * (t : ℝ) * (C_bits : ℝ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left ht_ge (by positivity)) hC_ge
            (by positivity) (by positivity)
  -- Step 3: apply `thm_direct_product`!
  have hdp := thm_direct_product (BipartiteNullCodewordRel (P.code : Set (Fin P.n → P.Alphabet)))
    μA μB ht_pos hbudget hsingle
  -- Step 4: reduce any deterministic `T-BiNC` protocol `p` to per-key `BiNC^t` public-coin
  -- protocols!
  rw [maxSuccessProb_le_iff]
  intro p hpT
  have hper_key : ∀ k : HashKey P,
      ((tbincUniformDist P).toOuterMeasure
        {xy | (p.run xy.1 xy.2).1 = k ∧ TotalBiNCRel P xy.1 xy.2 (p.run xy.1 xy.2)}).toReal ≤
        (2 : ℝ) ^ (-(10 : ℝ) ^ (-6 : ℤ) * (t : ℝ)) := by
    intro k
    let μrA : PMF (Fin t → Fin (P.n / 2) → P.Alphabet → Fin 63) := PMF.uniformOfFintype _
    let μrB : PMF (Fin t → Fin (P.n - P.n / 2) → P.Alphabet → Fin 63) := PMF.uniformOfFintype _
    let πk : PublicCoin (Fin t → Fin (P.n / 2) → P.Alphabet → Bool)
        (Fin t → Fin (P.n - P.n / 2) → P.Alphabet → Bool) (Fin t → Fin P.n → P.Alphabet) :=
      (pairProdDist μrA μrB).map fun rr =>
        protocolComap p (fun gA => expandAlice P k gA rr.1) (fun gB => expandBob P k gB rr.2)
          Prod.snd
    have hπk_depth : πk.depth ≤ T_bits := by
      unfold PublicCoin.depth PMF.maxCost
      refine iSup₂_le fun q hq => ?_
      rw [PMF.mem_support_map_iff] at hq
      obtain ⟨rr, _, rfl⟩ := hq
      rw [protocolComap_depth]
      exact Nat.cast_le.mpr hpT
    -- Coupling: expanding `(gA, gB) ~ prodDist μA μB t` with `(rA, rB) ~ μrA × μrB` gives
    -- `tbincUniformDist P`!
    have hlaw :
        ((pairProdDist μrA μrB).bind fun rr =>
          (prodDist μA μB t).map fun gg =>
            (expandAlice P k gg.1 rr.1, expandBob P k gg.2 rr.2)) =
        tbincUniformDist P := by
      have hA_law :
          (pairProdDist (PMF.pi fun _ : Fin t => μA) μrA).map
              (fun gr => expandAlice P k gr.1 gr.2) =
            PMF.uniformOfFintype (Fin t → Alice6Oracle P) :=
        map_expand_side_eq_uniform (fun j a => hashEval P k ⟨j, by omega⟩ a)
      have hB_law :
          (pairProdDist (PMF.pi fun _ : Fin t => μB) μrB).map
              (fun gr => expandBob P k gr.1 gr.2) =
            PMF.uniformOfFintype (Fin t → Bob6Oracle P) :=
        map_expand_side_eq_uniform (fun j a => hashEval P k ⟨P.n / 2 + j, by omega⟩ a)
      ext ⟨hA, hB⟩
      rw [PMF.bind_apply, tsum_fintype, Fintype.sum_prod_type]
      simp_rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, pairProdDist_apply,
        prodDist_apply]
      have hL :
          ∑ rA, ∑ rB, (μrA rA * μrB rB) *
            ∑ gA, ∑ gB, (if (hA, hB) = (expandAlice P k gA rA, expandBob P k gB rB) then
              (∏ i, μA (gA i)) * (∏ i, μB (gB i)) else 0) =
          (∑ gA, ∑ rA, if hA = expandAlice P k gA rA then
              (∏ i, μA (gA i)) * μrA rA else 0) *
          (∑ gB, ∑ rB, if hB = expandBob P k gB rB then
              (∏ i, μB (gB i)) * μrB rB else 0) := by
        symm
        calc (∑ gA, ∑ rA, if hA = expandAlice P k gA rA then (∏ i, μA (gA i)) * μrA rA else 0) *
              (∑ gB, ∑ rB, if hB = expandBob P k gB rB then (∏ i, μB (gB i)) * μrB rB else 0)
            = (∑ rA, ∑ gA, if hA = expandAlice P k gA rA then (∏ i, μA (gA i)) * μrA rA else 0) *
              (∑ rB, ∑ gB, if hB = expandBob P k gB rB then (∏ i, μB (gB i)) * μrB rB else 0) := by
              congr 1 <;> exact Finset.sum_comm
          _ = ∑ rA, ∑ rB,
                (∑ gA, if hA = expandAlice P k gA rA then (∏ i, μA (gA i)) * μrA rA else 0) *
                (∑ gB, if hB = expandBob P k gB rB then (∏ i, μB (gB i)) * μrB rB else 0) :=
              Finset.sum_mul_sum _ _ _ _
          _ = ∑ rA, ∑ rB, (μrA rA * μrB rB) *
                ∑ gA, ∑ gB, (if (hA, hB) = (expandAlice P k gA rA, expandBob P k gB rB) then
                  (∏ i, μA (gA i)) * (∏ i, μB (gB i)) else 0) := by
              refine Finset.sum_congr rfl fun rA _ => Finset.sum_congr rfl fun rB _ => ?_
              rw [Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun gA _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun gB _ => ?_
              by_cases h1 : hA = expandAlice P k gA rA <;>
                by_cases h2 : hB = expandBob P k gB rB <;> simp [h1, h2]; ring
      rw [hL]
      have hA_val := congrArg (fun Q => Q hA) hA_law
      have hB_val := congrArg (fun Q => Q hB) hB_law
      rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type] at hA_val hB_val
      simp_rw [pairProdDist_apply, Cslib.Probability.PMF.pi_apply] at hA_val hB_val
      rw [hA_val, hB_val, tbincUniformDist, pairProdDist_apply]
    -- Show `Pr[p wins with key k] ≤ pubCoinDistributionalSuccess πk (prodDist μA μB t) (BiNC^t)`!
    have hle_pub :
        ((tbincUniformDist P).toOuterMeasure
          {xy | (p.run xy.1 xy.2).1 = k ∧ TotalBiNCRel P xy.1 xy.2 (p.run xy.1 xy.2)}).toReal ≤
        pubCoinDistributionalSuccess πk (prodDist μA μB t)
          (prodRel (BipartiteNullCodewordRel (P.code : Set (Fin P.n → P.Alphabet))) t) := by
      rw [pubCoinDistributionalSuccess_eq]
      refine ENNReal.toReal_mono (Cslib.Probability.PMF.toOuterMeasure_ne_top _ _) ?_
      dsimp only [πk]
      rw [← hlaw, PMF.bind_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_bind_apply,
        tsum_fintype, tsum_fintype]
      refine Finset.sum_le_sum fun rr _ => mul_le_mul_of_nonneg_left ?_ zero_le
      simp only [Function.comp_apply, PMF.toOuterMeasure_map_apply]
      refine MeasureTheory.measure_mono fun gg hgg => ?_
      rcases hgg with ⟨hk_eq, hrel⟩
      intro i
      dsimp only
      rw [protocolComap_run]
      have hi := hrel i
      rw [hk_eq, and6_xor_combine_expand] at hi
      exact hi
    exact hle_pub.trans ((pubCoinDistributionalSuccess_le_maxSuccessProb hπk_depth).trans hdp)
  -- Step 5: union bound over all `k : HashKey P`!
  have hunion :
      detDistributionalSuccess p (tbincUniformDist P) (TotalBiNCRel P) ≤
        ∑ k : HashKey P, ((tbincUniformDist P).toOuterMeasure
          {xy | (p.run xy.1 xy.2).1 = k ∧ TotalBiNCRel P xy.1 xy.2 (p.run xy.1 xy.2)}).toReal := by
    rw [detDistributionalSuccess_eq]
    have hcov :
        {xy : (Fin t → Alice6Oracle P) × (Fin t → Bob6Oracle P) |
          TotalBiNCRel P xy.1 xy.2 (p.run xy.1 xy.2)} =
        ⋃ k : HashKey P,
          {xy : (Fin t → Alice6Oracle P) × (Fin t → Bob6Oracle P) |
            (p.run xy.1 xy.2).1 = k ∧ TotalBiNCRel P xy.1 xy.2 (p.run xy.1 xy.2)} := by
      ext xy; simp
    rw [hcov]
    have hle_enn :
        (tbincUniformDist P).toOuterMeasure
            (⋃ k : HashKey P,
              {xy | (p.run xy.1 xy.2).1 = k ∧ TotalBiNCRel P xy.1 xy.2 (p.run xy.1 xy.2)}) ≤
          ∑ k : HashKey P, (tbincUniformDist P).toOuterMeasure
            {xy | (p.run xy.1 xy.2).1 = k ∧ TotalBiNCRel P xy.1 xy.2 (p.run xy.1 xy.2)} :=
      MeasureTheory.measure_iUnion_fintype_le _ _
    have hfin : ∀ k : HashKey P, (tbincUniformDist P).toOuterMeasure
        {xy | (p.run xy.1 xy.2).1 = k ∧ TotalBiNCRel P xy.1 xy.2 (p.run xy.1 xy.2)} ≠ ⊤ :=
      fun _ => Cslib.Probability.PMF.toOuterMeasure_ne_top _ _
    rw [← ENNReal.toReal_sum (fun k _ => hfin k)]
    exact ENNReal.toReal_mono (ENNReal.sum_ne_top.mpr fun k _ => hfin k) hle_enn
  calc detDistributionalSuccess p (tbincUniformDist P) (TotalBiNCRel P)
      ≤ ∑ _k : HashKey P, (2 : ℝ) ^ (-(10 : ℝ) ^ (-6 : ℤ) * (t : ℝ)) :=
        hunion.trans (Finset.sum_le_sum fun k _ => hper_key k)
    _ = (Fintype.card (HashKey P) : ℝ) * (2 : ℝ) ^ (-(10 : ℝ) ^ (-6 : ℤ) * (t : ℝ)) := by simp
    _ = (2 : ℝ) ^ ((keyBits P : ℝ) + -(10 : ℝ) ^ (-6 : ℤ) * (t : ℝ)) := by
        rw [card_hashKey, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast (2 : ℝ) (keyBits P),
          ← Real.rpow_add (by norm_num)]
    _ ≤ (2 : ℝ) ^ (-nR) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have ht_eq : (t : ℝ) = nR * (keyBits P : ℝ) := by
          dsimp only [t]; rw [tbincInstances_eq]; push_cast; rfl
        have hr_ge : nR ≤ (keyBits P : ℝ) := by
          have : P.n ≤ keyBits P := by
            rw [keyBits_eq, hashDegree_eq, hashFieldDeg_eq]
            have h1 : 1 ≤ P.n := P.n_pos
            have h2 : 1 ≤ 2 * P.t * P.m + P.t + 6 := by omega
            nlinarith
          dsimp only [nR]; exact_mod_cast this
        have h106 : (10 : ℝ) ^ (-6 : ℤ) = (1000000 : ℝ)⁻¹ := by norm_num
        rw [ht_eq, h106]
        nlinarith

end ClassicalLowerBoundTBNC

/-! ### 3. Classical NP-verifier (TFNP) and headline theorem `thm:main` (`main.tex:210-218`) -/

section MainTheorem

/-- Classical deterministic NP verifier for `TotalBiNCRel P`: checks that every `x i` belongs to
the folded Reed–Solomon code `P.code` and that all `t * n` queried 6-bit entries evaluate to
`and6 (H_i_j (x_i_j) ⊕ h_k(j, x_i_j)) = false`. -/
def totalBiNCVerify (P : CodeParams)
    (hA : Fin (tbincInstances P) → Alice6Oracle P)
    (hB : Fin (tbincInstances P) → Bob6Oracle P)
    (sol : HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet)) : Bool :=
  have : DecidablePred (· ∈ P.code) := Classical.decPred _
  decide (∀ i : Fin (tbincInstances P),
    sol.2 i ∈ P.code ∧
      ∀ j : Fin P.n,
        and6 (xorBits (combine6Oracles (hA i) (hB i) j (sol.2 i j))
          (hashEval P sol.1 j (sol.2 i j))) = false)

theorem totalBiNCVerify_eq_true_iff (P : CodeParams)
    (hA : Fin (tbincInstances P) → Alice6Oracle P)
    (hB : Fin (tbincInstances P) → Bob6Oracle P)
    (sol : HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet)) :
    totalBiNCVerify P hA hB sol = true ↔ TotalBiNCRel P hA hB sol := by
  unfold totalBiNCVerify
  simp only [decide_eq_true_eq, totalBiNCRel_iff, nullCodewordRel_iff, and6Oracle_apply,
    xorOracle_apply]
  exact Iff.rfl

/-- Symmetric half input bit-length `N = t * (n - n / 2) * |Σ| * 6` so that Alice and Bob both
receive bit-strings in `{0, 1}^N` (`main.tex:212`). -/
@[expose] def tbincHalfBits (P : CodeParams) : ℕ :=
  tbincInstances P * (P.n - P.n / 2) * Fintype.card P.Alphabet * 6

/-- Bijection between Bob's oracle domain and `{0, 1}^{tbincHalfBits P}`. -/
def tbincBobBitEquiv (P : CodeParams) :
    (Fin (tbincHalfBits P) → Bool) ≃ (Fin (tbincInstances P) → Bob6Oracle P) :=
  let eIdx :
      (((Fin (tbincInstances P) × Fin (P.n - P.n / 2)) × P.Alphabet) × Fin 6) ≃
        Fin (tbincHalfBits P) :=
    Fintype.equivFinOfCardEq (by
      simp only [tbincHalfBits, Fintype.card_prod, Fintype.card_fin])
  (Equiv.arrowCongr eIdx.symm (Equiv.refl Bool)).trans
    ((Equiv.curry _ _ _).trans
      (Equiv.arrowCongr (Equiv.refl _) (Equiv.refl _) |>.trans
        ((Equiv.curry _ _ _).trans
          (Equiv.curry _ _ _))))

/-- Coordinate projection mapping Alice's padded bit-string `x : Fin (tbincHalfBits P) → Bool` to
her `t` tuples of `n / 2` six-bit oracles (ignoring the single padding coordinate when `P.n` is
odd). -/
def tbincAliceBitProj (P : CodeParams) (x : Fin (tbincHalfBits P) → Bool) :
    Fin (tbincInstances P) → Alice6Oracle P :=
  fun i j a r => tbincBobBitEquiv P x i ⟨j.1, by omega⟩ a r

theorem map_tbincAliceBitProj_uniform (P : CodeParams) :
    (PMF.uniformOfFintype (Fin (tbincHalfBits P) → Bool)).map (tbincAliceBitProj P) =
      PMF.uniformOfFintype (Fin (tbincInstances P) → Alice6Oracle P) := by
  classical
  have heq : (PMF.uniformOfFintype (Fin (tbincHalfBits P) → Bool)).map (tbincAliceBitProj P) =
      (PMF.uniformOfFintype (Fin (tbincInstances P) → Bob6Oracle P)).map
        (fun hB i j a r => hB i ⟨j.1, by omega⟩ a r) := by
    have hcomp : tbincAliceBitProj P =
        (fun hB : Fin (tbincInstances P) →
          Bob6Oracle P => fun i j a r => hB i ⟨j.1, by omega⟩ a r) ∘
          tbincBobBitEquiv P := rfl
    rw [hcomp, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  rw [heq, uniformOfFintype_pi (ι := Fin (tbincInstances P)),
    uniformOfFintype_pi (ι := Fin (tbincInstances P))]
  rw [@map_comp_pi (Fin (tbincInstances P)) (Bob6Oracle P) (Alice6Oracle P) _ _ _
    (fun _ => PMF.uniformOfFintype (Bob6Oracle P)) (fun hB j a r => hB ⟨j.1, by omega⟩ a r)]
  congr 1; funext _
  -- Coordinate projection from `Fin (P.n - P.n / 2)` onto its prefix `Fin (P.n / 2)` preserves
  -- uniformity!
  let eSplit : Bob6Oracle P ≃
      Alice6Oracle P × (Fin ((P.n - P.n / 2) - P.n / 2) → P.Alphabet → (Fin 6 → Bool)) :=
    { toFun := fun hB =>
        (fun j => hB ⟨j.1, by omega⟩, fun j => hB ⟨P.n / 2 + j.1, by omega⟩)
      invFun := fun p j =>
        if hj : j.1 < P.n / 2 then p.1 ⟨j.1, hj⟩ else p.2 ⟨j.1 - P.n / 2, by omega⟩
      left_inv := fun hB => funext fun j => by
        dsimp only; split_ifs with hj
        · rfl
        · congr 1; ext; dsimp; omega
      right_inv := fun ⟨a, b⟩ => Prod.ext (funext fun j => by simp [j.isLt])
        (funext fun j => by simp [show ¬(P.n / 2 + j.1 < P.n / 2) by omega]) }
  have hcomp2 : (fun (hB : Bob6Oracle P) (j : Fin (P.n / 2)) (a : P.Alphabet) (r : Fin 6) =>
      hB ⟨j.1, by omega⟩ a r) = Prod.fst ∘ eSplit := rfl
  rw [hcomp2, ← PMF.map_comp, Cslib.Probability.PMF.uniformOfFintype_map_equiv]
  ext hA
  rw [PMF.map_apply, tsum_fintype, Fintype.sum_prod_type, Finset.sum_eq_single hA]
  · simp only [↓reduceIte, Cslib.Probability.PMF.uniformOfFintype_apply, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul,
      ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Or.inl (ENNReal.natCast_ne_top _))]
    rw [← mul_assoc, mul_comm _ ((Fintype.card (Alice6Oracle P) : ℝ≥0∞)⁻¹), mul_assoc,
      ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) (ENNReal.natCast_ne_top _),
      mul_one]
  · intro hA' _ hne; exact Finset.sum_eq_zero fun _ _ => by simp [hne.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Symmetric bit-string encoding `S ⊆ {0, 1}^N × {0, 1}^N × Q` of `T-BiNC` (`main.tex:212`). -/
@[expose] def tbincBitRel (P : CodeParams)
    (x y : Fin (tbincHalfBits P) → Bool)
    (sol : HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet)) : Prop :=
  TotalBiNCRel P (tbincAliceBitProj P x) (tbincBobBitEquiv P y) sol

/-- Classical local NP-verifiability of `tbincBitRel P`: for any candidate solution `sol`,
there exists a subset `Q_A, Q_B ⊆ Fin (tbincHalfBits P)` of at most `42 * P.n ^ 6` input bit
positions (explicitly, the `6` bits of each queried `(i, j, sol.2 i j)`) such that membership
`tbincBitRel P x y sol` depends solely on `x` restricted to `Q_A` and `y` restricted to `Q_B`. -/
theorem tbincBitRel_local_verifiable (P : CodeParams)
    (sol : HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet)) :
    ∃ (QA QB : Finset (Fin (tbincHalfBits P))),
      QA.card + QB.card ≤ 42 * P.n ^ 6 ∧
      ∀ x₁ x₂ y₁ y₂ : Fin (tbincHalfBits P) → Bool,
        (∀ a ∈ QA, x₁ a = x₂ a) → (∀ b ∈ QB, y₁ b = y₂ b) →
        (tbincBitRel P x₁ y₁ sol ↔ tbincBitRel P x₂ y₂ sol) := by
  classical
  let eIdx :
      (((Fin (tbincInstances P) × Fin (P.n - P.n / 2)) × P.Alphabet) × Fin 6) ≃
        Fin (tbincHalfBits P) :=
    Fintype.equivFinOfCardEq (by
      simp only [tbincHalfBits, Fintype.card_prod, Fintype.card_fin])
  let QA : Finset (Fin (tbincHalfBits P)) :=
    (Finset.univ : Finset ((Fin (tbincInstances P) × Fin (P.n / 2)) × Fin 6)).image fun q =>
      eIdx (((q.1.1, ⟨q.1.2.1, by omega⟩), sol.2 q.1.1 ⟨q.1.2.1, by omega⟩), q.2)
  let QB : Finset (Fin (tbincHalfBits P)) :=
    (Finset.univ : Finset ((Fin (tbincInstances P) × Fin (P.n - P.n / 2)) × Fin 6)).image fun q =>
      eIdx (((q.1.1, q.1.2), sol.2 q.1.1 ⟨P.n / 2 + q.1.2.1, by omega⟩), q.2)
  refine ⟨QA, QB, ?_, fun x₁ x₂ y₁ y₂ hx hy => ?_⟩
  · have hA_card : QA.card ≤ tbincInstances P * (P.n / 2) * 6 := by
      calc QA.card ≤ #(Finset.univ : Finset ((Fin (tbincInstances P) × Fin (P.n / 2)) × Fin 6)) :=
            Finset.card_image_le
        _ = tbincInstances P * (P.n / 2) * 6 := by simp
    have hB_card : QB.card ≤ tbincInstances P * (P.n - P.n / 2) * 6 := by
      calc QB.card ≤
        #(Finset.univ : Finset ((Fin (tbincInstances P) × Fin (P.n - P.n / 2)) × Fin 6)) :=
            Finset.card_image_le
        _ = tbincInstances P * (P.n - P.n / 2) * 6 := by simp
    have hinst : tbincInstances P ≤ 7 * P.n ^ 5 := by
      rw [tbincInstances_eq]
      calc P.n * keyBits P ≤ P.n * (7 * P.n ^ 4) := Nat.mul_le_mul_left _ (keyBits_le P)
        _ = 7 * P.n ^ 5 := by ring
    have hsum : P.n / 2 + (P.n - P.n / 2) = P.n := Nat.add_sub_of_le (Nat.div_le_self P.n 2)
    calc QA.card + QB.card
        ≤ tbincInstances P * (P.n / 2) * 6 + tbincInstances P * (P.n - P.n / 2) * 6 :=
          Nat.add_le_add hA_card hB_card
      _ = tbincInstances P * (P.n / 2 + (P.n - P.n / 2)) * 6 := by ring
      _ = tbincInstances P * P.n * 6 := by rw [hsum]
      _ ≤ (7 * P.n ^ 5) * P.n * 6 := Nat.mul_le_mul_right 6 (Nat.mul_le_mul_right P.n hinst)
      _ = 42 * P.n ^ 6 := by ring
  · -- Agreement on `QA, QB` implies identical oracle evaluations on every `(i, j, sol.2 i j)`!
    have hEq_oracle : ∀ (i : Fin (tbincInstances P)) (j : Fin P.n),
        combine6Oracles (tbincAliceBitProj P x₁ i) (tbincBobBitEquiv P y₁ i) j (sol.2 i j) =
        combine6Oracles (tbincAliceBitProj P x₂ i) (tbincBobBitEquiv P y₂ i) j (sol.2 i j) := by
      intro i j
      funext r
      simp only [combine6Oracles_apply]
      split_ifs with hj
      · have hmem : eIdx (((i, ⟨j.1, by omega⟩), sol.2 i ⟨j.1, by omega⟩), r) ∈ QA :=
          Finset.mem_image.mpr ⟨((i, ⟨j.1, hj⟩), r), Finset.mem_univ _, rfl⟩
        have hval := hx _ hmem
        simpa [tbincAliceBitProj, tbincBobBitEquiv, eIdx] using hval
      · have hidx : (⟨P.n / 2 + ((j : ℕ) - P.n / 2), by omega⟩ : Fin P.n) = j := by
          ext; dsimp; omega
        have hmem : eIdx (((i, ⟨j.1 - P.n / 2, by omega⟩),
            sol.2 i ⟨P.n / 2 + (j.1 - P.n / 2), by omega⟩), r) ∈ QB :=
          Finset.mem_image.mpr ⟨((i, ⟨j.1 - P.n / 2, by omega⟩), r), Finset.mem_univ _, rfl⟩
        have hval := hy _ hmem
        rw [hidx] at hval
        simpa [tbincBobBitEquiv, eIdx] using hval
    unfold tbincBitRel
    simp only [totalBiNCRel_iff, nullCodewordRel_iff, and6Oracle_apply, xorOracle_apply]
    refine forall_congr' fun i => and_congr_right fun _ => forall_congr' fun j => ?_
    rw [hEq_oracle i j]

/-- Lift a `QSMPProtocol` along input maps `fA : X → X'`, `fB : Y → Y'` preserving exact cost. -/
private def qsmpComap {X Y X' Y' O : Type*} (proto : QSMPProtocol X' Y' O)
    (fA : X → X') (fB : Y → Y') : QSMPProtocol X Y O where
  aliceQubits := proto.aliceQubits
  bobQubits := proto.bobQubits
  aliceDim := proto.aliceDim
  bobDim := proto.bobDim
  ancDim := proto.ancDim
  aliceDim_le := proto.aliceDim_le
  bobDim_le := proto.bobDim_le
  aliceState := proto.aliceState ∘ fA
  bobState := proto.bobState ∘ fB
  charlieAnc := proto.charlieAnc
  norm_aliceState := fun x => proto.norm_aliceState (fA x)
  norm_bobState := fun y => proto.norm_bobState (fB y)
  norm_charlieAnc := proto.norm_charlieAnc
  charlieUnitary := proto.charlieUnitary
  charlieDecode := proto.charlieDecode

/-- **Main Theorem (`thm:main`, `main.tex:210-218`)**: for every `P : CodeParams` with `P.t ≥ 2000`,
setting `N = tbincHalfBits P` and `λ_in = Nat.clog 2 N` (`2 ^ (2 * P.t * P.m) ≤ N`, so
`P.n ≤ λ_in ≤ P.n ^ 1.1`), the symmetric two-party search problem
`S = tbincBitRel P ⊆ {0, 1}^N × {0, 1}^N × Q` satisfies simultaneously:
1. **Totality**: every `(x, y) ∈ {0, 1}^N × {0, 1}^N` has a valid solution `q ∈ Q`.
2. **Quantum SMP easiness**: there exists a pure-state quantum SMP protocol (zero shared randomness,
   zero entanglement) using at most `49000 * λ_in ^ 9` (`poly(λ_in)`) qubits that solves `S` in the
   worst case with error at most `1 / 3`.
3. **Exponential classical two-way lower bound**: even over the uniform distribution on
   `{0, 1}^N × {0, 1}^N`, every classical two-way randomized communication protocol using at most
   `⌊2 ^ (λ_in ^ 0.7)⌋` bits succeeds with probability at most `2 ^ (-P.n)`.
4. **Classical NP / TFNP verifiability**: for every candidate solution `q ∈ Q`, membership
   `S x y q` is decidable and depends on at most `42 * λ_in ^ 6` input bits of `(x, y)`. -/
theorem thm_main (P : CodeParams) (ht : 2000 ≤ P.t) :
    let N := tbincHalfBits P
    let lam := Nat.clog 2 N
    let Q := HashKey P × (Fin (tbincInstances P) → Fin P.n → P.Alphabet)
    let S := tbincBitRel P
    -- (0) Input size scaling `P.n ≤ lam` and `2 ^ P.n ≤ N`
    P.n ≤ lam ∧ 2 ^ P.n ≤ N ∧
    -- (1) Totality
    (∀ x y : Fin N → Bool, ∃ q : Q, S x y q) ∧
    -- (2) Poly(lam)-qubit quantum SMP protocol with worst-case error ≤ 1 / 3
    (∃ proto : QSMPProtocol (Fin N → Bool) (Fin N → Bool) Q,
      proto.cost ≤ 49000 * lam ^ 9 ∧
      ∀ x y, 1 - (1 / 3 : ℝ) ≤ proto.successProb S x y) ∧
    -- (3) Exponential `2 ^ (lam ^ 0.7)` classical two-way randomized lower bound under uniform
    -- input
    (maxSuccessProb S
        (pairProdDist (PMF.uniformOfFintype (Fin N → Bool)) (PMF.uniformOfFintype (Fin N → Bool)))
        ⌊(2 : ℝ) ^ ((lam : ℝ) ^ (0.7 : ℝ))⌋₊ ≤
      (2 : ℝ) ^ (-(P.n : ℝ))) ∧
    -- (4) Classical NP / poly-query verifiability
    (∀ q : Q, ∃ (QA QB : Finset (Fin N)),
      QA.card + QB.card ≤ 42 * lam ^ 6 ∧
      ∀ x₁ x₂ y₁ y₂ : Fin N → Bool,
        (∀ a ∈ QA, x₁ a = x₂ a) → (∀ b ∈ QB, y₁ b = y₂ b) → (S x₁ y₁ q ↔ S x₂ y₂ q)) := by
  classical
  intro N lam Q S
  -- Step 0: relate `P.n`, `N = tbincHalfBits P`, and `lam = Nat.clog 2 N`.
  have hn_large : (10 : ℝ) ^ 50 ≤ (P.n : ℝ) := by
    have h2 : (10 : ℝ) ^ 50 + 1 ≤ (2 : ℝ) ^ (200 : ℕ) := by norm_num
    have h2t : (2 : ℝ) ^ (200 : ℕ) ≤ (2 : ℝ) ^ P.t :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1 : (2 : ℝ) ^ P.t - 1 = (P.n : ℝ) := by
      rw [CodeParams.n_eq]
      rw [Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      simp
    linarith
  have h2n_le_N : 2 ^ P.n ≤ N := by
    have hcard : 2 ^ P.n ≤ Fintype.card P.Alphabet := by
      rw [P.card_alphabet, CodeParams.q_eq, ← pow_mul]
      refine Nat.pow_le_pow_right (by norm_num) ?_
      have h1 : P.n ≤ P.m := by
        rw [CodeParams.n_eq, CodeParams.m_eq]
        exact (Nat.sub_le (2 ^ P.t) 1).trans (Nat.le_succ _)
      have h2 : 1 ≤ 2 * P.t := by omega
      nlinarith
    have hpos_pref : 1 ≤ tbincInstances P * (P.n - P.n / 2) := by
      have h1 : 1 ≤ tbincInstances P := Nat.mul_pos P.n_pos (by
        rw [keyBits_eq, hashDegree_eq, hashFieldDeg_eq]; have := P.n_pos; positivity)
      have h2 : 1 ≤ P.n - P.n / 2 := by have := P.n_pos; omega
      exact Nat.mul_pos h1 h2
    unfold N tbincHalfBits
    calc 2 ^ P.n ≤ Fintype.card P.Alphabet := hcard
      _ ≤ 1 * Fintype.card P.Alphabet * 6 := by omega
      _ ≤ tbincInstances P * (P.n - P.n / 2) * Fintype.card P.Alphabet * 6 := by
          exact Nat.mul_le_mul_right 6 (Nat.mul_le_mul_right _ hpos_pref)
  have hn_le_lam : P.n ≤ lam := by
    unfold lam
    have h1 : P.n = Nat.clog 2 (2 ^ P.n) := (Nat.clog_pow 2 P.n (by norm_num)).symm
    rw [h1]
    exact Nat.clog_mono_right 2 h2n_le_N
  -- Upper bound `lam ≤ 4 * P.n * P.t` so `lam ^ 0.7 ≤ P.n ^ 0.8 / 2`!
  have hlam_le : lam ≤ 4 * P.n * P.t := by
    have hN_le : N ≤ 2 ^ (4 * P.n * P.t) := by
      have ht_le : P.t ≤ P.n := by
        have hpow : P.t + 1 ≤ 2 ^ P.t := by
          induction P.t with
          | zero => norm_num
          | succ k ih =>
            rw [pow_succ']
            have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by norm_num)
            omega
        rw [CodeParams.n_eq]; omega
      have hinst : tbincInstances P ≤ 7 * P.n ^ 5 := by
        rw [tbincInstances_eq]
        calc P.n * keyBits P ≤ P.n * (7 * P.n ^ 4) := Nat.mul_le_mul_left _ (keyBits_le P)
          _ = 7 * P.n ^ 5 := by ring
      have hpref : tbincInstances P * (P.n - P.n / 2) * 6 ≤ 2 ^ (P.n * P.t) := by
        have h6 : tbincInstances P * (P.n - P.n / 2) * 6 ≤ 42 * P.n ^ 6 := by
          have hhalf : P.n - P.n / 2 ≤ P.n := Nat.sub_le _ _
          calc tbincInstances P * (P.n - P.n / 2) * 6
              ≤ (7 * P.n ^ 5) * P.n * 6 :=
                Nat.mul_le_mul_right 6 (Nat.mul_le_mul hinst hhalf)
            _ = 42 * P.n ^ 6 := by ring
        have h42 : 42 * P.n ^ 6 ≤ 2 ^ (7 * P.t) := by
          have hn2t : P.n ≤ 2 ^ P.t := Nat.sub_le _ _
          have h42_2t : 42 ≤ 2 ^ P.t := by
            calc 42 ≤ 2 ^ 6 := by norm_num
              _ ≤ 2 ^ P.t := Nat.pow_le_pow_right (by norm_num) (by omega)
          calc 42 * P.n ^ 6 ≤ 2 ^ P.t * (2 ^ P.t) ^ 6 :=
                Nat.mul_le_mul h42_2t (Nat.pow_le_pow_left hn2t 6)
            _ = 2 ^ (7 * P.t) := by rw [← pow_mul, ← pow_add]; congr 1; ring
        have h7n : 7 ≤ P.n := by
          have : 10 ≤ P.n := by
            have : (10 : ℝ) ≤ (P.n : ℝ) := by linarith
            exact_mod_cast this
          omega
        exact h6.trans (h42.trans (Nat.pow_le_pow_right (by norm_num)
          (Nat.mul_le_mul_right P.t h7n)))
      have halpha : Fintype.card P.Alphabet ≤ 2 ^ (3 * P.n * P.t) := by
        rw [P.card_alphabet, CodeParams.q_eq, ← pow_mul]
        refine Nat.pow_le_pow_right (by norm_num) ?_
        have h2m : 2 * P.m ≤ 3 * P.n := by
          have hn4 : 4 ≤ P.n := by
            have : (4 : ℝ) ≤ (P.n : ℝ) := by linarith
            exact_mod_cast this
          rw [CodeParams.m_eq, CodeParams.n_eq] at *; omega
        nlinarith
      calc N = tbincInstances P * (P.n - P.n / 2) * 6 * Fintype.card P.Alphabet := by
            unfold N tbincHalfBits; ring
        _ ≤ 2 ^ (P.n * P.t) * 2 ^ (3 * P.n * P.t) := Nat.mul_le_mul hpref halpha
        _ = 2 ^ (4 * P.n * P.t) := by rw [← pow_add]; congr 1; ring
    calc lam = Nat.clog 2 N := rfl
      _ ≤ Nat.clog 2 (2 ^ (4 * P.n * P.t)) := Nat.clog_mono_right 2 hN_le
      _ = 4 * P.n * P.t := Nat.clog_pow 2 _ (by norm_num)
  -- (1) Totality
  have htot : ∀ x y : Fin N → Bool, ∃ q : Q, S x y q := fun x y =>
    totalBiNCRel_total P ht (tbincAliceBitProj P x) (tbincBobBitEquiv P y)
  -- (2) Quantum SMP protocol
  have hqsmp : ∃ proto : QSMPProtocol (Fin N → Bool) (Fin N → Bool) Q,
      proto.cost ≤ 49000 * lam ^ 9 ∧
      ∀ x y, 1 - (1 / 3 : ℝ) ≤ proto.successProb S x y := by
    obtain ⟨hcost, hsolves⟩ := lem_quantum_easiness_tbinc P ht
    refine ⟨qsmpComap (tbincQSMPProtocol P) (tbincAliceBitProj P) (tbincBobBitEquiv P), ?_, ?_⟩
    · calc (qsmpComap (tbincQSMPProtocol P) (tbincAliceBitProj P) (tbincBobBitEquiv P)).cost
          = (tbincQSMPProtocol P).cost := by rw [QSMPProtocol.cost_eq, QSMPProtocol.cost_eq]; rfl
        _ ≤ 49000 * P.n ^ 9 := hcost
        _ ≤ 49000 * lam ^ 9 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn_le_lam 9)
    · intro x y
      have hprob : (qsmpComap (tbincQSMPProtocol P) (tbincAliceBitProj P)
          (tbincBobBitEquiv P)).successProb S x y =
          (tbincQSMPProtocol P).successProb (TotalBiNCRel P)
            (tbincAliceBitProj P x) (tbincBobBitEquiv P y) := by
        rw [QSMPProtocol.successProb_eq_measureProb, QSMPProtocol.successProb_eq_measureProb]
        rfl
      rw [hprob]
      exact hsolves (tbincAliceBitProj P x) (tbincBobBitEquiv P y)
  -- (3) Classical two-way lower bound under uniform distribution on `{0, 1}^N × {0, 1}^N`
  have hclass :
      maxSuccessProb S
        (pairProdDist (PMF.uniformOfFintype (Fin N → Bool)) (PMF.uniformOfFintype (Fin N → Bool)))
        ⌊(2 : ℝ) ^ ((lam : ℝ) ^ (0.7 : ℝ))⌋₊ ≤
      (2 : ℝ) ^ (-(P.n : ℝ)) := by
    -- Check `⌊2 ^ (lam ^ 0.7)⌋ ≤ 2 ^ (P.n ^ 0.8) / 10 ^ 21`!
    set T_bits := ⌊(2 : ℝ) ^ ((lam : ℝ) ^ (0.7 : ℝ))⌋₊
    have hT_le : (T_bits : ℝ) ≤ (2 : ℝ) ^ ((P.n : ℝ) ^ (0.8 : ℝ)) / (10 : ℝ) ^ 21 := by
      have hlam_pow : (lam : ℝ) ^ (0.7 : ℝ) ≤ (P.n : ℝ) ^ (0.8 : ℝ) - 70 := by
        -- Since `4 * P.t ≤ P.n ^ 0.1` (`2^2000 ≫ (4*2000)^10`), `lam ≤ P.n ^ 1.1`!
        have h4t_le : (4 * (P.t : ℝ)) ≤ (P.n : ℝ) ^ (0.1 : ℝ) := by
          have hpow10 : (4 * (P.t : ℝ)) ^ 10 ≤ (P.n : ℝ) := by
            have h1 : ∀ t, 2000 ≤ t → (4 * t) ^ 10 + 1 ≤ 2 ^ t := by
              intro t ht'
              -- `4 * t ≤ 2 ^ (t / 10)` since for `t ≥ 2000`, `2 ^ 200 > (4 * 2000)^10` and
              -- induction doubles RHS while multiplying LHS by `< 1.01`.
              induction t with
              | zero => omega
              | succ m ih =>
                by_cases hm : 2000 ≤ m
                · have hih := ih hm
                  have hstep : (4 * (m + 1)) ^ 10 ≤ 2 * (4 * m) ^ 10 := by
                    -- Since `m ≥ 2000`, `200 * (m + 1) ≤ 201 * m`, so `(m + 1) ^ 10 ≤ 2 * m ^ 10`.
                    have h2 : (m + 1) ^ 10 ≤ 2 * m ^ 10 := by
                      have h200 : 200 * (m + 1) ≤ 201 * m := by omega
                      have hpow : 200 ^ 10 * (m + 1) ^ 10 ≤ 201 ^ 10 * m ^ 10 := by
                        simpa only [mul_pow] using Nat.pow_le_pow_left h200 10
                      have h201 : 201 ^ 10 ≤ 2 * 200 ^ 10 := by norm_num
                      have hmul : 200 ^ 10 * (m + 1) ^ 10 ≤ 200 ^ 10 * (2 * m ^ 10) := by
                        calc 200 ^ 10 * (m + 1) ^ 10 ≤ 201 ^ 10 * m ^ 10 := hpow
                          _ ≤ (2 * 200 ^ 10) * m ^ 10 := Nat.mul_le_mul_right _ h201
                          _ = 200 ^ 10 * (2 * m ^ 10) := by ring
                      exact Nat.le_of_mul_le_mul_left hmul (by norm_num)
                    calc (4 * (m + 1)) ^ 10 = 4 ^ 10 * (m + 1) ^ 10 := mul_pow _ _ _
                      _ ≤ 4 ^ 10 * (2 * m ^ 10) := Nat.mul_le_mul_left _ h2
                      _ = 2 * (4 * m) ^ 10 := by rw [mul_pow]; ring
                  calc (4 * (m + 1)) ^ 10 + 1
                      ≤ 2 * (4 * m) ^ 10 + 1 := Nat.add_le_add_right hstep 1
                    _ ≤ 2 * ((4 * m) ^ 10 + 1) := by omega
                    _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 hih
                    _ = 2 ^ (m + 1) := (pow_succ' 2 m).symm
                · have hm2000 : m + 1 = 2000 := by omega
                  calc (4 * (m + 1)) ^ 10 + 1
                      = (4 * 2000) ^ 10 + 1 := by rw [hm2000]
                    _ ≤ 2 ^ 130 := by norm_num
                    _ ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by omega) (by omega)
            have hnat := h1 P.t ht
            have hnat2 : (4 * P.t) ^ 10 ≤ P.n := by rw [CodeParams.n_eq]; omega
            exact_mod_cast hnat2
          have h0 : 0 ≤ 4 * (P.t : ℝ) := by positivity
          calc 4 * (P.t : ℝ) = ((4 * (P.t : ℝ)) ^ ((10 : ℕ) : ℝ)) ^ (0.1 : ℝ) := by
                rw [← Real.rpow_mul h0]; norm_num
            _ = ((4 * (P.t : ℝ)) ^ (10 : ℕ)) ^ (0.1 : ℝ) := by rw [Real.rpow_natCast]
            _ ≤ (P.n : ℝ) ^ (0.1 : ℝ) := Real.rpow_le_rpow (by positivity) hpow10 (by norm_num)
        have hlam_r : (lam : ℝ) ≤ (P.n : ℝ) ^ (1.1 : ℝ) := by
          have h1 : (lam : ℝ) ≤ 4 * (P.n : ℝ) * (P.t : ℝ) := by exact_mod_cast hlam_le
          calc (lam : ℝ) ≤ (P.n : ℝ) * (4 * (P.t : ℝ)) := by linarith
            _ ≤ (P.n : ℝ) * (P.n : ℝ) ^ (0.1 : ℝ) :=
                mul_le_mul_of_nonneg_left h4t_le (Nat.cast_nonneg _)
            _ = (P.n : ℝ) ^ ((1 : ℝ) + 0.1) := by
                rw [Real.rpow_add (by linarith), Real.rpow_one]
            _ = (P.n : ℝ) ^ (1.1 : ℝ) := by norm_num
        have hpow07 : (lam : ℝ) ^ (0.7 : ℝ) ≤ (P.n : ℝ) ^ (0.77 : ℝ) := by
          calc (lam : ℝ) ^ (0.7 : ℝ) ≤ ((P.n : ℝ) ^ (1.1 : ℝ)) ^ (0.7 : ℝ) :=
                Real.rpow_le_rpow (Nat.cast_nonneg _) hlam_r (by norm_num)
            _ = (P.n : ℝ) ^ (0.77 : ℝ) := by
                rw [← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
        have hgap : (P.n : ℝ) ^ (0.77 : ℝ) + 70 ≤ (P.n : ℝ) ^ (0.8 : ℝ) := by
          have h03 : (10 : ℝ) ≤ (P.n : ℝ) ^ (0.03 : ℝ) := by
            calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
              _ ≤ ((10 : ℝ) ^ ((50 : ℕ) : ℝ)) ^ (0.03 : ℝ) := by
                  rw [← Real.rpow_mul (by norm_num)]
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = ((10 : ℝ) ^ (50 : ℕ)) ^ (0.03 : ℝ) := by rw [Real.rpow_natCast]
              _ ≤ (P.n : ℝ) ^ (0.03 : ℝ) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
          have hmul : (P.n : ℝ) ^ (0.77 : ℝ) * 10 ≤ (P.n : ℝ) ^ (0.8 : ℝ) := by
            calc (P.n : ℝ) ^ (0.77 : ℝ) * 10 ≤ (P.n : ℝ) ^ (0.77 : ℝ) * (P.n : ℝ) ^ (0.03 : ℝ) :=
                  mul_le_mul_of_nonneg_left h03 (by positivity)
              _ = (P.n : ℝ) ^ ((0.77 : ℝ) + 0.03) := (Real.rpow_add (by linarith) _ _).symm
              _ = (P.n : ℝ) ^ (0.8 : ℝ) := by norm_num
          have h77_big : (10 : ℝ) ≤ (P.n : ℝ) ^ (0.77 : ℝ) := by
            calc (10 : ℝ) = (10 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 10).symm
              _ ≤ ((10 : ℝ) ^ ((50 : ℕ) : ℝ)) ^ (0.77 : ℝ) := by
                  rw [← Real.rpow_mul (by norm_num)]
                  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
              _ = ((10 : ℝ) ^ (50 : ℕ)) ^ (0.77 : ℝ) := by rw [Real.rpow_natCast]
              _ ≤ (P.n : ℝ) ^ (0.77 : ℝ) := Real.rpow_le_rpow (by positivity) hn_large (by norm_num)
          linarith
        linarith
      calc (T_bits : ℝ) ≤ (2 : ℝ) ^ ((lam : ℝ) ^ (0.7 : ℝ)) := Nat.floor_le (by positivity)
        _ ≤ (2 : ℝ) ^ ((P.n : ℝ) ^ (0.8 : ℝ) - 70) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) hlam_pow
        _ = (2 : ℝ) ^ ((P.n : ℝ) ^ (0.8 : ℝ)) / (2 : ℝ) ^ (70 : ℝ) :=
            Real.rpow_sub (by norm_num) _ _
        _ ≤ (2 : ℝ) ^ ((P.n : ℝ) ^ (0.8 : ℝ)) / (10 : ℝ) ^ 21 := by
            refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
            rw [show (70 : ℝ) = ((70 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
            norm_num
    -- Transport any deterministic bit-string protocol `p` to `tbincUniformDist P` via
    -- `map_tbincAliceBitProj_uniform` and `tbincBobBitEquiv`!
    have hlb := lem_classical_lb_tbinc P ht hT_le
    rw [maxSuccessProb_le_iff]
    intro p hpT
    -- Lift `p` to a public-coin protocol on `(Fin t → Alice6Oracle P) × (Fin t → Bob6Oracle P)` by
    -- sampling Alice's unused padding bits uniformly at random!
    let ePad : (Fin (tbincHalfBits P) → Bool) ≃
        (Fin (tbincInstances P) → Alice6Oracle P) ×
          (Fin (tbincInstances P) → Fin ((P.n - P.n / 2) - P.n / 2) → P.Alphabet → (Fin 6 →
            Bool)) :=
      (tbincBobBitEquiv P).trans
        { toFun := fun hB =>
            (fun i j => hB i ⟨j.1, by omega⟩, fun i j => hB i ⟨P.n / 2 + j.1, by omega⟩)
          invFun := fun ab i j =>
            if hj : j.1 < P.n / 2 then ab.1 i ⟨j.1, hj⟩ else ab.2 i ⟨j.1 - P.n / 2, by omega⟩
          left_inv := fun hB => funext fun i => funext fun j => by
            dsimp only; split_ifs with hj
            · rfl
            · congr 1; ext; dsimp; omega
          right_inv := fun ⟨a, b⟩ => Prod.ext
            (funext fun i => funext fun j => by simp [j.isLt])
            (funext fun i => funext fun j => by
              simp [show ¬(P.n / 2 + j.1 < P.n / 2) by omega]) }
    let μPad := PMF.uniformOfFintype
      (Fin (tbincInstances P) → Fin ((P.n - P.n / 2) - P.n / 2) → P.Alphabet → (Fin 6 → Bool))
    let π : PublicCoin (Fin (tbincInstances P) → Alice6Oracle P)
        (Fin (tbincInstances P) → Bob6Oracle P) Q :=
      μPad.map fun pad =>
        protocolComap p (fun hA => ePad.symm (hA, pad)) (fun hB => (tbincBobBitEquiv P).symm hB) id
    have hπ_depth : π.depth ≤ T_bits := by
      unfold PublicCoin.depth PMF.maxCost
      refine iSup₂_le fun q hq => ?_
      rw [PMF.mem_support_map_iff] at hq
      obtain ⟨pad, _, rfl⟩ := hq
      rw [protocolComap_depth]; exact Nat.cast_le.mpr hpT
    have hproj_ePad : ∀ hA pad, tbincAliceBitProj P (ePad.symm (hA, pad)) = hA := fun hA pad => by
      funext i j a r
      simp [tbincAliceBitProj, ePad, j.isLt]
    have hsucc_eq :
        detDistributionalSuccess p
          (pairProdDist (PMF.uniformOfFintype (Fin N → Bool)) (PMF.uniformOfFintype (Fin N → Bool)))
          S =
        pubCoinDistributionalSuccess π (tbincUniformDist P) (TotalBiNCRel P) := by
      rw [detDistributionalSuccess_eq, pubCoinDistributionalSuccess_eq]
      congr 1
      dsimp only [π]
      rw [PMF.bind_map, PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply,
        tsum_fintype, tsum_fintype]
      have hLHS_equiv :
          ∑ xy : (Fin N → Bool) × (Fin N → Bool),
            {xy | S xy.1 xy.2 (p.run xy.1 xy.2)}.indicator
              (pairProdDist (PMF.uniformOfFintype (Fin N → Bool))
                (PMF.uniformOfFintype (Fin N → Bool))) xy =
          ∑ pad, μPad pad *
            ((tbincUniformDist P).map fun hAB =>
              (hAB, (protocolComap p (fun hA => ePad.symm (hA, pad))
                (fun hB => (tbincBobBitEquiv P).symm hB) id).run hAB.1 hAB.2)).toOuterMeasure
              {q | TotalBiNCRel P q.1.1 q.1.2 q.2} := by
        let eAll : ((Fin (tbincInstances P) → Alice6Oracle P) ×
              (Fin (tbincInstances P) → Fin ((P.n - P.n / 2) - P.n / 2) → P.Alphabet → (Fin 6 →
                Bool))) ×
            (Fin (tbincInstances P) → Bob6Oracle P) ≃ (Fin N → Bool) × (Fin N → Bool) :=
          ePad.symm.prodCongr (tbincBobBitEquiv P).symm
        have hsum_eAll :
            ∑ xy : (Fin N → Bool) × (Fin N → Bool),
              {xy | S xy.1 xy.2 (p.run xy.1 xy.2)}.indicator
                (pairProdDist (PMF.uniformOfFintype (Fin N → Bool))
                  (PMF.uniformOfFintype (Fin N → Bool))) xy =
            ∑ pad, ∑ hA, ∑ hB,
              {xy | S xy.1 xy.2 (p.run xy.1 xy.2)}.indicator
                (pairProdDist (PMF.uniformOfFintype (Fin N → Bool))
                  (PMF.uniformOfFintype (Fin N → Bool))) (eAll ((hA, pad), hB)) := by
          have : Fintype (Fin (tbincInstances P) → Alice6Oracle P) := inferInstance
          have : Fintype (Fin (tbincInstances P) → Bob6Oracle P) := inferInstance
          have : Fintype (Fin (tbincInstances P) → Fin ((P.n - P.n / 2) - P.n / 2) →
              P.Alphabet → (Fin 6 → Bool)) := inferInstance
          rw [Fintype.sum_equiv eAll.symm
            (fun xy => {xy | S xy.1 xy.2 (p.run xy.1 xy.2)}.indicator
              (pairProdDist (PMF.uniformOfFintype (Fin N → Bool))
                (PMF.uniformOfFintype (Fin N → Bool))) xy)
            (fun t => {xy | S xy.1 xy.2 (p.run xy.1 xy.2)}.indicator
              (pairProdDist (PMF.uniformOfFintype (Fin N → Bool))
                (PMF.uniformOfFintype (Fin N → Bool))) (eAll t))
            (fun xy => by simp)]
          rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.sum_comm]
          convert rfl
        rw [hsum_eAll]
        have hRHS_expand : ∀ pad,
            μPad pad *
              ((tbincUniformDist P).map fun hAB =>
                (hAB, (protocolComap p (fun hA => ePad.symm (hA, pad))
                  (fun hB => (tbincBobBitEquiv P).symm hB) id).run hAB.1 hAB.2)).toOuterMeasure
                {q | TotalBiNCRel P q.1.1 q.1.2 q.2} =
            ∑ hA, ∑ hB, {xy | S xy.1 xy.2 (p.run xy.1 xy.2)}.indicator
              (pairProdDist (PMF.uniformOfFintype (Fin N → Bool))
                (PMF.uniformOfFintype (Fin N → Bool)))
              (eAll ((hA, pad), hB)) := fun pad => by
          rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_apply]
          have htsum :
              ∑' hAB : (Fin (tbincInstances P) → Alice6Oracle P) ×
                  (Fin (tbincInstances P) → Bob6Oracle P),
                ((fun hAB => (hAB, (protocolComap p (fun hA => ePad.symm (hA, pad))
                  (fun hB => (tbincBobBitEquiv P).symm hB) id).run hAB.1 hAB.2)) ⁻¹'
                  {q | TotalBiNCRel P q.1.1 q.1.2 q.2}).indicator (tbincUniformDist P) hAB =
              ∑ hA, ∑ hB,
                ((fun hAB => (hAB, (protocolComap p (fun hA => ePad.symm (hA, pad))
                  (fun hB => (tbincBobBitEquiv P).symm hB) id).run hAB.1 hAB.2)) ⁻¹'
                  {q | TotalBiNCRel P q.1.1 q.1.2 q.2}).indicator
                    (tbincUniformDist P) (hA, hB) := by
            have : Fintype (Fin (tbincInstances P) → Alice6Oracle P) := inferInstance
            have : Fintype (Fin (tbincInstances P) → Bob6Oracle P) := inferInstance
            rw [tsum_fintype, Fintype.sum_prod_type]
            convert rfl
          rw [htsum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun hA _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun hB _ => ?_
          have hmem_iff : (hA, hB) ∈ (fun hAB =>
              (hAB, (protocolComap p (fun hA => ePad.symm (hA, pad))
                (fun hB => (tbincBobBitEquiv P).symm hB) id).run hAB.1 hAB.2)) ⁻¹'
                {q | TotalBiNCRel P q.1.1 q.1.2 q.2} ↔
              eAll ((hA, pad), hB) ∈ {xy | S xy.1 xy.2 (p.run xy.1 xy.2)} := by
            simp only [Set.mem_preimage, Set.mem_ofPred_eq, protocolComap_run, id_eq, eAll,
              Equiv.prodCongr_apply, Prod.map_apply, S, tbincBitRel, hproj_ePad,
              Equiv.apply_symm_apply]
          have hcardN : Fintype.card (Fin N → Bool) =
              Fintype.card (Fin (tbincInstances P) → Alice6Oracle P) *
              Fintype.card (Fin (tbincInstances P) → Fin ((P.n - P.n / 2) - P.n / 2) →
                P.Alphabet → (Fin 6 → Bool)) := by
            have : Fintype (Fin (tbincInstances P) → Alice6Oracle P) := inferInstance
            have : Fintype (Fin (tbincInstances P) → Fin ((P.n - P.n / 2) - P.n / 2) →
                P.Alphabet → (Fin 6 → Bool)) := inferInstance
            convert (Fintype.card_congr ePad).trans (Fintype.card_prod _ _)
          have hcardNB : Fintype.card (Fin N → Bool) =
              Fintype.card (Fin (tbincInstances P) → Bob6Oracle P) :=
            Fintype.card_congr (tbincBobBitEquiv P)
          have hprob_eq : μPad pad * tbincUniformDist P (hA, hB) =
              pairProdDist (PMF.uniformOfFintype (Fin N → Bool))
                (PMF.uniformOfFintype (Fin N → Bool)) (eAll ((hA, pad), hB)) := by
            simp only [μPad, tbincUniformDist, eAll, Equiv.prodCongr_apply, Prod.map_apply,
              pairProdDist_apply, Cslib.Probability.PMF.uniformOfFintype_apply]
            rw [← hcardNB, hcardN, Nat.cast_mul,
              ENNReal.mul_inv (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
                (Or.inl (ENNReal.natCast_ne_top _))]
            ring
          by_cases hm : eAll ((hA, pad), hB) ∈ {xy | S xy.1 xy.2 (p.run xy.1 xy.2)}
          · rw [Set.indicator_of_mem (hmem_iff.mpr hm), Set.indicator_of_mem hm, hprob_eq]
          · rw [Set.indicator_of_notMem (fun h => hm (hmem_iff.mp h)), Set.indicator_of_notMem hm,
              mul_zero]
        simp_rw [hRHS_expand]
      exact hLHS_equiv
    rw [hsucc_eq]
    exact (pubCoinDistributionalSuccess_le_maxSuccessProb hπ_depth).trans hlb
  -- (4) Classical NP / local verifiability
  have hverif : ∀ q : Q, ∃ (QA QB : Finset (Fin N)),
      QA.card + QB.card ≤ 42 * lam ^ 6 ∧
      ∀ x₁ x₂ y₁ y₂ : Fin N → Bool,
        (∀ a ∈ QA, x₁ a = x₂ a) → (∀ b ∈ QB, y₁ b = y₂ b) → (S x₁ y₁ q ↔ S x₂ y₂ q) := fun q => by
    obtain ⟨QA, QB, hcard, hiff⟩ := tbincBitRel_local_verifiable P q
    exact ⟨QA, QB, hcard.trans (Nat.mul_le_mul_left 42 (Nat.pow_le_pow_left hn_le_lam 6)), hiff⟩
  exact ⟨hn_le_lam, h2n_le_N, htot, hqsmp, hclass, hverif⟩

/-- **Unconditional non-degenerate joint-hypothesis witness for `thm_main`**: `P = ⟨2000, by omega⟩`
satisfies all hypotheses of `thm_main`, `lem_quantum_easiness_tbinc`, `lem_classical_lb_tbinc`,
`thm_binc_lb_codeParams`, and `thm_quantum_easiness`, with non-degenerate input length
`2 ^ (2 ^ 2000 - 1) ≤ tbincHalfBits P`. -/
theorem thm_main_nonvacuous_witness :
    ∃ P : CodeParams, 2000 ≤ P.t ∧ 0 < tbincHalfBits P ∧ 2 ^ P.n ≤ tbincHalfBits P := by
  refine ⟨⟨2000, by omega⟩, le_rfl, ?_, ?_⟩
  · have h := (thm_main ⟨2000, by omega⟩ le_rfl).2.1
    exact lt_of_lt_of_le (Nat.pos_of_ne_zero (by positivity)) h
  · exact (thm_main ⟨2000, by omega⟩ le_rfl).2.1

end MainTheorem

end Papers.arxiv_2411_03296
