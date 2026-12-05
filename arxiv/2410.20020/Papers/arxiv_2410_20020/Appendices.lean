module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Pernice, Oscar Sprumont, Mary
   Wootters, "List-Decoding Capacity Implies Capacity on the q-ary Symmetric Channel",
   arXiv:2410.20020 (v1), https://arxiv.org/abs/2410.20020. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2410_20020.Capacity
public import Papers.arxiv_2410_20020.MainResults

/-!
# Appendices: The $q$-ary Erasure Channel, Necessity of the Distance Condition, and Counterexamples

This module formalizes Appendices A, B, and C (together with Theorem 3 from Section 1.1) of
Francisco Pernice, Oscar Sprumont, and Mary Wootters, *List-Decoding Capacity Implies Capacity
on the q-ary Symmetric Channel* (`arXiv:2410.20020v1`):
* **Appendix A (Erasure Channel)**: For any (not necessarily linear) $(p, L)$-list-decodable code
  $C \subseteq \alpha^n$ with minimum distance $d_{\min}(C) = \omega(\log L)$, the probability under
  an independent erasure pattern $z \sim p' = p - (\ln n) / \sqrt{n}$ that the erasure ambiguity set
  $S(z) = \{c' \in C : \forall i,\; z_i = 0 \implies c'_i = c_i\}$ contains any codeword other than
  the transmitted codeword $c$ is at most $e^{-2 \ln^2 n} + L p^{d_{\min}(C)} = o(1)$.
* **Appendix B (Necessity of the Distance Condition)**: Adjoining the first standard basis vector
  $e_1 = (1, 0, \dots, 0)$ to any linear code family $\{C'_n \subseteq \mathbb{F}_q^n\}$ that
  achieves list-decoding capacity produces a linear code family $\{C_n = \mathrm{span}(e_1, C'_n)\}$
  of minimum distance $1$ that still achieves list-decoding capacity, yet has decoding success
  probability at most $1 - p'$ on the $q$-ary symmetric channel $\mathrm{qSC}_{p'}$ and therefore
  fails to achieve $\mathrm{qSC}_p$ capacity.
* **Appendix C (Counterexamples to Kindarji et al.)**: Explicit counterexamples over repetition
  codes showing that the non-decoding region
  $U_0 = \{x \in \mathbb{F}_q^n : \exists c \in C \setminus \{0\},\; d(x, c) \le d(x, 0)\}$ is not
  monotone with respect to coordinate support inclusion for $q = 3$ ($n = 16$), and that a boundary
  point of $U_0$ can have strictly fewer than $d_{\min}(C) / 2$ neighbors outside $U_0$ for
  $q = n = 5$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20020.erasureAmbiguitySet`,
  `Papers.arxiv_2410_20020.erasureChannelWord`,
  `Papers.arxiv_2410_20020.erasureDecoder`,
  `Papers.arxiv_2410_20020.qaryProb_mem_erasureAmbiguitySet`,
  `Papers.arxiv_2410_20020.qaryProb_exists_ne_mem_erasureAmbiguitySet_le`,
  `Papers.arxiv_2410_20020.qaryProb_erasureAmbiguitySet_sub_log_div_sqrt_le`,
  `Papers.arxiv_2410_20020.tendsto_erasureAmbiguity_error_zero_of_isListDecodable`,
  `Papers.arxiv_2410_20020.admitsReliableCommErasure_of_isListDecodable`: exact
  pairwise erasure confusion probability $p'^{d(c, c')}$, finite-$n$ union bound via Hoeffding's
  inequality and list-decodability, explicit erasure-channel decoder $D_n$, and asymptotic
  vanishing of the erasure decoding failure probability when
  $d_{\min}(C_n) / \ln \max(L_n, 2) \to \infty$.
* `Papers.arxiv_2410_20020.firstBasisWord`, `Papers.arxiv_2410_20020.extendWithFirstBasis`:
  the first standard basis vector $e_1$ and the extended linear code $\mathrm{span}(e_1, C')$.
* `Papers.arxiv_2410_20020.hammingMinDist_extendWithFirstBasis_eq_one`,
  `Papers.arxiv_2410_20020.isListDecodable_extendWithFirstBasis`,
  `Papers.arxiv_2410_20020.achievesListDecodingCapacity_extendWithFirstBasis`: preservation of
  list-decodability (with list size multiplied by $q$) and list-decoding capacity under
  `extendWithFirstBasis`, while reducing the minimum distance to $1$.
* `Papers.arxiv_2410_20020.decodingSuccessProb_extendWithFirstBasis_le`,
  `Papers.arxiv_2410_20020.min_qaryProb_extendWithFirstBasis_le_one_sub`,
  `Papers.arxiv_2410_20020.min_randomized_success_extendWithFirstBasis_le_one_sub`,
  `Papers.arxiv_2410_20020.not_achievesQSCCapacity_extendWithFirstBasis`,
  `Papers.arxiv_2410_20020.exists_constMinDist_achievesListCap_not_qscCap`:
  upper bound $1 - p'$ on the $\mathrm{qSC}_{p'}$ decoding success probability of
  $\mathrm{span}(e_1, C')$ for all deterministic and randomized decoders, failure to achieve
  $\mathrm{qSC}_p$ capacity, and unconditional existence of constant-distance counterexamples.
* `Papers.arxiv_2410_20020.nonDecodingRegion`,
  `Papers.arxiv_2410_20020.IsKindarjiSupportMonotone`,
  `Papers.arxiv_2410_20020.kindarji_support_monotonicity_counterexample`,
  `Papers.arxiv_2410_20020.kindarji_boundary_neighbors_counterexample`: counterexamples to the
  support-monotonicity and boundary-degree claims of Kindarji et al. on `TauCeti.repetitionCode`.

## Source correspondence

* Section 1.1, Theorem 3 (`\label{capacitythm}`, `intro3.tex:56-59`) and Appendix A
  (`\label{aerasure}`, `main.tex:663-694`, Equations (20)–(21) `\label{farunlikely}`)
  $\leftrightarrow$ `erasureAmbiguitySet`,
  `erasureChannelWord`, `erasureDecoder`,
  `qaryProb_mem_erasureAmbiguitySet`, `qaryProb_exists_ne_mem_erasureAmbiguitySet_le`,
  `qaryProb_erasureAmbiguitySet_sub_log_div_sqrt_le`,
  `tendsto_erasureAmbiguity_error_zero_of_isListDecodable`,
  `admitsReliableCommErasure_of_isListDecodable`.
* Section 1.1 (`intro3.tex:52`) and Appendix B (`\label{app:distance}`, `main.tex:696-701`)
  $\leftrightarrow$ `firstBasisWord`, `extendWithFirstBasis`,
  `hammingMinDist_extendWithFirstBasis_eq_one`, `isListDecodable_extendWithFirstBasis`,
  `achievesListDecodingCapacity_extendWithFirstBasis`,
  `decodingSuccessProb_extendWithFirstBasis_le`, `min_qaryProb_extendWithFirstBasis_le_one_sub`,
  `min_randomized_success_extendWithFirstBasis_le_one_sub`,
  `not_achievesQSCCapacity_extendWithFirstBasis`,
  `exists_constMinDist_achievesListCap_not_qscCap`.
* Appendix C (`\label{appendixmistake}`, `main.tex:706-712`) $\leftrightarrow$
  `nonDecodingRegion`, `IsKindarjiSupportMonotone`,
  `kindarji_support_monotonicity_counterexample`, `kindarji_boundary_neighbors_counterexample`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2410_20020

open Finset Filter Real
open scoped BigOperators Topology

variable {F : Type*}

/-! ### Appendix A: The $q$-ary Erasure Channel (Theorem 3) -/

/-- Classical decidability of membership in subsets of $n$-tuples. -/
noncomputable local instance (priority := 100) instDecidablePredMemWordSet {n : ℕ}
    {α : Type*} (S : Set (Fin n → α)) :
    DecidablePred (· ∈ S) :=
  Classical.decPred _

/-- The erasure ambiguity set
$S(z) = \{c' \in C : \forall i \in [n],\; z_i = 0 \implies c'_i = c_i\}$ of codewords in
$C \subseteq \alpha^n$ that agree with the transmitted codeword $c \in \alpha^n$ on all non-erased
coordinates ($z_i = 0$, where $z \in \{0, 1\}^n$ is represented as `Fin n → ZMod 2`). -/
def erasureAmbiguitySet {α : Type*} {n : ℕ} (C : Set (Fin n → α))
    (c : Fin n → α) (z : Fin n → ZMod 2) : Set (Fin n → α) :=
  {c' ∈ C | ∀ i : Fin n, z i = 0 → c' i = c i}

theorem erasureAmbiguitySet_def {α : Type*} {n : ℕ} (C : Set (Fin n → α))
    (c : Fin n → α) (z : Fin n → ZMod 2) :
    erasureAmbiguitySet C c z = {c' ∈ C | ∀ i : Fin n, z i = 0 → c' i = c i} :=
  rfl

@[simp, grind =]
theorem mem_erasureAmbiguitySet_iff {α : Type*} {n : ℕ} {C : Set (Fin n → α)}
    {c c' : Fin n → α} {z : Fin n → ZMod 2} :
    c' ∈ erasureAmbiguitySet C c z ↔ c' ∈ C ∧ ∀ i : Fin n, z i = 0 → c' i = c i :=
  Iff.rfl

theorem self_mem_erasureAmbiguitySet {α : Type*} {n : ℕ} {C : Set (Fin n → α)}
    {c : Fin n → α} (hc : c ∈ C) (z : Fin n → ZMod 2) :
    c ∈ erasureAmbiguitySet C c z :=
  ⟨hc, fun _ _ ↦ rfl⟩

/-- Any codeword $c' \in S(z)$ agrees with $c$ outside the support of the erasure pattern $z$, so
$d(c, c') \le \mathrm{wt}(z)$. -/
theorem hammingDist_le_hammingNorm_of_mem_erasureAmbiguitySet {α : Type*} [DecidableEq α]
    {n : ℕ} {C : Set (Fin n → α)} {c c' : Fin n → α} {z : Fin n → ZMod 2}
    (hc' : c' ∈ erasureAmbiguitySet C c z) :
    hammingDist c c' ≤ hammingNorm z := by
  unfold hammingDist hammingNorm
  refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  refine ⟨hi.1, fun hz0 ↦ hi.2 (hc'.2 i hz0).symm⟩

/-- For any codeword $c' \in C$, the probability under an independent erasure pattern
$z \sim p'$ (modeled by `qaryProb (F := ZMod 2) p'`) that $c' \in S(z)$ is exactly
$p'^{d(c, c')}$. -/
theorem qaryProb_mem_erasureAmbiguitySet {α : Type*} [DecidableEq α] {n : ℕ}
    (C : Set (Fin n → α)) {c c' : Fin n → α} (hc' : c' ∈ C) (p' : ℝ) :
    qaryProb (F := ZMod 2) p' {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} =
      p' ^ hammingDist c c' := by
  classical
  let g : Fin n → ZMod 2 → ℝ := fun i a ↦
    if a = 0 → c' i = c i then qaryCoordWeight (F := ZMod 2) p' a else 0
  have h_prod : ∀ z : Fin n → ZMod 2,
      (if z ∈ {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} then
        qaryNoisyWeight (F := ZMod 2) p' z else 0) =
        ∏ i : Fin n, g i (z i) := by
    intro z
    by_cases hz : ∀ i : Fin n, z i = 0 → c' i = c i
    · have hmem : z ∈ {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} := ⟨hc', hz⟩
      simp only [hmem, ↓reduceIte, qaryNoisyWeight_def]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      dsimp [g]
      exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h (hz i))).symm
    · have hmem : z ∉ {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} :=
        fun h ↦ hz h.2
      simp only [hmem, ↓reduceIte]
      push Not at hz
      rcases hz with ⟨i, hzi, hne⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [g, hzi, hne]
  rw [qaryProb_def]
  simp_rw [h_prod]
  rw [← Fintype.prod_sum]
  have h_coord : ∀ i : Fin n,
      (∑ a : ZMod 2, g i a) = if c i ≠ c' i then p' else 1 := by
    intro i
    by_cases hci : c i = c' i
    · simp only [ne_eq, hci, not_true_eq_false, ↓reduceIte]
      have h_all : ∀ a : ZMod 2, g i a = qaryCoordWeight (F := ZMod 2) p' a := by
        intro a
        simp [g, hci.symm]
      simp_rw [h_all]
      exact sum_qaryCoordWeight_eq_one (F := ZMod 2) p'
    · simp only [ne_eq, hci, not_false_eq_true, ↓reduceIte]
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod 2))]
      have hci' : c' i ≠ c i := Ne.symm hci
      have h0 : g i 0 = 0 := by
        simp [g, hci']
      have h_single : Finset.univ.erase (0 : ZMod 2) = {1} := by decide
      have h1 : g i 1 = p' := by
        have h10 : (1 : ZMod 2) ≠ 0 := by decide
        have hg1 : g i 1 = qaryCoordWeight (F := ZMod 2) p' 1 := by
          simp [g, h10]
        rw [hg1, qaryCoordWeight_of_ne_zero p' h10]
        have hcard : (Fintype.card (ZMod 2) : ℝ) = 2 := by norm_num
        rw [hcard]
        ring
      rw [h0, zero_add, h_single, Finset.sum_singleton, h1]
  simp_rw [h_coord]
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin n ↦ c i ≠ c' i)]
  have h_ne :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ c i ≠ c' i),
        (if c i ≠ c' i then p' else 1)) = p' ^ hammingDist c c' := by
    have h_eq :
        (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ c i ≠ c' i),
          (if c i ≠ c' i then p' else 1)) =
          ∏ _i ∈ Finset.univ.filter (fun i : Fin n ↦ c i ≠ c' i), p' := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_filter] at hi
      simp [hi.2]
    rw [h_eq, Finset.prod_const, hammingDist]
  have h_eq_one :
      (∏ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬c i ≠ c' i),
        (if c i ≠ c' i then p' else 1)) = 1 := by
    refine Finset.prod_eq_one fun i hi ↦ ?_
    rw [Finset.mem_filter] at hi
    simp [hi.2]
  rw [h_ne, h_eq_one, mul_one]

/-- If $c, c' \in C$ are distinct codewords and $0 \le p' \le 1$, then
$\Pr_{z \sim p'}[c' \in S(z)] \le p'^{d_{\min}(C)}$. -/
theorem qaryProb_mem_erasureAmbiguitySet_le_pow_hammingMinDist {α : Type*} [DecidableEq α]
    {n : ℕ} {C : Set (Fin n → α)} {c c' : Fin n → α} (hc : c ∈ C) (hc' : c' ∈ C)
    (hne : c' ≠ c) {p' : ℝ} (hp'0 : 0 ≤ p') (hp'1 : p' ≤ 1) :
    qaryProb (F := ZMod 2) p' {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} ≤
      p' ^ C.hammingMinDist := by
  rw [qaryProb_mem_erasureAmbiguitySet C hc' p']
  exact pow_le_pow_of_le_one hp'0 hp'1 (Set.hammingMinDist_le hc hc' hne.symm)

/-- If $c, c' \in C$ are distinct codewords and $0 \le p' \le p \le 1$, then
$\Pr_{z \sim p'}[c' \in S(z)] \le p^{d_{\min}(C)}$. -/
theorem qaryProb_mem_erasureAmbiguitySet_le_of_le {α : Type*} [DecidableEq α]
    {n : ℕ} {C : Set (Fin n → α)} {c c' : Fin n → α} (hc : c ∈ C) (hc' : c' ∈ C)
    (hne : c' ≠ c) {p' p : ℝ} (hp'0 : 0 ≤ p') (hp'p : p' ≤ p) (hp1 : p ≤ 1) :
    qaryProb (F := ZMod 2) p' {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} ≤
      p ^ C.hammingMinDist :=
  (qaryProb_mem_erasureAmbiguitySet_le_pow_hammingMinDist hc hc' hne hp'0
    (hp'p.trans hp1)).trans (pow_le_pow_left₀ hp'0 hp'p C.hammingMinDist)

/-- Finite-$n$ erasure ambiguity union bound from the proof of Theorem 3: for any
$(p, L)$-list-decodable code $C \subseteq \alpha^n$, sent codeword $c \in C$, and erasure
rate $0 \le p' \le p \le 1$,
$\Pr_{z \sim p'}[\exists c' \in S(z),\; c' \neq c] \le
e^{-2 (p - p')^2 n} + (L - 1) p'^{d_{\min}(C)}$. -/
theorem qaryProb_exists_ne_mem_erasureAmbiguitySet_le {α : Type*} [Fintype α] [DecidableEq α]
    {n L : ℕ} {p p' : ℝ} (hp'0 : 0 ≤ p') (hp'p : p' ≤ p) (hp1 : p ≤ 1)
    {C : Set (Fin n → α)} (hL : IsListDecodable p L C) {c : Fin n → α} (hc : c ∈ C) :
    qaryProb (F := ZMod 2) p'
      {z : Fin n → ZMod 2 | ∃ c' ∈ erasureAmbiguitySet C c z, c' ≠ c} ≤
      Real.exp (-2 * (p - p') ^ 2 * n) + ((L - 1 : ℕ) : ℝ) * p' ^ C.hammingMinDist := by
  classical
  have hp'1 : p' ≤ 1 := hp'p.trans hp1
  have hp'_icc : p' ∈ Set.Icc (0 : ℝ) 1 := ⟨hp'0, hp'1⟩
  let ball : Finset (Fin n → α) :=
    @Finset.filter (Fin n → α)
      (fun c' : Fin n → α ↦ c' ∈ C ∧ (hammingDist c c' : ℝ) ≤ p * n)
      (Classical.decPred _) Finset.univ
  let B : Finset (Fin n → α) := ball.erase c
  have hc_ball : c ∈ ball := by
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨Finset.mem_univ c, hc, ?_⟩
    simp [mul_nonneg (hp'0.trans hp'p) (Nat.cast_nonneg n)]
  have hB_card : B.card ≤ L - 1 := by
    have h1 : B.card + 1 = ball.card := Finset.card_erase_add_one hc_ball
    have h2 : ball.card ≤ L := (isListDecodable_iff.mp hL) c
    omega
  let t : ℝ := (p - p') * n
  have ht : 0 ≤ t := mul_nonneg (sub_nonneg.mpr hp'p) (Nat.cast_nonneg n)
  have h_pt : ∀ z : Fin n → ZMod 2,
      (if z ∈ {z : Fin n → ZMod 2 | ∃ c' ∈ erasureAmbiguitySet C c z, c' ≠ c} then
        qaryNoisyWeight (F := ZMod 2) p' z else 0) ≤
        (if z ∈ {z : Fin n → ZMod 2 | p' * n + t < (hammingNorm z : ℝ)} then
          qaryNoisyWeight (F := ZMod 2) p' z else 0) +
        ∑ c' ∈ B,
          (if z ∈ {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} then
            qaryNoisyWeight (F := ZMod 2) p' z else 0) := by
    intro z
    have hw_nonneg : 0 ≤ qaryNoisyWeight (F := ZMod 2) p' z :=
      qaryNoisyWeight_nonneg hp'_icc z
    have h_tail_nonneg :
        0 ≤ (if z ∈ {z : Fin n → ZMod 2 | p' * n + t < (hammingNorm z : ℝ)} then
          qaryNoisyWeight (F := ZMod 2) p' z else 0) := by
      split_ifs <;> linarith
    have h_sum_nonneg :
        0 ≤ ∑ c' ∈ B,
          (if z ∈ {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} then
            qaryNoisyWeight (F := ZMod 2) p' z else 0) := by
      refine Finset.sum_nonneg fun c' _ ↦ ?_
      split_ifs <;> linarith
    by_cases h_bad : z ∈ {z : Fin n → ZMod 2 | ∃ c' ∈ erasureAmbiguitySet C c z, c' ≠ c}
    · simp only [h_bad, ↓reduceIte]
      rcases h_bad with ⟨c', hc'S, hc'ne⟩
      by_cases h_gt : p' * n + t < (hammingNorm z : ℝ)
      · have h_mem_gt : z ∈ {z : Fin n → ZMod 2 | p' * n + t < (hammingNorm z : ℝ)} := h_gt
        simp only [h_mem_gt, ↓reduceIte]
        linarith
      · have h_le : (hammingNorm z : ℝ) ≤ p * n := by
          have h_eq : p' * n + t = p * n := by dsimp [t]; ring
          linarith
        have h_dist_le : (hammingDist c c' : ℝ) ≤ p * n := by
          have h_nat : hammingDist c c' ≤ hammingNorm z :=
            hammingDist_le_hammingNorm_of_mem_erasureAmbiguitySet hc'S
          exact (Nat.cast_le.mpr h_nat).trans h_le
        have hc'_B : c' ∈ B := by
          refine Finset.mem_erase.mpr ⟨hc'ne, ?_⟩
          rw [@Finset.mem_filter _ _ (Classical.decPred _)]
          exact ⟨Finset.mem_univ c', hc'S.1, h_dist_le⟩
        have h_term_le :
            qaryNoisyWeight (F := ZMod 2) p' z ≤
              ∑ c'' ∈ B,
                (if z ∈ {z : Fin n → ZMod 2 | c'' ∈ erasureAmbiguitySet C c z} then
                  qaryNoisyWeight (F := ZMod 2) p' z else 0) := by
          refine le_trans ?_
            (Finset.single_le_sum
              (f := fun c'' ↦
                if z ∈ {z : Fin n → ZMod 2 | c'' ∈ erasureAmbiguitySet C c z} then
                  qaryNoisyWeight (F := ZMod 2) p' z else 0)
              (fun c'' _ ↦ by split_ifs <;> linarith) hc'_B)
          have h_mem_c' : z ∈ {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} := hc'S
          rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h h_mem_c')]
        linarith
    · simp only [h_bad, ↓reduceIte]
      linarith
  have h_sum_le :
      qaryProb (F := ZMod 2) p'
        {z : Fin n → ZMod 2 | ∃ c' ∈ erasureAmbiguitySet C c z, c' ≠ c} ≤
        qaryProb (F := ZMod 2) p'
          {z : Fin n → ZMod 2 | p' * n + t < (hammingNorm z : ℝ)} +
        ∑ c' ∈ B,
          qaryProb (F := ZMod 2) p'
            {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z} := by
    rw [qaryProb_def, qaryProb_def]
    simp_rw [qaryProb_def]
    rw [Finset.sum_comm (s := B), ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun z _ ↦ h_pt z
  have h_hoeff :
      qaryProb (F := ZMod 2) p'
        {z : Fin n → ZMod 2 | p' * n + t < (hammingNorm z : ℝ)} ≤
        Real.exp (-2 * (p - p') ^ 2 * n) := by
    refine (qaryProb_hammingNorm_gt_le (F := ZMod 2) hp'_icc ht).trans_eq ?_
    congr 1
    rcases eq_or_ne n 0 with rfl | hn
    · simp [t]
    · have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      dsimp [t]
      field_simp [hn0]
  have h_union :
      (∑ c' ∈ B,
        qaryProb (F := ZMod 2) p'
          {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z}) ≤
        ((L - 1 : ℕ) : ℝ) * p' ^ C.hammingMinDist := by
    calc
      (∑ c' ∈ B,
          qaryProb (F := ZMod 2) p'
            {z : Fin n → ZMod 2 | c' ∈ erasureAmbiguitySet C c z})
        ≤ ∑ _c' ∈ B, p' ^ C.hammingMinDist := by
          refine Finset.sum_le_sum fun c' hc'B ↦ ?_
          have hc'ne : c' ≠ c := (Finset.mem_erase.mp hc'B).1
          have hc'ball : c' ∈ ball := (Finset.mem_erase.mp hc'B).2
          rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hc'ball
          exact qaryProb_mem_erasureAmbiguitySet_le_pow_hammingMinDist hc hc'ball.2.1
            hc'ne hp'0 hp'1
      _ = (B.card : ℝ) * p' ^ C.hammingMinDist := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((L - 1 : ℕ) : ℝ) * p' ^ C.hammingMinDist :=
          mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hB_card) (pow_nonneg hp'0 _)
  linarith

/-- Specialization of the erasure ambiguity union bound to the erasure probability
$p' = p - (\ln n) / \sqrt{n}$ of Appendix A (`main.tex:668, 678–693`). -/
theorem qaryProb_erasureAmbiguitySet_sub_log_div_sqrt_le {α : Type*} [Fintype α] [DecidableEq α]
    {n L : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp0 : Real.log n / √n ≤ p) (hp1 : p ≤ 1)
    {C : Set (Fin n → α)} (hL : IsListDecodable p L C) {c : Fin n → α} (hc : c ∈ C) :
    qaryProb (F := ZMod 2) (p - Real.log n / √n)
      {z : Fin n → ZMod 2 | ∃ c' ∈ erasureAmbiguitySet C c z, c' ≠ c} ≤
      Real.exp (-2 * (Real.log n) ^ 2) + (L : ℝ) * p ^ C.hammingMinDist := by
  let p' : ℝ := p - Real.log n / √n
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn_real
  have h_log_nonneg : 0 ≤ Real.log n := Real.log_nonneg hn_real
  have h_div_nonneg : 0 ≤ Real.log n / √n := div_nonneg h_log_nonneg (Real.sqrt_nonneg _)
  have hp'0 : 0 ≤ p' := sub_nonneg.mpr hp0
  have hp'p : p' ≤ p := sub_le_self p h_div_nonneg
  have h_step := qaryProb_exists_ne_mem_erasureAmbiguitySet_le hp'0 hp'p hp1 hL hc
  have h_exp_eq : -2 * (p - p') ^ 2 * (n : ℝ) = -2 * (Real.log n) ^ 2 := by
    have h_sub : p - p' = Real.log n / √n := by dsimp [p']; ring
    rw [h_sub, div_pow, Real.sq_sqrt hn_pos.le]
    field_simp [hn_pos.ne']
  have h_L_le : ((L - 1 : ℕ) : ℝ) ≤ (L : ℝ) := by exact_mod_cast Nat.sub_le L 1
  have h_pow_le : p' ^ C.hammingMinDist ≤ p ^ C.hammingMinDist :=
    pow_le_pow_left₀ hp'0 hp'p C.hammingMinDist
  have h_mul_le : ((L - 1 : ℕ) : ℝ) * p' ^ C.hammingMinDist ≤ (L : ℝ) * p ^ C.hammingMinDist :=
    mul_le_mul h_L_le h_pow_le (pow_nonneg hp'0 _) (Nat.cast_nonneg L)
  rw [h_exp_eq] at h_step
  linarith

private theorem tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop :=
  Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨max 0 (b ^ 2), fun x hx ↦ by
    rcases le_or_gt b 0 with hb | hb
    · exact hb.trans (Real.sqrt_nonneg _)
    · rw [← Real.sqrt_sq hb.le]
      exact Real.sqrt_le_sqrt ((le_max_right 0 (b ^ 2)).trans hx)⟩

private theorem tendsto_one_div_natCast_nhds_zero :
    Tendsto (fun n : ℕ ↦ 1 / (n : ℝ)) atTop (nhds 0) := by
  have h : Tendsto (fun x : ℝ ↦ 1 / x) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  exact h.comp tendsto_natCast_atTop_atTop

private theorem tendsto_log_div_sqrt_atTop_nhds_zero :
    Tendsto (fun n : ℕ ↦ Real.log n / √(n : ℝ)) atTop (nhds 0) := by
  have h_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.log n / √(n : ℝ) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    exact div_nonneg (Real.log_nonneg hn1) (Real.sqrt_nonneg _)
  have h_upper : ∀ᶠ n : ℕ in atTop,
      Real.log n / √(n : ℝ) ≤ 4 / Real.sqrt (Real.sqrt (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := zero_lt_one.trans_le hn1
    let r : ℝ := Real.sqrt (Real.sqrt (n : ℝ))
    have hr_pos : 0 < r := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hn_pos)
    have hr_sq : r * r = √(n : ℝ) := Real.mul_self_sqrt (Real.sqrt_nonneg _)
    have h_log_r : Real.log (n : ℝ) = 4 * Real.log r := by
      dsimp [r]
      rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hn_pos.le]
      ring
    have h_log_le : Real.log r ≤ r :=
      (Real.log_le_sub_one_of_pos hr_pos).trans (by linarith)
    calc
      Real.log (n : ℝ) / √(n : ℝ)
        = (4 * Real.log r) / (r * r) := by rw [h_log_r, hr_sq]
      _ ≤ (4 * r) / (r * r) :=
          div_le_div_of_nonneg_right (by linarith) (mul_nonneg hr_pos.le hr_pos.le)
      _ = 4 / r := by
          rw [mul_div_mul_right 4 r hr_pos.ne']
  have h_sqrt_atTop :
      Tendsto (fun n : ℕ ↦ Real.sqrt (Real.sqrt (n : ℝ))) atTop atTop :=
    (tendsto_sqrt_atTop.comp tendsto_sqrt_atTop).comp tendsto_natCast_atTop_atTop
  have h_rhs_zero :
      Tendsto (fun n : ℕ ↦ 4 / Real.sqrt (Real.sqrt (n : ℝ))) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop h_sqrt_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_rhs_zero h_nonneg h_upper

/-- **Theorem 3** (`\label{capacitythm}`, `intro3.tex:56-59` and `main.tex:667-694`):
If $\{C_n \subseteq \alpha^n\}$ is a sequence of $(p, L_n)$-list-decodable codes (not necessarily
linear) whose minimum distance satisfies $d_{\min}(C_n) = \omega(\log L_n)$ (formalized as
$d_{\min}(C_n) / \ln \max(L_n, 2) \to \infty$), then under independent erasures at rate
$p' = p - (\ln n) / \sqrt{n}$, the probability that the erasure ambiguity set $S(z)$ contains any
codeword other than the transmitted codeword $c \in C_n$ tends to $0$ uniformly over $c \in C_n$. -/
theorem tendsto_erasureAmbiguity_error_zero_of_isListDecodable {α : Type*} [Fintype α]
    [DecidableEq α] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {L : ℕ → ℕ}
    {C : ∀ n, Set (Fin n → α)}
    (hL : ∀ᶠ n in atTop, IsListDecodable p (L n) (C n))
    (hd : Tendsto (fun n ↦ ((C n).hammingMinDist : ℝ) / Real.log (max (L n) 2))
      atTop atTop) :
    ∃ ε : ℕ → ℝ,
      Tendsto ε atTop (nhds 0) ∧
      ∀ᶠ n in atTop, ∀ c ∈ C n,
        qaryProb (F := ZMod 2) (p - Real.log n / √n)
          {z : Fin n → ZMod 2 | ∃ c' ∈ erasureAmbiguitySet (C n) c z, c' ≠ c} ≤ ε n := by
  let ε : ℕ → ℝ := fun n ↦
    Real.exp (-2 * (Real.log n) ^ 2) + (L n : ℝ) * p ^ (C n).hammingMinDist
  refine ⟨ε, ?_, ?_⟩
  · have h_exp1 : Tendsto (fun n : ℕ ↦ Real.exp (-2 * (Real.log n) ^ 2)) atTop (nhds 0) := by
      have h_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ Real.exp (-2 * (Real.log n) ^ 2) :=
        Eventually.of_forall fun _ ↦ Real.exp_nonneg _
      have h_le_inv : ∀ᶠ n : ℕ in atTop,
          Real.exp (-2 * (Real.log n) ^ 2) ≤ 1 / (n : ℝ) := by
        filter_upwards [eventually_ge_atTop (⌈Real.exp 1⌉₊ + 1)] with n hn
        have h_exp_le : Real.exp 1 ≤ (n : ℝ) := by
          have h1 : (⌈Real.exp 1⌉₊ : ℝ) ≤ (n : ℝ) := by
            exact_mod_cast (by omega : ⌈Real.exp 1⌉₊ ≤ n)
          exact (Nat.le_ceil (Real.exp 1)).trans h1
        have hn_pos : (0 : ℝ) < (n : ℝ) := (Real.exp_pos 1).trans_le h_exp_le
        have h_log1 : 1 ≤ Real.log (n : ℝ) := by
          rw [← Real.log_exp 1]
          exact Real.log_le_log (Real.exp_pos 1) h_exp_le
        have h_sq : -2 * (Real.log (n : ℝ)) ^ 2 ≤ -Real.log (n : ℝ) := by
          nlinarith
        calc
          Real.exp (-2 * (Real.log (n : ℝ)) ^ 2)
            ≤ Real.exp (-Real.log (n : ℝ)) := Real.exp_le_exp.mpr h_sq
          _ = 1 / (n : ℝ) := by rw [one_div, Real.exp_neg, Real.exp_log hn_pos]
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        tendsto_one_div_natCast_nhds_zero h_nonneg h_le_inv
    have h_exp2 : Tendsto (fun n : ℕ ↦ (L n : ℝ) * p ^ (C n).hammingMinDist) atTop (nhds 0) := by
      have h_log_p_neg : Real.log p < 0 := Real.log_neg hp.1 hp.2
      have h_neg_log_p_pos : 0 < -Real.log p := neg_pos.mpr h_log_p_neg
      have h_log2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
      let u : ℕ → ℝ := fun n ↦
        Real.log 2 *
          (1 - (-Real.log p) * (((C n).hammingMinDist : ℝ) / Real.log (max (L n) 2)))
      have hu_atBot : Tendsto u atTop atBot := by
        have h1 : Tendsto
            (fun n ↦ (-Real.log p) * (((C n).hammingMinDist : ℝ) / Real.log (max (L n) 2)))
            atTop atTop :=
          Tendsto.const_mul_atTop h_neg_log_p_pos hd
        have h2 : Tendsto
            (fun n ↦ 1 + -((-Real.log p) * (((C n).hammingMinDist : ℝ) / Real.log (max (L n) 2))))
            atTop atBot :=
          tendsto_const_nhds.add_atBot (tendsto_neg_atTop_atBot.comp h1)
        have h2' : Tendsto
            (fun n ↦ 1 - (-Real.log p) * (((C n).hammingMinDist : ℝ) / Real.log (max (L n) 2)))
            atTop atBot := by
          simpa [sub_eq_add_neg] using h2
        exact Tendsto.const_mul_atBot h_log2_pos h2'
      have h_nonneg : ∀ᶠ n : ℕ in atTop, 0 ≤ (L n : ℝ) * p ^ (C n).hammingMinDist :=
        Eventually.of_forall fun n ↦
          mul_nonneg (Nat.cast_nonneg (L n)) (pow_nonneg hp.1.le _)
      have h_upper : ∀ᶠ n : ℕ in atTop,
          (L n : ℝ) * p ^ (C n).hammingMinDist ≤ Real.exp (u n) := by
        filter_upwards [hd.eventually_ge_atTop (1 / (-Real.log p))] with n hn
        let M : ℝ := (max (L n) 2 : ℕ)
        have h2_le_M : (2 : ℝ) ≤ M := by
          dsimp [M]
          exact_mod_cast le_max_right (L n) 2
        have hM_pos : 0 < M := by linarith
        have hL_le_M : (L n : ℝ) ≤ M := by
          dsimp [M]
          exact_mod_cast le_max_left (L n) 2
        have h_log2_le : Real.log 2 ≤ Real.log M :=
          Real.log_le_log zero_lt_two h2_le_M
        have h_logM_pos : 0 < Real.log M := h_log2_pos.trans_le h_log2_le
        have h_cast_M : Real.log (max (L n : ℝ) 2) = Real.log M := by
          dsimp [M]
          push_cast
          rfl
        rw [h_cast_M] at hn
        have h_bracket_nonpos :
            1 - (-Real.log p) * (((C n).hammingMinDist : ℝ) / Real.log M) ≤ 0 := by
          have h_mul_ge :
              1 ≤ (-Real.log p) * (((C n).hammingMinDist : ℝ) / Real.log M) := by
            calc
              (1 : ℝ) = (-Real.log p) * (1 / (-Real.log p)) :=
                (mul_one_div_cancel h_neg_log_p_pos.ne').symm
              _ ≤ (-Real.log p) * (((C n).hammingMinDist : ℝ) / Real.log M) :=
                mul_le_mul_of_nonneg_left hn h_neg_log_p_pos.le
          linarith
        calc
          (L n : ℝ) * p ^ (C n).hammingMinDist
            ≤ M * p ^ (C n).hammingMinDist :=
              mul_le_mul_of_nonneg_right hL_le_M (pow_nonneg hp.1.le _)
          _ = Real.exp (Real.log M) * Real.exp (((C n).hammingMinDist : ℝ) * Real.log p) := by
              rw [Real.exp_log hM_pos, ← Real.rpow_natCast p,
                Real.rpow_def_of_pos hp.1, mul_comm (Real.log p)]
          _ = Real.exp
                (Real.log M *
                  (1 - (-Real.log p) * (((C n).hammingMinDist : ℝ) / Real.log M))) := by
              rw [← Real.exp_add]
              congr 1
              field_simp [h_logM_pos.ne']
              ring
          _ ≤ Real.exp (u n) := by
              apply Real.exp_le_exp.mpr
              dsimp [u]
              rw [h_cast_M]
              exact mul_le_mul_of_nonpos_right h_log2_le h_bracket_nonpos
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (Real.tendsto_exp_atBot.comp hu_atBot) h_nonneg h_upper
    simpa [ε] using h_exp1.add h_exp2
  · have h_log_le_p : ∀ᶠ n : ℕ in atTop, Real.log n / √(n : ℝ) ≤ p := by
      filter_upwards [tendsto_log_div_sqrt_atTop_nhds_zero.eventually (gt_mem_nhds hp.1)] with n hn
      exact hn.le
    filter_upwards [eventually_ge_atTop 1, h_log_le_p, hL] with n hn1 hp0 hLn c hc
    exact qaryProb_erasureAmbiguitySet_sub_log_div_sqrt_le hn1 hp0 hp.2.le hLn hc

/-- Received channel word induced by transmitting `c : Fin n → α` through an erasure pattern
`z : Fin n → ZMod 2`, where `z i = 0` delivers `some (c i)` and `z i ≠ 0` delivers `none`
(`?`). -/
def erasureChannelWord {α : Type*} {n : ℕ} (c : Fin n → α) (z : Fin n → ZMod 2) :
    Fin n → Option α :=
  fun i ↦ if z i = 0 then some (c i) else none

theorem erasureChannelWord_apply {α : Type*} {n : ℕ} (c : Fin n → α) (z : Fin n → ZMod 2)
    (i : Fin n) :
    erasureChannelWord c z i = if z i = 0 then some (c i) else none :=
  rfl

/-- Canonical erasure-channel decoder `D : (Fin n → Option α) → (Fin n → α)` returning the
unique codeword in `C` consistent with all non-erased coordinates when one exists (and an
arbitrary codeword of `C` otherwise). -/
noncomputable def erasureDecoder {α : Type*} [Nonempty α] {n : ℕ} (C : Set (Fin n → α))
    (y : Fin n → Option α) : Fin n → α :=
  @dite (Fin n → α) (∃ c ∈ C, ∀ i : Fin n, ∀ a : α, y i = some a → c i = a)
    (Classical.propDecidable _)
    (fun h ↦ h.choose)
    (fun _ ↦ @dite (Fin n → α) C.Nonempty (Classical.propDecidable _)
      (fun hC ↦ hC.some) (fun _ _ ↦ Classical.arbitrary α))

theorem erasureDecoder_mem {α : Type*} [Nonempty α] {n : ℕ} {C : Set (Fin n → α)}
    (hC : C.Nonempty) (y : Fin n → Option α) :
    erasureDecoder C y ∈ C := by
  unfold erasureDecoder
  split_ifs with h
  · exact h.choose_spec.1
  · exact hC.some_mem

theorem erasureDecoder_erasureChannelWord_eq_of_subsingleton {α : Type*} [Nonempty α] {n : ℕ}
    {C : Set (Fin n → α)} {c : Fin n → α} (hc : c ∈ C) {z : Fin n → ZMod 2}
    (huniq : ∀ c' ∈ erasureAmbiguitySet C c z, c' = c) :
    erasureDecoder C (erasureChannelWord c z) = c := by
  have hex : ∃ c' ∈ C, ∀ i : Fin n, ∀ a : α,
      erasureChannelWord c z i = some a → c' i = a := by
    refine ⟨c, hc, fun i a ha ↦ ?_⟩
    simp only [erasureChannelWord] at ha
    split_ifs at ha with hzi
    · exact Option.some.inj ha
  unfold erasureDecoder
  have heq :
      @dite (Fin n → α)
        (∃ c' ∈ C, ∀ i : Fin n, ∀ a : α, erasureChannelWord c z i = some a → c' i = a)
        (Classical.propDecidable _)
        (fun h ↦ h.choose)
        (fun _ ↦ @dite (Fin n → α) C.Nonempty (Classical.propDecidable _)
          (fun hC ↦ hC.some) (fun _ _ ↦ Classical.arbitrary α)) =
        hex.choose := by
    cases Classical.propDecidable
      (∃ c' ∈ C, ∀ i : Fin n, ∀ a : α, erasureChannelWord c z i = some a → c' i = a) with
    | isTrue _ => rfl
    | isFalse hnot => exact False.elim (hnot hex)
  rw [heq]
  refine huniq hex.choose ⟨hex.choose_spec.1, fun i hzi ↦ ?_⟩
  exact hex.choose_spec.2 i (c i) (by simp [erasureChannelWord, hzi])

/-- **Theorem 3 (Explicit Erasure Decoder Form)** (`\label{capacitythm}`, `intro3.tex:56-59` and
`main.tex:667-694`):
If $\{C_n \subseteq \alpha^n\}$ is a sequence of nonempty $(p, L_n)$-list-decodable codes (not
necessarily linear) with $p \in (0, 1)$ and $d_{\min}(C_n) = \omega(\log L_n)$, then there exist
erasure decoders $D_n : (\mathrm{Option}\,\alpha)^n \to C_n$ and $\varepsilon_n \to 0$ such that
eventually for every transmitted codeword $c \in C_n$, under independent erasures
$z \sim p - (\ln n) / \sqrt{n}$, the decoded codeword equals $c$ with probability at least
$1 - \varepsilon_n$. -/
theorem admitsReliableCommErasure_of_isListDecodable {α : Type*} [Finite α] [Nonempty α]
    [DecidableEq α] {p : ℝ} (hp : p ∈ Set.Ioo 0 1) {L : ℕ → ℕ}
    {C : ∀ n, Set (Fin n → α)} (hCne : ∀ n, (C n).Nonempty)
    (hL : ∀ᶠ n in atTop, IsListDecodable p (L n) (C n))
    (hd : Tendsto (fun n ↦ ((C n).hammingMinDist : ℝ) / Real.log (max (L n) 2))
      atTop atTop) :
    ∃ (D : ∀ n, (Fin n → Option α) → (Fin n → α)) (ε : ℕ → ℝ),
      Tendsto ε atTop (nhds 0) ∧
      ∀ᶠ n in atTop,
        (∀ y, D n y ∈ C n) ∧
        ∀ c ∈ C n,
          1 - ε n ≤
            qaryProb (F := ZMod 2) (p - Real.log n / √n)
              {z : Fin n → ZMod 2 | D n (erasureChannelWord c z) = c} := by
  classical
  have := Fintype.ofFinite α
  obtain ⟨ε, hε_lim, hε_ev⟩ := tendsto_erasureAmbiguity_error_zero_of_isListDecodable hp hL hd
  refine ⟨fun n ↦ erasureDecoder (C n), ε, hε_lim, ?_⟩
  have h_log_le_p : ∀ᶠ n : ℕ in atTop, Real.log n / √(n : ℝ) ≤ p := by
    filter_upwards [tendsto_log_div_sqrt_atTop_nhds_zero.eventually (gt_mem_nhds hp.1)] with n hn
    exact hn.le
  filter_upwards [eventually_ge_atTop 1, h_log_le_p, hε_ev] with n hn1 hlog_le hεn
  refine ⟨fun y ↦ erasureDecoder_mem (hCne n) y, fun c hc ↦ ?_⟩
  let p' : ℝ := p - Real.log n / √(n : ℝ)
  have hn_real : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hp'0 : 0 ≤ p' := sub_nonneg.mpr hlog_le
  have hp'1 : p' ≤ 1 := (sub_le_self p (div_nonneg (Real.log_nonneg hn_real)
    (Real.sqrt_nonneg _))).trans hp.2.le
  have hp'_icc : p' ∈ Set.Icc (0 : ℝ) 1 := ⟨hp'0, hp'1⟩
  have h_part :
      qaryProb (F := ZMod 2) p'
          {z : Fin n → ZMod 2 | erasureDecoder (C n) (erasureChannelWord c z) = c} +
        qaryProb (F := ZMod 2) p'
          {z : Fin n → ZMod 2 | erasureDecoder (C n) (erasureChannelWord c z) ≠ c} = 1 := by
    rw [qaryProb_def, qaryProb_def, ← Finset.sum_add_distrib,
      ← sum_qaryNoisyWeight_eq_one (F := ZMod 2) (n := n) p']
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    by_cases hz : erasureDecoder (C n) (erasureChannelWord c z) = c <;> simp [hz]
  have h_err_le :
      qaryProb (F := ZMod 2) p'
          {z : Fin n → ZMod 2 | erasureDecoder (C n) (erasureChannelWord c z) ≠ c} ≤
        qaryProb (F := ZMod 2) p'
          {z : Fin n → ZMod 2 | ∃ c' ∈ erasureAmbiguitySet (C n) c z, c' ≠ c} := by
    rw [qaryProb_def, qaryProb_def]
    refine Finset.sum_le_sum fun z _ ↦ ?_
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exfalso
      apply h2
      by_contra hall
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_not] at hall
      exact h1 (erasureDecoder_erasureChannelWord_eq_of_subsingleton hc hall)
    · exact qaryNoisyWeight_nonneg hp'_icc z
    · exact le_rfl
  have h_amb := hεn c hc
  change qaryProb (F := ZMod 2) p'
    {z : Fin n → ZMod 2 | ∃ c' ∈ erasureAmbiguitySet (C n) c z, c' ≠ c} ≤ ε n at h_amb
  linarith

/-! ### Appendix B: Necessity of the Minimum Distance Condition -/

/-- The first standard basis word $e_1 = (1, 0, \dots, 0) \in F^n$ for $n > 0$. -/
def firstBasisWord {n : ℕ} [Zero F] [One F] (hn : 0 < n) : Fin n → F :=
  Function.update (0 : Fin n → F) ⟨0, hn⟩ 1

theorem firstBasisWord_def {n : ℕ} [Zero F] [One F] (hn : 0 < n) :
    firstBasisWord (F := F) hn = Function.update (0 : Fin n → F) ⟨0, hn⟩ 1 :=
  rfl

@[simp]
theorem firstBasisWord_apply_zero {n : ℕ} [Zero F] [One F] (hn : 0 < n) :
    firstBasisWord (F := F) hn ⟨0, hn⟩ = 1 := by
  simp [firstBasisWord]

theorem firstBasisWord_apply_of_ne {n : ℕ} [Zero F] [One F] (hn : 0 < n)
    {i : Fin n} (hi : i ≠ ⟨0, hn⟩) :
    firstBasisWord (F := F) hn i = 0 := by
  simp [firstBasisWord, Function.update_of_ne hi]

theorem firstBasisWord_ne_zero {n : ℕ} [Zero F] [One F] [NeZero (1 : F)] (hn : 0 < n) :
    firstBasisWord (F := F) hn ≠ 0 := by
  intro h
  have h0 := congr_fun h ⟨0, hn⟩
  simp at h0

@[simp]
theorem wordSupport_firstBasisWord {n : ℕ} [Zero F] [One F] [DecidableEq F] [NeZero (1 : F)]
    (hn : 0 < n) :
    wordSupport (firstBasisWord (F := F) hn) = {⟨0, hn⟩} := by
  ext i
  rw [mem_wordSupport_iff, Finset.mem_singleton]
  by_cases hi : i = ⟨0, hn⟩
  · subst hi; simp
  · simp [firstBasisWord_apply_of_ne hn hi, hi]

@[simp]
theorem hammingNorm_firstBasisWord {n : ℕ} [Zero F] [One F] [DecidableEq F] [NeZero (1 : F)]
    (hn : 0 < n) :
    hammingNorm (firstBasisWord (F := F) hn) = 1 := by
  rw [← card_wordSupport_eq_hammingNorm, wordSupport_firstBasisWord, Finset.card_singleton]

/-- The extended linear code $C = \mathrm{span}\{e_1, C'\} \subseteq F^n$ obtained by adjoining
the first standard basis word $e_1$ to $C'$ when $n > 0$ (and $C'$ when $n = 0$). -/
def extendWithFirstBasis {n : ℕ} [Ring F] (C' : Submodule F (Fin n → F)) :
    Submodule F (Fin n → F) :=
  if hn : 0 < n then C' ⊔ Submodule.span F {firstBasisWord hn} else C'

theorem extendWithFirstBasis_def {n : ℕ} [Ring F] (C' : Submodule F (Fin n → F)) :
    extendWithFirstBasis C' =
      if hn : 0 < n then C' ⊔ Submodule.span F {firstBasisWord hn} else C' :=
  rfl

theorem extendWithFirstBasis_of_pos {n : ℕ} [Ring F] (C' : Submodule F (Fin n → F))
    (hn : 0 < n) :
    extendWithFirstBasis C' = C' ⊔ Submodule.span F {firstBasisWord hn} := by
  simp [extendWithFirstBasis, hn]

theorem le_extendWithFirstBasis {n : ℕ} [Ring F] (C' : Submodule F (Fin n → F)) :
    C' ≤ extendWithFirstBasis C' := by
  unfold extendWithFirstBasis
  split_ifs
  · exact le_sup_left
  · exact le_rfl

theorem firstBasisWord_mem_extendWithFirstBasis {n : ℕ} [Ring F]
    (C' : Submodule F (Fin n → F)) (hn : 0 < n) :
    firstBasisWord hn ∈ extendWithFirstBasis C' := by
  rw [extendWithFirstBasis_of_pos C' hn]
  exact Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _))

/-- Every codeword in $\mathrm{span}\{e_1, C'\}$ decomposes as $c' + a \cdot e_1$ for some
$c' \in C'$ and $a \in F$. -/
theorem mem_extendWithFirstBasis_iff {n : ℕ} [Ring F] {C' : Submodule F (Fin n → F)}
    (hn : 0 < n) {c : Fin n → F} :
    c ∈ extendWithFirstBasis C' ↔ ∃ c' ∈ C', ∃ a : F, c = c' + a • firstBasisWord hn := by
  rw [extendWithFirstBasis_of_pos C' hn, Submodule.mem_sup]
  constructor
  · rintro ⟨c', hc', y, hy, rfl⟩
    rw [Submodule.mem_span_singleton] at hy
    rcases hy with ⟨a, rfl⟩
    exact ⟨c', hc', a, rfl⟩
  · rintro ⟨c', hc', a, rfl⟩
    exact ⟨c', hc', a • firstBasisWord hn, Submodule.mem_span_singleton.mpr ⟨a, rfl⟩, rfl⟩

/-- For $n > 0$, the extended linear code $\mathrm{span}\{e_1, C'\}$ has minimum Hamming
distance $1$. -/
theorem hammingMinDist_extendWithFirstBasis_eq_one {n : ℕ} [Ring F] [DecidableEq F]
    [Nontrivial F] (C' : Submodule F (Fin n → F)) (hn : 0 < n) :
    (extendWithFirstBasis C' : Set (Fin n → F)).hammingMinDist = 1 := by
  have h0 : (0 : Fin n → F) ∈ (extendWithFirstBasis C' : Set (Fin n → F)) :=
    (extendWithFirstBasis C').zero_mem
  have he1 : firstBasisWord (F := F) hn ∈ (extendWithFirstBasis C' : Set (Fin n → F)) :=
    firstBasisWord_mem_extendWithFirstBasis C' hn
  have hne : firstBasisWord (F := F) hn ≠ 0 := firstBasisWord_ne_zero hn
  have h_le : (extendWithFirstBasis C' : Set (Fin n → F)).hammingMinDist ≤ 1 := by
    simpa [hammingNorm_firstBasisWord hn] using
      Set.hammingMinDist_le_hammingNorm h0 he1 hne
  have h_pos : 0 < (extendWithFirstBasis C' : Set (Fin n → F)).hammingMinDist :=
    Set.hammingMinDist_pos_iff.mpr ⟨firstBasisWord hn, he1, 0, h0, hne⟩
  omega

/-- If $C' \subseteq F^n$ ($n > 0$) is $(r + 1 / n, L')$-list-decodable, then
$\mathrm{span}\{e_1, C'\}$ is $(r, |F| \cdot L')$-list-decodable. -/
theorem isListDecodable_extendWithFirstBasis {n : ℕ} [Field F] [Fintype F] [DecidableEq F]
    {C' : Submodule F (Fin n → F)} (hn : 0 < n) {r : ℝ} {L' : ℕ}
    (hL' : IsListDecodable (r + 1 / (n : ℝ)) L' (C' : Set (Fin n → F))) :
    IsListDecodable r (Fintype.card F * L') (extendWithFirstBasis C' : Set (Fin n → F)) := by
  classical
  rw [isListDecodable_iff]
  intro z
  let B' : Finset (Fin n → F) :=
    @Finset.filter (Fin n → F)
      (fun c' : Fin n → F ↦ c' ∈ (C' : Set (Fin n → F)) ∧
        (hammingDist z c' : ℝ) ≤ (r + 1 / (n : ℝ)) * n)
      (Classical.decPred _) Finset.univ
  let B : Finset (Fin n → F) :=
    @Finset.filter (Fin n → F)
      (fun c : Fin n → F ↦ c ∈ (extendWithFirstBasis C' : Set (Fin n → F)) ∧
        (hammingDist z c : ℝ) ≤ r * n)
      (Classical.decPred _) Finset.univ
  have h_sub :
      B ⊆ ((Finset.univ : Finset F) ×ˢ B').image
        (fun p : F × (Fin n → F) ↦ p.2 + p.1 • firstBasisWord hn) := by
    intro c hc
    rw [@Finset.mem_filter _ _ (Classical.decPred _)] at hc
    rcases (mem_extendWithFirstBasis_iff hn).mp hc.2.1 with ⟨c', hc', a, rfl⟩
    refine Finset.mem_image.mpr ⟨(a, c'), Finset.mem_product.mpr ⟨Finset.mem_univ a, ?_⟩, rfl⟩
    rw [@Finset.mem_filter _ _ (Classical.decPred _)]
    refine ⟨Finset.mem_univ c', hc', ?_⟩
    have h_step_dist : hammingDist (c' + a • firstBasisWord hn) c' ≤ 1 := by
      have h_sub_eq : (Finset.univ.filter fun i : Fin n ↦
          (c' + a • firstBasisWord (F := F) hn : Fin n → F) i ≠ c' i) ⊆ {⟨0, hn⟩} := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_singleton]
        by_contra hne0
        apply hi.2
        simp [firstBasisWord_apply_of_ne hn hne0]
      exact (Finset.card_le_card h_sub_eq).trans (by simp)
    have h_tri : hammingDist z c' ≤ hammingDist z (c' + a • firstBasisWord hn) + 1 :=
      (hammingDist_triangle z (c' + a • firstBasisWord hn) c').trans
        (Nat.add_le_add_left h_step_dist _)
    have h_tri_real :
        (hammingDist z c' : ℝ) ≤ (hammingDist z (c' + a • firstBasisWord hn) : ℝ) + 1 := by
      exact_mod_cast h_tri
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have h_rn : r * (n : ℝ) + 1 = (r + 1 / (n : ℝ)) * n := by
      field_simp [hn0]
    linarith [hc.2.2]
  calc
    B.card
      ≤ (((Finset.univ : Finset F) ×ˢ B').image
          (fun p : F × (Fin n → F) ↦ p.2 + p.1 • firstBasisWord hn)).card :=
        Finset.card_le_card h_sub
    _ ≤ ((Finset.univ : Finset F) ×ˢ B').card := Finset.card_image_le
    _ = Fintype.card F * B'.card := by rw [Finset.card_product, Finset.card_univ]
    _ ≤ Fintype.card F * L' := Nat.mul_le_mul_left _ ((isListDecodable_iff.mp hL') z)

/-- Adjoining $e_1$ to any sequence of linear codes $\{C'_n \subseteq \mathbb{F}_q^n\}$ that
achieves list-decoding capacity yields a sequence of linear codes $\{\mathrm{span}(e_1, C'_n)\}$
that still achieves list-decoding capacity (`main.tex:698`). -/
theorem achievesListDecodingCapacity_extendWithFirstBasis [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} {C' : ∀ n, Submodule F (Fin n → F)}
    (hC' : AchievesListDecodingCapacity p C') :
    AchievesListDecodingCapacity p (fun n ↦ extendWithFirstBasis (C' n)) := by
  refine ⟨?_, ?_⟩
  · have h_le : ∀ᶠ n : ℕ in atTop,
        codeRate (C' n : Set (Fin n → F)) ≤
          codeRate (extendWithFirstBasis (C' n) : Set (Fin n → F)) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [codeRate_submodule_eq_finrank_div, codeRate_submodule_eq_finrank_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      exact_mod_cast Submodule.finrank_mono (le_extendWithFirstBasis (C' n))
    have h_ge : ∀ᶠ n : ℕ in atTop,
        codeRate (extendWithFirstBasis (C' n) : Set (Fin n → F)) ≤
          codeRate (C' n : Set (Fin n → F)) + 1 / (n : ℝ) := by
      filter_upwards [eventually_gt_atTop 0] with n hn
      rw [codeRate_submodule_eq_finrank_div, codeRate_submodule_eq_finrank_div, ← add_div]
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
      have h_dim :
          Module.finrank F (extendWithFirstBasis (C' n)) ≤
            Module.finrank F (C' n) + 1 := by
        rw [extendWithFirstBasis_of_pos (C' n) hn]
        have h_sup :=
          Submodule.finrank_sup_add_finrank_inf_eq (C' n)
            (Submodule.span F {firstBasisWord hn})
        have h_span :
            Module.finrank F (Submodule.span F {firstBasisWord (F := F) hn}) = 1 :=
          finrank_span_singleton (firstBasisWord_ne_zero (F := F) hn)
        omega
      exact_mod_cast h_dim
    have h_upper_lim :
        Tendsto (fun n : ℕ ↦ codeRate (C' n : Set (Fin n → F)) + 1 / (n : ℝ))
          atTop
          (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) := by
      simp_rw [codeRate_eq_codingCodeRate]
      simpa using hC'.1.add tendsto_one_div_natCast_nhds_zero
    have h_lower_lim :
        Tendsto (fun n : ℕ ↦ codeRate (C' n : Set (Fin n → F)))
          atTop
          (nhds (1 - Real.qaryEntropy (Fintype.card F) p / Real.log (Fintype.card F))) := by
      simp_rw [codeRate_eq_codingCodeRate]
      exact hC'.1
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' h_lower_lim h_upper_lim h_le h_ge
  · intro L hL
    let q : ℕ := Fintype.card F
    have hq_pos : 0 < q := Fintype.card_pos
    let L' : ℕ → ℕ := fun n ↦ L n / q
    have hL' : Tendsto L' atTop atTop := by
      rw [Filter.tendsto_atTop_atTop] at hL ⊢
      intro b
      obtain ⟨N, hN⟩ := hL ((b + 1) * q)
      refine ⟨N, fun n hn ↦ ?_⟩
      have h1 : b * q ≤ L n := by
        have h2 := hN n hn
        nlinarith
      exact (Nat.le_div_iff_mul_le hq_pos).mpr h1
    obtain ⟨ε', hε'_tendsto, hε'_ev⟩ := hC'.2 L' hL'
    let ε : ℕ → ℝ := fun n ↦ ε' n + 1 / (n : ℝ)
    refine ⟨ε, by simpa [ε] using hε'_tendsto.add tendsto_one_div_natCast_nhds_zero, ?_⟩
    filter_upwards [eventually_gt_atTop 0, hε'_ev] with n hn ⟨hε'0, hL'_dec⟩
    refine ⟨add_nonneg hε'0 (div_nonneg zero_le_one (Nat.cast_nonneg n)), ?_⟩
    have h_eq : p - ε n + 1 / (n : ℝ) = p - ε' n := by dsimp [ε]; ring
    rw [← h_eq] at hL'_dec
    have h_ext := isListDecodable_extendWithFirstBasis hn hL'_dec
    exact h_ext.mono_right (Nat.mul_div_le (L n) q)

/-- Every error vector $z \in \Omega_0(\mathrm{span}\{e_1, C'\})$ decoded to $0$ by the canonical
maximum-likelihood decoder must have $z_0 = 0$, because otherwise subtracting $z_0 e_1 \in C$
strictly decreases the Hamming weight of $z$. -/
theorem apply_zero_eq_zero_of_mem_zeroDecodingRegion_extendWithFirstBasis
    {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    {C' : Submodule F (Fin n → F)} (hn : 0 < n) {z : Fin n → F}
    (hz : z ∈ zeroDecodingRegion (extendWithFirstBasis C')) :
    z ⟨0, hn⟩ = 0 := by
  rw [mem_zeroDecodingRegion_iff, mlDecoder_eq_zero_iff] at hz
  by_contra hz0
  let c : Fin n → F := z ⟨0, hn⟩ • firstBasisWord (F := F) hn
  have hc : c ∈ extendWithFirstBasis C' :=
    (extendWithFirstBasis C').smul_mem (z ⟨0, hn⟩)
      (firstBasisWord_mem_extendWithFirstBasis C' hn)
  have h_le : hammingNorm z ≤ hammingNorm (z - c) :=
    hammingNorm_le_of_wordLe (hz c hc)
  have h_sub_eq : z - c = Function.update z ⟨0, hn⟩ 0 := by
    ext i
    by_cases hi : i = ⟨0, hn⟩
    · subst hi
      simp [c]
    · simp [c, firstBasisWord_apply_of_ne hn hi, Function.update_of_ne hi]
  have h_ssub : wordSupport (Function.update z ⟨0, hn⟩ 0) ⊂ wordSupport z := by
    refine Finset.ssubset_iff_of_subset (fun i hi ↦ ?_) |>.mpr
      ⟨⟨0, hn⟩, mem_wordSupport_iff.mpr hz0, by simp⟩
    rw [mem_wordSupport_iff] at hi ⊢
    by_cases hi0 : i = ⟨0, hn⟩
    · subst hi0; simp at hi
    · simpa [Function.update_of_ne hi0] using hi
  have h_lt : hammingNorm (z - c) < hammingNorm z := by
    rw [h_sub_eq, ← card_wordSupport_eq_hammingNorm, ← card_wordSupport_eq_hammingNorm]
    exact Finset.card_lt_card h_ssub
  exact (not_lt_of_ge h_le) h_lt

/-- The $\mathrm{qSC}_{p'}$ probability that a coordinate $i$ of $z \sim p'$ vanishes is
$1 - p'$. -/
theorem qaryProb_coord_eq_zero {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] [Nontrivial F]
    (i : Fin n) (p' : ℝ) :
    qaryProb (F := F) p' {z : Fin n → F | z i = 0} = 1 - p' := by
  classical
  let g : Fin n → F → ℝ := fun j a ↦
    if j = i → a = 0 then qaryCoordWeight p' a else 0
  have h_prod : ∀ z : Fin n → F,
      (if z ∈ {z : Fin n → F | z i = 0} then qaryNoisyWeight p' z else 0) =
        ∏ j : Fin n, g j (z j) := by
    intro z
    by_cases hzi : z i = 0
    · have hmem : z ∈ {z : Fin n → F | z i = 0} := hzi
      simp only [hmem, ↓reduceIte, qaryNoisyWeight_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      dsimp [g]
      exact (ite_eq_left_iff.mpr fun h ↦ False.elim (h fun hji : j = i ↦ hji ▸ hzi)).symm
    · have hmem : z ∉ {z : Fin n → F | z i = 0} := hzi
      simp only [hmem, ↓reduceIte]
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp [g, hzi]
  rw [qaryProb_def]
  simp_rw [h_prod]
  rw [← Fintype.prod_sum, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hi : (∑ a : F, g i a) = 1 - p' := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : F))]
    have h0 : g i 0 = 1 - p' := by simp [g]
    have h_rest : ∑ a ∈ Finset.univ.erase (0 : F), g i a = 0 := by
      refine Finset.sum_eq_zero fun a ha ↦ ?_
      have ha0 : a ≠ 0 := Finset.ne_of_mem_erase ha
      simp [g, ha0]
    rw [h0, h_rest, add_zero]
  have h_other :
      (∏ j ∈ Finset.univ.erase i, ∑ a : F, g j a) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have h_all : ∀ a : F, g j a = qaryCoordWeight p' a := by
      intro a
      simp [g, hji]
    simp_rw [h_all]
    exact sum_qaryCoordWeight_eq_one (F := F) p'
  rw [hi, h_other, mul_one]

/-- For $n > 0$ and $p' \in [0, 1]$, the decoding success probability of `mlDecoder` on
$\mathrm{span}\{e_1, C'\}$ over $\mathrm{qSC}_{p'}$ is at most $1 - p'$ (`main.tex:700`). -/
theorem decodingSuccessProb_extendWithFirstBasis_le {n : ℕ} [Field F] [Fintype F]
    [DecidableEq F] (C' : Submodule F (Fin n → F)) (hn : 0 < n) {p' : ℝ}
    (hp' : p' ∈ Set.Icc 0 1) :
    decodingSuccessProb (extendWithFirstBasis C') p' ≤ 1 - p' := by
  classical
  rw [decodingSuccessProb_def, ← qaryProb_coord_eq_zero (F := F) ⟨0, hn⟩ p']
  rw [qaryProb_def, qaryProb_def]
  refine Finset.sum_le_sum fun z _ ↦ ?_
  by_cases hz : z ∈ zeroDecodingRegion (extendWithFirstBasis C')
  · have hz0 : z ∈ {z : Fin n → F | z ⟨0, hn⟩ = 0} :=
      apply_zero_eq_zero_of_mem_zeroDecodingRegion_extendWithFirstBasis hn hz
    simp [hz, hz0]
  · simp only [hz, ↓reduceIte]
    split_ifs
    · exact qaryNoisyWeight_nonneg hp' z
    · exact le_rfl

/-- For any deterministic decoder $D : F^n \to F^n$ and $0 \le p' \le (q - 1) / q$, the
worst-case codeword decoding success probability of $D$ on $\mathrm{span}\{e_1, C'\}$ ($n > 0$)
is at most $1 - p'$. -/
theorem min_qaryProb_extendWithFirstBasis_le_one_sub {n : ℕ} [Field F] [Fintype F]
    [DecidableEq F] (C' : Submodule F (Fin n → F))
    [DecidablePred (· ∈ (extendWithFirstBasis C' : Set (Fin n → F)))]
    (hn : 0 < n) (D : (Fin n → F) → (Fin n → F)) {p' : ℝ} (hp'0 : 0 ≤ p')
    (hp'q : p' ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :
    (Finset.univ.filter (· ∈ (extendWithFirstBasis C' : Set (Fin n → F)))).inf'
        ⟨0, by simp⟩
        (fun c ↦ qaryProb p' {z | D (c + z) = c}) ≤
      1 - p' := by
  classical
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hp'1 : p' ≤ 1 := hp'q.trans ((div_le_one hq_pos).mpr (by linarith))
  have h_opt := min_qaryProb_le_symmetricMLDecoder (extendWithFirstBasis C')
    (isSymmetricMLDecoder_mlDecoder (extendWithFirstBasis C')) D hp'0 hp'q
  have h0_mem :
      (0 : Fin n → F) ∈ Finset.univ.filter (· ∈ (extendWithFirstBasis C' : Set (Fin n → F))) := by
    simp
  have h_inf_le :
      (Finset.univ.filter (· ∈ (extendWithFirstBasis C' : Set (Fin n → F)))).inf'
          ⟨0, by simp⟩
          (fun c ↦ qaryProb p' {z | mlDecoder (extendWithFirstBasis C') (c + z) = c}) ≤
        decodingSuccessProb (extendWithFirstBasis C') p' := by
    refine (Finset.inf'_le _ h0_mem).trans_eq ?_
    exact qaryProb_mlDecoder_add_comm_eq (extendWithFirstBasis C') p'
      (extendWithFirstBasis C').zero_mem
  exact (h_opt.trans h_inf_le).trans
    (decodingSuccessProb_extendWithFirstBasis_le C' hn ⟨hp'0, hp'1⟩)

/-- For any randomized decoder $W$ and $0 \le p' \le (q - 1) / q$, the worst-case codeword
decoding success probability of $W$ on $\mathrm{span}\{e_1, C'\}$ ($n > 0$) is at most
$1 - p'$ (`main.tex:700`). -/
theorem min_randomized_success_extendWithFirstBasis_le_one_sub {n : ℕ} [Field F] [Fintype F]
    [DecidableEq F] (C' : Submodule F (Fin n → F))
    [DecidablePred (· ∈ (extendWithFirstBasis C' : Set (Fin n → F)))]
    (hn : 0 < n) (W : (Fin n → F) → (Fin n → F) → ℝ)
    (hW_nonneg : ∀ m c, 0 ≤ W m c)
    (hW_sum : ∀ m, (∑ c ∈ Finset.univ.filter (· ∈ (extendWithFirstBasis C' : Set (Fin n → F))),
      W m c) ≤ 1)
    {p' : ℝ} (hp'0 : 0 ≤ p')
    (hp'q : p' ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :
    (Finset.univ.filter (· ∈ (extendWithFirstBasis C' : Set (Fin n → F)))).inf'
        ⟨0, by simp⟩
        (fun c ↦ ∑ z : Fin n → F, qaryNoisyWeight p' z * W (c + z) c) ≤
      1 - p' := by
  classical
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hp'1 : p' ≤ 1 := hp'q.trans ((div_le_one hq_pos).mpr (by linarith))
  have h_opt := min_randomized_success_le_symmetricMLDecoder (extendWithFirstBasis C')
    (isSymmetricMLDecoder_mlDecoder (extendWithFirstBasis C')) W
    (fun m c _ ↦ hW_nonneg m c) hW_sum hp'0 hp'q
  have h_eq :
      qaryProb p' {z | mlDecoder (extendWithFirstBasis C') z = 0} =
        decodingSuccessProb (extendWithFirstBasis C') p' := by
    rw [decodingSuccessProb_def]
    rfl
  exact (h_opt.trans_eq h_eq).trans
    (decodingSuccessProb_extendWithFirstBasis_le C' hn ⟨hp'0, hp'1⟩)

/-- For any $0 < p \le (q - 1) / q$ and any sequence of linear codes
$\{C'_n \subseteq \mathbb{F}_q^n\}$, the extended code family
$\{\mathrm{span}(e_1, C'_n)\}$ does not achieve capacity on the $q$-ary symmetric channel
$\mathrm{qSC}_p$ (`main.tex:700`). -/
theorem not_achievesQSCCapacity_extendWithFirstBasis [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 < p)
    (hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))
    (C' : ∀ n, Submodule F (Fin n → F)) :
    ¬ AchievesQSCCapacity p (fun n ↦ extendWithFirstBasis (C' n)) := by
  classical
  rintro ⟨_, D, ε, hε_tendsto, hε_ev⟩
  have h_eps_lt : ∀ᶠ n : ℕ in atTop, ε n < p / 2 :=
    hε_tendsto.eventually (gt_mem_nhds (half_pos hp0))
  have h_ev : ∀ᶠ n : ℕ in atTop, False := by
    filter_upwards [eventually_gt_atTop 0, hε_ev, h_eps_lt] with
      n hn ⟨hε0, hpε_icc, _, h_succ⟩ hε_lt
    have hp'q : p - ε n ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ) :=
      (sub_le_self p hε0).trans hpq
    have h_min_ge :
        1 - ε n ≤
          (Finset.univ.filter (· ∈ (extendWithFirstBasis (C' n) : Set (Fin n → F)))).inf'
            ⟨0, by simp⟩
            (fun c ↦ qaryProb (p - ε n) {z | D n (c + z) = c}) := by
      refine Finset.le_inf' ⟨0, by simp⟩ _ fun c hc ↦ ?_
      exact h_succ c (Finset.mem_filter.mp hc).2
    have h_min_le :=
      min_qaryProb_extendWithFirstBasis_le_one_sub (C' n) hn (D n) hpε_icc.1 hp'q
    linarith
  exact h_ev.exists.choose_spec

/-- **Unconditional necessity of the distance condition** (`intro3.tex:52`, `main.tex:696-701`):
for every finite field $F$ and every noise fraction $p \in (0, (q - 1) / q]$, there exists a
sequence of linear codes $\{C_n \subseteq F^n\}$ with constant minimum distance $d_{\min}(C_n) = 1$
(for all $n > 0$) that achieves list-decoding capacity at $p$ yet does not achieve capacity over
the $q$-ary symmetric channel $\mathrm{qSC}_p$. -/
theorem exists_constMinDist_achievesListCap_not_qscCap
    (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    {p : ℝ} (hp0 : 0 < p)
    (hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :
    ∃ C : ∀ n, Submodule F (Fin n → F),
      (∀ n, 0 < n → (C n : Set (Fin n → F)).hammingMinDist = 1) ∧
      AchievesListDecodingCapacity p C ∧
      ¬ AchievesQSCCapacity p C := by
  obtain ⟨C', hCap', _, _⟩ :=
    exists_linearCode_achievesListDecodingCapacity_and_minDist F hp0 hpq
  exact ⟨fun n ↦ extendWithFirstBasis (C' n),
    fun n hn ↦ hammingMinDist_extendWithFirstBasis_eq_one (C' n) hn,
    achievesListDecodingCapacity_extendWithFirstBasis hCap',
    not_achievesQSCCapacity_extendWithFirstBasis hp0 hpq C'⟩

/-! ### Appendix C: Counterexamples to Kindarji et al. -/

/-- The non-decoding region
$U_0 = \{x \in F^n : \exists c \in C \setminus \{0\},\; d(x, c) \le d(x, 0)\}$ of a linear code
$C \subseteq F^n$ (`main.tex:711`). -/
def nonDecodingRegion {n : ℕ} [Ring F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) : Set (Fin n → F) :=
  {x | ∃ c ∈ C, c ≠ 0 ∧ hammingDist x c ≤ hammingDist x 0}

theorem nonDecodingRegion_def {n : ℕ} [Ring F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) :
    nonDecodingRegion C = {x | ∃ c ∈ C, c ≠ 0 ∧ hammingDist x c ≤ hammingDist x 0} :=
  rfl

@[simp, grind =]
theorem mem_nonDecodingRegion_iff {n : ℕ} [Ring F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {x : Fin n → F} :
    x ∈ nonDecodingRegion C ↔ ∃ c ∈ C, c ≠ 0 ∧ hammingDist x c ≤ hammingDist x 0 :=
  Iff.rfl

/-- Kindarji et al.'s support-inclusion monotonicity property for a subset $U \subseteq F^n$:
whenever $\mathrm{supp}(x) \subseteq \mathrm{supp}(y)$ and $x \in U$, one also has $y \in U$
(`main.tex:709`). -/
def IsKindarjiSupportMonotone {n : ℕ} [Zero F] [DecidableEq F]
    (U : Set (Fin n → F)) : Prop :=
  ∀ x y : Fin n → F, wordSupport x ⊆ wordSupport y → x ∈ U → y ∈ U

theorem isKindarjiSupportMonotone_def {n : ℕ} [Zero F] [DecidableEq F]
    (U : Set (Fin n → F)) :
    IsKindarjiSupportMonotone U =
      (∀ x y : Fin n → F, wordSupport x ⊆ wordSupport y → x ∈ U → y ∈ U) :=
  rfl

@[simp, grind =]
theorem isKindarjiSupportMonotone_iff {n : ℕ} [Zero F] [DecidableEq F]
    {U : Set (Fin n → F)} :
    IsKindarjiSupportMonotone U ↔
      ∀ x y : Fin n → F, wordSupport x ⊆ wordSupport y → x ∈ U → y ∈ U :=
  Iff.rfl

theorem mem_nonDecodingRegion_repetitionCode_iff {n : ℕ} [Ring F] [DecidableEq F]
    (hn : 0 < n) {x : Fin n → F} :
    x ∈ nonDecodingRegion (TauCeti.repetitionCode F (Fin n)) ↔
      ∃ a : F, a ≠ 0 ∧ hammingDist x (fun _ ↦ a) ≤ hammingDist x 0 := by
  rw [mem_nonDecodingRegion_iff]
  constructor
  · rintro ⟨c, hc, hc0, hdist⟩
    rcases (TauCeti.mem_repetitionCode (R := F) (ι := Fin n)).mp hc with ⟨a, rfl⟩
    have ha0 : a ≠ 0 := by
      rintro rfl
      exact hc0 rfl
    exact ⟨a, ha0, hdist⟩
  · rintro ⟨a, ha0, hdist⟩
    refine ⟨fun _ ↦ a, (TauCeti.mem_repetitionCode (R := F) (ι := Fin n)).mpr ⟨a, rfl⟩, ?_, hdist⟩
    intro h
    exact ha0 (congr_fun h ⟨0, hn⟩)

instance instDecidableMemNonDecodingRegionRepetitionCode {n : ℕ} [Ring F] [Fintype F]
    [DecidableEq F] (x : Fin n → F) :
    Decidable (x ∈ nonDecodingRegion (TauCeti.repetitionCode F (Fin n))) :=
  if hn : 0 < n then
    decidable_of_iff
      (∃ a : F, a ≠ 0 ∧ hammingDist x (fun _ ↦ a) ≤ hammingDist x 0)
      (mem_nonDecodingRegion_repetitionCode_iff hn).symm
  else
    isFalse (by
      have hn0 : n = 0 := Nat.eq_zero_of_not_pos hn
      subst hn0
      rintro ⟨c, _, hc0, _⟩
      exact hc0 (Subsingleton.elim c 0))

/-- **First counterexample to Kindarji et al.** (`main.tex:709`):
For $q = 3$, $n = 16$, and the repetition code $C = \mathrm{span}\{(1, \dots, 1)\} \subseteq
\mathbb{F}_3^{16}$, let $x$ have $1$ in the first $n / 2 + 1 = 9$ coordinates and $0$ elsewhere,
and let $y$ have $1$ in the first $n / 4 + 1 = 5$ coordinates, $2$ in the next $5$ coordinates,
and $0$ elsewhere. Then $\mathrm{supp}(x) \subseteq \mathrm{supp}(y)$ and
$x \in U_0(C)$, whereas $y \notin U_0(C)$; in particular, the non-decoding region $U_0(C)$ does
not satisfy Kindarji et al.'s support-monotonicity property. -/
theorem kindarji_support_monotonicity_counterexample :
    let C := TauCeti.repetitionCode (ZMod 3) (Fin 16)
    let x : Fin 16 → ZMod 3 := fun i ↦ if i.val < 9 then 1 else 0
    let y : Fin 16 → ZMod 3 := fun i ↦ if i.val < 5 then 1 else if i.val < 10 then 2 else 0
    wordSupport x ⊆ wordSupport y ∧
      x ∈ nonDecodingRegion C ∧
      y ∉ nonDecodingRegion C ∧
      ¬ IsKindarjiSupportMonotone (nonDecodingRegion C) := by
  dsimp only
  let C := TauCeti.repetitionCode (ZMod 3) (Fin 16)
  let x : Fin 16 → ZMod 3 := fun i ↦ if i.val < 9 then 1 else 0
  let y : Fin 16 → ZMod 3 := fun i ↦ if i.val < 5 then 1 else if i.val < 10 then 2 else 0
  have h_supp : wordSupport x ⊆ wordSupport y := by decide
  have hx : x ∈ nonDecodingRegion C := by decide
  have hy : y ∉ nonDecodingRegion C := by decide
  refine ⟨h_supp, hx, hy, fun hmono ↦ hy (hmono x y h_supp hx)⟩

/-- **Second counterexample to Kindarji et al.** (`main.tex:711`):
For $q = n = 5$ and the repetition code $C = \mathrm{span}\{(1, 1, 1, 1, 1)\} \subseteq
\mathbb{F}_5^5$ (which has minimum distance $d_{\min}(C) = 5$), the word
$x = (0, 1, 1, 2, 3) \in U_0(C)$ has a neighbor outside $U_0(C)$ obtained by zeroing a non-zero
coordinate, but the number of such neighbors outside $U_0(C)$ is exactly $2 < 5 / 2 =
d_{\min}(C) / 2$. -/
theorem kindarji_boundary_neighbors_counterexample :
    let C := TauCeti.repetitionCode (ZMod 5) (Fin 5)
    let x : Fin 5 → ZMod 5 := ![0, 1, 1, 2, 3]
    let neighborsOut :=
      Finset.univ.filter fun i : Fin 5 ↦
        x i ≠ 0 ∧ Function.update x i 0 ∉ nonDecodingRegion C
    (C : Set (Fin 5 → ZMod 5)).hammingMinDist = 5 ∧
      x ∈ nonDecodingRegion C ∧
      neighborsOut.card = 2 ∧
      0 < neighborsOut.card ∧
      (neighborsOut.card : ℝ) < ((C : Set (Fin 5 → ZMod 5)).hammingMinDist : ℝ) / 2 := by
  dsimp only
  have : Fact (1 < 5) := ⟨by decide⟩
  have hd :
      (TauCeti.repetitionCode (ZMod 5) (Fin 5) : Set (Fin 5 → ZMod 5)).hammingMinDist = 5 := by
    simp
  have hx : (![0, 1, 1, 2, 3] : Fin 5 → ZMod 5) ∈
      nonDecodingRegion (TauCeti.repetitionCode (ZMod 5) (Fin 5)) := by
    decide
  have hcard :
      (Finset.univ.filter fun i : Fin 5 ↦
        (![0, 1, 1, 2, 3] : Fin 5 → ZMod 5) i ≠ 0 ∧
          Function.update (![0, 1, 1, 2, 3] : Fin 5 → ZMod 5) i 0 ∉
            nonDecodingRegion (TauCeti.repetitionCode (ZMod 5) (Fin 5))).card = 2 := by
    decide
  refine ⟨hd, hx, hcard, by omega, ?_⟩
  rw [hcard, hd]
  norm_num

end Papers.arxiv_2410_20020
