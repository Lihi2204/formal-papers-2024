module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huiqin Xie, Qiqing Xia, Ke Wang, Yanjun Li,
   Li Yang, "A Quantum Automatic Tool for Finding Impossible Differentials", arXiv:2407.10056,
   https://arxiv.org/abs/2407.10056. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_10056.Defs
import CslibFrontier.Probability.IID.Event
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.Product
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2407_10056.ImpossibleDiff
import Papers.arxiv_2407_10056.SimonFindStruct

/-!
# Counterexamples and Non-Degenerate Witnesses for `arXiv:2407.10056`

This module provides:

1. **Counterexample to the literal forward-only Theorem 4 bound (`main.tex:501`,
   `main.tex:510-511`)**: a concrete 2-round, 5-bit, 1-key-bit iterated block cipher
   `counterexampleThm4Cipher` whose forward components all have degree `≤ 2` (so
   `cipherBarTheta counterexampleThm4Cipher ≤ 1 / 2`), whereas the inverse component `i = 1` is
   cubic and has a non-linear-structure duad with match probability `3 / 4 > 1 / 2`. For
   `e₀ = 1 / 2` and `c = 7 > 3 / (1 - e₀) = 6`, both the single-iteration distribution
   `findImpoDiff2IterDist` and the full algorithm `findImpoDiff2AllDist` fail to satisfy the
   literal bound `1 - 2(2((1 + e₀)/2)^c)^{n + m + 1}`. This motivates the sharp repair in
   `theorem_4_findImpoDiff2_iter` and `theorem_4_findImpoDiff2_all` under `cipherBarThetaSym`.
2. **Counterexample to an unscaled simultaneous all-splits Theorem 3 bound (`main.tex:359-361`)**:
   a 3-bit, 1-key-bit Toffoli involution cipher `involutionCipher3 K` over `r = 2K` rounds with
   `cipherTheta ≤ 1 / 2` for every `K ≥ 1`. While each individual split satisfies the exact factor
   `2` bound (`theorem_3_findImpoDiff_split`), taking `K` sufficiently large shows that the
   simultaneous probability across all `r - 1` splits strictly violates
   `1 - 2(2((1 + e₀)/2)^c)^{2n + m}`, confirming that the `(r - 1)` union-bound factor in
   `theorem_3_findImpoDiff_all_splits` is mathematically necessary.
3. **Unconditional non-degenerate joint-hypothesis witnesses**: concrete intended-domain
   inhabitants witnessing all hypotheses of Theorems 1, 2, 3, and repaired Theorem 4 simultaneously
   with strictly positive success probability bounds.

## Main definitions

* `thm4Round`, `counterexampleThm4Cipher`: 5-bit, 1-key-bit, 2-round iterated block cipher for
  the Theorem 4 formalization note.
* `toffoliRound`, `involutionCipher3`: 3-bit, 1-key-bit Toffoli involution block cipher used for
  the Theorem 3 all-splits counterexample and non-degenerate witnesses.
* `simonRelaxedWitnessFun`, `simonRelaxedWitnessPeriod`: 3-bit periodic nonlinear function
  witnessing Theorem 1 with `simonEpsilon = 1 / 2 < 1` (strictly beyond exact Simon's promise).

## Main results

* `cipherBarTheta_counterexampleThm4_le`: `cipherBarTheta counterexampleThm4Cipher ≤ 1 / 2`.
* `theorem_4_literal_counterexample`, `theorem_4_all_literal_counterexample`: strict violation of
  the literal forward-only Theorem 4 bound at `e₀ = 1 / 2`, `c = 7`.
* `cipherTheta_involutionCipher3_le`: `cipherTheta (involutionCipher3 K) ≤ 1 / 2`.
* `theorem_3_all_splits_counterexample`: strict violation of the unscaled simultaneous Theorem 3
  bound for `c = 7`, `e₀ = 1 / 2` at sufficiently large round count `r = 2K`.
* `witness_theorem_1_simon_relaxed`, `witness_theorem_2_findStruct`,
  `witness_theorem_3_findImpoDiff`, `witness_theorem_4_findImpoDiff2`: unconditional
  non-degenerate witnesses for Theorems 1–4.
-/

public section

namespace Papers.arxiv_2407_10056

open Finset Cslib Cslib.BitString Cslib.Probability

/-! ### Private Algebraic and Probabilistic Helpers -/

private theorem pmf_toOuterMeasure_le_one {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≤ 1 := by
  calc μ.toOuterMeasure S ≤ μ.toOuterMeasure Set.univ := μ.toOuterMeasure.mono (Set.subset_univ S)
    _ = 1 := by
      rw [PMF.toOuterMeasure_eq_tsum_mul_indicator]
      simp [μ.tsum_coe]

private theorem pmf_toOuterMeasure_ne_top {α : Type*} (μ : PMF α) (S : Set α) :
    μ.toOuterMeasure S ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ S)

private theorem pmf_toOuterMeasure_toReal_le_one {α : Type*} (μ : PMF α) (S : Set α) :
    (μ.toOuterMeasure S).toReal ≤ 1 := by
  have h := ENNReal.toReal_mono ENNReal.one_ne_top (pmf_toOuterMeasure_le_one μ S)
  simpa using h

private theorem real_prod_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := h0 a (mem_insert_self a s)
    have ha1 : f a ≤ 1 := h1 a (mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => h1 i (mem_insert_of_mem hi))
    nlinarith

private theorem real_prod_le_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ) (q : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (hq : ∀ i ∈ s, f i ≤ q) : ∏ i ∈ s, f i ≤ q ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
    have ha0 : 0 ≤ f a := h0 a (mem_insert_self a s)
    have haq : f a ≤ q := hq a (mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi => h0 i (mem_insert_of_mem hi)
    have hsq : ∏ i ∈ s, f i ≤ q ^ s.card :=
      ih (fun i hi => h0 i (mem_insert_of_mem hi)) (fun i hi => hq i (mem_insert_of_mem hi))
    exact mul_le_mul haq hsq hs0 (ha0.trans haq)

/-- If an involution `σ` on `BitString N` maps every element satisfying `P` to one failing `P`,
then at most half of all `N`-bit strings satisfy `P`. -/
private theorem card_filter_le_half_of_involutive {N : ℕ} (P : BitString N → Prop)
    [DecidablePred P] (σ : BitString N → BitString N)
    (hinv : Function.Involutive σ) (hflip : ∀ u, P u → ¬P (σ u)) :
    ((univ.filter P).card : ℝ) / (2 ^ N : ℝ) ≤ 1 / 2 := by
  let S := univ.filter P
  have hdisj : Disjoint S (S.image σ) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    rw [mem_image] at himg
    rcases himg with ⟨u, hu, rfl⟩
    exact hflip u (mem_filter.mp hu).2 (mem_filter.mp hx).2
  have hcard_img : (S.image σ).card = S.card :=
    Finset.card_image_of_injective S hinv.injective
  have hle : S.card + S.card ≤ 2 ^ N := by
    calc S.card + S.card
        = S.card + (S.image σ).card := by rw [hcard_img]
      _ = (S ∪ S.image σ).card := (Finset.card_union_of_disjoint hdisj).symm
      _ ≤ (univ : Finset (BitString N)).card := Finset.card_le_univ _
      _ = 2 ^ N := by rw [card_univ, BitString.card]
  have hleR : (S.card : ℝ) + (S.card : ℝ) ≤ (2 ^ N : ℝ) := by exact_mod_cast hle
  have hpos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- If an involution `σ` flips `P u` to `¬P (σ u)` in both directions, then exactly half of all
`N`-bit strings satisfy `P`. -/
private theorem card_filter_eq_half_of_involutive {N : ℕ} (P : BitString N → Prop)
    [DecidablePred P] (σ : BitString N → BitString N)
    (hinv : Function.Involutive σ) (hflip : ∀ u, P (σ u) ↔ ¬P u) :
    ((univ.filter P).card : ℝ) / (2 ^ N : ℝ) = 1 / 2 := by
  let S := univ.filter P
  have hdisj : Disjoint S (S.image σ) := by
    rw [Finset.disjoint_left]
    intro x hx himg
    rw [mem_image] at himg
    rcases himg with ⟨u, hu, rfl⟩
    exact ((hflip u).mp (mem_filter.mp hx).2) (mem_filter.mp hu).2
  have hunion : S ∪ S.image σ = univ := by
    ext x
    simp only [mem_union, mem_image, mem_filter, mem_univ, true_and, iff_true, S]
    by_cases hx : P x
    · exact Or.inl hx
    · refine Or.inr ⟨σ x, ?_, hinv x⟩
      exact (hflip x).mpr hx
  have hcard_img : (S.image σ).card = S.card :=
    Finset.card_image_of_injective S hinv.injective
  have heq : S.card + S.card = 2 ^ N := by
    calc S.card + S.card
        = S.card + (S.image σ).card := by rw [hcard_img]
      _ = (S ∪ S.image σ).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = (univ : Finset (BitString N)).card := by rw [hunion]
      _ = 2 ^ N := by rw [card_univ, BitString.card]
  have heqR : (S.card : ℝ) + (S.card : ℝ) = (2 ^ N : ℝ) := by exact_mod_cast heq
  have hpos : (0 : ℝ) < (2 ^ N : ℝ) := by positivity
  rw [div_eq_div_iff (ne_of_gt hpos) (by norm_num : (2 : ℝ) ≠ 0)]
  linarith

/-- For any affine/constant-derivative Boolean function `F : BitString N → BitString d`, every
non-linear-structure duad has `matchProb F a b = 0`. -/
private theorem matchProb_eq_zero_of_const_deriv {N d : ℕ} (F : BitString N → BitString d)
    (a : BitString N) (b c : BitString d)
    (hconst : ∀ u : BitString N, F u + F (u + a) = c)
    (hnot : (a, b) ∉ linearStructureSpace F) :
    matchProb F a b = 0 := by
  have hne : c ≠ b := by
    intro hcb
    apply hnot
    rw [mem_linearStructureSpace_iff]
    intro u
    rw [add_comm, hconst u, hcb]
  rw [matchProb_eq_card_div]
  have hempty : (univ.filter fun u : BitString N => F u + F (u + a) = b) = ∅ := by
    ext u
    simp only [mem_filter, mem_univ, true_and, notMem_empty, iff_false]
    rw [hconst u]
    exact hne
  rw [hempty, card_empty, Nat.cast_zero, zero_div]

/-- Exact probability that `p` lies in the random solution space `L` returned by
`findStructOutputDist F c`. -/
private theorem findStructOutputDist_mem_prob {N d : ℕ} (F : BitString N → BitString d)
    (c : ℕ) (p : BitString N × BitString d) :
    (findStructOutputDist F c).toOuterMeasure {L | p ∈ L} =
      ENNReal.ofReal (((1 + matchProb F p.1 p.2) / 2) ^ (c * (N + d))) := by
  have hmap :
      (findStructOutputDist F c).toOuterMeasure {L | p ∈ L} =
        (findStructSampleDist F c).toOuterMeasure
          {γs : Fin (c * (N + d)) → BitString N × BitString d |
            ∀ i, γs i ∈ ({γ | pairDot γ p = false} : Set (BitString N × BitString d))} := by
    classical
    rw [findStructOutputDist_eq, PMF.toOuterMeasure_eq_tsum_mul_indicator,
      PMF.toOuterMeasure_eq_tsum_mul_indicator]
    simp_rw [PMF.map_apply]
    calc ∑' L, (∑' γs, if L = pairOrthogonalSubgroup γs then findStructSampleDist F c γs else 0) *
            ({L | p ∈ L} : Set _).indicator 1 L
        = ∑' L, ∑' γs,
            (if L = pairOrthogonalSubgroup γs then findStructSampleDist F c γs else 0) *
              ({L | p ∈ L} : Set _).indicator 1 L := by
            refine tsum_congr fun L => (ENNReal.tsum_mul_right ..).symm
      _ = ∑' γs, ∑' L,
            (if L = pairOrthogonalSubgroup γs then findStructSampleDist F c γs else 0) *
              ({L | p ∈ L} : Set _).indicator 1 L := tsum_comm
      _ = ∑' γs, findStructSampleDist F c γs *
            ({γs | ∀ i, γs i ∈ ({γ | pairDot γ p = false} : Set _)} : Set _).indicator 1 γs := by
            refine tsum_congr fun γs => ?_
            rw [tsum_eq_single (pairOrthogonalSubgroup γs)]
            · simp only [↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq,
                mem_pairOrthogonalSubgroup_iff, Pi.one_apply]
            · intro L hL; simp [hL]
  rw [hmap, findStructSampleDist_eq, ← PMF.piFin_const, PMF.toOuterMeasure_piFin_forall,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hsingle :
      (findStructSubroutineDist F).toOuterMeasure {γ | pairDot γ p = false} =
        ENNReal.ofReal ((1 + matchProb F p.1 p.2) / 2) := by
    have hfin := pmf_toOuterMeasure_ne_top (findStructSubroutineDist F)
      {γ | pairDot γ p = false}
    have hreal := findStruct_orth_prob_eq F p.1 p.2
    rw [← ENNReal.ofReal_toReal hfin, hreal]
  rw [hsingle, ENNReal.ofReal_pow (by have := matchProb_nonneg F p.1 p.2; linarith)]

/-- Lower bound on the probability of outputting a false-positive pair `(Δx₁, Δx₂)` in a
miss-in-the-middle iteration combining two independent `FindStruct` calls on `F₁` and `F₂`. -/
private theorem missInTheMiddle_all_impo_prob_le {m n d : ℕ}
    (F₁ F₂ : BitString (m + n) → BitString d) (c : ℕ)
    (Efull : BitString m → BitString n → BitString n)
    (Δx₁ Δx₂ : BitString n) (Δy₁ Δy₂ : BitString d)
    (h1 : Δx₁ ≠ 0) (h2 : Δx₂ ≠ 0) (hy : Δy₁ ≠ Δy₂) (hnot : ¬IsImpoDiff Efull Δx₁ Δx₂) :
    (((findStructOutputDist F₁ c).bind fun L₁ =>
        (findStructOutputDist F₂ c).map fun L₂ =>
          missInTheMiddlePairs L₁ L₂).toOuterMeasure
        {S | ∀ p ∈ S, IsImpoDiff Efull p.1 p.2}).toReal ≤
      1 - ((1 + matchProb F₁ (Fin.append 0 Δx₁) Δy₁) / 2) ^ (c * (m + n + d)) *
          ((1 + matchProb F₂ (Fin.append 0 Δx₂) Δy₂) / 2) ^ (c * (m + n + d)) := by
  classical
  let μ₁ := findStructOutputDist F₁ c
  let μ₂ := findStructOutputDist F₂ c
  let μ := μ₁.bind fun L₁ => μ₂.map fun L₂ => missInTheMiddlePairs L₁ L₂
  let Good : Set (Set (BitString n × BitString n)) := {S | ∀ p ∈ S, IsImpoDiff Efull p.1 p.2}
  let p₁ : BitString (m + n) × BitString d := (Fin.append 0 Δx₁, Δy₁)
  let p₂ : BitString (m + n) × BitString d := (Fin.append 0 Δx₂, Δy₂)
  let E₁ : Set (AddSubgroup (BitString (m + n) × BitString d)) := {L₁ | p₁ ∈ L₁}
  let E₂ : Set (AddSubgroup (BitString (m + n) × BitString d)) := {L₂ | p₂ ∈ L₂}
  have hcompl := PMF.toOuterMeasure_toReal_add_compl μ Good
  suffices hbad :
      ((1 + matchProb F₁ p₁.1 p₁.2) / 2) ^ (c * (m + n + d)) *
        ((1 + matchProb F₂ p₂.1 p₂.2) / 2) ^ (c * (m + n + d)) ≤
        (μ.toOuterMeasure Goodᶜ).toReal by
    linarith
  have hjoint_le : μ₁.toOuterMeasure E₁ * μ₂.toOuterMeasure E₂ ≤ μ.toOuterMeasure Goodᶜ := by
    have hμ_bad :
        μ.toOuterMeasure Goodᶜ =
          ∑' L₁, μ₁ L₁ * ∑' L₂, μ₂ L₂ * Goodᶜ.indicator 1 (missInTheMiddlePairs L₁ L₂) := by
      rw [PMF.toOuterMeasure_eq_tsum_mul_indicator]
      simp_rw [μ, PMF.bind_apply, PMF.map_apply]
      calc ∑' S, (∑' L₁, μ₁ L₁ * ∑' L₂, if S = missInTheMiddlePairs L₁ L₂ then μ₂ L₂ else 0) *
              Goodᶜ.indicator 1 S
          = ∑' S, ∑' L₁, μ₁ L₁ *
              ((∑' L₂, if S = missInTheMiddlePairs L₁ L₂ then μ₂ L₂ else 0) *
                Goodᶜ.indicator 1 S) := by
              refine tsum_congr fun S => ?_
              rw [← ENNReal.tsum_mul_right]
              refine tsum_congr fun L₁ => by rw [mul_assoc]
        _ = ∑' L₁, μ₁ L₁ * ∑' S,
              (∑' L₂, if S = missInTheMiddlePairs L₁ L₂ then μ₂ L₂ else 0) *
                Goodᶜ.indicator 1 S := by
              rw [tsum_comm]
              refine tsum_congr fun L₁ => ENNReal.tsum_mul_left
        _ = ∑' L₁, μ₁ L₁ * ∑' L₂, μ₂ L₂ * Goodᶜ.indicator 1 (missInTheMiddlePairs L₁ L₂) := by
              refine tsum_congr fun L₁ => congrArg (μ₁ L₁ * ·) ?_
              calc ∑' S, (∑' L₂, if S = missInTheMiddlePairs L₁ L₂ then μ₂ L₂ else 0) *
                      Goodᶜ.indicator 1 S
                  = ∑' S, ∑' L₂,
                      (if S = missInTheMiddlePairs L₁ L₂ then μ₂ L₂ else 0) *
                        Goodᶜ.indicator 1 S := by
                      refine tsum_congr fun S => (ENNReal.tsum_mul_right ..).symm
                _ = ∑' L₂, ∑' S,
                      (if S = missInTheMiddlePairs L₁ L₂ then μ₂ L₂ else 0) *
                        Goodᶜ.indicator 1 S := tsum_comm
                _ = ∑' L₂, μ₂ L₂ * Goodᶜ.indicator 1 (missInTheMiddlePairs L₁ L₂) := by
                      refine tsum_congr fun L₂ => ?_
                      rw [tsum_eq_single (missInTheMiddlePairs L₁ L₂)]
                      · simp only [↓reduceIte]
                      · intro S hS; simp [hS]
    rw [hμ_bad, PMF.toOuterMeasure_eq_tsum_mul_indicator, PMF.toOuterMeasure_eq_tsum_mul_indicator,
      ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun L₁ => ?_
    by_cases hL₁ : L₁ ∈ E₁
    · simp only [Set.indicator_apply, hL₁, ↓reduceIte, Pi.one_apply, mul_one]
      rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun L₂ => ?_
      by_cases hL₂ : L₂ ∈ E₂
      · have hbad_mem : missInTheMiddlePairs L₁ L₂ ∈ Goodᶜ := by
          intro hgood
          apply hnot
          refine hgood (Δx₁, Δx₂) ?_
          rw [mem_missInTheMiddlePairs_iff]
          exact ⟨h1, h2, Δy₁, Δy₂, hL₁, hL₂, hy⟩
        simp only [hL₂, hbad_mem, ↓reduceIte, mul_one, le_rfl]
      · simp only [hL₂, ↓reduceIte, mul_zero, zero_le]
    · simp only [Set.indicator_apply, hL₁, ↓reduceIte, mul_zero, zero_mul, zero_le]
  have h1prob : μ₁.toOuterMeasure E₁ =
      ENNReal.ofReal (((1 + matchProb F₁ p₁.1 p₁.2) / 2) ^ (c * (m + n + d))) :=
    findStructOutputDist_mem_prob F₁ c p₁
  have h2prob : μ₂.toOuterMeasure E₂ =
      ENNReal.ofReal (((1 + matchProb F₂ p₂.1 p₂.2) / 2) ^ (c * (m + n + d))) :=
    findStructOutputDist_mem_prob F₂ c p₂
  have hnn1 : 0 ≤ ((1 + matchProb F₁ p₁.1 p₁.2) / 2) ^ (c * (m + n + d)) :=
    pow_nonneg (by have := matchProb_nonneg F₁ p₁.1 p₁.2; linarith) _
  have hnn2 : 0 ≤ ((1 + matchProb F₂ p₂.1 p₂.2) / 2) ^ (c * (m + n + d)) :=
    pow_nonneg (by have := matchProb_nonneg F₂ p₂.1 p₂.2; linarith) _
  rw [h1prob, h2prob, ← ENNReal.ofReal_mul hnn1] at hjoint_le
  have htoReal := ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top μ Goodᶜ) hjoint_le
  rwa [ENNReal.toReal_ofReal (mul_nonneg hnn1 hnn2)] at htoReal

/-! ### Counterexample 1: Literal Forward-Only Theorem 4 (`main.tex:501`, `main.tex:510-511`) -/

/-- The 5-bit, 1-key-bit round permutation
`E_k(x₀, x₁, x₂, x₃, x₄) = (x₁ ⊕ (x₂ ∧ x₃) ⊕ k₀, x₀, x₂ ⊕ (x₀ ∧ x₄), x₃, x₄)`.
Every forward component has algebraic degree `≤ 2`, whereas inverse component `1` has cubic term
`y₁ ∧ y₃ ∧ y₄`. -/
def thm4Round (k : BitString 1) : Equiv.Perm (BitString 5) where
  toFun x i :=
    match i with
    | ⟨0, _⟩ => (x 1 ^^ (x 2 && x 3)) ^^ k 0
    | ⟨1, _⟩ => x 0
    | ⟨2, _⟩ => x 2 ^^ (x 0 && x 4)
    | ⟨3, _⟩ => x 3
    | ⟨4, _⟩ => x 4
  invFun y i :=
    match i with
    | ⟨0, _⟩ => y 1
    | ⟨1, _⟩ => (y 0 ^^ k 0) ^^ ((y 2 ^^ (y 1 && y 4)) && y 3)
    | ⟨2, _⟩ => y 2 ^^ (y 1 && y 4)
    | ⟨3, _⟩ => y 3
    | ⟨4, _⟩ => y 4
  left_inv x := by
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  right_inv y := by
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Bool.xor_assoc, Bool.xor_self, Bool.xor_false]

/-- The 2-round, 5-bit, 1-key-bit iterated block cipher used to refute the literal forward-only
Theorem 4 bound (`main.tex:501`, `main.tex:510-511`). -/
def counterexampleThm4Cipher : IteratedBlockCipher 1 5 2 :=
  ⟨thm4Round⟩

/-- Every forward component `E[i]` of `thm4Round` has `findStructTheta ≤ 1 / 2`. -/
private theorem findStructTheta_thm4Round_comp_le (i : Fin 5) :
    findStructTheta (componentFun thm4Round i) ≤ 1 / 2 := by
  rw [findStructTheta_le_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  intro ⟨a, b⟩ hnot
  let flipCoord : Fin 6 → BitString 6 → BitString 6 := fun idx u => Function.update u idx (!u idx)
  have hflip_inv : ∀ idx : Fin 6, Function.Involutive (flipCoord idx) := by
    intro idx u
    ext j
    by_cases hj : j = idx
    · subst hj; simp [flipCoord]
    · simp [flipCoord, Function.update_of_ne hj]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hnot ⊢
  · -- Component 0: `x₁ ⊕ (x₂ ∧ x₃) ⊕ k₀`
    have hderiv : ∀ u : BitString 6,
        (componentFun thm4Round 0 u + componentFun thm4Round 0 (u + a)) 0 =
          ((((a 2 ^^ a 0) ^^ (a 3 && a 4)) ^^ (u 3 && a 4)) ^^ (a 3 && u 4)) := by
      intro u
      simp only [Pi.add_apply, componentFun_apply]
      change (((u 2 ^^ (u 3 && u 4)) ^^ u 0) ^^
          (((u 2 ^^ a 2) ^^ ((u 3 ^^ a 3) && (u 4 ^^ a 4))) ^^ (u 0 ^^ a 0))) =
        ((((a 2 ^^ a 0) ^^ (a 3 && a 4)) ^^ (u 3 && a 4)) ^^ (a 3 && u 4))
      cases u 0 <;> cases u 2 <;> cases u 3 <;> cases u 4 <;>
        cases a 0 <;> cases a 2 <;> cases a 3 <;> cases a 4 <;> rfl
    by_cases ha3 : a 3 = true
    · rw [matchProb_eq_card_div]
      refine card_filter_le_half_of_involutive _ (flipCoord 4) (hflip_inv 4) fun u hu => ?_
      intro hfu
      have h1 := congrFun hu 0
      have h2 := congrFun hfu 0
      rw [hderiv u] at h1
      rw [hderiv (flipCoord 4 u)] at h2
      have hu0 : flipCoord 4 u 3 = u 3 := Function.update_of_ne (by decide) _ _
      have hu4 : flipCoord 4 u 4 = !u 4 := Function.update_self _ _ _
      rw [hu0, hu4, ha3] at h2
      rw [ha3] at h1
      rw [← h1] at h2
      revert h2
      cases a 2 <;> cases a 0 <;> cases a 4 <;> cases u 3 <;> cases u 4 <;> decide
    · have ha3f : a 3 = false := Bool.eq_false_iff.mpr ha3
      by_cases ha4 : a 4 = true
      · rw [matchProb_eq_card_div]
        refine card_filter_le_half_of_involutive _ (flipCoord 3) (hflip_inv 3) fun u hu => ?_
        intro hfu
        have h1 := congrFun hu 0
        have h2 := congrFun hfu 0
        rw [hderiv u] at h1
        rw [hderiv (flipCoord 3 u)] at h2
        have hu3 : flipCoord 3 u 3 = !u 3 := Function.update_self _ _ _
        have hu4 : flipCoord 3 u 4 = u 4 := Function.update_of_ne (by decide) _ _
        rw [hu3, hu4, ha3f, ha4] at h2
        rw [ha3f, ha4] at h1
        rw [← h1] at h2
        revert h2
        cases a 2 <;> cases a 0 <;> cases u 3 <;> cases u 4 <;> decide
      · have ha4f : a 4 = false := Bool.eq_false_iff.mpr ha4
        have hzero : matchProb (componentFun thm4Round 0) a b = 0 :=
          matchProb_eq_zero_of_const_deriv _ a b (fun _ => a 2 ^^ a 0) (fun u => by
            ext j; fin_cases j; dsimp only [Fin.zero_eta]
            rw [hderiv u, ha3f, ha4f]; simp) hnot
        linarith
  · -- Component 1: linear (`x₀`)
    have hzero : matchProb (componentFun thm4Round 1) a b = 0 :=
      matchProb_eq_zero_of_const_deriv _ a b (fun _ => a 1) (fun u => by
        ext j; fin_cases j; dsimp only [Fin.zero_eta]
        simp only [Pi.add_apply, componentFun_apply]
        change (u 1 ^^ (u 1 ^^ a 1)) = a 1
        cases u 1 <;> cases a 1 <;> rfl) hnot
    linarith
  · -- Component 2: `x₂ ⊕ (x₀ ∧ x₄)`
    have hderiv : ∀ u : BitString 6,
        (componentFun thm4Round 2 u + componentFun thm4Round 2 (u + a)) 0 =
          (((a 3 ^^ (a 1 && a 5)) ^^ (u 1 && a 5)) ^^ (a 1 && u 5)) := by
      intro u
      simp only [Pi.add_apply, componentFun_apply]
      change ((u 3 ^^ (u 1 && u 5)) ^^ ((u 3 ^^ a 3) ^^ ((u 1 ^^ a 1) && (u 5 ^^ a 5)))) =
        (((a 3 ^^ (a 1 && a 5)) ^^ (u 1 && a 5)) ^^ (a 1 && u 5))
      cases u 1 <;> cases u 3 <;> cases u 5 <;> cases a 1 <;> cases a 3 <;> cases a 5 <;> rfl
    by_cases ha1 : a 1 = true
    · rw [matchProb_eq_card_div]
      refine card_filter_le_half_of_involutive _ (flipCoord 5) (hflip_inv 5) fun u hu => ?_
      intro hfu
      have h1 := congrFun hu 0
      have h2 := congrFun hfu 0
      rw [hderiv u] at h1
      rw [hderiv (flipCoord 5 u)] at h2
      have hu1 : flipCoord 5 u 1 = u 1 := Function.update_of_ne (by decide) _ _
      have hu5 : flipCoord 5 u 5 = !u 5 := Function.update_self _ _ _
      rw [hu1, hu5, ha1] at h2
      rw [ha1] at h1
      rw [← h1] at h2
      revert h2
      cases a 3 <;> cases a 5 <;> cases u 1 <;> cases u 5 <;> decide
    · have ha1f : a 1 = false := Bool.eq_false_iff.mpr ha1
      by_cases ha5 : a 5 = true
      · rw [matchProb_eq_card_div]
        refine card_filter_le_half_of_involutive _ (flipCoord 1) (hflip_inv 1) fun u hu => ?_
        intro hfu
        have h1 := congrFun hu 0
        have h2 := congrFun hfu 0
        rw [hderiv u] at h1
        rw [hderiv (flipCoord 1 u)] at h2
        have hu1 : flipCoord 1 u 1 = !u 1 := Function.update_self _ _ _
        have hu5 : flipCoord 1 u 5 = u 5 := Function.update_of_ne (by decide) _ _
        rw [hu1, hu5, ha1f, ha5] at h2
        rw [ha1f, ha5] at h1
        rw [← h1] at h2
        revert h2
        cases a 3 <;> cases u 1 <;> cases u 5 <;> decide
      · have ha5f : a 5 = false := Bool.eq_false_iff.mpr ha5
        have hzero : matchProb (componentFun thm4Round 2) a b = 0 :=
          matchProb_eq_zero_of_const_deriv _ a b (fun _ => a 3) (fun u => by
            ext j; fin_cases j; dsimp only [Fin.zero_eta]
            rw [hderiv u, ha1f, ha5f]; simp) hnot
        linarith
  · -- Component 3: linear (`x₃`)
    have hzero : matchProb (componentFun thm4Round 3) a b = 0 :=
      matchProb_eq_zero_of_const_deriv _ a b (fun _ => a 4) (fun u => by
        ext j; fin_cases j; dsimp only [Fin.zero_eta]
        simp only [Pi.add_apply, componentFun_apply]
        change (u 4 ^^ (u 4 ^^ a 4)) = a 4
        cases u 4 <;> cases a 4 <;> rfl) hnot
    linarith
  · -- Component 4: linear (`x₄`)
    have hzero : matchProb (componentFun thm4Round 4) a b = 0 :=
      matchProb_eq_zero_of_const_deriv _ a b (fun _ => a 5) (fun u => by
        ext j; fin_cases j; dsimp only [Fin.zero_eta]
        simp only [Pi.add_apply, componentFun_apply]
        change (u 5 ^^ (u 5 ^^ a 5)) = a 5
        cases u 5 <;> cases a 5 <;> rfl) hnot
    linarith

/-- The literal forward-only parameter `Θ̄` of `counterexampleThm4Cipher` is at most `1 / 2`. -/
theorem cipherBarTheta_counterexampleThm4_le :
    cipherBarTheta counterexampleThm4Cipher ≤ 1 / 2 := by
  rw [cipherBarTheta_le_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  intro j i
  have hj : splitIndex j = 1 := by
    have := j.2
    rw [splitIndex_eq]
    omega
  have hred : counterexampleThm4Cipher.reducedPerm (splitIndex j) = thm4Round := by
    funext k
    rw [hj, IteratedBlockCipher.reducedPerm_eq, pow_one]
    rfl
  rw [hred]
  exact findStructTheta_thm4Round_comp_le i

/-- Input difference `Δx₁ = (1, 1, 0, 0, 0)` for the Theorem 4 counterexample. -/
private def ce4Dx1 : BitString 5 := fun i => decide (i = 0 ∨ i = 1)

/-- Output difference `Δx₂ = (0, 1, 0, 0, 0)` for the Theorem 4 counterexample. -/
private def ce4Dx2 : BitString 5 := fun i => decide (i = 1)

/-- Inverse component `1` of `thm4Round` has match probability `3 / 4` at `(0, Δx₂, 0)`. -/
private theorem matchProb_thm4Round_inv_comp1 :
    matchProb (componentInvFun thm4Round 1) (Fin.append (0 : BitString 1) ce4Dx2) 0 = 3 / 4 := by
  rw [matchProb_eq_card_div]
  have hpred : ∀ u : BitString 6,
      (componentInvFun thm4Round 1 u +
          componentInvFun thm4Round 1 (u + Fin.append (0 : BitString 1) ce4Dx2) = 0) ↔
        !(u 4 && u 5) = true := by
    intro u
    have heval :
        (componentInvFun thm4Round 1 u +
            componentInvFun thm4Round 1 (u + Fin.append (0 : BitString 1) ce4Dx2)) 0 =
          (((u 1 ^^ u 0) ^^ ((u 3 ^^ (u 2 && u 5)) && u 4)) ^^
            (((u 1 ^^ false) ^^ (u 0 ^^ false)) ^^
              (((u 3 ^^ false) ^^ ((u 2 ^^ true) && (u 5 ^^ false))) && (u 4 ^^ false)))) := by
      simp only [Pi.add_apply, componentInvFun_apply]
      rfl
    constructor
    · intro h
      have h0 := congrFun h 0
      rw [heval] at h0
      have h0' : (((u 1 ^^ u 0) ^^ ((u 3 ^^ (u 2 && u 5)) && u 4)) ^^
            (((u 1 ^^ false) ^^ (u 0 ^^ false)) ^^
              (((u 3 ^^ false) ^^ ((u 2 ^^ true) && (u 5 ^^ false))) && (u 4 ^^ false)))) =
          false := h0
      revert h0'
      cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> cases u 4 <;> cases u 5 <;> decide
    · intro h
      ext j; fin_cases j; dsimp only [Fin.zero_eta]
      rw [heval]
      change (((u 1 ^^ u 0) ^^ ((u 3 ^^ (u 2 && u 5)) && u 4)) ^^
            (((u 1 ^^ false) ^^ (u 0 ^^ false)) ^^
              (((u 3 ^^ false) ^^ ((u 2 ^^ true) && (u 5 ^^ false))) && (u 4 ^^ false)))) = false
      revert h
      cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> cases u 4 <;> cases u 5 <;> decide
  let e : BitString 6 ≃ BitString 4 × (Bool × Bool) :=
    { toFun := fun u => (fun i : Fin 4 => u ⟨i.1, by omega⟩, (u 4, u 5))
      invFun := fun p j =>
        if h : j.1 < 4 then p.1 ⟨j.1, h⟩
        else if j.1 = 4 then p.2.1
        else p.2.2
      left_inv := fun u => by
        ext j
        fin_cases j <;> rfl
      right_inv := fun ⟨v, b4, b5⟩ => by
        refine Prod.ext ?_ (Prod.ext rfl rfl)
        ext i; fin_cases i <;> rfl }
  have hcard :
      (univ.filter fun u : BitString 6 =>
          componentInvFun thm4Round 1 u +
            componentInvFun thm4Round 1 (u + Fin.append (0 : BitString 1) ce4Dx2) = 0).card =
        48 := by
    let T : Finset (BitString 4 × (Bool × Bool)) :=
      univ ×ˢ ({(false, false), (false, true), (true, false)} : Finset (Bool × Bool))
    have hbij :
        (univ.filter fun u : BitString 6 =>
            componentInvFun thm4Round 1 u +
              componentInvFun thm4Round 1 (u + Fin.append (0 : BitString 1) ce4Dx2) = 0).card =
          T.card := by
      refine Finset.card_bij (fun u _ => e u) ?_ ?_ ?_
      · intro u hu
        have h := (hpred u).mp (mem_filter.mp hu).2
        simp only [T, mem_product, mem_univ, true_and, mem_insert, mem_singleton, e,
          Equiv.coe_fn_mk]
        cases h4 : u 4 <;> cases h5 : u 5 <;> simp_all
      · intro u₁ _ u₂ _ heq
        exact e.injective heq
      · intro p hp
        refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
        rw [mem_filter]
        refine ⟨mem_univ _, (hpred (e.symm p)).mpr ?_⟩
        simp only [T, mem_product, mem_univ, true_and, mem_insert, mem_singleton] at hp
        rcases p with ⟨v, b4, b5⟩
        rcases hp with h | h | h <;> cases h <;> rfl
    rw [hbij, card_product, card_univ, BitString.card]
    norm_num
  rw [hcard]
  norm_num

/-- `(ce4Dx1, ce4Dx2)` is NOT an impossible differential of the 2-round cipher
`counterexampleThm4Cipher` (witnessed by `k = 0`, `x = (0, 0, 0, 1, 1)`). -/
private theorem not_isImpoDiff_counterexampleThm4 :
    ¬IsImpoDiff (fun k x => counterexampleThm4Cipher.toRoundBlockCipher.fullPerm k x)
      ce4Dx1 ce4Dx2 := by
  rw [isImpoDiff_iff]
  intro himpo
  let x : BitString 5 := fun i => decide (i = 3 ∨ i = 4)
  have hne := himpo 0 x
  have hfull : counterexampleThm4Cipher.toRoundBlockCipher.fullPerm 0 =
      (thm4Round 0) * (thm4Round 0) := by
    rw [RoundBlockCipher.fullPerm_eq, counterexampleThm4Cipher.prefixPerm_eq_reducedPerm,
      IteratedBlockCipher.reducedPerm_eq, sq]
    rfl
  rw [hfull] at hne
  apply hne
  ext i
  fin_cases i <;> decide

/-- **Counterexample to literal Theorem 4 (`main.tex:501`, `main.tex:510-511`)**:
Even on a 2-round cipher (single split `r₁ = r₂ = 1`) with `cipherBarTheta ≤ 1 / 2` and
`c = 7 > 3 / (1 - e₀) = 6`, the single-iteration distribution at `(r₁ = 1, i = 1)` strictly violates
the literal forward-only lower bound `1 - 2(2((1 + e₀)/2)^c)^{n + m + 1}`. -/
theorem theorem_4_literal_counterexample :
    cipherBarTheta counterexampleThm4Cipher ≤ 1 / 2 ∧
      (3 / (1 - (1 / 2 : ℝ)) < (7 : ℝ)) ∧
      ((findImpoDiff2IterDist counterexampleThm4Cipher.toRoundBlockCipher 7
          ⟨0, by decide⟩ ⟨1, by decide⟩).toOuterMeasure
        {S | ∀ p ∈ S,
          IsImpoDiff (fun k x => counterexampleThm4Cipher.toRoundBlockCipher.fullPerm k x)
            p.1 p.2}).toReal <
        1 - 2 * (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (1 + 5 + 1) := by
  refine ⟨cipherBarTheta_counterexampleThm4_le, by norm_num, ?_⟩
  rw [findImpoDiff2IterDist_eq]
  let j0 : Fin (2 - 1) := ⟨0, by decide⟩
  have hpref : counterexampleThm4Cipher.toRoundBlockCipher.prefixPerm
      (splitIndex j0) (splitIndex_le j0) = thm4Round := by
    funext k
    rw [counterexampleThm4Cipher.prefixPerm_eq_reducedPerm, splitIndex_eq]
    simp only [j0, Nat.zero_add, IteratedBlockCipher.reducedPerm_eq, pow_one]
    rfl
  have hsuff : counterexampleThm4Cipher.toRoundBlockCipher.suffixPerm (splitIndex j0) =
      thm4Round := by
    funext k
    rw [counterexampleThm4Cipher.suffixPerm_eq_reducedPerm (splitIndex_le j0), splitIndex_eq]
    simp only [j0, Nat.zero_add, Nat.reduceSub, IteratedBlockCipher.reducedPerm_eq, pow_one]
    rfl
  change (((findStructOutputDist
      (componentFun (counterexampleThm4Cipher.toRoundBlockCipher.prefixPerm
        (splitIndex j0) (splitIndex_le j0)) ⟨1, by decide⟩) 7).bind fun L₁ =>
      (findStructOutputDist
        (componentInvFun (counterexampleThm4Cipher.toRoundBlockCipher.suffixPerm
          (splitIndex j0)) ⟨1, by decide⟩) 7).map fun L₂ =>
        missInTheMiddlePairs L₁ L₂).toOuterMeasure _).toReal < _
  rw [hpref, hsuff]
  have h1ne : ce4Dx1 ≠ 0 := by intro h; have := congrFun h 0; exact Bool.false_ne_true this.symm
  have h2ne : ce4Dx2 ≠ 0 := by intro h; have := congrFun h 1; exact Bool.false_ne_true this.symm
  have hyne : (1 : BitString 1) ≠ (0 : BitString 1) := by
    intro h; have := congrFun h 0; exact Bool.false_ne_true this.symm
  have hle := missInTheMiddle_all_impo_prob_le
    (componentFun thm4Round 1) (componentInvFun thm4Round 1) 7
    (fun k x => counterexampleThm4Cipher.toRoundBlockCipher.fullPerm k x)
    ce4Dx1 ce4Dx2 (1 : BitString 1) 0 h1ne h2ne hyne not_isImpoDiff_counterexampleThm4
  have hm1 : matchProb (componentFun thm4Round 1) (Fin.append (0 : BitString 1) ce4Dx1)
      (1 : BitString 1) = 1 := by
    rw [matchProb_eq_one_iff, mem_linearStructureSpace_iff]
    intro u
    ext j; fin_cases j; dsimp only [Fin.zero_eta]
    simp only [Pi.add_apply, componentFun_apply]
    change ((u 1 ^^ true) ^^ u 1) = true
    cases u 1 <;> rfl
  have hm2 := matchProb_thm4Round_inv_comp1
  rw [hm1, hm2] at hle
  calc _ ≤ 1 - ((1 + 1) / 2) ^ (7 * (1 + 5 + 1)) * ((1 + 3 / 4) / 2) ^ (7 * (1 + 5 + 1)) := hle
    _ < 1 - 2 * (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (1 + 5 + 1) := by norm_num

/-- **Full-algorithm corollary of the Theorem 4 counterexample**: the full output distribution
`findImpoDiff2AllDist` of Algorithm `FindImpoDiff2` on `counterexampleThm4Cipher` also strictly
violates the literal forward-only bound `1 - 2(2((1 + e₀)/2)^c)^{n + m + 1}`. -/
theorem theorem_4_all_literal_counterexample :
    ((findImpoDiff2AllDist counterexampleThm4Cipher.toRoundBlockCipher 7).toOuterMeasure
      {S | ∀ p ∈ S,
        IsImpoDiff (fun k x => counterexampleThm4Cipher.toRoundBlockCipher.fullPerm k x)
          p.1 p.2}).toReal <
      1 - 2 * (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (1 + 5 + 1) := by
  let E := counterexampleThm4Cipher.toRoundBlockCipher
  let Good : Set (Set (BitString 5 × BitString 5)) :=
    {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}
  let p₀ : Fin 1 × Fin 5 := (⟨0, by decide⟩, ⟨1, by decide⟩)
  let π := PMF.pi (fun p : Fin 1 × Fin 5 => findImpoDiff2IterDist E 7 p.1 p.2)
  have hle_iter :
      ((findImpoDiff2AllDist E 7).toOuterMeasure Good).toReal ≤
        ((findImpoDiff2IterDist E 7 p₀.1 p₀.2).toOuterMeasure Good).toReal := by
    rw [findImpoDiff2AllDist_eq]
    have hmap1 :
        ((π.map fun outs => ⋃ p : Fin 1 × Fin 5, outs p).toOuterMeasure Good).toReal =
          (π.toOuterMeasure {outs | ∀ p : Fin 1 × Fin 5, outs p ∈ Good}).toReal := by
      classical
      congr 1
      rw [PMF.toOuterMeasure_eq_tsum_mul_indicator, PMF.toOuterMeasure_eq_tsum_mul_indicator]
      simp_rw [PMF.map_apply]
      calc ∑' S, (∑' outs, if S = ⋃ p, outs p then π outs else 0) * Good.indicator 1 S
          = ∑' S, ∑' outs, (if S = ⋃ p, outs p then π outs else 0) * Good.indicator 1 S := by
              refine tsum_congr fun S => (ENNReal.tsum_mul_right ..).symm
        _ = ∑' outs, ∑' S, (if S = ⋃ p, outs p then π outs else 0) * Good.indicator 1 S :=
              tsum_comm
        _ = ∑' outs, π outs * ({outs | ∀ p, outs p ∈ Good} : Set _).indicator 1 outs := by
              refine tsum_congr fun outs => ?_
              rw [tsum_eq_single (⋃ p, outs p)]
              · simp only [↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq, Good,
                  Set.mem_iUnion, forall_exists_index, Pi.one_apply]
                congr 1
                exact if_congr ⟨fun h p x hx => h x p hx, fun h x p hx => h p x hx⟩ rfl rfl
              · intro S hS; simp [hS]
    have hmap2 :
        ((findImpoDiff2IterDist E 7 p₀.1 p₀.2).toOuterMeasure Good).toReal =
          (π.toOuterMeasure {outs | outs p₀ ∈ Good}).toReal := by
      have heval : π.map (fun outs => outs p₀) = findImpoDiff2IterDist E 7 p₀.1 p₀.2 :=
        PMF.pi_map_eval (fun p : Fin 1 × Fin 5 => findImpoDiff2IterDist E 7 p.1 p.2) p₀
      rw [← heval]
      classical
      congr 1
      rw [PMF.toOuterMeasure_eq_tsum_mul_indicator, PMF.toOuterMeasure_eq_tsum_mul_indicator]
      simp_rw [PMF.map_apply]
      calc ∑' S, (∑' outs, if S = outs p₀ then π outs else 0) * Good.indicator 1 S
          = ∑' S, ∑' outs, (if S = outs p₀ then π outs else 0) * Good.indicator 1 S := by
              refine tsum_congr fun S => (ENNReal.tsum_mul_right ..).symm
        _ = ∑' outs, ∑' S, (if S = outs p₀ then π outs else 0) * Good.indicator 1 S := tsum_comm
        _ = ∑' outs, π outs * ({outs | outs p₀ ∈ Good} : Set _).indicator 1 outs := by
              refine tsum_congr fun outs => ?_
              rw [tsum_eq_single (outs p₀)]
              · simp only [↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
              · intro S hS; simp [hS]
    rw [hmap1, hmap2]
    exact ENNReal.toReal_mono (pmf_toOuterMeasure_ne_top π _)
      (π.toOuterMeasure.mono fun outs h => h p₀)
  exact lt_of_le_of_lt hle_iter theorem_4_literal_counterexample.2.2

/-! ### Counterexample 2: Simultaneous All-Splits Bound for Theorem 3 (`main.tex:359-361`) -/

/-- The 3-bit, 1-key-bit Toffoli involution round permutation
`E_k(x₀, x₁, x₂) = (x₀ ⊕ (x₁ ∧ x₂) ⊕ k₀, x₁, x₂)`. -/
def toffoliRound (k : BitString 1) : Equiv.Perm (BitString 3) where
  toFun x i :=
    match i with
    | ⟨0, _⟩ => (x 0 ^^ (x 1 && x 2)) ^^ k 0
    | ⟨1, _⟩ => x 1
    | ⟨2, _⟩ => x 2
  invFun x i :=
    match i with
    | ⟨0, _⟩ => (x 0 ^^ (x 1 && x 2)) ^^ k 0
    | ⟨1, _⟩ => x 1
    | ⟨2, _⟩ => x 2
  left_inv x := by
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases k 0 <;> rfl
  right_inv x := by
    ext i
    fin_cases i <;>
      simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases k 0 <;> rfl

/-- `toffoliRound k` is an involution for every key `k`. -/
theorem toffoliRound_mul_self (k : BitString 1) :
    toffoliRound k * toffoliRound k = 1 := by
  ext x i
  exact congrFun ((toffoliRound k).left_inv x) i

/-- `toffoliRound k` equals its own inverse. -/
theorem toffoliRound_symm (k : BitString 1) : (toffoliRound k).symm = toffoliRound k := by rfl

/-- The `2K`-round Toffoli involution cipher on 3-bit blocks with 1-bit key. -/
def involutionCipher3 (K : ℕ) : IteratedBlockCipher 1 3 (2 * K) :=
  ⟨toffoliRound⟩

/-- Powers of `toffoliRound k` depend only on parity of the exponent. -/
private theorem toffoliRound_pow (k : BitString 1) :
    ∀ t : ℕ, (toffoliRound k) ^ t = if t % 2 = 0 then 1 else toffoliRound k
  | 0 => by simp
  | t + 1 => by
    rw [pow_succ, toffoliRound_pow k t]
    by_cases h : t % 2 = 0
    · have h' : (t + 1) % 2 ≠ 0 := by omega
      simp [h, h']
    · have h' : (t + 1) % 2 = 0 := by omega
      simp [h, h', toffoliRound_mul_self]

/-- Full-block `findStructTheta` of `toffoliRound` is at most `1 / 2`. -/
theorem findStructTheta_toffoliRound_le :
    findStructTheta (keyedPermAsFun toffoliRound) ≤ 1 / 2 := by
  rw [findStructTheta_le_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  intro ⟨a, b⟩ hnot
  let flipCoord : Fin 4 → BitString 4 → BitString 4 := fun idx u => Function.update u idx (!u idx)
  have hflip_inv : ∀ idx : Fin 4, Function.Involutive (flipCoord idx) := by
    intro idx u
    ext j
    by_cases hj : j = idx
    · subst hj; simp [flipCoord]
    · simp [flipCoord, Function.update_of_ne hj]
  have hderiv0 : ∀ u : BitString 4,
      (keyedPermAsFun toffoliRound u + keyedPermAsFun toffoliRound (u + a)) 0 =
        ((((a 1 ^^ a 0) ^^ (a 2 && a 3)) ^^ (u 2 && a 3)) ^^ (a 2 && u 3)) := by
    intro u
    simp only [Pi.add_apply, keyedPermAsFun_apply]
    change (((u 1 ^^ (u 2 && u 3)) ^^ u 0) ^^
        (((u 1 ^^ a 1) ^^ ((u 2 ^^ a 2) && (u 3 ^^ a 3))) ^^ (u 0 ^^ a 0))) =
      ((((a 1 ^^ a 0) ^^ (a 2 && a 3)) ^^ (u 2 && a 3)) ^^ (a 2 && u 3))
    cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;>
      cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl
  by_cases ha2 : a 2 = true
  · rw [matchProb_eq_card_div]
    refine card_filter_le_half_of_involutive _ (flipCoord 3) (hflip_inv 3) fun u hu => ?_
    intro hfu
    have h1 := congrFun hu 0
    have h2 := congrFun hfu 0
    rw [hderiv0 u] at h1
    rw [hderiv0 (flipCoord 3 u)] at h2
    have hu2 : flipCoord 3 u 2 = u 2 := Function.update_of_ne (by decide) _ _
    have hu3 : flipCoord 3 u 3 = !u 3 := Function.update_self _ _ _
    rw [hu2, hu3, ha2] at h2
    rw [ha2] at h1
    rw [← h1] at h2
    revert h2
    cases a 0 <;> cases a 1 <;> cases a 3 <;> cases u 2 <;> cases u 3 <;> decide
  · have ha2f : a 2 = false := Bool.eq_false_iff.mpr ha2
    by_cases ha3 : a 3 = true
    · rw [matchProb_eq_card_div]
      refine card_filter_le_half_of_involutive _ (flipCoord 2) (hflip_inv 2) fun u hu => ?_
      intro hfu
      have h1 := congrFun hu 0
      have h2 := congrFun hfu 0
      rw [hderiv0 u] at h1
      rw [hderiv0 (flipCoord 2 u)] at h2
      have hu2 : flipCoord 2 u 2 = !u 2 := Function.update_self _ _ _
      have hu3 : flipCoord 2 u 3 = u 3 := Function.update_of_ne (by decide) _ _
      rw [hu2, hu3, ha2f, ha3] at h2
      rw [ha2f, ha3] at h1
      rw [← h1] at h2
      revert h2
      cases a 0 <;> cases a 1 <;> cases u 2 <;> cases u 3 <;> decide
    · have ha3f : a 3 = false := Bool.eq_false_iff.mpr ha3
      let c : BitString 3 := fun j =>
        match j with
        | ⟨0, _⟩ => a 1 ^^ a 0
        | ⟨1, _⟩ => a 2
        | ⟨2, _⟩ => a 3
      have hzero : matchProb (keyedPermAsFun toffoliRound) a b = 0 :=
        matchProb_eq_zero_of_const_deriv _ a b c (fun u => by
          ext j
          fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
          · rw [hderiv0 u, ha2f, ha3f]; simp [c]
          · simp only [Pi.add_apply, keyedPermAsFun_apply]
            change (u 2 ^^ (u 2 ^^ a 2)) = a 2
            cases u 2 <;> cases a 2 <;> rfl
          · simp only [Pi.add_apply, keyedPermAsFun_apply]
            change (u 3 ^^ (u 3 ^^ a 3)) = a 3
            cases u 3 <;> cases a 3 <;> rfl) hnot
      linarith

/-- For every `K : ℕ`, `cipherTheta (involutionCipher3 K) ≤ 1 / 2`. -/
theorem cipherTheta_involutionCipher3_le (K : ℕ) :
    cipherTheta (involutionCipher3 K) ≤ 1 / 2 := by
  rw [cipherTheta_le_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  intro j
  have hred : (involutionCipher3 K).reducedPerm (splitIndex j) =
      if splitIndex j % 2 = 0 then (fun _ => 1) else toffoliRound := by
    funext k
    rw [IteratedBlockCipher.reducedPerm_eq]
    change (toffoliRound k) ^ splitIndex j = _
    rw [toffoliRound_pow]
    split_ifs <;> rfl
  rw [hred]
  split_ifs
  · rw [findStructTheta_le_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro ⟨a, b⟩ hnot
    have hzero : matchProb (keyedPermAsFun (fun _ : BitString 1 => (1 : Equiv.Perm (BitString 3))))
        a b = 0 :=
      matchProb_eq_zero_of_const_deriv _ a b (sndBits a) (fun u => by
        ext i
        simp only [Pi.add_apply, keyedPermAsFun_apply, Equiv.Perm.one_apply]
        change (sndBits u i ^^ (sndBits u i ^^ sndBits a i)) = sndBits a i
        cases sndBits u i <;> cases sndBits a i <;> rfl) hnot
    linarith
  · exact findStructTheta_toffoliRound_le

/-- Input/output difference `(0, 1, 0)` for the Theorem 3 all-splits counterexample and witness. -/
def ce3Dx : BitString 3 := fun i => decide (i = 1)

/-- Intermediate difference `(1, 1, 0)` for the Theorem 3 all-splits counterexample. -/
private def ce3Dy2 : BitString 3 := fun i => decide (i = 0 ∨ i = 1)

/-- For `toffoliRound`, `matchProb` at `((0, (0, 1, 0)), (0, 1, 0))` equals `1 / 2`. -/
private theorem matchProb_toffoliRound_ce3_1 :
    matchProb (keyedPermAsFun toffoliRound) (Fin.append (0 : BitString 1) ce3Dx) ce3Dx = 1 / 2 := by
  rw [matchProb_eq_card_div]
  let σ : BitString 4 → BitString 4 := fun u => Function.update u 3 (!u 3)
  have hinv : Function.Involutive σ := by
    intro u; ext j; by_cases hj : j = 3
    · subst hj; simp [σ]
    · simp [σ, Function.update_of_ne hj]
  have hchar : ∀ u : BitString 4,
      (keyedPermAsFun toffoliRound u +
          keyedPermAsFun toffoliRound (u + Fin.append (0 : BitString 1) ce3Dx) = ce3Dx) ↔
        u 3 = false := by
    intro u
    have heval0 :
        (keyedPermAsFun toffoliRound u +
            keyedPermAsFun toffoliRound (u + Fin.append (0 : BitString 1) ce3Dx)) 0 =
          (((u 1 ^^ (u 2 && u 3)) ^^ u 0) ^^
            (((u 1 ^^ false) ^^ ((u 2 ^^ true) && (u 3 ^^ false))) ^^ (u 0 ^^ false))) := by
      simp only [Pi.add_apply, keyedPermAsFun_apply]
      rfl
    constructor
    · intro h
      have h0 := congrFun h 0
      rw [heval0] at h0
      have h0' : (((u 1 ^^ (u 2 && u 3)) ^^ u 0) ^^
          (((u 1 ^^ false) ^^ ((u 2 ^^ true) && (u 3 ^^ false))) ^^ (u 0 ^^ false))) = false := h0
      revert h0'
      cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> decide
    · intro hu3
      ext j
      fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [heval0, hu3]
        change (((u 1 ^^ (u 2 && false)) ^^ u 0) ^^
            (((u 1 ^^ false) ^^ ((u 2 ^^ true) && (false ^^ false))) ^^ (u 0 ^^ false))) = false
        cases u 0 <;> cases u 1 <;> cases u 2 <;> rfl
      · simp only [Pi.add_apply, keyedPermAsFun_apply]
        change (u 2 ^^ (u 2 ^^ true)) = true
        cases u 2 <;> rfl
      · simp only [Pi.add_apply, keyedPermAsFun_apply]
        change (u 3 ^^ (u 3 ^^ false)) = false
        cases u 3 <;> rfl
  refine card_filter_eq_half_of_involutive _ σ hinv fun u => ?_
  rw [hchar (σ u), hchar u]
  simp only [σ, Function.update_self]
  cases u 3 <;> decide

/-- For `toffoliRound`, `matchProb` at `((0, (0, 1, 0)), (1, 1, 0))` equals `1 / 2`. -/
private theorem matchProb_toffoliRound_ce3_2 :
    matchProb (keyedPermInvAsFun toffoliRound) (Fin.append (0 : BitString 1) ce3Dx) ce3Dy2 =
      1 / 2 := by
  rw [keyedPermInvAsFun_eq]
  have hsymm : (fun k => (toffoliRound k).symm) = toffoliRound := funext toffoliRound_symm
  rw [hsymm, matchProb_eq_card_div]
  let σ : BitString 4 → BitString 4 := fun u => Function.update u 3 (!u 3)
  have hinv : Function.Involutive σ := by
    intro u; ext j; by_cases hj : j = 3
    · subst hj; simp [σ]
    · simp [σ, Function.update_of_ne hj]
  have hchar : ∀ u : BitString 4,
      (keyedPermAsFun toffoliRound u +
          keyedPermAsFun toffoliRound (u + Fin.append (0 : BitString 1) ce3Dx) = ce3Dy2) ↔
        u 3 = true := by
    intro u
    have heval0 :
        (keyedPermAsFun toffoliRound u +
            keyedPermAsFun toffoliRound (u + Fin.append (0 : BitString 1) ce3Dx)) 0 =
          (((u 1 ^^ (u 2 && u 3)) ^^ u 0) ^^
            (((u 1 ^^ false) ^^ ((u 2 ^^ true) && (u 3 ^^ false))) ^^ (u 0 ^^ false))) := by
      simp only [Pi.add_apply, keyedPermAsFun_apply]
      rfl
    constructor
    · intro h
      have h0 := congrFun h 0
      rw [heval0] at h0
      have h0' : (((u 1 ^^ (u 2 && u 3)) ^^ u 0) ^^
          (((u 1 ^^ false) ^^ ((u 2 ^^ true) && (u 3 ^^ false))) ^^ (u 0 ^^ false))) = true := h0
      revert h0'
      cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> decide
    · intro hu3
      ext j
      fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
      · rw [heval0, hu3]
        change (((u 1 ^^ (u 2 && true)) ^^ u 0) ^^
            (((u 1 ^^ false) ^^ ((u 2 ^^ true) && (true ^^ false))) ^^ (u 0 ^^ false))) = true
        cases u 0 <;> cases u 1 <;> cases u 2 <;> rfl
      · simp only [Pi.add_apply, keyedPermAsFun_apply]
        change (u 2 ^^ (u 2 ^^ true)) = true
        cases u 2 <;> rfl
      · simp only [Pi.add_apply, keyedPermAsFun_apply]
        change (u 3 ^^ (u 3 ^^ false)) = false
        cases u 3 <;> rfl
  refine card_filter_eq_half_of_involutive _ σ hinv fun u => ?_
  rw [hchar (σ u), hchar u]
  simp only [σ, Function.update_self]
  cases u 3 <;> decide

/-- **Counterexample to an unscaled simultaneous all-splits Theorem 3 bound (`main.tex:359-361`)**:
There exists an iterated block cipher `E` (`m = 1`, `n = 3`, `r = 2K ≥ 2`) with
`cipherTheta E ≤ 1 / 2` and `c = 7 > 3 / (1 - 1 / 2) = 6` such that the simultaneous soundness
probability of `findImpoDiffAllDist E.toRoundBlockCipher 7` is strictly smaller than the
unscaled single-split expression `1 - 2(2((1 + 1 / 2)/2)^7)^{2 * 3 + 1}`. This confirms that the
factor `(r - 1)` in `theorem_3_findImpoDiff_all_splits` cannot be omitted when quantifying over all
`r - 1` splits simultaneously. -/
theorem theorem_3_all_splits_counterexample :
    ∃ (r : ℕ) (_ : 2 ≤ r) (E : IteratedBlockCipher 1 3 r),
      cipherTheta E ≤ 1 / 2 ∧
        (3 / (1 - (1 / 2 : ℝ)) < (7 : ℝ)) ∧
        ((findImpoDiffAllDist E.toRoundBlockCipher 7).toOuterMeasure
          {S | ∀ p ∈ S,
            IsImpoDiff (fun k x => E.toRoundBlockCipher.fullPerm k x) p.1 p.2}).toReal <
          1 - 2 * (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (2 * 3 + 1) := by
  let q : ℝ := 1 - ((1 + (1 / 2 : ℝ)) / 2) ^ (7 * (1 + 3 + 3)) *
      ((1 + (1 / 2 : ℝ)) / 2) ^ (7 * (1 + 3 + 3))
  have hq_nonneg : 0 ≤ q := by norm_num [q]
  have hq_lt_one : q < 1 := by norm_num [q]
  have hrhs_pos : 0 < 1 - 2 * (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (2 * 3 + 1) := by norm_num
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one hrhs_pos hq_lt_one
  let K := K₀ + 1
  have hqK : q ^ K < 1 - 2 * (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (2 * 3 + 1) := by
    have hle : q ^ K ≤ q ^ K₀ :=
      pow_le_pow_of_le_one hq_nonneg (le_of_lt hq_lt_one) (Nat.le_succ K₀)
    exact lt_of_le_of_lt hle hK₀
  refine ⟨2 * K, by omega, involutionCipher3 K, cipherTheta_involutionCipher3_le K, by norm_num, ?_⟩
  let E := (involutionCipher3 K).toRoundBlockCipher
  have hfull : ∀ k, E.fullPerm k = 1 := by
    intro k
    rw [RoundBlockCipher.fullPerm_eq, (involutionCipher3 K).prefixPerm_eq_reducedPerm,
      IteratedBlockCipher.reducedPerm_eq]
    change (toffoliRound k) ^ (2 * K) = 1
    rw [toffoliRound_pow]
    have hev : (2 * K) % 2 = 0 := Nat.mul_mod_right 2 K
    simp [hev]
  have hnotImpo : ¬IsImpoDiff (fun k x => E.fullPerm k x) ce3Dx ce3Dx := by
    rw [isImpoDiff_iff]
    intro himpo
    have h0 := himpo 0 0
    rw [hfull 0] at h0
    apply h0
    ext i
    simp [ce3Dx]
  let Good : Set (Set (BitString 3 × BitString 3)) :=
    {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}
  have hprod_eq :
      (findImpoDiffAllDist E 7).toOuterMeasure Good =
        ∏ j : Fin (2 * K - 1), (findImpoDiffSplitDist E 7 j).toOuterMeasure Good := by
    rw [findImpoDiffAllDist_eq]
    let π := PMF.piFin (fun j : Fin (2 * K - 1) => findImpoDiffSplitDist E 7 j)
    have hmap :
        (π.map fun outs => ⋃ j : Fin (2 * K - 1), outs j).toOuterMeasure Good =
          π.toOuterMeasure {outs | ∀ j : Fin (2 * K - 1), outs j ∈ Good} := by
      classical
      rw [PMF.toOuterMeasure_eq_tsum_mul_indicator, PMF.toOuterMeasure_eq_tsum_mul_indicator]
      simp_rw [PMF.map_apply]
      calc ∑' S, (∑' outs, if S = ⋃ j, outs j then π outs else 0) * Good.indicator 1 S
          = ∑' S, ∑' outs, (if S = ⋃ j, outs j then π outs else 0) * Good.indicator 1 S := by
              refine tsum_congr fun S => (ENNReal.tsum_mul_right ..).symm
        _ = ∑' outs, ∑' S, (if S = ⋃ j, outs j then π outs else 0) * Good.indicator 1 S :=
              tsum_comm
        _ = ∑' outs, π outs * ({outs | ∀ j, outs j ∈ Good} : Set _).indicator 1 outs := by
              refine tsum_congr fun outs => ?_
              rw [tsum_eq_single (⋃ j, outs j)]
              · simp only [↓reduceIte, Set.indicator_apply, Set.mem_ofPred_eq, Good,
                  Set.mem_iUnion, forall_exists_index, Pi.one_apply]
                congr 1
                exact if_congr ⟨fun h j x hx => h x j hx, fun h x j hx => h j x hx⟩ rfl rfl
              · intro S hS; simp [hS]
    rw [hmap, PMF.toOuterMeasure_piFin_forall]
  have hreal_eq :
      ((findImpoDiffAllDist E 7).toOuterMeasure Good).toReal =
        ∏ j : Fin (2 * K - 1), ((findImpoDiffSplitDist E 7 j).toOuterMeasure Good).toReal := by
    rw [hprod_eq, ENNReal.toReal_prod]
  let odds : Finset (Fin (2 * K - 1)) :=
    univ.image fun s : Fin K => (⟨2 * s.1, by omega⟩ : Fin (2 * K - 1))
  have hcard_odds : odds.card = K := by
    rw [card_image_of_injective]
    · simp
    · intro a b hab
      simp only [Fin.mk.injEq] at hab
      exact Fin.ext (by omega)
  have hfactor_le_one : ∀ j : Fin (2 * K - 1),
      ((findImpoDiffSplitDist E 7 j).toOuterMeasure Good).toReal ≤ 1 := fun j =>
    pmf_toOuterMeasure_toReal_le_one _ _
  have hfactor_nonneg : ∀ j : Fin (2 * K - 1),
      0 ≤ ((findImpoDiffSplitDist E 7 j).toOuterMeasure Good).toReal := fun _ =>
    ENNReal.toReal_nonneg
  have hodd_bound : ∀ j ∈ odds,
      ((findImpoDiffSplitDist E 7 j).toOuterMeasure Good).toReal ≤ q := by
    intro j hj
    rcases mem_image.mp hj with ⟨s, _, rfl⟩
    have hidx_val : (⟨2 * s.1, by omega⟩ : Fin (2 * K - 1)).1 = 2 * s.1 := rfl
    have hsplit_odd : splitIndex (⟨2 * s.1, by omega⟩ : Fin (2 * K - 1)) % 2 ≠ 0 := by
      rw [splitIndex_eq, hidx_val]; omega
    have hrem_odd : (2 * K - splitIndex (⟨2 * s.1, by omega⟩ : Fin (2 * K - 1))) % 2 ≠ 0 := by
      rw [splitIndex_eq, hidx_val]; omega
    have hpref : E.prefixPerm (splitIndex (⟨2 * s.1, by omega⟩ : Fin (2 * K - 1)))
        (splitIndex_le _) = toffoliRound := by
      funext k
      rw [(involutionCipher3 K).prefixPerm_eq_reducedPerm, IteratedBlockCipher.reducedPerm_eq]
      change (toffoliRound k) ^ _ = toffoliRound k
      rw [toffoliRound_pow]
      simp [hsplit_odd]
    have hsuff : E.suffixPerm (splitIndex (⟨2 * s.1, by omega⟩ : Fin (2 * K - 1))) =
        toffoliRound := by
      funext k
      rw [(involutionCipher3 K).suffixPerm_eq_reducedPerm (splitIndex_le _),
        IteratedBlockCipher.reducedPerm_eq]
      change (toffoliRound k) ^ _ = toffoliRound k
      rw [toffoliRound_pow]
      simp [hrem_odd]
    rw [findImpoDiffSplitDist_eq, hpref, hsuff]
    have h1ne : ce3Dx ≠ 0 := by intro h; have := congrFun h 1; exact Bool.false_ne_true this.symm
    have hyne : ce3Dx ≠ ce3Dy2 := by
      intro h; have := congrFun h 0; exact Bool.false_ne_true this
    have hle := missInTheMiddle_all_impo_prob_le
      (keyedPermAsFun toffoliRound) (keyedPermInvAsFun toffoliRound) 7
      (fun k x => E.fullPerm k x) ce3Dx ce3Dx ce3Dx ce3Dy2 h1ne h1ne hyne hnotImpo
    rw [matchProb_toffoliRound_ce3_1, matchProb_toffoliRound_ce3_2] at hle
    exact hle
  have hprod_le_odds :
      ∏ j : Fin (2 * K - 1), ((findImpoDiffSplitDist E 7 j).toOuterMeasure Good).toReal ≤
        ∏ j ∈ odds, ((findImpoDiffSplitDist E 7 j).toOuterMeasure Good).toReal := by
    rw [← Finset.prod_mul_prod_compl odds]
    exact mul_le_of_le_one_right
      (Finset.prod_nonneg fun j _ => hfactor_nonneg j)
      (real_prod_le_one oddsᶜ _ (fun j _ => hfactor_nonneg j) (fun j _ => hfactor_le_one j))
  have hodds_le_pow :
      ∏ j ∈ odds, ((findImpoDiffSplitDist E 7 j).toOuterMeasure Good).toReal ≤ q ^ K :=
    (real_prod_le_pow odds _ q (fun j _ => hfactor_nonneg j) hodd_bound).trans_eq
      (congrArg (q ^ ·) hcard_odds)
  rw [hreal_eq]
  exact lt_of_le_of_lt (hprod_le_odds.trans hodds_le_pow) hqK

/-! ### Unconditional Non-Degenerate Joint-Hypothesis Witnesses (Theorems 1–4) -/

/-- A concrete 3-bit nonlinear periodic function `F(x₀, x₁, x₂) = (x₀ ∧ x₁, 0, 0)` with period
`s = (0, 0, 1) ≠ 0` and exact `simonEpsilon F s = 1 / 2 < 1` (witnessing Theorem 1 strictly beyond
exact Simon's promise). -/
def simonRelaxedWitnessFun (x : BitString 3) : BitString 3 :=
  fun i => if i = 0 then x 0 && x 1 else false

/-- Nontrivial period `s = (0, 0, 1)` for `simonRelaxedWitnessFun`. -/
def simonRelaxedWitnessPeriod : BitString 3 :=
  fun i => decide (i = 2)

/-- **Unconditional non-degenerate witness for Theorem 1 (`theorem_1_simon_relaxed`)**:
`simonRelaxedWitnessFun` has nontrivial period `s = (0, 0, 1) ≠ 0`, `simonEpsilon ≤ 1 / 2 < 1`,
and strictly positive Theorem 1 success probability at `c = 7`. -/
theorem witness_theorem_1_simon_relaxed :
    simonRelaxedWitnessPeriod ≠ 0 ∧
      IsPeriod simonRelaxedWitnessFun simonRelaxedWitnessPeriod ∧
      simonEpsilon simonRelaxedWitnessFun simonRelaxedWitnessPeriod ≤ 1 / 2 ∧
      0 < 1 - (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ 3 ∧
      1 - (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ 3 ≤
        ((simonOutputDist simonRelaxedWitnessFun (7 * 3)).toOuterMeasure
          {L : AddSubgroup (BitString 3) |
            (L : Set (BitString 3)) = {0, simonRelaxedWitnessPeriod}}).toReal := by
  have hs0 : simonRelaxedWitnessPeriod ≠ 0 := by
    intro h; have := congrFun h 2; exact Bool.false_ne_true this.symm
  have hper : IsPeriod simonRelaxedWitnessFun simonRelaxedWitnessPeriod := by
    rw [isPeriod_iff]
    intro x
    ext j; fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · change ((x 0 ^^ false) && (x 1 ^^ false)) = (x 0 && x 1)
      simp
    · rfl
    · rfl
  have heps : simonEpsilon simonRelaxedWitnessFun simonRelaxedWitnessPeriod ≤ 1 / 2 := by
    rw [simonEpsilon_le_iff _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro t ht0 hts
    have h01 : t 0 = true ∨ t 1 = true := by
      by_contra hboth
      push Not at hboth
      rcases hboth with ⟨h0, h1⟩
      have h0f : t 0 = false := Bool.eq_false_iff.mpr h0
      have h1f : t 1 = false := Bool.eq_false_iff.mpr h1
      cases h2 : t 2
      · apply ht0; ext i; fin_cases i <;> simp [h0f, h1f, h2] <;> rfl
      · apply hts; ext i; fin_cases i <;> simp [simonRelaxedWitnessPeriod, h0f, h1f, h2]
    rw [matchProb_eq_card_div]
    rcases h01 with ht0t | ht1t
    · let σ : BitString 3 → BitString 3 := fun x => Function.update x 1 (!x 1)
      have hinv : Function.Involutive σ := by
        intro x; ext i; by_cases hi : i = 1
        · subst hi; simp [σ]
        · simp [σ, Function.update_of_ne hi]
      refine card_filter_le_half_of_involutive _ σ hinv fun x hx => ?_
      intro hfx
      have h1 := congrFun hx 0
      have h2 := congrFun hfx 0
      change ((x 0 && x 1) ^^ ((x 0 ^^ t 0) && (x 1 ^^ t 1))) = false at h1
      change ((x 0 && !x 1) ^^ ((x 0 ^^ t 0) && (!x 1 ^^ t 1))) = false at h2
      rw [ht0t] at h1 h2
      revert h1 h2
      cases x 0 <;> cases x 1 <;> cases t 1 <;> decide
    · let σ : BitString 3 → BitString 3 := fun x => Function.update x 0 (!x 0)
      have hinv : Function.Involutive σ := by
        intro x; ext i; by_cases hi : i = 0
        · subst hi; simp [σ]
        · simp [σ, Function.update_of_ne hi]
      refine card_filter_le_half_of_involutive _ σ hinv fun x hx => ?_
      intro hfx
      have h1 := congrFun hx 0
      have h2 := congrFun hfx 0
      change ((x 0 && x 1) ^^ ((x 0 ^^ t 0) && (x 1 ^^ t 1))) = false at h1
      change ((!x 0 && x 1) ^^ ((!x 0 ^^ t 0) && (x 1 ^^ t 1))) = false at h2
      rw [ht1t] at h1 h2
      revert h1 h2
      cases x 0 <;> cases x 1 <;> cases t 0 <;> decide
  have hprob := theorem_1_simon_relaxed simonRelaxedWitnessFun simonRelaxedWitnessPeriod
    hper (1 / 2) heps 7
  exact ⟨hs0, hper, heps, by norm_num, hprob⟩

/-- **Unconditional non-degenerate witness for Theorem 2 (`theorem_2_findStruct_prob`)**:
`keyedPermAsFun toffoliRound : BitString 4 → BitString 3` has nontrivial linear structure space
(neither `⊥` nor `⊤`), `findStructTheta ≤ 1 / 2 < 1`, and strictly positive Theorem 2 success
probability at `c = 7`. -/
theorem witness_theorem_2_findStruct :
    let F := keyedPermAsFun toffoliRound
    let e₀ : ℝ := 1 / 2
    ((Fin.append (0 : BitString 1) (fun i : Fin 3 => decide (i = 0)),
        fun i : Fin 3 => decide (i = 0)) ∈ linearStructureSpace F) ∧
      ((Fin.append (0 : BitString 1) ce3Dx, ce3Dx) ∉ linearStructureSpace F) ∧
      findStructTheta F ≤ e₀ ∧
      0 < 1 - (2 * ((1 + e₀) / 2) ^ 7) ^ (4 + 3) ∧
      1 - (2 * ((1 + e₀) / 2) ^ 7) ^ (4 + 3) ≤
        ((findStructOutputDist F 7).toOuterMeasure {L | L = linearStructureSpace F}).toReal := by
  refine ⟨?_, ?_, findStructTheta_toffoliRound_le, by norm_num, ?_⟩
  · rw [mem_linearStructureSpace_iff]
    intro u
    ext j
    fin_cases j <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
    · simp only [Pi.add_apply, keyedPermAsFun_apply]
      change ((((u 1 ^^ true) ^^ ((u 2 ^^ false) && (u 3 ^^ false))) ^^ (u 0 ^^ false)) ^^
          ((u 1 ^^ (u 2 && u 3)) ^^ u 0)) = true
      cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;> rfl
    · simp only [Pi.add_apply, keyedPermAsFun_apply]
      change ((u 2 ^^ false) ^^ u 2) = false
      cases u 2 <;> rfl
    · simp only [Pi.add_apply, keyedPermAsFun_apply]
      change ((u 3 ^^ false) ^^ u 3) = false
      cases u 3 <;> rfl
  · intro hmem
    have h1 := (matchProb_eq_one_iff _ _ _).mpr hmem
    have hhalf := matchProb_toffoliRound_ce3_1
    linarith
  · exact theorem_2_findStruct_prob (keyedPermAsFun toffoliRound) (e₀ := 1 / 2)
      findStructTheta_toffoliRound_le 7

/-- **Unconditional non-degenerate witness for Theorem 3 (`theorem_3_findImpoDiff_all_splits`)**:
The 2-round, 3-bit, 1-key-bit nonlinear cipher `involutionCipher3 1` has `cipherTheta ≤ 1 / 2 < 1`,
a genuine impossible differential `((1, 0, 0), (0, 1, 0))`, and strictly positive Theorem 3
soundness probability at `c = 7`. -/
theorem witness_theorem_3_findImpoDiff :
    let E := involutionCipher3 1
    let α : BitString 3 := fun i => decide (i = 0)
    let β : BitString 3 := fun i => decide (i = 1)
    α ≠ 0 ∧ β ≠ 0 ∧
      IsImpoDiff (fun k x => E.toRoundBlockCipher.fullPerm k x) α β ∧
      cipherTheta E ≤ 1 / 2 ∧
      0 < 1 - 2 * ((2 - 1 : ℕ) : ℝ) * (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (2 * 3 + 1) ∧
      1 - 2 * ((2 - 1 : ℕ) : ℝ) * (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (2 * 3 + 1) ≤
        ((findImpoDiffAllDist E.toRoundBlockCipher 7).toOuterMeasure
          {S | ∀ p ∈ S,
            IsImpoDiff (fun k x => E.toRoundBlockCipher.fullPerm k x) p.1 p.2}).toReal := by
  let E := involutionCipher3 1
  have hfull : ∀ k, E.toRoundBlockCipher.fullPerm k = 1 := by
    intro k
    rw [RoundBlockCipher.fullPerm_eq, E.prefixPerm_eq_reducedPerm,
      IteratedBlockCipher.reducedPerm_eq]
    change (toffoliRound k) ^ 2 = 1
    rw [sq, toffoliRound_mul_self]
  refine ⟨?_, ?_, ?_, cipherTheta_involutionCipher3_le 1, by norm_num, ?_⟩
  · intro h; have := congrFun h 0; exact Bool.false_ne_true this.symm
  · intro h; have := congrFun h 1; exact Bool.false_ne_true this.symm
  · rw [isImpoDiff_iff]
    intro k x h
    rw [hfull k] at h
    have h0 := congrFun h 0
    change (x 0 ^^ (true ^^ x 0)) = false at h0
    revert h0; cases x 0 <;> decide
  · exact theorem_3_findImpoDiff_all_splits E (e₀ := 1 / 2)
      (cipherTheta_involutionCipher3_le 1) 7

/-- Every component `E[i]` of `toffoliRound` (which equals its own inverse) has
`findStructTheta ≤ 1 / 2`. -/
private theorem findStructTheta_toffoliRound_comp_le (i : Fin 3) :
    findStructTheta (componentFun toffoliRound i) ≤ 1 / 2 := by
  rw [findStructTheta_le_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  intro ⟨a, b⟩ hnot
  let flipCoord : Fin 4 → BitString 4 → BitString 4 := fun idx u => Function.update u idx (!u idx)
  have hflip_inv : ∀ idx : Fin 4, Function.Involutive (flipCoord idx) := by
    intro idx u; ext j; by_cases hj : j = idx
    · subst hj; simp [flipCoord]
    · simp [flipCoord, Function.update_of_ne hj]
  fin_cases i <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hnot ⊢
  · have hderiv : ∀ u : BitString 4,
        (componentFun toffoliRound 0 u + componentFun toffoliRound 0 (u + a)) 0 =
          ((((a 1 ^^ a 0) ^^ (a 2 && a 3)) ^^ (u 2 && a 3)) ^^ (a 2 && u 3)) := by
      intro u
      simp only [Pi.add_apply, componentFun_apply]
      change (((u 1 ^^ (u 2 && u 3)) ^^ u 0) ^^
          (((u 1 ^^ a 1) ^^ ((u 2 ^^ a 2) && (u 3 ^^ a 3))) ^^ (u 0 ^^ a 0))) =
        ((((a 1 ^^ a 0) ^^ (a 2 && a 3)) ^^ (u 2 && a 3)) ^^ (a 2 && u 3))
      cases u 0 <;> cases u 1 <;> cases u 2 <;> cases u 3 <;>
        cases a 0 <;> cases a 1 <;> cases a 2 <;> cases a 3 <;> rfl
    by_cases ha2 : a 2 = true
    · rw [matchProb_eq_card_div]
      refine card_filter_le_half_of_involutive _ (flipCoord 3) (hflip_inv 3) fun u hu => ?_
      intro hfu
      have h1 := congrFun hu 0
      have h2 := congrFun hfu 0
      rw [hderiv u] at h1
      rw [hderiv (flipCoord 3 u)] at h2
      have hu2 : flipCoord 3 u 2 = u 2 := Function.update_of_ne (by decide) _ _
      have hu3 : flipCoord 3 u 3 = !u 3 := Function.update_self _ _ _
      rw [hu2, hu3, ha2] at h2
      rw [ha2] at h1
      rw [← h1] at h2
      revert h2
      cases a 0 <;> cases a 1 <;> cases a 3 <;> cases u 2 <;> cases u 3 <;> decide
    · have ha2f : a 2 = false := Bool.eq_false_iff.mpr ha2
      by_cases ha3 : a 3 = true
      · rw [matchProb_eq_card_div]
        refine card_filter_le_half_of_involutive _ (flipCoord 2) (hflip_inv 2) fun u hu => ?_
        intro hfu
        have h1 := congrFun hu 0
        have h2 := congrFun hfu 0
        rw [hderiv u] at h1
        rw [hderiv (flipCoord 2 u)] at h2
        have hu2 : flipCoord 2 u 2 = !u 2 := Function.update_self _ _ _
        have hu3 : flipCoord 2 u 3 = u 3 := Function.update_of_ne (by decide) _ _
        rw [hu2, hu3, ha2f, ha3] at h2
        rw [ha2f, ha3] at h1
        rw [← h1] at h2
        revert h2
        cases a 0 <;> cases a 1 <;> cases u 2 <;> cases u 3 <;> decide
      · have ha3f : a 3 = false := Bool.eq_false_iff.mpr ha3
        have hzero : matchProb (componentFun toffoliRound 0) a b = 0 :=
          matchProb_eq_zero_of_const_deriv _ a b (fun _ => a 1 ^^ a 0) (fun u => by
            ext j; fin_cases j; dsimp only [Fin.zero_eta]
            rw [hderiv u, ha2f, ha3f]; simp) hnot
        linarith
  · have hzero : matchProb (componentFun toffoliRound 1) a b = 0 :=
      matchProb_eq_zero_of_const_deriv _ a b (fun _ => a 2) (fun u => by
        ext j; fin_cases j; dsimp only [Fin.zero_eta]
        simp only [Pi.add_apply, componentFun_apply]
        change (u 2 ^^ (u 2 ^^ a 2)) = a 2
        cases u 2 <;> cases a 2 <;> rfl) hnot
    linarith
  · have hzero : matchProb (componentFun toffoliRound 2) a b = 0 :=
      matchProb_eq_zero_of_const_deriv _ a b (fun _ => a 3) (fun u => by
        ext j; fin_cases j; dsimp only [Fin.zero_eta]
        simp only [Pi.add_apply, componentFun_apply]
        change (u 3 ^^ (u 3 ^^ a 3)) = a 3
        cases u 3 <;> cases a 3 <;> rfl) hnot
    linarith

/-- **Unconditional non-degenerate witness for repaired Theorem 4 (`theorem_4_findImpoDiff2_all`)**:
The 2-round, 3-bit, 1-key-bit nonlinear cipher `involutionCipher3 1` satisfies
`cipherBarThetaSym ≤ 1 / 2 < 1` and achieves strictly positive Theorem 4 soundness probability at
`c = 7`. -/
theorem witness_theorem_4_findImpoDiff2 :
    let E := (involutionCipher3 1).toRoundBlockCipher
    cipherBarThetaSym E ≤ 1 / 2 ∧
      0 < 1 - 2 * ((3 * (2 * 1 - 1) : ℕ) : ℝ) *
        (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (1 + 3 + 1) ∧
      1 - 2 * ((3 * (2 * 1 - 1) : ℕ) : ℝ) *
        (2 * ((1 + (1 / 2 : ℝ)) / 2) ^ 7) ^ (1 + 3 + 1) ≤
        ((findImpoDiff2AllDist E 7).toOuterMeasure
          {S | ∀ p ∈ S, IsImpoDiff (fun k x => E.fullPerm k x) p.1 p.2}).toReal := by
  let E := (involutionCipher3 1).toRoundBlockCipher
  have htheta : cipherBarThetaSym E ≤ 1 / 2 := by
    rw [cipherBarThetaSym_le_iff _ (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    intro j i
    have hj : splitIndex j = 1 := by
      have := j.2; rw [splitIndex_eq]; omega
    have hpref : E.prefixPerm (splitIndex j) (splitIndex_le j) = toffoliRound := by
      funext k
      rw [(involutionCipher3 1).prefixPerm_eq_reducedPerm, hj,
        IteratedBlockCipher.reducedPerm_eq, pow_one]
      rfl
    have hsuff : E.suffixPerm (splitIndex j) = toffoliRound := by
      funext k
      rw [(involutionCipher3 1).suffixPerm_eq_reducedPerm (splitIndex_le j), hj,
        IteratedBlockCipher.reducedPerm_eq]
      have hsub : 2 * 1 - 1 = 1 := rfl
      rw [hsub, pow_one]
      rfl
    rw [hpref, hsuff, componentInvFun_eq,
      show (fun k => (toffoliRound k).symm) = toffoliRound from funext toffoliRound_symm]
    exact ⟨findStructTheta_toffoliRound_comp_le i, findStructTheta_toffoliRound_comp_le i⟩
  exact ⟨htheta, by norm_num, theorem_4_findImpoDiff2_all E (e₀ := 1 / 2) htheta 7⟩

end Papers.arxiv_2407_10056
