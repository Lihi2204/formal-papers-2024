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

public import Mathlib.Data.Finset.Max
public import Mathlib.Order.PiLex
public import Mathlib.Order.Prod.Lex.Basic
public import Papers.arxiv_2410_20020.Preliminaries
public import TauCeti.InformationTheory.Coding.Elementary.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

/-!
# Maximum-Likelihood Decoding, Symmetry, and Relative Support Bounds

This module formalizes Section 2.4 and the first half of Section 4 of
Francisco Pernice, Oscar Sprumont, and Mary Wootters, *List-Decoding Capacity Implies Capacity
on the q-ary Symmetric Channel* (`arXiv:2410.20020v1`). It includes:
* symmetric maximum-likelihood decoders and their optimality over both deterministic and
  randomized decoders on the $q$-ary symmetric channel when $p \in [0, (q - 1)/q]$;
* the total tie-breaking order $\prec$ on $\mathbb{F}_q^n$, the concrete maximum-likelihood
  decoder $D^*$, its decoding regions $\Omega_c$ and $\Omega = \Omega_0$, translation symmetry,
  and the monotone decreasing property of $\mathbb{1}_\Omega$;
* the relative support lower bound for codewords at distance at least $\mathrm{wt}(z)$ from $z$.

All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_20020.IsSymmetricMLDecoder`,
  `Papers.arxiv_2410_20020.IsLiteralSymmetricMLDecoder`: predicates characterizing
  coset-equivariant and literal one-way symmetric minimum-distance decoders $D^* : F^n \to C$.
* `Papers.arxiv_2410_20020.qaryNoisyWeight_le_of_hammingNorm_le`: antitonicity of the $q$-ary
  $p$-noisy weight in the Hamming weight when $0 \le p \le (q - 1) / q$.
* `Papers.arxiv_2410_20020.min_randomized_success_le_symmetricMLDecoder`,
  `Papers.arxiv_2410_20020.min_qaryProb_le_symmetricMLDecoder`,
  `Papers.arxiv_2410_20020.exists_codeword_qaryProb_le_symmetricMLDecoder`,
  `Papers.arxiv_2410_20020.exists_decoder_gt_symmetricMLDecoder_of_gt_threshold`,
  `Papers.arxiv_2410_20020.exists_literalSymmetricMLDecoder_not_optimal`: optimality of any
  symmetric maximum-likelihood decoder among all randomized and deterministic decoders for
  $0 \le p \le (q - 1) / q$, together with counterexamples above $(q - 1) / q$ and under the
  literal one-way symmetry implication.
* `Papers.arxiv_2410_20020.wordOrderKey`, `Papers.arxiv_2410_20020.wordLt`,
  `Papers.arxiv_2410_20020.wordLe`: the total tie-breaking order $\prec$ on $F^n$.
* `Papers.arxiv_2410_20020.mlDecoder`, `Papers.arxiv_2410_20020.decodingRegion`,
  `Papers.arxiv_2410_20020.zeroDecodingRegion`,
  `Papers.arxiv_2410_20020.decodingSuccessProb`: the canonical maximum-likelihood decoder
  $D^*(z) = \arg\min_{c \in C}^{\prec} (z - c)$, its decoding regions $\Omega_c$ and $\Omega$,
  and the decoding success probability $g(p) = \Pr_{z \sim p}[z \in \Omega]$.
* `Papers.arxiv_2410_20020.qaryProb_mlDecoder_add_eq`,
  `Papers.arxiv_2410_20020.isMonotoneDecreasing_charFun_zeroDecodingRegion`: translation
  invariance of the decoding success probability across codewords and monotone decreasing
  behavior of $\mathbb{1}_\Omega$.
* `Papers.arxiv_2410_20020.minDistToCode`, `Papers.arxiv_2410_20020.large_support`: minimum
  Hamming distance from a word to a code and the support-difference lower bound
  $|\mathrm{supp}(c) \setminus \mathrm{supp}(z)| \ge d_{\min}(C) / q - d(z, c) + d(z, C)$.

## Source correspondence

* Section 2.4, Fact 6 (`\label{bestdecoder}`, `main.tex:210-222`) $\leftrightarrow$
  `IsSymmetricMLDecoder`, `IsLiteralSymmetricMLDecoder`,
  `min_randomized_success_le_symmetricMLDecoder`,
  `min_qaryProb_le_symmetricMLDecoder`, `exists_codeword_qaryProb_le_symmetricMLDecoder`,
  `exists_literalSymmetricMLDecoder_not_optimal`,
  `exists_decoder_gt_symmetricMLDecoder_of_gt_threshold`.
* Section 4, Lemma 10 (`\label{largesupport}`, `main.tex:426-467`) $\leftrightarrow$
  `minDistToCode`, `large_support`.
* Section 4, Equation (15) (`\label{maxdecoderdefn}`, `main.tex:469-476`) $\leftrightarrow$
  `wordOrderKey`, `wordLt`, `wordLe`, `mlDecoder`, `decodingRegion`, `zeroDecodingRegion`.
* Section 4, Claim 11 (`\label{decodersymmetry}`, `main.tex:477-499`) $\leftrightarrow$
  `add_mem_decodingRegion_iff`, `qaryProb_mlDecoder_add_eq`,
  `isMonotoneDecreasing_charFun_zeroDecodingRegion`.

## Formalization notes

* In Section 2.4 (`\label{bestdecoder}`, `main.tex:216`), symmetric tie-breaking for a
  minimum-distance decoder $D^* : F^n \to C$ is defined literally by the one-way implication
  "$D^*(z) = 0 \implies D^*(z + c) = c$", whereas optimality (Fact 6) requires coset-equivariant
  tie-breaking "$D^*(z + c) = c \iff D^*(z) = 0$". We formalize the repaired condition in
  `IsSymmetricMLDecoder`, preserve the literal one-way condition in `IsLiteralSymmetricMLDecoder`,
  and exhibit an explicit counterexample on `TauCeti.repetitionCode (ZMod 2) (Fin 2)` at
  $p = 1 / 4 \in (0, 1 / 2]$ in `exists_literalSymmetricMLDecoder_not_optimal`.
* In Section 2.4, Fact 6 (`\label{bestdecoder}`, `main.tex:218`), the optimality of a minimum
  Hamming distance decoder $D^*$ is stated for all $p \in (0, 1)$. On the $q$-ary symmetric
  channel, the coordinate weight $1 - p$ at $0$ is at least the non-zero symbol weight
  $p / (q - 1)$ if and only if $p \le (q - 1) / q$. For $p \in ((q - 1) / q, 1)$, larger Hamming
  distance corresponds to strictly larger likelihood; we prove Fact 6 on the sharp range
  $0 \le p \le (q - 1) / q$ and provide a counterexample for $p = 3 / 4 > (2 - 1) / 2$ over
  $\mathbb{F}_2$ in `exists_decoder_gt_symmetricMLDecoder_of_gt_threshold`.
-/

@[expose] public section

namespace Papers.arxiv_2410_20020

open Finset Filter Real
open scoped BigOperators Topology

variable {F : Type*}

private theorem hammingNorm_sub_eq_hammingDist {n : ℕ} [AddGroup F] [DecidableEq F]
    (y z : Fin n → F) :
    hammingNorm (y - z) = hammingDist y z :=
  card_wordSupport_sub_eq_hammingDist y z

private theorem hammingNorm_neg_word {n : ℕ} [AddGroup F] [DecidableEq F] (z : Fin n → F) :
    hammingNorm (-z) = hammingNorm z := by
  simp only [← card_wordSupport_eq_hammingNorm]
  congr 1
  ext i
  simp

/-! ### Section 2.4: Symmetric Maximum-Likelihood Decoders and Optimality (Fact 6) -/

/-- A deterministic decoder $D^* : F^n \to F^n$ is a *symmetric maximum-likelihood decoder*
(in the minimum Hamming distance sense of Section 2.4) for a linear code $C \subseteq F^n$ if:
1. $D^*(m) \in C$ for all $m \in F^n$;
2. $D^*(m)$ minimizes the Hamming distance $d(m, c)$ over all $c \in C$; and
3. tie-breaking is translation-symmetric with respect to $C$: for all $z \in F^n$ and $c \in C$,
   $D^*(z + c) = c \iff D^*(z) = 0$. -/
def IsSymmetricMLDecoder {n : ℕ} [Ring F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (Dstar : (Fin n → F) → (Fin n → F)) : Prop :=
  (∀ m, Dstar m ∈ C) ∧
  (∀ m, ∀ c ∈ C, hammingDist m (Dstar m) ≤ hammingDist m c) ∧
  (∀ z, ∀ c ∈ C, Dstar (z + c) = c ↔ Dstar z = 0)

/-- The literal symmetry condition stated at `main.tex:216` (`Dstar z = 0 → Dstar (z + c) = c`).
See `exists_literalSymmetricMLDecoder_not_optimal` for why the biconditional in
`IsSymmetricMLDecoder` is needed for Fact 6 (`main.tex:218-221`). -/
def IsLiteralSymmetricMLDecoder {n : ℕ} [Ring F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (Dstar : (Fin n → F) → (Fin n → F)) : Prop :=
  (∀ m, Dstar m ∈ C) ∧
  (∀ m, ∀ c ∈ C, hammingDist m (Dstar m) ≤ hammingDist m c) ∧
  (∀ z, ∀ c ∈ C, Dstar z = 0 → Dstar (z + c) = c)

theorem isLiteralSymmetricMLDecoder_def {n : ℕ} [Ring F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (Dstar : (Fin n → F) → (Fin n → F)) :
    IsLiteralSymmetricMLDecoder C Dstar =
      ((∀ m, Dstar m ∈ C) ∧
       (∀ m, ∀ c ∈ C, hammingDist m (Dstar m) ≤ hammingDist m c) ∧
       (∀ z, ∀ c ∈ C, Dstar z = 0 → Dstar (z + c) = c)) :=
  rfl

@[simp, grind =]
theorem isLiteralSymmetricMLDecoder_iff {n : ℕ} [Ring F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {Dstar : (Fin n → F) → (Fin n → F)} :
    IsLiteralSymmetricMLDecoder C Dstar ↔
      (∀ m, Dstar m ∈ C) ∧
      (∀ m, ∀ c ∈ C, hammingDist m (Dstar m) ≤ hammingDist m c) ∧
      (∀ z, ∀ c ∈ C, Dstar z = 0 → Dstar (z + c) = c) :=
  Iff.rfl

theorem isSymmetricMLDecoder_def {n : ℕ} [Ring F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (Dstar : (Fin n → F) → (Fin n → F)) :
    IsSymmetricMLDecoder C Dstar =
      ((∀ m, Dstar m ∈ C) ∧
       (∀ m, ∀ c ∈ C, hammingDist m (Dstar m) ≤ hammingDist m c) ∧
       (∀ z, ∀ c ∈ C, Dstar (z + c) = c ↔ Dstar z = 0)) :=
  rfl

@[simp, grind =]
theorem isSymmetricMLDecoder_iff {n : ℕ} [Ring F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {Dstar : (Fin n → F) → (Fin n → F)} :
    IsSymmetricMLDecoder C Dstar ↔
      (∀ m, Dstar m ∈ C) ∧
      (∀ m, ∀ c ∈ C, hammingDist m (Dstar m) ≤ hammingDist m c) ∧
      (∀ z, ∀ c ∈ C, Dstar (z + c) = c ↔ Dstar z = 0) :=
  Iff.rfl

theorem IsSymmetricMLDecoder.toLiteral {n : ℕ} [Ring F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {Dstar : (Fin n → F) → (Fin n → F)}
    (hD : IsSymmetricMLDecoder C Dstar) :
    IsLiteralSymmetricMLDecoder C Dstar :=
  ⟨hD.1, hD.2.1, fun z c hc ↦ (hD.2.2 z c hc).mpr⟩

theorem IsSymmetricMLDecoder.mem {n : ℕ} [Ring F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {Dstar : (Fin n → F) → (Fin n → F)}
    (hD : IsSymmetricMLDecoder C Dstar) (m : Fin n → F) :
    Dstar m ∈ C :=
  hD.1 m

theorem IsSymmetricMLDecoder.hammingDist_le {n : ℕ} [Ring F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {Dstar : (Fin n → F) → (Fin n → F)}
    (hD : IsSymmetricMLDecoder C Dstar) (m : Fin n → F) {c : Fin n → F} (hc : c ∈ C) :
    hammingDist m (Dstar m) ≤ hammingDist m c :=
  hD.2.1 m c hc

theorem IsSymmetricMLDecoder.add_eq_iff {n : ℕ} [Ring F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {Dstar : (Fin n → F) → (Fin n → F)}
    (hD : IsSymmetricMLDecoder C Dstar) (z : Fin n → F) {c : Fin n → F} (hc : c ∈ C) :
    Dstar (z + c) = c ↔ Dstar z = 0 :=
  hD.2.2 z c hc

theorem IsSymmetricMLDecoder.add_comm_eq_iff {n : ℕ} [Ring F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {Dstar : (Fin n → F) → (Fin n → F)}
    (hD : IsSymmetricMLDecoder C Dstar) (z : Fin n → F) {c : Fin n → F} (hc : c ∈ C) :
    Dstar (c + z) = c ↔ Dstar z = 0 := by
  rw [add_comm c z, hD.add_eq_iff z hc]

theorem IsSymmetricMLDecoder.qaryProb_add_eq {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {Dstar : (Fin n → F) → (Fin n → F)}
    (hD : IsSymmetricMLDecoder C Dstar) (p : ℝ) {c : Fin n → F} (hc : c ∈ C) :
    qaryProb p {z | Dstar (c + z) = c} = qaryProb p {z | Dstar z = 0} := by
  rw [qaryProb_def, qaryProb_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Set.mem_ofPred_eq, hD.add_comm_eq_iff z hc]

/-- When $0 \le p \le (q - 1) / q$, the $q$-ary $p$-noisy product weight $\mathrm{wt}_p(z)$ is
antitone with respect to the Hamming weight $\mathrm{wt}(z)$. -/
theorem qaryNoisyWeight_le_of_hammingNorm_le {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    [Nontrivial F] {p : ℝ} (hp0 : 0 ≤ p)
    (hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ))
    {y z : Fin n → F} (h : hammingNorm y ≤ hammingNorm z) :
    qaryNoisyWeight p z ≤ qaryNoisyWeight p y := by
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hq1_pos : (0 : ℝ) < (Fintype.card F : ℝ) - 1 := by linarith
  have h_div_le : p / ((Fintype.card F : ℝ) - 1) ≤ 1 - p := by
    rw [div_le_iff₀ hq1_pos]
    have hpq' : p * (Fintype.card F : ℝ) ≤ (Fintype.card F : ℝ) - 1 :=
      (le_div_iff₀ hq_pos).mp hpq
    linarith
  have h_div_nonneg : 0 ≤ p / ((Fintype.card F : ℝ) - 1) := div_nonneg hp0 hq1_pos.le
  have h1p_nonneg : 0 ≤ 1 - p := h_div_nonneg.trans h_div_le
  have hzn : hammingNorm z ≤ n := by
    simpa [hammingNorm] using Finset.card_le_univ (Finset.univ.filter fun i : Fin n ↦ z i ≠ 0)
  have h_ny : n - hammingNorm y = (n - hammingNorm z) + (hammingNorm z - hammingNorm y) := by
    omega
  have h_mz : hammingNorm z = hammingNorm y + (hammingNorm z - hammingNorm y) := by
    omega
  have h_pow_z :
      (p / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm z =
        (p / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm y *
          (p / ((Fintype.card F : ℝ) - 1)) ^ (hammingNorm z - hammingNorm y) := by
    rw [← pow_add, ← h_mz]
  have h_pow_y :
      (1 - p) ^ (n - hammingNorm y) =
        (1 - p) ^ (n - hammingNorm z) *
          (1 - p) ^ (hammingNorm z - hammingNorm y) := by
    rw [← pow_add, ← h_ny]
  rw [qaryNoisyWeight_eq_pow_hammingNorm p z, qaryNoisyWeight_eq_pow_hammingNorm p y,
    h_pow_z, h_pow_y]
  have h_pow :
      (p / ((Fintype.card F : ℝ) - 1)) ^ (hammingNorm z - hammingNorm y) ≤
        (1 - p) ^ (hammingNorm z - hammingNorm y) :=
    pow_le_pow_left₀ h_div_nonneg h_div_le _
  have h_pref_nonneg :
      0 ≤ (1 - p) ^ (n - hammingNorm z) *
        (p / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm y :=
    mul_nonneg (pow_nonneg h1p_nonneg _) (pow_nonneg h_div_nonneg _)
  calc
    (1 - p) ^ (n - hammingNorm z) *
        ((p / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm y *
          (p / ((Fintype.card F : ℝ) - 1)) ^ (hammingNorm z - hammingNorm y))
      = ((1 - p) ^ (n - hammingNorm z) *
          (p / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm y) *
          (p / ((Fintype.card F : ℝ) - 1)) ^ (hammingNorm z - hammingNorm y) := by ring
    _ ≤ ((1 - p) ^ (n - hammingNorm z) *
          (p / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm y) *
          (1 - p) ^ (hammingNorm z - hammingNorm y) :=
        mul_le_mul_of_nonneg_left h_pow h_pref_nonneg
    _ = ((1 - p) ^ (n - hammingNorm z) * (1 - p) ^ (hammingNorm z - hammingNorm y)) *
          (p / ((Fintype.card F : ℝ) - 1)) ^ hammingNorm y := by ring

/-- Optimality of a symmetric maximum-likelihood decoder among all randomized decoders
(represented by decoding transition weights $W(m, c) \ge 0$ with $\sum_{c \in C} W(m, c) \le 1$)
for $0 \le p \le (q - 1) / q$. -/
theorem min_randomized_success_le_symmetricMLDecoder {n : ℕ} [Ring F] [Fintype F]
    [DecidableEq F] [Nontrivial F] (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ (C : Set (Fin n → F)))]
    {Dstar : (Fin n → F) → (Fin n → F)} (hDstar : IsSymmetricMLDecoder C Dstar)
    (W : (Fin n → F) → (Fin n → F) → ℝ)
    (hW_nonneg : ∀ m, ∀ c ∈ C, 0 ≤ W m c)
    (hW_sum : ∀ m,
      ∑ c ∈ Finset.univ.filter (· ∈ (C : Set (Fin n → F))), W m c ≤ 1)
    {p : ℝ} (hp0 : 0 ≤ p)
    (hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :
    (Finset.univ.filter (· ∈ (C : Set (Fin n → F)))).inf'
        ⟨0, by simp⟩
        (fun c ↦ ∑ z : Fin n → F, qaryNoisyWeight p z * W (c + z) c) ≤
      qaryProb p {z | Dstar z = 0} := by
  let CF : Finset (Fin n → F) := Finset.univ.filter (· ∈ (C : Set (Fin n → F)))
  have h0_mem : (0 : Fin n → F) ∈ CF := by simp [CF]
  have hq_gt_one : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by linarith
  have hp1 : p ≤ 1 := hpq.trans ((div_le_one hq_pos).mpr (by linarith))
  have hp_icc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have h_reindex : ∀ c : Fin n → F,
      (∑ z : Fin n → F, qaryNoisyWeight p z * W (c + z) c) =
        ∑ m : Fin n → F, qaryNoisyWeight p (m - c) * W m c := by
    intro c
    rw [← Equiv.sum_comp (Equiv.subRight c)]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have h_add : c + (m - c) = m := by abel
    simp [Equiv.subRight, h_add]
  have h_pt_m : ∀ m : Fin n → F,
      (∑ c ∈ CF, qaryNoisyWeight p (m - c) * W m c) ≤
        qaryNoisyWeight p (m - Dstar m) := by
    intro m
    calc
      (∑ c ∈ CF, qaryNoisyWeight p (m - c) * W m c)
        ≤ ∑ c ∈ CF, qaryNoisyWeight p (m - Dstar m) * W m c := by
          refine Finset.sum_le_sum fun c hc ↦ ?_
          have hcC : c ∈ C := (Finset.mem_filter.mp hc).2
          have h_dist : hammingNorm (m - Dstar m) ≤ hammingNorm (m - c) := by
            simpa [hammingNorm_sub_eq_hammingDist] using hDstar.hammingDist_le m hcC
          exact mul_le_mul_of_nonneg_right
            (qaryNoisyWeight_le_of_hammingNorm_le hp0 hpq h_dist) (hW_nonneg m c hcC)
      _ = qaryNoisyWeight p (m - Dstar m) * ∑ c ∈ CF, W m c :=
          (Finset.mul_sum CF (fun c ↦ W m c) (qaryNoisyWeight p (m - Dstar m))).symm
      _ ≤ qaryNoisyWeight p (m - Dstar m) * 1 :=
          mul_le_mul_of_nonneg_left (hW_sum m) (qaryNoisyWeight_nonneg hp_icc _)
      _ = qaryNoisyWeight p (m - Dstar m) := mul_one _
  have h_Dstar_sum :
      (∑ m : Fin n → F, qaryNoisyWeight p (m - Dstar m)) =
        ∑ c ∈ CF, qaryProb p {z | Dstar z = 0} := by
    have h_part :
        (∑ m : Fin n → F, qaryNoisyWeight p (m - Dstar m)) =
          ∑ c ∈ CF, ∑ m : Fin n → F,
            if Dstar m = c then qaryNoisyWeight p (m - c) else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hm_mem : Dstar m ∈ CF := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDstar.mem m⟩
      rw [Finset.sum_ite_eq CF (Dstar m) (fun c ↦ qaryNoisyWeight p (m - c))]
      simp [hm_mem]
    rw [h_part]
    refine Finset.sum_congr rfl fun c hc ↦ ?_
    have hcC : c ∈ C := (Finset.mem_filter.mp hc).2
    rw [← hDstar.qaryProb_add_eq p hcC, qaryProb_def]
    rw [← Equiv.sum_comp (Equiv.addLeft c)]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    have h_sub : c + z - c = z := by abel
    simp [Equiv.addLeft, h_sub]
  have h_total_le :
      (∑ c ∈ CF, CF.inf' ⟨0, h0_mem⟩
        (fun c' ↦ ∑ z : Fin n → F, qaryNoisyWeight p z * W (c' + z) c')) ≤
        ∑ c ∈ CF, qaryProb p {z | Dstar z = 0} := by
    calc
      (∑ c ∈ CF, CF.inf' ⟨0, h0_mem⟩
          (fun c' ↦ ∑ z : Fin n → F, qaryNoisyWeight p z * W (c' + z) c'))
        ≤ ∑ c ∈ CF, ∑ z : Fin n → F, qaryNoisyWeight p z * W (c + z) c :=
          Finset.sum_le_sum fun c hc ↦ Finset.inf'_le _ hc
      _ = ∑ c ∈ CF, ∑ m : Fin n → F, qaryNoisyWeight p (m - c) * W m c :=
          Finset.sum_congr rfl fun c _ ↦ h_reindex c
      _ = ∑ m : Fin n → F, ∑ c ∈ CF, qaryNoisyWeight p (m - c) * W m c :=
          Finset.sum_comm
      _ ≤ ∑ m : Fin n → F, qaryNoisyWeight p (m - Dstar m) :=
          Finset.sum_le_sum fun m _ ↦ h_pt_m m
      _ = ∑ c ∈ CF, qaryProb p {z | Dstar z = 0} := h_Dstar_sum
  simp only [Finset.sum_const, nsmul_eq_mul] at h_total_le
  have h_card_pos : (0 : ℝ) < (CF.card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨0, h0_mem⟩)
  exact le_of_mul_le_mul_left h_total_le h_card_pos

/-- For any linear code $C$, symmetric maximum-likelihood decoder $D^*$, deterministic decoder
$D$, and noise rate $0 \le p \le (q - 1) / q$, there exists a codeword $c \in C$ on which the
decoding success probability of $D$ does not exceed that of $D^*$. -/
theorem exists_codeword_qaryProb_le_symmetricMLDecoder {n : ℕ} [Ring F] [Fintype F]
    [DecidableEq F] [Nontrivial F] (C : Submodule F (Fin n → F))
    {Dstar : (Fin n → F) → (Fin n → F)} (hDstar : IsSymmetricMLDecoder C Dstar)
    (D : (Fin n → F) → (Fin n → F)) {p : ℝ} (hp0 : 0 ≤ p)
    (hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :
    ∃ c ∈ C, qaryProb p {z | D (c + z) = c} ≤ qaryProb p {z | Dstar (c + z) = c} := by
  classical
  let CF : Finset (Fin n → F) := Finset.univ.filter (· ∈ (C : Set (Fin n → F)))
  have h0_mem : (0 : Fin n → F) ∈ CF := by simp [CF]
  let W : (Fin n → F) → (Fin n → F) → ℝ := fun m c ↦ if D m = c then 1 else 0
  have hW_nonneg : ∀ m, ∀ c ∈ C, 0 ≤ W m c := by
    intro m c _; dsimp [W]; split_ifs <;> norm_num
  have hW_sum : ∀ m, ∑ c ∈ CF, W m c ≤ 1 := by
    intro m
    dsimp [W]
    rw [Finset.sum_ite_eq]
    split_ifs <;> norm_num
  have h_le := min_randomized_success_le_symmetricMLDecoder C hDstar W hW_nonneg hW_sum hp0 hpq
  obtain ⟨c, hcCF, hc_eq⟩ :=
    Finset.exists_mem_eq_inf' ⟨0, h0_mem⟩
      (fun c' ↦ ∑ z : Fin n → F, qaryNoisyWeight p z * W (c' + z) c')
  have hcC : c ∈ C := (Finset.mem_filter.mp hcCF).2
  refine ⟨c, hcC, ?_⟩
  rw [hDstar.qaryProb_add_eq p hcC]
  have h_prob_eq :
      qaryProb p {z | D (c + z) = c} =
        ∑ z : Fin n → F, qaryNoisyWeight p z * W (c + z) c := by
    rw [qaryProb_def]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    dsimp [W]
    split_ifs <;> ring
  rw [h_prob_eq, ← hc_eq]
  exact h_le

/-- Worst-case codeword optimality of any symmetric maximum-likelihood decoder $D^*$ among
deterministic decoders $D$ for $0 \le p \le (q - 1) / q$. -/
theorem min_qaryProb_le_symmetricMLDecoder {n : ℕ} [Ring F] [Fintype F]
    [DecidableEq F] [Nontrivial F] (C : Submodule F (Fin n → F))
    [DecidablePred (· ∈ (C : Set (Fin n → F)))]
    {Dstar : (Fin n → F) → (Fin n → F)} (hDstar : IsSymmetricMLDecoder C Dstar)
    (D : (Fin n → F) → (Fin n → F)) {p : ℝ} (hp0 : 0 ≤ p)
    (hpq : p ≤ ((Fintype.card F : ℝ) - 1) / (Fintype.card F : ℝ)) :
    (Finset.univ.filter (· ∈ (C : Set (Fin n → F)))).inf'
        ⟨0, by simp⟩
        (fun c ↦ qaryProb p {z | D (c + z) = c}) ≤
      (Finset.univ.filter (· ∈ (C : Set (Fin n → F)))).inf'
        ⟨0, by simp⟩
        (fun c ↦ qaryProb p {z | Dstar (c + z) = c}) := by
  let CF : Finset (Fin n → F) := Finset.univ.filter (· ∈ (C : Set (Fin n → F)))
  have h0_mem : (0 : Fin n → F) ∈ CF := by simp [CF]
  obtain ⟨c, hcC, hc_le⟩ :=
    exists_codeword_qaryProb_le_symmetricMLDecoder C hDstar D hp0 hpq
  have hcCF : c ∈ CF := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcC⟩
  refine Finset.le_inf' ⟨0, h0_mem⟩ _ fun c' hc' ↦ ?_
  have hc'C : c' ∈ C := (Finset.mem_filter.mp hc').2
  calc
    CF.inf' ⟨0, h0_mem⟩ (fun c₀ ↦ qaryProb p {z | D (c₀ + z) = c₀})
      ≤ qaryProb p {z | D (c + z) = c} := Finset.inf'_le _ hcCF
    _ ≤ qaryProb p {z | Dstar (c + z) = c} := hc_le
    _ = qaryProb p {z | Dstar z = 0} := hDstar.qaryProb_add_eq p hcC
    _ = qaryProb p {z | Dstar (c' + z) = c'} := (hDstar.qaryProb_add_eq p hc'C).symm

/-- When $p \in ((q - 1) / q, 1)$, a minimum-Hamming-distance symmetric decoder $D^*$ can have
strictly smaller decoding success probability than another deterministic decoder $D$: over
$\mathbb{F}_2^1$ with $C = \mathbb{F}_2^1$ and $p = 3 / 4 \in (0, 1)$, the identity decoder
$D^* = \mathrm{id}$ has success probability $1 / 4$ on every codeword whereas the bit-flip
decoder $D(m) = m + 1$ has success probability $3 / 4$ on every codeword. -/
theorem exists_decoder_gt_symmetricMLDecoder_of_gt_threshold :
    ∃ (C : Submodule (ZMod 2) (Fin 1 → ZMod 2))
      (Dstar D : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2)) (p : ℝ),
      p ∈ Set.Ioo (0 : ℝ) 1 ∧
      IsSymmetricMLDecoder C Dstar ∧
      (∀ m, D m ∈ C) ∧
      ∀ c ∈ C,
        qaryProb p {z | Dstar (c + z) = c} < qaryProb p {z | D (c + z) = c} := by
  let C : Submodule (ZMod 2) (Fin 1 → ZMod 2) := ⊤
  let Dstar : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2) := id
  let D : (Fin 1 → ZMod 2) → (Fin 1 → ZMod 2) := fun m ↦ m + 1
  refine ⟨C, Dstar, D, 3 / 4, ⟨by norm_num, by norm_num⟩, ?_, fun _ ↦ Submodule.mem_top, ?_⟩
  · refine ⟨fun _ ↦ Submodule.mem_top, fun m c _ ↦ ?_, fun z c _ ↦ ?_⟩
    · simp [Dstar]
    · simp [Dstar]
  · intro c _
    have h_star : qaryProb (3 / 4) {z : Fin 1 → ZMod 2 | Dstar (c + z) = c} = 1 / 4 := by
      rw [qaryProb_def]
      have h_ite : ∀ z : Fin 1 → ZMod 2,
          (if z ∈ {z : Fin 1 → ZMod 2 | Dstar (c + z) = c} then
            qaryNoisyWeight (3 / 4) z else 0) =
            if z = 0 then qaryNoisyWeight (3 / 4) z else 0 := by
        intro z
        simp [Dstar]
      simp_rw [h_ite]
      rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 1 → ZMod 2)]
      simp [qaryNoisyWeight_def]
      norm_num
    have h_flip : qaryProb (3 / 4) {z : Fin 1 → ZMod 2 | D (c + z) = c} = 3 / 4 := by
      have h_mem : ∀ z : Fin 1 → ZMod 2, D (c + z) = c ↔ z = 1 := by
        intro z
        simp only [D]
        constructor
        · intro h
          ext i
          fin_cases i
          have h0 := congr_fun h 0
          simp only [Pi.add_apply, Pi.one_apply] at h0 ⊢
          have : c 0 + z 0 + 1 - c 0 - 1 = c 0 - c 0 - 1 := by rw [h0]
          ring_nf at this
          simpa [show (-1 : ZMod 2) = 1 by decide] using this
        · rintro rfl
          ext i
          fin_cases i
          simp only [Pi.add_apply, Pi.one_apply]
          have h11 : (1 : ZMod 2) + 1 = 0 := by decide
          rw [add_assoc, h11, add_zero]
      rw [qaryProb_def]
      have h_ite : ∀ z : Fin 1 → ZMod 2,
          (if z ∈ {z : Fin 1 → ZMod 2 | D (c + z) = c} then
            qaryNoisyWeight (3 / 4) z else 0) =
            if z = 1 then qaryNoisyWeight (3 / 4) z else 0 := by
        intro z
        simp [h_mem z]
      simp_rw [h_ite]
      rw [Finset.sum_ite_eq' Finset.univ (1 : Fin 1 → ZMod 2)]
      simp [qaryNoisyWeight_def]
      norm_num
    linarith

/-- Under the literal one-way symmetry condition `IsLiteralSymmetricMLDecoder`
(`Dstar z = 0 → Dstar (z + c) = c`, `main.tex:216`), Fact 6 (`\label{bestdecoder}`,
`main.tex:218-221`) fails even on the optimal noise interval $p \in (0, (q - 1) / q]$:
over $\mathbb{F}_2^2$ with the binary repetition code $C = \{00, 11\}$ and $p = 1 / 4$,
setting $D^*(00) = 00$ and $D^*(m) = 11$ for $m \neq 00$ satisfies
`IsLiteralSymmetricMLDecoder C Dstar`, yet $\min_{c \in C} \Pr_{z \sim 1/4}[D^*(c + z) = c] =
9 / 16 < 12 / 16 = \min_{c \in C} \Pr_{z \sim 1/4}[D(c + z) = c]$ for the nearest-codeword
decoder $D$ breaking $(1, 0)$ toward $00$ and $(0, 1)$ toward $11$. -/
theorem exists_literalSymmetricMLDecoder_not_optimal :
    ∃ (C : Submodule (ZMod 2) (Fin 2 → ZMod 2))
      (Dstar D : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2)) (p : ℝ),
      p ∈ Set.Ioo (0 : ℝ) (((Fintype.card (ZMod 2) : ℝ) - 1) / (Fintype.card (ZMod 2) : ℝ)) ∧
      IsLiteralSymmetricMLDecoder C Dstar ∧
      (∀ m, D m ∈ C) ∧
      ∃ _ : DecidablePred (· ∈ (C : Set (Fin 2 → ZMod 2))),
        (Finset.univ.filter (· ∈ (C : Set (Fin 2 → ZMod 2)))).inf'
            ⟨0, by simp⟩ (fun c ↦ qaryProb p {z | Dstar (c + z) = c}) <
          (Finset.univ.filter (· ∈ (C : Set (Fin 2 → ZMod 2)))).inf'
            ⟨0, by simp⟩ (fun c ↦ qaryProb p {z | D (c + z) = c}) := by
  classical
  let ones2 : Fin 2 → ZMod 2 := ![1, 1]
  let C : Submodule (ZMod 2) (Fin 2 → ZMod 2) := TauCeti.repetitionCode (ZMod 2) (Fin 2)
  let Dstar : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) := fun m ↦ if m = 0 then 0 else ones2
  let D : (Fin 2 → ZMod 2) → (Fin 2 → ZMod 2) :=
    fun m ↦ if m = 0 ∨ m = ![1, 0] then 0 else ones2
  have h1_eq : Function.const (Fin 2) (1 : ZMod 2) = ones2 := by
    ext i
    fin_cases i <;> rfl
  have h1_mem : ones2 ∈ C := by
    rw [← h1_eq]
    exact (TauCeti.mem_repetitionCode (R := ZMod 2) (ι := Fin 2)).mpr ⟨1, rfl⟩
  have hC_mem_iff : ∀ c : Fin 2 → ZMod 2, c ∈ C ↔ c = 0 ∨ c = ones2 := by
    intro c
    rw [show C = TauCeti.repetitionCode (ZMod 2) (Fin 2) from rfl, TauCeti.mem_repetitionCode]
    constructor
    · rintro ⟨a, rfl⟩
      fin_cases a
      · left; rfl
      · right; exact h1_eq
    · rintro (rfl | rfl)
      · exact ⟨0, rfl⟩
      · exact ⟨1, h1_eq⟩
  have h_z2_dich : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have h_vec_dich :
      ∀ z : Fin 2 → ZMod 2, z = 0 ∨ z = ![1, 0] ∨ z = ![0, 1] ∨ z = ones2 := by
    intro z
    rcases h_z2_dich (z 0) with h0 | h0 <;> rcases h_z2_dich (z 1) with h1 | h1
    · left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; left; ext i; fin_cases i <;> simp [h0, h1]
    · right; right; right; ext i; fin_cases i <;> simp [h0, h1, ones2]
  have h_ones2_ne : ones2 ≠ 0 := by decide
  have h_p_mem :
      (1 / 4 : ℝ) ∈ Set.Ioo (0 : ℝ)
        (((Fintype.card (ZMod 2) : ℝ) - 1) / (Fintype.card (ZMod 2) : ℝ)) := by
    rw [ZMod.card 2]
    norm_num
  have h_lit : IsLiteralSymmetricMLDecoder C Dstar := by
    refine ⟨?_, ?_, ?_⟩
    · intro m
      dsimp [Dstar]
      split_ifs
      · exact C.zero_mem
      · exact h1_mem
    · intro m c hc
      dsimp [Dstar]
      rcases (hC_mem_iff c).mp hc with rfl | rfl
      · split_ifs with hm0
        · simp [hm0]
        · rcases h_vec_dich m with rfl | rfl | rfl | rfl
          · exact False.elim (hm0 rfl)
          · decide
          · decide
          · decide
      · split_ifs with hm0
        · subst hm0; decide
        · exact le_rfl
    · intro z c hc hz0
      have hz_eq : z = 0 := by
        dsimp [Dstar] at hz0
        split_ifs at hz0 with hz0'
        · exact hz0'
        · exact False.elim (h_ones2_ne hz0)
      subst hz_eq
      rw [zero_add]
      rcases (hC_mem_iff c).mp hc with rfl | rfl
      · simp [Dstar]
      · simp [Dstar, h_ones2_ne]
  have h_D_mem : ∀ m, D m ∈ C := by
    intro m
    dsimp [D]
    split_ifs
    · exact C.zero_mem
    · exact h1_mem
  have h_qwt : ∀ z : Fin 2 → ZMod 2,
      qaryNoisyWeight (1 / 4 : ℝ) z =
        if z = 0 then (9 / 16 : ℝ)
        else if z = ones2 then (1 / 16 : ℝ)
        else (3 / 16 : ℝ) := by
    intro z
    rcases h_vec_dich z with rfl | rfl | rfl | rfl
    · simp [qaryNoisyWeight_def, qaryCoordWeight_def]
      norm_num
    · have hne0 : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := by decide
      have hne1 : (![1, 0] : Fin 2 → ZMod 2) ≠ ones2 := by decide
      simp [hne0, hne1, qaryNoisyWeight_def, qaryCoordWeight_def, Fin.prod_univ_two]
      norm_num
    · have hne0 : (![0, 1] : Fin 2 → ZMod 2) ≠ 0 := by decide
      have hne1 : (![0, 1] : Fin 2 → ZMod 2) ≠ ones2 := by decide
      simp [hne0, hne1, qaryNoisyWeight_def, qaryCoordWeight_def, Fin.prod_univ_two]
      norm_num
    · simp [h_ones2_ne, qaryNoisyWeight_def, Fin.prod_univ_two, ones2]
      norm_num
  have h_star_0 : qaryProb (1 / 4 : ℝ) {z | Dstar (0 + z) = 0} = 9 / 16 := by
    rw [qaryProb_def]
    have h_ite : ∀ z : Fin 2 → ZMod 2,
        (if z ∈ {z : Fin 2 → ZMod 2 | Dstar (0 + z) = 0} then
          qaryNoisyWeight (1 / 4 : ℝ) z else 0) =
          if z = 0 then qaryNoisyWeight (1 / 4 : ℝ) z else 0 := by
      intro z
      by_cases hz : z = 0
      · subst hz; simp [Dstar]
      · simp [Dstar, hz, h_ones2_ne]
    simp_rw [h_ite]
    rw [Finset.sum_ite_eq' Finset.univ (0 : Fin 2 → ZMod 2)]
    simpa [Finset.mem_univ] using h_qwt 0
  have h_D_0 : qaryProb (1 / 4 : ℝ) {z | D (0 + z) = 0} = 12 / 16 := by
    rw [qaryProb_def]
    have h_univ : (Finset.univ : Finset (Fin 2 → ZMod 2)) = {0, ![1, 0], ![0, 1], ones2} := by
      ext z
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact h_vec_dich z
    rw [h_univ]
    have h_d_val : ∀ z : Fin 2 → ZMod 2,
        D (0 + z) = 0 ↔ z = 0 ∨ z = ![1, 0] := by
      intro z
      simp only [zero_add, D]
      split_ifs with h
      · exact iff_of_true rfl h
      · exact iff_of_false h_ones2_ne h
    simp_rw [Set.mem_ofPred_eq, h_d_val]
    have h0_not : (0 : Fin 2 → ZMod 2) ∉ ({![1, 0], ![0, 1], ones2} : Finset _) := by decide
    have h10_not : (![1, 0] : Fin 2 → ZMod 2) ∉ ({![0, 1], ones2} : Finset _) := by decide
    have h01_not : (![0, 1] : Fin 2 → ZMod 2) ≠ ones2 := by decide
    rw [Finset.sum_insert h0_not, Finset.sum_insert h10_not, Finset.sum_pair h01_not]
    have ht0 : ((0 : Fin 2 → ZMod 2) = 0 ∨ (0 : Fin 2 → ZMod 2) = ![1, 0]) := Or.inl rfl
    have ht10 : ((![1, 0] : Fin 2 → ZMod 2) = 0 ∨ (![1, 0] : Fin 2 → ZMod 2) = ![1, 0]) :=
      Or.inr rfl
    have hf01 : ¬((![0, 1] : Fin 2 → ZMod 2) = 0 ∨ (![0, 1] : Fin 2 → ZMod 2) = ![1, 0]) := by
      decide
    have hf11 : ¬(ones2 = 0 ∨ ones2 = ![1, 0]) := by decide
    split_ifs
    have hw0 : qaryNoisyWeight (1 / 4 : ℝ) (0 : Fin 2 → ZMod 2) = 9 / 16 := by
      simpa using h_qwt 0
    have hw10 : qaryNoisyWeight (1 / 4 : ℝ) (![1, 0] : Fin 2 → ZMod 2) = 3 / 16 := by
      have hne0 : (![1, 0] : Fin 2 → ZMod 2) ≠ 0 := by decide
      have hne1 : (![1, 0] : Fin 2 → ZMod 2) ≠ ones2 := by decide
      simpa [hne0, hne1] using h_qwt ![1, 0]
    rw [hw0, hw10]
    norm_num
  have h_D_1 : qaryProb (1 / 4 : ℝ) {z | D (ones2 + z) = ones2} = 12 / 16 := by
    have h_eq :
        qaryProb (1 / 4 : ℝ) {z | D (ones2 + z) = ones2} =
          qaryProb (1 / 4 : ℝ) {z | D (0 + z) = 0} := by
      rw [qaryProb_def, qaryProb_def]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      have h_iff : D (ones2 + z) = ones2 ↔ D (0 + z) = 0 := by
        rcases h_vec_dich z with rfl | rfl | rfl | rfl <;> decide
      simp only [Set.mem_ofPred_eq, h_iff]
    rw [h_eq, h_D_0]
  refine ⟨C, Dstar, D, 1 / 4, h_p_mem, h_lit, h_D_mem, Classical.decPred _, ?_⟩
  have h_inf_le :
      (Finset.univ.filter (· ∈ (C : Set (Fin 2 → ZMod 2)))).inf'
          ⟨0, by simp⟩ (fun c ↦ qaryProb (1 / 4 : ℝ) {z | Dstar (c + z) = c}) ≤
        9 / 16 := by
    have h0_mem : (0 : Fin 2 → ZMod 2) ∈ Finset.univ.filter (· ∈ (C : Set (Fin 2 → ZMod 2))) := by
      simp
    exact (Finset.inf'_le _ h0_mem).trans_eq h_star_0
  have h_inf_ge :
      12 / 16 ≤
        (Finset.univ.filter (· ∈ (C : Set (Fin 2 → ZMod 2)))).inf'
          ⟨0, by simp⟩ (fun c ↦ qaryProb (1 / 4 : ℝ) {z | D (c + z) = c}) := by
    refine Finset.le_inf' ⟨0, by simp⟩ _ fun c hc ↦ ?_
    have hcC : c ∈ C := (Finset.mem_filter.mp hc).2
    rcases (hC_mem_iff c).mp hcC with rfl | rfl
    · exact h_D_0.ge
    · exact h_D_1.ge
  linarith

/-! ### Section 4: Tie-Breaking Order $\prec$, Maximum-Likelihood Decoder $D^*$, and Claim 11 -/

/-- Rank of a symbol $a \in F$ in $\{0, 1, \dots, q\}$, mapping $0 \mapsto 0$ and non-zero
symbols injectively into $\{1, \dots, q\}$. -/
noncomputable def symbolRank [Fintype F] [DecidableEq F] [Zero F] (a : F) : ℕ :=
  if a = 0 then 0 else (Fintype.equivFin F a).val + 1

@[simp]
theorem symbolRank_zero [Fintype F] [DecidableEq F] [Zero F] :
    symbolRank (0 : F) = 0 := by
  simp [symbolRank]

theorem symbolRank_pos_of_ne_zero [Fintype F] [DecidableEq F] [Zero F] {a : F} (ha : a ≠ 0) :
    0 < symbolRank a := by
  simp [symbolRank, ha]

@[simp]
theorem symbolRank_eq_zero_iff [Fintype F] [DecidableEq F] [Zero F] {a : F} :
    symbolRank a = 0 ↔ a = 0 := by
  unfold symbolRank
  split_ifs with ha <;> simp [ha]

theorem symbolRank_injective [Fintype F] [DecidableEq F] [Zero F] :
    Function.Injective (symbolRank (F := F)) := by
  intro a b hab
  by_cases ha : a = 0 <;> by_cases hb : b = 0
  · rw [ha, hb]
  · simp [symbolRank, ha, hb] at hab
  · simp [symbolRank, ha, hb] at hab
  · simp only [symbolRank, ha, hb, ↓reduceIte, add_left_inj] at hab
    exact (Fintype.equivFin F).injective (Fin.ext hab)

/-- Coordinate support indicator vector in $\{0, 1\}^n$: `0` where $a_i = 0$ and `1` where
$a_i \neq 0$. -/
def supportInd {n : ℕ} [Zero F] [DecidableEq F] (a : Fin n → F) (i : Fin n) : ℕ :=
  if a i = 0 then 0 else 1

theorem supportInd_def {n : ℕ} [Zero F] [DecidableEq F] (a : Fin n → F) (i : Fin n) :
    supportInd a i = if a i = 0 then 0 else 1 :=
  rfl

@[simp]
theorem supportInd_eq_zero_iff {n : ℕ} [Zero F] [DecidableEq F] {a : Fin n → F} {i : Fin n} :
    supportInd a i = 0 ↔ a i = 0 := by
  unfold supportInd
  split_ifs with h <;> simp [h]

@[simp]
theorem supportInd_eq_one_iff {n : ℕ} [Zero F] [DecidableEq F] {a : Fin n → F} {i : Fin n} :
    supportInd a i = 1 ↔ a i ≠ 0 := by
  unfold supportInd
  split_ifs with h <;> simp [h]

theorem supportInd_eq_iff_wordSupport_eq {n : ℕ} [Zero F] [DecidableEq F] {a b : Fin n → F} :
    supportInd a = supportInd b ↔ wordSupport a = wordSupport b := by
  constructor
  · intro h
    ext i
    have hi := congr_fun h i
    simp only [mem_wordSupport_iff, ← supportInd_eq_one_iff, hi]
  · intro h
    ext i
    have hi : i ∈ wordSupport a ↔ i ∈ wordSupport b := by rw [h]
    simp only [mem_wordSupport_iff] at hi
    unfold supportInd
    by_cases hai : a i = 0
    · have hbi : b i = 0 := not_imp_not.mp hi.mpr hai
      simp [hai, hbi]
    · have hbi : b i ≠ 0 := hi.mp hai
      simp [hai, hbi]

/-- Injective key mapping words in $F^n$ into a lexicographic product order encoding the
tie-breaking total order $\prec$ of Section 4:
1. smaller Hamming weight $\mathrm{wt}(a) < \mathrm{wt}(b)$;
2. if $\mathrm{wt}(a) = \mathrm{wt}(b)$, $\mathrm{supp}(a)$ comes *after* $\mathrm{supp}(b)$
   in the $\{0, 1\}^n$ lexicographic order;
3. if $\mathrm{supp}(a) = \mathrm{supp}(b)$, $a$ comes *after* $b$ in the full lexicographic
   order induced by `symbolRank`. -/
noncomputable def wordOrderKey {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (a : Fin n → F) :
    ℕ ×ₗ Lex (Fin n → OrderDual ℕ) ×ₗ Lex (Fin n → OrderDual ℕ) :=
  toLex (hammingNorm a,
    toLex (toLex (fun i : Fin n ↦ OrderDual.toDual (supportInd a i)),
           toLex (fun i : Fin n ↦ OrderDual.toDual (symbolRank (a i)))))

theorem wordOrderKey_injective {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] :
    Function.Injective (wordOrderKey (F := F) (n := n)) := by
  intro a b hab
  have h1 := Prod.ext_iff.mp (ofLex_inj.mp hab)
  have h2 := (Prod.ext_iff.mp (ofLex_inj.mp h1.2)).2
  have h3 : (fun i : Fin n ↦ OrderDual.toDual (symbolRank (a i))) =
      fun i : Fin n ↦ OrderDual.toDual (symbolRank (b i)) :=
    ofLex_inj.mp h2
  ext i
  exact symbolRank_injective (OrderDual.toDual.injective (congr_fun h3 i))

/-- Strict tie-breaking total order $a \prec b$ on $F^n$. -/
def wordLt {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] (a b : Fin n → F) : Prop :=
  wordOrderKey a < wordOrderKey b

/-- Reflexive tie-breaking total order $a \preceq b$ on $F^n$. -/
def wordLe {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] (a b : Fin n → F) : Prop :=
  wordOrderKey a ≤ wordOrderKey b

theorem wordLt_def {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] (a b : Fin n → F) :
    wordLt a b = (wordOrderKey a < wordOrderKey b) :=
  rfl

theorem wordLe_def {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] (a b : Fin n → F) :
    wordLe a b = (wordOrderKey a ≤ wordOrderKey b) :=
  rfl

theorem wordLe_refl {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] (a : Fin n → F) :
    wordLe a a :=
  le_rfl

theorem wordLe_trans {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] {a b c : Fin n → F}
    (hab : wordLe a b) (hbc : wordLe b c) :
    wordLe a c :=
  le_trans hab hbc

theorem wordLe_antisymm {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] {a b : Fin n → F}
    (hab : wordLe a b) (hba : wordLe b a) :
    a = b :=
  wordOrderKey_injective (le_antisymm hab hba)

theorem wordLe_total {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] (a b : Fin n → F) :
    wordLe a b ∨ wordLe b a :=
  le_total (wordOrderKey a) (wordOrderKey b)

theorem wordLe_of_wordLt {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] {a b : Fin n → F}
    (h : wordLt a b) :
    wordLe a b :=
  le_of_lt h

theorem wordLt_iff_le_and_ne {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] {a b : Fin n → F} :
    wordLt a b ↔ wordLe a b ∧ a ≠ b := by
  unfold wordLt wordLe
  rw [lt_iff_le_and_ne, ne_eq, wordOrderKey_injective.eq_iff]

theorem not_wordLe_iff_wordLt {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] {a b : Fin n → F} :
    ¬wordLe a b ↔ wordLt b a :=
  not_le

theorem not_wordLt_iff_wordLe {n : ℕ} [Zero F] [Fintype F] [DecidableEq F] {a b : Fin n → F} :
    ¬wordLt a b ↔ wordLe b a :=
  not_lt

theorem wordLt_of_hammingNorm_lt {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    {a b : Fin n → F} (h : hammingNorm a < hammingNorm b) :
    wordLt a b :=
  Prod.Lex.toLex_lt_toLex.mpr (.inl h)

theorem hammingNorm_le_of_wordLe {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    {a b : Fin n → F} (h : wordLe a b) :
    hammingNorm a ≤ hammingNorm b := by
  rcases Prod.Lex.toLex_le_toLex.mp h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

/-- If $\mathrm{wt}(a) = \mathrm{wt}(b)$ and at the first coordinate $i$ where the supports of
$a$ and $b$ differ we have $a_i \neq 0$ and $b_i = 0$, then $a \prec b$. -/
theorem wordLt_of_hammingNorm_eq_of_min_diff {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    {a b : Fin n → F} (hw : hammingNorm a = hammingNorm b) (i : Fin n)
    (hai : a i ≠ 0) (hbi : b i = 0) (hmin : ∀ k < i, (a k = 0 ↔ b k = 0)) :
    wordLt a b := by
  unfold wordLt wordOrderKey
  refine Prod.Lex.toLex_lt_toLex.mpr (.inr ⟨hw, ?_⟩)
  refine Prod.Lex.toLex_lt_toLex.mpr (.inl ?_)
  refine ⟨i, fun k hk ↦ ?_, ?_⟩
  · change OrderDual.toDual (supportInd a k) = OrderDual.toDual (supportInd b k)
    rw [OrderDual.toDual_inj]
    unfold supportInd
    by_cases hak : a k = 0
    · have hbk : b k = 0 := (hmin k hk).mp hak
      simp [hak, hbk]
    · have hbk : b k ≠ 0 := not_imp_not.mpr (hmin k hk).mpr hak
      simp [hak, hbk]
  · change supportInd b i < supportInd a i
    simp [supportInd, hai, hbi]

/-- If $\mathrm{wt}(a) = \mathrm{wt}(b)$, $a \prec b$, and $\mathrm{supp}(a) \neq \mathrm{supp}(b)$,
then there is a coordinate $j \in \mathrm{supp}(a) \setminus \mathrm{supp}(b)$ strictly smaller
than every coordinate in $\mathrm{supp}(b) \setminus \mathrm{supp}(a)$. -/
theorem exists_lt_in_sdiff_of_wordLt_of_hammingNorm_eq {n : ℕ} [Zero F] [Fintype F]
    [DecidableEq F] {a b : Fin n → F} (hw : hammingNorm a = hammingNorm b)
    (hlt : wordLt a b) (hsupp : wordSupport a ≠ wordSupport b) :
    ∀ i ∈ wordSupport b \ wordSupport a, ∃ j ∈ wordSupport a \ wordSupport b, j < i := by
  rcases Prod.Lex.toLex_lt_toLex.mp hlt with h_wt | ⟨_, h_rest⟩
  · exact False.elim ((ne_of_lt h_wt) hw)
  rcases Prod.Lex.toLex_lt_toLex.mp h_rest with h_supp_lt | ⟨h_supp_eq, _⟩
  · rcases h_supp_lt with ⟨j, hj_eq, hj_lt⟩
    have hj_lt' : supportInd b j < supportInd a j := hj_lt
    have hbj0 : b j = 0 := by
      by_contra hbj
      have h1 : supportInd b j = 1 := supportInd_eq_one_iff.mpr hbj
      have h2 : supportInd a j ≤ 1 := by unfold supportInd; split_ifs <;> omega
      omega
    have haj : a j ≠ 0 := by
      by_contra haj0
      have h0 : supportInd a j = 0 := supportInd_eq_zero_iff.mpr haj0
      omega
    have hj_mem : j ∈ wordSupport a \ wordSupport b := by
      simp [haj, hbj0]
    intro i hi
    have hi_b : b i ≠ 0 := by simp only [Finset.mem_sdiff, mem_wordSupport_iff] at hi; exact hi.1
    have hi_a : a i = 0 := by
      simp only [Finset.mem_sdiff, mem_wordSupport_iff, not_not] at hi; exact hi.2
    refine ⟨j, hj_mem, ?_⟩
    by_contra h_not_lt
    rcases eq_or_lt_of_le (not_lt.mp h_not_lt) with rfl | hij
    · exact haj hi_a
    · have h_eq_i : supportInd a i = supportInd b i := OrderDual.toDual.injective (hj_eq i hij)
      simp [supportInd, hi_a, hi_b] at h_eq_i
  · have h_ind_eq : supportInd a = supportInd b := by
      ext i
      exact OrderDual.toDual.injective (congr_fun (ofLex_inj.mp h_supp_eq) i)
    exact False.elim (hsupp (supportInd_eq_iff_wordSupport_eq.mp h_ind_eq))

private theorem toLex_update_lt_of_eq {n : ℕ} {α : Type*} [LinearOrder α]
    (i : Fin n) {f g : Fin n → α} (hi : f i = g i) (v : α)
    (h : toLex f < toLex g) :
    toLex (Function.update f i v) < toLex (Function.update g i v) := by
  rcases h with ⟨j, hj_eq, hj_lt⟩
  have hj_lt' : f j < g j := hj_lt
  have hji : j ≠ i := by
    rintro rfl
    exact (ne_of_lt hj_lt') hi
  refine ⟨j, fun k hk ↦ ?_, ?_⟩
  · change Function.update f i v k = Function.update g i v k
    by_cases hki : k = i
    · subst hki; simp
    · rw [Function.update_of_ne hki, Function.update_of_ne hki]
      exact hj_eq k hk
  · change Function.update f i v j < Function.update g i v j
    rw [Function.update_of_ne hji, Function.update_of_ne hji]
    exact hj_lt'

private theorem toLex_update_le_of_eq {n : ℕ} {α : Type*} [LinearOrder α]
    (i : Fin n) {f g : Fin n → α} (hi : f i = g i) (v : α)
    (h : toLex f ≤ toLex g) :
    toLex (Function.update f i v) ≤ toLex (Function.update g i v) := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [ofLex_inj.mp heq]
  · exact le_of_lt (toLex_update_lt_of_eq i hi v hlt)

private theorem hammingNorm_update_zero_add_one {n : ℕ} [Zero F] [DecidableEq F]
    {z : Fin n → F} {i : Fin n} (hzi : z i ≠ 0) :
    hammingNorm (Function.update z i 0) + 1 = hammingNorm z := by
  simp only [← card_wordSupport_eq_hammingNorm]
  have hi_mem : i ∈ wordSupport z := mem_wordSupport_iff.mpr hzi
  have h_erase : wordSupport (Function.update z i 0) = (wordSupport z).erase i := by
    ext k
    by_cases hki : k = i
    · subst hki; simp
    · simp [hki]
  rw [h_erase]
  exact Finset.card_erase_add_one hi_mem

/-- Setting a coordinate $i$ to $0$ in two words $y, w \in F^n$ that agree at coordinate $i$
preserves the tie-breaking order $y \preceq w$. -/
theorem wordLe_update_zero_of_eq {n : ℕ} [Zero F] [Fintype F] [DecidableEq F]
    (i : Fin n) {y w : Fin n → F} (hi : y i = w i) (hle : wordLe y w) :
    wordLe (Function.update y i 0) (Function.update w i 0) := by
  by_cases hyi : y i = 0
  · have hwi : w i = 0 := hi.symm.trans hyi
    have hy_upd : Function.update y i 0 = y := by rw [← hyi, Function.update_eq_self]
    have hw_upd : Function.update w i 0 = w := by rw [← hwi, Function.update_eq_self]
    rw [hy_upd, hw_upd]
    exact hle
  · have hwi : w i ≠ 0 := by rw [← hi]; exact hyi
    have h_hy := hammingNorm_update_zero_add_one hyi
    have h_hw := hammingNorm_update_zero_add_one hwi
    have h_supp_upd : ∀ z : Fin n → F,
        (fun k ↦ OrderDual.toDual (supportInd (Function.update z i 0) k)) =
          Function.update (fun k ↦ OrderDual.toDual (supportInd z k)) i
            (OrderDual.toDual 0) := by
      intro z
      ext k
      by_cases hki : k = i
      · subst hki; simp [supportInd]
      · simp [supportInd, Function.update_of_ne hki]
    have h_rank_upd : ∀ z : Fin n → F,
        (fun k ↦ OrderDual.toDual (symbolRank (Function.update z i 0 k))) =
          Function.update (fun k ↦ OrderDual.toDual (symbolRank (z k))) i
            (OrderDual.toDual 0) := by
      intro z
      ext k
      by_cases hki : k = i
      · subst hki; simp
      · simp [Function.update_of_ne hki]
    have h_supp_i :
        OrderDual.toDual (supportInd y i) = OrderDual.toDual (supportInd w i) := by
      simp [supportInd, hi]
    have h_rank_i :
        OrderDual.toDual (symbolRank (y i)) = OrderDual.toDual (symbolRank (w i)) := by
      simp [hi]
    unfold wordLe wordOrderKey at hle ⊢
    rcases Prod.Lex.toLex_le_toLex.mp hle with h_wt_lt | ⟨h_wt_eq, h_rest⟩
    · refine le_of_lt (Prod.Lex.toLex_lt_toLex.mpr (.inl ?_))
      omega
    · refine Prod.Lex.toLex_le_toLex.mpr (.inr ⟨by omega, ?_⟩)
      rw [h_supp_upd y, h_supp_upd w, h_rank_upd y, h_rank_upd w]
      rcases Prod.Lex.toLex_le_toLex.mp h_rest with h_s_lt | ⟨h_s_eq, h_r_le⟩
      · exact le_of_lt (Prod.Lex.toLex_lt_toLex.mpr
          (.inl (toLex_update_lt_of_eq i h_supp_i _ h_s_lt)))
      · refine Prod.Lex.toLex_le_toLex.mpr (.inr ⟨?_, ?_⟩)
        · rw [ofLex_inj.mp h_s_eq]
        · exact toLex_update_le_of_eq i h_rank_i _ h_r_le

theorem exists_min_wordLe {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (z : Fin n → F) :
    ∃ c ∈ C, ∀ c' ∈ C, wordLe (z - c) (z - c') := by
  classical
  let CF : Finset (Fin n → F) := Finset.univ.filter (· ∈ (C : Set (Fin n → F)))
  have h0 : (0 : Fin n → F) ∈ CF := by simp [CF]
  obtain ⟨c, hcCF, hc_min⟩ :=
    Finset.exists_min_image CF (fun c' ↦ wordOrderKey (z - c')) ⟨0, h0⟩
  refine ⟨c, (Finset.mem_filter.mp hcCF).2, fun c' hc' ↦ ?_⟩
  exact hc_min c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'⟩)

/-- The canonical maximum-likelihood decoder $D^*(z) = \arg\min_{c \in C}^{\prec} (z - c)$
with respect to the total tie-breaking order $\prec$ on $F^n$. -/
noncomputable def mlDecoder {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (z : Fin n → F) : Fin n → F :=
  (exists_min_wordLe C z).choose

theorem mlDecoder_mem {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (z : Fin n → F) :
    mlDecoder C z ∈ C :=
  (exists_min_wordLe C z).choose_spec.1

theorem wordLe_sub_mlDecoder {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (z : Fin n → F) {c : Fin n → F} (hc : c ∈ C) :
    wordLe (z - mlDecoder C z) (z - c) :=
  (exists_min_wordLe C z).choose_spec.2 c hc

theorem mlDecoder_eq_iff {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (z c : Fin n → F) :
    mlDecoder C z = c ↔ c ∈ C ∧ ∀ c' ∈ C, wordLe (z - c) (z - c') := by
  constructor
  · rintro rfl
    exact ⟨mlDecoder_mem C z, fun c' hc' ↦ wordLe_sub_mlDecoder C z hc'⟩
  · rintro ⟨hc, hmin⟩
    have h1 := wordLe_sub_mlDecoder C z hc
    have h2 := hmin (mlDecoder C z) (mlDecoder_mem C z)
    have h_sub_eq : z - mlDecoder C z = z - c := wordLe_antisymm h1 h2
    exact sub_right_inj.mp h_sub_eq

theorem mlDecoder_eq_zero_iff {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (z : Fin n → F) :
    mlDecoder C z = 0 ↔ ∀ c' ∈ C, wordLe z (z - c') := by
  rw [mlDecoder_eq_iff]
  simp [C.zero_mem]

theorem hammingDist_mlDecoder_le {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (z : Fin n → F) {c : Fin n → F} (hc : c ∈ C) :
    hammingDist z (mlDecoder C z) ≤ hammingDist z c := by
  rw [← hammingNorm_sub_eq_hammingDist, ← hammingNorm_sub_eq_hammingDist]
  exact hammingNorm_le_of_wordLe (wordLe_sub_mlDecoder C z hc)

theorem mlDecoder_add_codeword {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (z : Fin n → F) {c : Fin n → F} (hc : c ∈ C) :
    mlDecoder C (z + c) = mlDecoder C z + c := by
  rw [mlDecoder_eq_iff]
  refine ⟨C.add_mem (mlDecoder_mem C z) hc, fun c' hc' ↦ ?_⟩
  have h1 : z + c - (mlDecoder C z + c) = z - mlDecoder C z := by abel
  have h2 : z + c - c' = z - (c' - c) := by abel
  rw [h1, h2]
  exact wordLe_sub_mlDecoder C z (C.sub_mem hc' hc)

@[simp]
theorem mlDecoder_codeword {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) {c : Fin n → F} (hc : c ∈ C) :
    mlDecoder C c = c := by
  have h0 : mlDecoder C 0 = 0 := by
    rw [mlDecoder_eq_zero_iff]
    intro c' _
    refine Prod.Lex.toLex_le_toLex.mpr ?_
    by_cases hc' : c' = 0
    · subst hc'; right; simp
    · left
      have : 0 < hammingNorm (0 - c') := by
        rw [zero_sub, hammingNorm_neg_word, hammingNorm_pos_iff]
        exact hc'
      simpa using this
  simpa [h0] using mlDecoder_add_codeword C 0 hc

/-- The canonical maximum-likelihood decoder `mlDecoder C` is a symmetric maximum-likelihood
decoder for `C`. -/
theorem isSymmetricMLDecoder_mlDecoder {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) :
    IsSymmetricMLDecoder C (mlDecoder C) := by
  refine ⟨mlDecoder_mem C, fun m c hc ↦ hammingDist_mlDecoder_le C m hc, fun z c hc ↦ ?_⟩
  rw [mlDecoder_add_codeword C z hc, add_eq_right]

/-- The decoding region $\Omega_c = \{z \in F^n : D^*(z) = c\}$ of a codeword $c \in C$. -/
def decodingRegion {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (c : Fin n → F) : Set (Fin n → F) :=
  {z | mlDecoder C z = c}

theorem decodingRegion_def {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (c : Fin n → F) :
    decodingRegion C c = {z | mlDecoder C z = c} :=
  rfl

@[simp, grind =]
theorem mem_decodingRegion_iff {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {c z : Fin n → F} :
    z ∈ decodingRegion C c ↔ mlDecoder C z = c :=
  Iff.rfl

noncomputable instance instDecidablePredMemDecodingRegion {n : ℕ} [Ring F] [Fintype F]
    [DecidableEq F] (C : Submodule F (Fin n → F)) (c : Fin n → F) :
    DecidablePred (· ∈ decodingRegion C c) :=
  fun z ↦ inferInstanceAs (Decidable (mlDecoder C z = c))

/-- The decoding region $\Omega = \Omega_0 = \{z \in F^n : D^*(z) = 0\}$ of the zero codeword. -/
def zeroDecodingRegion {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) : Set (Fin n → F) :=
  decodingRegion C 0

theorem zeroDecodingRegion_def {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) :
    zeroDecodingRegion C = decodingRegion C 0 :=
  rfl

@[simp, grind =]
theorem mem_zeroDecodingRegion_iff {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {z : Fin n → F} :
    z ∈ zeroDecodingRegion C ↔ mlDecoder C z = 0 :=
  Iff.rfl

noncomputable instance instDecidablePredMemZeroDecodingRegion {n : ℕ} [Ring F] [Fintype F]
    [DecidableEq F] (C : Submodule F (Fin n → F)) :
    DecidablePred (· ∈ zeroDecodingRegion C) :=
  fun z ↦ inferInstanceAs (Decidable (mlDecoder C z = 0))

theorem zero_mem_zeroDecodingRegion {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) :
    (0 : Fin n → F) ∈ zeroDecodingRegion C := by
  simp

/-- The decoding success probability $g(p) = \Pr_{z \sim p}[z \in \Omega]$ of `mlDecoder C`
under the $q$-ary $p$-noisy distribution. -/
noncomputable def decodingSuccessProb {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (p : ℝ) : ℝ :=
  qaryProb p (zeroDecodingRegion C)

theorem decodingSuccessProb_def {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (p : ℝ) :
    decodingSuccessProb C p = qaryProb p (zeroDecodingRegion C) :=
  rfl

/-- Translation by a codeword $c \in C$ maps $\Omega_0$ bijectively onto $\Omega_c$:
$z + c \in \Omega_c \iff z \in \Omega_0$. -/
theorem add_mem_decodingRegion_iff {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    {C : Submodule F (Fin n → F)} {c : Fin n → F} (hc : c ∈ C) (z : Fin n → F) :
    z + c ∈ decodingRegion C c ↔ z ∈ zeroDecodingRegion C := by
  simp only [mem_decodingRegion_iff, mem_zeroDecodingRegion_iff]
  exact (isSymmetricMLDecoder_mlDecoder C).add_eq_iff z hc

/-- Symmetry of the maximum-likelihood decoder $D^*$ across codewords:
$\Pr_{z \sim p}[D^*(z + c) = c] = \Pr_{z \sim p}[z \in \Omega_0]$ for all $c \in C$. -/
theorem qaryProb_mlDecoder_add_eq {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (p : ℝ) {c : Fin n → F} (hc : c ∈ C) :
    qaryProb p {z | mlDecoder C (z + c) = c} = qaryProb p (zeroDecodingRegion C) := by
  rw [qaryProb_def, qaryProb_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp only [Set.mem_ofPred_eq, mem_zeroDecodingRegion_iff,
    (isSymmetricMLDecoder_mlDecoder C).add_eq_iff z hc]

theorem qaryProb_mlDecoder_add_comm_eq {n : ℕ} [Ring F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) (p : ℝ) {c : Fin n → F} (hc : c ∈ C) :
    qaryProb p {z | mlDecoder C (c + z) = c} = decodingSuccessProb C p := by
  rw [decodingSuccessProb_def, ← qaryProb_mlDecoder_add_eq C p hc, qaryProb_def, qaryProb_def]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  simp [add_comm c z]

/-- The indicator function $\mathbb{1}_\Omega$ of the zero-codeword decoding region
$\Omega = \{z \in F^n : D^*(z) = 0\}$ is monotone decreasing. -/
theorem isMonotoneDecreasing_charFun_zeroDecodingRegion {n : ℕ} [Ring F] [Fintype F]
    [DecidableEq F] (C : Submodule F (Fin n → F)) :
    IsMonotoneDecreasing (charFun (zeroDecodingRegion C)) := by
  refine ⟨charFun_eq_zero_or_one (zeroDecodingRegion C), fun i z a ha ↦ ?_⟩
  let za : Fin n → F := Function.update z i a
  let z0 : Fin n → F := Function.update z i 0
  change charFun (zeroDecodingRegion C) za ≤ charFun (zeroDecodingRegion C) z0
  by_cases hza : za ∈ zeroDecodingRegion C
  · suffices hz0 : z0 ∈ zeroDecodingRegion C by
      simp [hza, hz0]
    rw [mem_zeroDecodingRegion_iff, mlDecoder_eq_zero_iff] at hza ⊢
    intro c hc
    have hza_c : wordLe za (za - c) := hza c hc
    by_cases hci : c i = 0
    · have h_eq_i : za i = (za - c) i := by simp [za, hci]
      have h_upd_za : Function.update za i 0 = z0 := by simp [za, z0]
      have h_upd_sub : Function.update (za - c) i 0 = z0 - c := by
        ext k
        by_cases hki : k = i
        · subst hki; simp [z0, hci]
        · simp [za, z0, Function.update_of_ne hki]
      have h_le := wordLe_update_zero_of_eq i h_eq_i hza_c
      rwa [h_upd_za, h_upd_sub] at h_le
    · refine wordLe_of_wordLt (wordLt_of_hammingNorm_lt ?_)
      have h_norm_za_le : hammingNorm za ≤ hammingNorm (za - c) :=
        hammingNorm_le_of_wordLe hza_c
      have h_za_i : za i ≠ 0 := by simp [za, ha]
      have h_z0_upd : Function.update za i 0 = z0 := by simp [za, z0]
      have h_norm_z0_lt : hammingNorm z0 < hammingNorm za := by
        have h_add := hammingNorm_update_zero_add_one h_za_i
        rw [h_z0_upd] at h_add
        omega
      have h_sub_le : hammingNorm (za - c) ≤ hammingNorm (z0 - c) := by
        simp only [← card_wordSupport_eq_hammingNorm]
        refine Finset.card_le_card fun k hk ↦ ?_
        rw [mem_wordSupport_iff] at hk ⊢
        by_cases hki : k = i
        · subst hki
          simp [z0, hci]
        · simpa [za, z0, Function.update_of_ne hki] using hk
      exact lt_of_lt_of_le h_norm_z0_lt (h_norm_za_le.trans h_sub_le)
  · simp only [charFun_apply, hza, ↓reduceIte]
    exact charFun_nonneg (zeroDecodingRegion C) z0

/-! ### Section 4: Lemma 10 (Support Difference Lower Bound) -/

/-- The minimum Hamming distance $\min_{c' \in C} d(z, c')$ from a word $z \in F^n$ to a code
$C \subseteq F^n$. -/
noncomputable def minDistToCode {n : ℕ} [DecidableEq F]
    (C : Set (Fin n → F)) (z : Fin n → F) : ℕ :=
  sInf {d : ℕ | ∃ c' ∈ C, hammingDist z c' = d}

theorem minDistToCode_def {n : ℕ} [DecidableEq F]
    (C : Set (Fin n → F)) (z : Fin n → F) :
    minDistToCode C z = sInf {d : ℕ | ∃ c' ∈ C, hammingDist z c' = d} :=
  rfl

theorem minDistToCode_le_hammingDist {n : ℕ} [DecidableEq F]
    {C : Set (Fin n → F)} (z : Fin n → F) {c' : Fin n → F} (hc' : c' ∈ C) :
    minDistToCode C z ≤ hammingDist z c' :=
  Nat.sInf_le ⟨c', hc', rfl⟩

theorem minDistToCode_eq_zero_of_mem {n : ℕ} [DecidableEq F]
    {C : Set (Fin n → F)} {z : Fin n → F} (hz : z ∈ C) :
    minDistToCode C z = 0 :=
  Nat.eq_zero_of_le_zero ((minDistToCode_le_hammingDist z hz).trans_eq (hammingDist_self z))

private theorem hammingDist_add_card_filter_eq_of_wordSupport_eq {n : ℕ} [Zero F] [DecidableEq F]
    (z c w : Fin n → F) (hw : wordSupport w = wordSupport c) :
    hammingDist z w +
        ((wordSupport c ∩ wordSupport z).filter (fun i ↦ w i = z i)).card =
      hammingDist z 0 + (wordSupport c \ wordSupport z).card := by
  let A : Finset (Fin n) := Finset.univ.filter fun i ↦ z i ≠ w i
  let B : Finset (Fin n) := (wordSupport c ∩ wordSupport z).filter fun i ↦ w i = z i
  change A.card + B.card = hammingDist z 0 + (wordSupport c \ wordSupport z).card
  have h_disj : Disjoint A B := by
    refine Finset.disjoint_left.mpr fun i hiA hiB ↦ ?_
    simp only [A, B, Finset.mem_filter] at hiA hiB
    exact hiA.2 hiB.2.symm
  have h_union : A ∪ B = wordSupport z ∪ wordSupport c := by
    ext i
    have h_wi : i ∈ wordSupport w ↔ i ∈ wordSupport c := by rw [hw]
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_inter, mem_wordSupport_iff] at h_wi ⊢
    constructor
    · rintro (hne | ⟨⟨hci, hzi⟩, _⟩)
      · by_cases hzi : z i = 0
        · right
          have hwi : w i ≠ 0 := by intro h0; exact hne (hzi.trans h0.symm)
          exact h_wi.mp hwi
        · left; exact hzi
      · left; exact hzi
    · intro h_mem
      by_cases hne : z i = w i
      · right
        rcases h_mem with hzi | hci
        · have hwi : w i ≠ 0 := hne ▸ hzi
          exact ⟨⟨h_wi.mp hwi, hzi⟩, hne.symm⟩
        · have hwi : w i ≠ 0 := h_wi.mpr hci
          have hzi : z i ≠ 0 := hne.symm ▸ hwi
          exact ⟨⟨hci, hzi⟩, hne.symm⟩
      · left; exact hne
  rw [← Finset.card_union_of_disjoint h_disj, h_union,
    ← Finset.union_sdiff_self_eq_union, Finset.card_union_of_disjoint Finset.disjoint_sdiff,
    hammingDist_zero_right, card_wordSupport_eq_hammingNorm]

/-- If $z \in \mathbb{F}_q^n$ and a non-zero codeword $c \in C$ satisfy $d(z, 0) \le d(z, c)$,
then $|\mathrm{supp}(c) \setminus \mathrm{supp}(z)| \ge d_{\min}(C) / q - d(z, c) + d(z, C)$. -/
theorem large_support {n : ℕ} [Field F] [Fintype F] [DecidableEq F]
    (C : Submodule F (Fin n → F)) {z c : Fin n → F} (hc : c ∈ C) (hc0 : c ≠ 0)
    (hdist : hammingDist z 0 ≤ hammingDist z c) :
    ((C : Set (Fin n → F)).hammingMinDist : ℝ) / (Fintype.card F : ℝ) -
      (hammingDist z c : ℝ) + (minDistToCode (C : Set (Fin n → F)) z : ℝ) ≤
      ((wordSupport c \ wordSupport z).card : ℝ) := by
  let S : Finset (Fin n) := wordSupport c \ wordSupport z
  let I : Finset (Fin n) := wordSupport c ∩ wordSupport z
  let M : Finset (Fin n) := I.filter fun i ↦ c i = z i
  let Mα : F → Finset (Fin n) := fun α ↦ I.filter fun i ↦ α * c i = z i
  let ν : ℝ := (hammingDist z c : ℝ) - (minDistToCode (C : Set (Fin n → F)) z : ℝ)
  have h_id_c := hammingDist_add_card_filter_eq_of_wordSupport_eq z c c rfl
  have h_M_le_S : M.card ≤ S.card := by
    change ((wordSupport c ∩ wordSupport z).filter fun i ↦ c i = z i).card ≤
      (wordSupport c \ wordSupport z).card
    omega
  have h_Mα_le : ∀ α ∈ Finset.univ.erase (0 : F),
      ((Mα α).card : ℝ) ≤ (S.card : ℝ) + ν := by
    intro α hα
    have hα0 : α ≠ 0 := Finset.ne_of_mem_erase hα
    have h_supp : wordSupport (α • c) = wordSupport c := by
      ext i
      simp [Pi.smul_apply, smul_eq_mul, hα0]
    have h_id_α := hammingDist_add_card_filter_eq_of_wordSupport_eq z c (α • c) h_supp
    have h_eq_nat :
        hammingDist z (α • c) + (Mα α).card = hammingDist z c + M.card :=
      h_id_α.trans h_id_c.symm
    have h_eq_real :
        (hammingDist z (α • c) : ℝ) + ((Mα α).card : ℝ) =
          (hammingDist z c : ℝ) + (M.card : ℝ) := by
      exact_mod_cast h_eq_nat
    have h_min_le :
        (minDistToCode (C : Set (Fin n → F)) z : ℝ) ≤ (hammingDist z (α • c) : ℝ) := by
      exact_mod_cast minDistToCode_le_hammingDist z (C.smul_mem α hc)
    have h_MS_real : (M.card : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast h_M_le_S
    dsimp [ν]
    linarith
  have h_sum_Mα :
      (∑ α ∈ Finset.univ.erase (0 : F), ((Mα α).card : ℝ)) = (I.card : ℝ) := by
    simp only [Mα, ← Finset.sum_boole]
    rw [Finset.sum_comm]
    have h_one : ∀ i ∈ I,
        (∑ x ∈ Finset.univ.erase (0 : F), (if x * c i = z i then (1 : ℝ) else 0)) = 1 := by
      intro i hi
      simp only [I, Finset.mem_inter, mem_wordSupport_iff] at hi
      rcases hi with ⟨hci, hzi⟩
      let α₀ : F := z i * (c i)⁻¹
      have hα₀_ne : α₀ ≠ 0 := mul_ne_zero hzi (inv_ne_zero hci)
      have hα₀_mem : α₀ ∈ Finset.univ.erase (0 : F) :=
        Finset.mem_erase.mpr ⟨hα₀_ne, Finset.mem_univ α₀⟩
      have h_iff : ∀ x : F, x * c i = z i ↔ x = α₀ := by
        intro x
        dsimp [α₀]
        constructor
        · intro hx
          rw [← hx, mul_assoc, mul_inv_cancel₀ hci, mul_one]
        · rintro rfl
          rw [mul_assoc, inv_mul_cancel₀ hci, mul_one]
      simp_rw [h_iff]
      rw [Finset.sum_ite_eq' (Finset.univ.erase (0 : F)) α₀]
      simp [hα₀_mem]
    rw [Finset.sum_congr rfl h_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  have h1 : 1 ≤ Fintype.card F := Nat.one_le_of_lt Fintype.one_lt_card
  have h_card_erase : ((Finset.univ.erase (0 : F)).card : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Nat.cast_sub h1,
      Nat.cast_one]
  have h_I_le : (I.card : ℝ) ≤ ((Fintype.card F : ℝ) - 1) * ((S.card : ℝ) + ν) := by
    rw [← h_sum_Mα]
    refine (Finset.sum_le_sum h_Mα_le).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, h_card_erase]
  have h_dmin_le : ((C : Set (Fin n → F)).hammingMinDist : ℝ) ≤ (S.card : ℝ) + (I.card : ℝ) := by
    have h_norm : (C : Set (Fin n → F)).hammingMinDist ≤ hammingNorm c :=
      Set.hammingMinDist_le_hammingNorm C.zero_mem hc hc0
    have h_part : hammingNorm c = S.card + I.card := by
      rw [← card_wordSupport_eq_hammingNorm]
      exact (Finset.card_sdiff_add_card_inter (wordSupport c) (wordSupport z)).symm
    rw [h_part] at h_norm
    exact_mod_cast h_norm
  have h_ν_nonneg : 0 ≤ ν := by
    dsimp [ν]
    have : (minDistToCode (C : Set (Fin n → F)) z : ℝ) ≤ (hammingDist z c : ℝ) := by
      exact_mod_cast minDistToCode_le_hammingDist z hc
    linarith
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := by
    exact_mod_cast (zero_lt_one.trans Fintype.one_lt_card)
  have h_total :
      ((C : Set (Fin n → F)).hammingMinDist : ℝ) ≤
        ((S.card : ℝ) + ν) * (Fintype.card F : ℝ) := by
    linarith
  have h_div := (div_le_iff₀ hq_pos).mpr h_total
  dsimp [ν, S] at h_div ⊢
  linarith

end Papers.arxiv_2410_20020
