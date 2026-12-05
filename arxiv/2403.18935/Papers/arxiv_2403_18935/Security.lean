module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Moltafet, Hamid R. Sadjadpour,
   Zouheir Rezki, "On the Semantic Security in the General Bounded Storage Model: A New Proof",
   arXiv:2403.18935, https://arxiv.org/abs/2403.18935. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18935.Goodness

import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Bit Security, Hybrid Semantic-Security Reduction, and Randomized Adversaries

Formalization of Section II.A Theorem 1, Section III Proposition 1, Remark 4 (line 258), and
Section III.B Lemma 10 of Mohammad Moltafet, Hamid R. Sadjadpour, and Zouheir Rezki, *"On the
Semantic Security in the General Bounded Storage Model: A New Proof"* (`arXiv:2403.18935v1`,
`Main.tex`).

## Main declarations

- **Bit security** (`Proposition 1`, `\label{bounded-lemma-1}`, lines 247–253; proof lines 413–443):
  - `Papers.«arxiv-2403.18935».bit_security_fixed_punctured`: for all $m \ge 1$, $n \ge 167$,
    $\beta \le 0.45 kn$, and any fixed punctured key $\underline{x}^{-i}$,
    $|\Pr[B_2(B_1(\boldsymbol{\alpha}), \mathbf{Z}, \underline{x}^{-i}) = X_i] - 1/2| <
    2^{-k/6} + 2^{-0.002kn + 1}$.
  - `Papers.«arxiv-2403.18935».bit_security_single_bit`: unconditional bit security for $m = 1$
    ($n \ge 167$, $\beta \le 0.45 kn$), where $\mathbf{X}^{-0}$ is empty.
- **Hybrid reduction from semantic security to bit security** (`Lemma 10`, `\label{bitsec-r-sem1}`,
  lines 446–455):
  - `Papers.«arxiv-2403.18935».hybridMessage`, `Papers.«arxiv-2403.18935».semantic_to_bit_security`:
    telescoping hybrid-message argument showing that semantic-security distinguishing advantage
    $\epsilon$ implies a deterministic bit-prediction adversary with advantage $\ge \epsilon/(2m)$
    for every $m \ge 1$.
- **Semantic security** (`Theorem 1`, `\label{Bounded-s-th}`, lines 207–212; proof lines 459–464):
  - `Papers.«arxiv-2403.18935».semantic_security_of_bit_security`: multi-bit semantic-security
    bound $m(2^{-k/6+1} + 2^{-0.002kn+2})$ whenever bit security holds for all
    $i \in \mathrm{Fin}\, m$.
  - `Papers.«arxiv-2403.18935».semantic_security_single_bit`: unconditional semantic-security
    bound $1 \cdot (2^{-k/6+1} + 2^{-0.002kn+2})$ for $1$-bit messages ($m = 1$, $n \ge 167$,
    $\beta \le 0.45 kn$).
- **Randomized adversary reduction** (`Remark 4`, lines 258–260):
  - `Papers.«arxiv-2403.18935».randomized_bit_security_of_deterministic`,
    `Papers.«arxiv-2403.18935».randomized_semantic_security_of_deterministic`,
    `Papers.«arxiv-2403.18935».randomized_bit_security_single_bit`,
    `Papers.«arxiv-2403.18935».randomized_semantic_security_single_bit`: Fubini averaging
    over finite help-string spaces reducing randomized adversaries to deterministic ones.

## Source correspondence

- Theorem `\label{Bounded-s-th}` (lines 207–212; proof lines 459–464):
  `semantic_security_of_bit_security`, `semantic_security_single_bit`,
  `randomized_semantic_security_single_bit`.
- Proposition `\label{bounded-lemma-1}` (lines 247–253; proof lines 413–443):
  `bit_security_fixed_punctured`, `bit_security_single_bit`,
  `randomized_bit_security_single_bit`.
- Remark 4 (lines 258–260):
  `randomized_bit_security_of_deterministic`, `randomized_semantic_security_of_deterministic`.
- Lemma 10 `\label{bitsec-r-sem1}` (lines 446–455):
  `hybridMessage`, `semantic_to_bit_security`.

## Formalization notes

See `README.md#formalization-notes` for the multi-bit ($m \ge 2$) parity attack against
unguarded Proposition `\label{bounded-lemma-1}` and Theorem `\label{Bounded-s-th}`, and why
Proposition 1 and Theorem 1 hold unconditionally for $m = 1$ (and for all $m \ge 1$ at fixed
$\underline{x}^{-i}$).
-/

@[expose] public section

namespace Papers.arxiv_2403_18935

open MeasureTheory ProbabilityTheory

private theorem product_prob_eq_avg {Ω₁ Ω₂ : Type*}
    [Fintype Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (P : Ω₁ → Ω₂ → Prop) :
    (uniformProb (Ω₁ × Ω₂)).real {p : Ω₁ × Ω₂ | P p.1 p.2} =
      (∑ x : Ω₁, (uniformProb Ω₂).real {y : Ω₂ | P x y}) / (Fintype.card Ω₁ : ℝ) := by
  classical
  let instFintype₂ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  rw [uniformProb_real_prod_setOf]
  simp_rw [uniformProb_real_setOf]
  have hpart : Finset.univ.filter (fun p : Ω₁ × Ω₂ ↦ P p.1 p.2) =
      (Finset.univ : Finset Ω₁).biUnion
        (fun x ↦ (Finset.univ.filter (fun y : Ω₂ ↦ P x y)).image (fun y ↦ (x, y))) := by
    ext ⟨x, y⟩
    simp
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset Ω₁)
      (fun x ↦ (Finset.univ.filter (fun y : Ω₂ ↦ P x y)).image (fun y ↦ (x, y))) := by
    intro x₁ _ x₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    simp only [Finset.mem_image, Prod.mk.injEq] at h1 h2
    obtain ⟨_, _, rfl, _⟩ := h1
    obtain ⟨_, _, hx, _⟩ := h2
    exact hne hx.symm
  rw [hpart, Finset.card_biUnion hdisj]
  have hfib : ∀ x : Ω₁,
      ((Finset.univ.filter (fun y : Ω₂ ↦ P x y)).image (fun y ↦ (x, y))).card =
        (Finset.univ.filter (fun y : Ω₂ ↦ P x y)).card := fun x ↦
    Finset.card_image_of_injective _ (fun a b h ↦ (Prod.ext_iff.mp h).2)
  simp_rw [hfib]
  push_cast
  simp_rw [div_eq_mul_inv]
  rw [← Finset.sum_mul, mul_inv]
  ring

private theorem prob_real_nonneg {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (S : Set Ω) : 0 ≤ μ.real S :=
  ENNReal.toReal_nonneg

private theorem prob_real_le_one {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω) : μ.real S ≤ 1 := by
  rw [Measure.real]
  calc (μ S).toReal ≤ (μ Set.univ).toReal :=
        ENNReal.toReal_mono (measure_ne_top μ Set.univ) (measure_mono (Set.subset_univ S))
    _ = 1 := by simp

private theorem abs_prob_sub_half_le_half {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (S : Set Ω) :
    |μ.real S - 1 / 2| ≤ 1 / 2 := by
  have h0 := prob_real_nonneg μ S
  have h1 := prob_real_le_one μ S
  rw [abs_le]
  constructor <;> linarith

/-! ### Bit Security (Proposition 1) -/

/-- Bit security for any fixed punctured key `xMinus` (`Proposition 1`, `\label{bounded-lemma-1}`):
for all $k \ge 0$, $n \ge 167$, $m \ge 1$, $\beta \le 0.45 kn$, any recording function $B_1$, any
decoding algorithm $B_2$, and any fixed punctured key $\underline{x}^{-i}$, the advantage over
uniform $(\boldsymbol{\alpha}, \mathbf{Z})$ in predicting $X_i = \mathbf{Z}(i, \boldsymbol{\alpha})$
is strictly less than $2^{-k/6} + 2^{-0.002kn + 1}$. -/
theorem bit_security_fixed_punctured {k n m β : ℕ} [NeZero n] (hn : 167 ≤ n)
    (hβ : (β : ℝ) ≤ (45 : ℝ) / 100 * k * n) (i : Fin m)
    (B₁ : AlphaSpace k n → (Fin β → Bool))
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (xMinus : {l : Fin m // l ≠ i} → Bool) :
    |(uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | B₂ (B₁ p.1) p.2 xMinus = finalKeyBit p.1 p.2 i} - 1 / 2| <
      (2 : ℝ) ^ (-(k : ℝ) / 6) + (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) := by
  classical
  let G : Finset (AlphaSpace k n) :=
    Finset.univ.filter (fun α ↦ isGoodDecoder i B₂ (B₁ α) xMinus α)
  let Bnd : Finset (AlphaSpace k n) :=
    Finset.univ.filter (fun α ↦ ¬isGoodDecoder i B₂ (B₁ α) xMinus α)
  let f : AlphaSpace k n → ℝ := fun α ↦
    (uniformProb (KeySpace k n)).real {Z | B₂ (B₁ α) Z xMinus = finalKeyBit α Z i}
  have hprob_avg :
      (uniformProb (AlphaSpace k n × KeySpace k n)).real
          {p | B₂ (B₁ p.1) p.2 xMinus = finalKeyBit p.1 p.2 i} =
        (∑ α : AlphaSpace k n, f α) / (Fintype.card (AlphaSpace k n) : ℝ) :=
    product_prob_eq_avg fun α Z ↦ B₂ (B₁ α) Z xMinus = finalKeyBit α Z i
  have hG_prob : (G.card : ℝ) / (Fintype.card (AlphaSpace k n) : ℝ) ≤
      (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) := by
    have h := prob_isGoodDecoder_le hn hβ i B₁ B₂ xMinus
    rw [uniformProb_real_setOf] at h
    exact h
  have hNpos : (0 : ℝ) < (Fintype.card (AlphaSpace k n) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h2kpos : (0 : ℝ) < (2 : ℝ) ^ (-(k : ℝ) / 6) := by positivity
  by_cases hBnd : Bnd.Nonempty
  · have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (AlphaSpace k n))
      (fun α ↦ isGoodDecoder i B₂ (B₁ α) xMinus α) f
    have hcard_split := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (AlphaSpace k n)))
      (fun α ↦ isGoodDecoder i B₂ (B₁ α) xMinus α)
    rw [Finset.card_univ] at hcard_split
    have hcardR : (G.card : ℝ) + (Bnd.card : ℝ) = (Fintype.card (AlphaSpace k n) : ℝ) := by
      exact_mod_cast hcard_split
    have hf_range : ∀ α : AlphaSpace k n, 0 ≤ f α ∧ f α ≤ 1 := fun α ↦
      ⟨prob_real_nonneg _ _, prob_real_le_one _ _⟩
    have hf_bnd : ∀ α ∈ Bnd,
        1 / 2 - (2 : ℝ) ^ (-(k : ℝ) / 6) < f α ∧
          f α < 1 / 2 + (2 : ℝ) ^ (-(k : ℝ) / 6) := by
      intro α hα
      have hnot : ¬isGoodDecoder i B₂ (B₁ α) xMinus α := (Finset.mem_filter.mp hα).2
      rw [isGoodDecoder_def, not_le, abs_lt] at hnot
      change -(2 : ℝ) ^ (-(k : ℝ) / 6) < f α - 1 / 2 ∧ f α - 1 / 2 < (2 : ℝ) ^ (-(k : ℝ) / 6)
        at hnot
      constructor <;> linarith
    have hsum_upper : ∑ α : AlphaSpace k n, f α <
        (G.card : ℝ) + (Fintype.card (AlphaSpace k n) : ℝ) *
          (1 / 2 + (2 : ℝ) ^ (-(k : ℝ) / 6)) := by
      have hG_le : ∑ α ∈ G, f α ≤ (G.card : ℝ) := by
        calc ∑ α ∈ G, f α ≤ ∑ _α ∈ G, (1 : ℝ) := Finset.sum_le_sum fun α _ ↦ (hf_range α).2
          _ = (G.card : ℝ) := by simp
      have hBnd_lt : ∑ α ∈ Bnd, f α <
          (Bnd.card : ℝ) * (1 / 2 + (2 : ℝ) ^ (-(k : ℝ) / 6)) := by
        calc ∑ α ∈ Bnd, f α
            < ∑ _α ∈ Bnd, (1 / 2 + (2 : ℝ) ^ (-(k : ℝ) / 6)) :=
              Finset.sum_lt_sum_of_nonempty hBnd fun α hα ↦ (hf_bnd α hα).2
          _ = (Bnd.card : ℝ) * (1 / 2 + (2 : ℝ) ^ (-(k : ℝ) / 6)) := by simp [mul_add]
      have hBnd_le_N : (Bnd.card : ℝ) ≤ (Fintype.card (AlphaSpace k n) : ℝ) := by
        linarith [show (0 : ℝ) ≤ (G.card : ℝ) by positivity]
      have hmul_le : (Bnd.card : ℝ) * (1 / 2 + (2 : ℝ) ^ (-(k : ℝ) / 6)) ≤
          (Fintype.card (AlphaSpace k n) : ℝ) * (1 / 2 + (2 : ℝ) ^ (-(k : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_right hBnd_le_N (by positivity)
      change ∑ α ∈ G, f α + ∑ α ∈ Bnd, f α = ∑ α : AlphaSpace k n, f α at hsplit
      linarith
    have hsum_lower :
        (Fintype.card (AlphaSpace k n) : ℝ) * (1 / 2 - (2 : ℝ) ^ (-(k : ℝ) / 6)) -
          (G.card : ℝ) < ∑ α : AlphaSpace k n, f α := by
      have hG_ge : (0 : ℝ) ≤ ∑ α ∈ G, f α := Finset.sum_nonneg fun α _ ↦ (hf_range α).1
      have hBnd_gt : (Bnd.card : ℝ) * (1 / 2 - (2 : ℝ) ^ (-(k : ℝ) / 6)) <
          ∑ α ∈ Bnd, f α := by
        calc (Bnd.card : ℝ) * (1 / 2 - (2 : ℝ) ^ (-(k : ℝ) / 6))
            = ∑ _α ∈ Bnd, (1 / 2 - (2 : ℝ) ^ (-(k : ℝ) / 6)) := by simp [mul_sub]
          _ < ∑ α ∈ Bnd, f α :=
              Finset.sum_lt_sum_of_nonempty hBnd fun α hα ↦ (hf_bnd α hα).1
      have hBnd_prod :
          (Fintype.card (AlphaSpace k n) : ℝ) * (1 / 2 - (2 : ℝ) ^ (-(k : ℝ) / 6)) -
            (G.card : ℝ) ≤
          (Bnd.card : ℝ) * (1 / 2 - (2 : ℝ) ^ (-(k : ℝ) / 6)) := by
        have h1 : (Bnd.card : ℝ) = (Fintype.card (AlphaSpace k n) : ℝ) - (G.card : ℝ) := by
          linarith
        rw [h1]
        have hle1 : 1 / 2 - (2 : ℝ) ^ (-(k : ℝ) / 6) ≤ 1 := by linarith
        nlinarith [show (0 : ℝ) ≤ (G.card : ℝ) by positivity]
      change ∑ α ∈ G, f α + ∑ α ∈ Bnd, f α = ∑ α : AlphaSpace k n, f α at hsplit
      linarith
    rw [hprob_avg, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos]
      have hG_mul : (G.card : ℝ) ≤
          (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) * (Fintype.card (AlphaSpace k n) : ℝ) :=
        (div_le_iff₀ hNpos).mp hG_prob
      linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNpos]
      have hG_mul : (G.card : ℝ) ≤
          (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) * (Fintype.card (AlphaSpace k n) : ℝ) :=
        (div_le_iff₀ hNpos).mp hG_prob
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hBnd
    have hG_univ : G = Finset.univ := by
      ext α
      simp only [Finset.mem_univ, iff_true]
      by_contra hnot
      have hnot' : ¬isGoodDecoder i B₂ (B₁ α) xMinus α :=
        fun hg ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hg⟩)
      have hmem : α ∈ Bnd := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnot'⟩
      rw [hBnd] at hmem
      exact Finset.notMem_empty α hmem
    have h1_le : (1 : ℝ) ≤ (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) := by
      rw [hG_univ, Finset.card_univ, div_self hNpos.ne'] at hG_prob
      exact hG_prob
    have hhalf := abs_prob_sub_half_le_half (uniformProb (AlphaSpace k n × KeySpace k n))
      {p | B₂ (B₁ p.1) p.2 xMinus = finalKeyBit p.1 p.2 i}
    linarith

/-- Unconditional single-bit security (`Proposition 1` for $m = 1$): when $m = 1$, $n \ge 167$, and
$\beta \le 0.45 kn$, the punctured key $\mathbf{X}^{-0}$ carries zero bits, so every recording
function $B_1$ and decoding algorithm $B_2$ satisfies
$|\Pr[B_2(B_1(\boldsymbol{\alpha}), \mathbf{Z}, \mathbf{X}^{-0}) = X_0] - 1/2| <
2^{-k/6} + 2^{-0.002kn + 1}$. -/
theorem bit_security_single_bit {k n β : ℕ} [NeZero n] (hn : 167 ≤ n)
    (hβ : (β : ℝ) ≤ (45 : ℝ) / 100 * k * n) (i : Fin 1)
    (B₁ : AlphaSpace k n → (Fin β → Bool))
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin 1 // l ≠ i} → Bool) → Bool) :
    |(uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | B₂ (B₁ p.1) p.2 (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2| <
      (2 : ℝ) ^ (-(k : ℝ) / 6) + (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) := by
  let emptyMinus : {l : Fin 1 // l ≠ i} → Bool := fun l ↦ False.elim (l.2 (Subsingleton.elim l.1 i))
  have hpunc : ∀ (α : AlphaSpace k n) (Z : KeySpace k n),
      puncturedKey α Z i = emptyMinus := fun α Z ↦ by
    ext l
    exact False.elim (l.2 (Subsingleton.elim l.1 i))
  have hset : {p : AlphaSpace k n × KeySpace k n |
        B₂ (B₁ p.1) p.2 (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} =
      {p : AlphaSpace k n × KeySpace k n |
        B₂ (B₁ p.1) p.2 emptyMinus = finalKeyBit p.1 p.2 i} := by
    ext p
    simp [hpunc]
  rw [hset]
  exact bit_security_fixed_punctured hn hβ i B₁ B₂ emptyMinus

/-! ### Hybrid Reduction from Semantic Security to Bit Security (Lemma 10) -/

/-- The $t$-th hybrid message between $\mathbf{M}^0$ and $\mathbf{M}^1$, taking the first $t$ bits
from $\mathbf{M}^1$ and the remaining bits from $\mathbf{M}^0$. -/
def hybridMessage {m : ℕ} (M₀ M₁ : Message m) (t : ℕ) : Message m :=
  fun l ↦ if l.1 < t then M₁ l else M₀ l

@[simp]
theorem hybridMessage_apply {m : ℕ} (M₀ M₁ : Message m) (t : ℕ) (l : Fin m) :
    hybridMessage M₀ M₁ t l = if l.1 < t then M₁ l else M₀ l := rfl

@[simp]
theorem hybridMessage_zero {m : ℕ} (M₀ M₁ : Message m) :
    hybridMessage M₀ M₁ 0 = M₀ := by
  ext l
  simp

@[simp]
theorem hybridMessage_self {m : ℕ} (M₀ M₁ : Message m) :
    hybridMessage M₀ M₁ m = M₁ := by
  ext l
  simp [l.isLt]

private def splicedCiphertext {m : ℕ} (M₀ M₁ : Message m) (i : Fin m)
    (xMinus : {l : Fin m // l ≠ i} → Bool) (y : Bool) : Message m :=
  fun l ↦
    if h : l = i then y
    else xor (hybridMessage M₀ M₁ i.1 l) (xMinus ⟨l, h⟩)

private lemma splicedCiphertext_of_eq_false {k n m : ℕ} [NeZero n]
    (M₀ M₁ : Message m) (i : Fin m) (α : AlphaSpace k n) (Z : KeySpace k n) (r : Bool)
    (h : finalKeyBit α Z i = xor (M₀ i) r) :
    splicedCiphertext M₀ M₁ i (puncturedKey α Z i) r =
      encrypt (hybridMessage M₀ M₁ i.1) α Z := by
  ext l
  dsimp only [splicedCiphertext]
  simp only [encrypt_apply, puncturedKey_apply]
  split_ifs with hli
  · subst hli
    simp only [hybridMessage_apply, lt_irrefl, ↓reduceIte]
    rw [h, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  · rfl

private lemma splicedCiphertext_of_ne_true {k n m : ℕ} [NeZero n]
    (M₀ M₁ : Message m) (i : Fin m) (hne : M₀ i ≠ M₁ i)
    (α : AlphaSpace k n) (Z : KeySpace k n) (r : Bool)
    (h : finalKeyBit α Z i ≠ xor (M₀ i) r) :
    splicedCiphertext M₀ M₁ i (puncturedKey α Z i) r =
      encrypt (hybridMessage M₀ M₁ (i.1 + 1)) α Z := by
  have hM1 : M₁ i = !(M₀ i) := by
    cases h0 : M₀ i <;> cases h1 : M₁ i <;> simp_all
  have hX : finalKeyBit α Z i = xor (M₁ i) r := by
    cases h0 : M₀ i <;> cases hr : r <;> cases hx : finalKeyBit α Z i <;> simp_all
  ext l
  dsimp only [splicedCiphertext]
  simp only [encrypt_apply, puncturedKey_apply]
  split_ifs with hli
  · subst hli
    simp only [hybridMessage_apply, lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
    rw [hX, ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]
  · simp only [hybridMessage_apply]
    have hval : l.1 ≠ i.1 := fun hv ↦ hli (Fin.ext hv)
    have hlt_iff : l.1 < i.1 + 1 ↔ l.1 < i.1 := by omega
    simp [hlt_iff]

private def hybridBitDecoder {k n m β : ℕ} (M₀ M₁ : Message m) (i : Fin m) (r : Bool)
    (A₂ : (Fin β → Bool) → KeySpace k n → Message m → Bool)
    (η : Fin β → Bool) (Z : KeySpace k n) (xMinus : {l : Fin m // l ≠ i} → Bool) : Bool :=
  xor (xor (M₀ i) r) (A₂ η Z (splicedCiphertext M₀ M₁ i xMinus r))

private lemma hybridBitDecoder_sum_indicator {k n m β : ℕ} [NeZero n]
    (M₀ M₁ : Message m) (i : Fin m) (hne : M₀ i ≠ M₁ i)
    (A₁ : AlphaSpace k n → (Fin β → Bool))
    (A₂ : (Fin β → Bool) → KeySpace k n → Message m → Bool)
    (p : AlphaSpace k n × KeySpace k n) :
    (if hybridBitDecoder M₀ M₁ i false A₂ (A₁ p.1) p.2 (puncturedKey p.1 p.2 i) =
        finalKeyBit p.1 p.2 i then (1 : ℝ) else 0) +
      (if hybridBitDecoder M₀ M₁ i true A₂ (A₁ p.1) p.2 (puncturedKey p.1 p.2 i) =
        finalKeyBit p.1 p.2 i then (1 : ℝ) else 0) =
    1 + (if A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ (i.1 + 1)) p.1 p.2) = true
          then (1 : ℝ) else 0) -
      (if A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ i.1) p.1 p.2) = true
        then (1 : ℝ) else 0) := by
  have hstep : ∀ r : Bool,
      (hybridBitDecoder M₀ M₁ i r A₂ (A₁ p.1) p.2 (puncturedKey p.1 p.2 i) =
        finalKeyBit p.1 p.2 i) ↔
      (if finalKeyBit p.1 p.2 i = xor (M₀ i) r then
        A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ i.1) p.1 p.2) = false
      else
        A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ (i.1 + 1)) p.1 p.2) = true) := by
    intro r
    dsimp only [hybridBitDecoder]
    split_ifs with hx
    · rw [splicedCiphertext_of_eq_false M₀ M₁ i p.1 p.2 r hx, hx]
      cases xor (M₀ i) r <;> cases A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ i.1) p.1 p.2) <;>
        decide
    · rw [splicedCiphertext_of_ne_true M₀ M₁ i hne p.1 p.2 r hx]
      have hx' : finalKeyBit p.1 p.2 i = !(xor (M₀ i) r) := by
        cases h1 : xor (M₀ i) r <;> cases h2 : finalKeyBit p.1 p.2 i <;> simp_all
      rw [hx']
      cases xor (M₀ i) r <;>
        cases A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ (i.1 + 1)) p.1 p.2) <;> decide
  have h0 := hstep false
  have h1 := hstep true
  have hexcl : (finalKeyBit p.1 p.2 i = xor (M₀ i) false) ↔
      ¬(finalKeyBit p.1 p.2 i = xor (M₀ i) true) := by
    cases M₀ i <;> cases finalKeyBit p.1 p.2 i <;> decide
  by_cases hf : finalKeyBit p.1 p.2 i = xor (M₀ i) false
  · have ht : ¬(finalKeyBit p.1 p.2 i = xor (M₀ i) true) := hexcl.mp hf
    simp only [hf, ↓reduceIte] at h0 h1
    cases hA0 : A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ i.1) p.1 p.2) <;>
      cases hA1 : A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ (i.1 + 1)) p.1 p.2) <;>
      simp_all
  · have ht : finalKeyBit p.1 p.2 i = xor (M₀ i) true := by
      cases h1 : M₀ i <;> cases h2 : finalKeyBit p.1 p.2 i <;> simp_all
    simp only [ht, ↓reduceIte] at h0 h1
    cases hA0 : A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ i.1) p.1 p.2) <;>
      cases hA1 : A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ (i.1 + 1)) p.1 p.2) <;>
      simp_all

/-- Hybrid reduction from semantic security to bit security (`Lemma 10`, `\label{bitsec-r-sem1}`,
lines 446–455): for any $k \ge 0$, $n \ge 1$, $m \ge 1$, any two messages
$\mathbf{M}^0, \mathbf{M}^1$, any recording function $A_1$, and any decoding algorithm $A_2$, if
the distinguishing advantage between $\mathbf{M}^0 \oplus \mathbf{X}$ and
$\mathbf{M}^1 \oplus \mathbf{X}$ is $\epsilon$, there exist $i \in \mathrm{Fin}\, m$, a recording
function $B_1$, and a decoding algorithm $B_2$ achieving bit-prediction advantage at least
$\epsilon / (2m)$. -/
theorem semantic_to_bit_security {k n m β : ℕ} [NeZero n] (hm1 : 1 ≤ m)
    (M₀ M₁ : Message m)
    (A₁ : AlphaSpace k n → (Fin β → Bool))
    (A₂ : (Fin β → Bool) → KeySpace k n → Message m → Bool) :
    ∃ (i : Fin m) (B₁ : AlphaSpace k n → (Fin β → Bool))
        (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool),
      B₁ = A₁ ∧
      |(uniformProb (AlphaSpace k n × KeySpace k n)).real
          {p | A₂ (A₁ p.1) p.2 (encrypt M₁ p.1 p.2) = true} -
        (uniformProb (AlphaSpace k n × KeySpace k n)).real
          {p | A₂ (A₁ p.1) p.2 (encrypt M₀ p.1 p.2) = true}| / (2 * (m : ℝ)) ≤
        |(uniformProb (AlphaSpace k n × KeySpace k n)).real
          {p | B₂ (B₁ p.1) p.2 (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2| := by
  classical
  let Ω := AlphaSpace k n × KeySpace k n
  let μ := uniformProb Ω
  let φ : ℕ → ℝ := fun t ↦
    μ.real {p : Ω | A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ t) p.1 p.2) = true}
  have htel : φ m - φ 0 = ∑ idx ∈ Finset.range m, (φ (idx + 1) - φ idx) :=
    (Finset.sum_range_sub φ m).symm
  have habs_le : |φ m - φ 0| ≤ ∑ idx ∈ Finset.range m, |φ (idx + 1) - φ idx| := by
    rw [htel]
    exact Finset.abs_sum_le_sum_abs _ _
  have havg_exists : ∃ idx ∈ Finset.range m,
      |φ m - φ 0| / (m : ℝ) ≤ |φ (idx + 1) - φ idx| := by
    by_contra hall
    push Not at hall
    have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
    have hsum_lt : ∑ idx ∈ Finset.range m, |φ (idx + 1) - φ idx| <
        ∑ _idx ∈ Finset.range m, (|φ m - φ 0| / (m : ℝ)) :=
      Finset.sum_lt_sum_of_nonempty hne hall
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum_lt
    have hmpos : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [mul_div_cancel₀ _ hmpos] at hsum_lt
    linarith
  obtain ⟨idx, hidx_mem, hidx_ge⟩ := havg_exists
  have hidx_lt : idx < m := Finset.mem_range.mp hidx_mem
  let i : Fin m := ⟨idx, hidx_lt⟩
  by_cases hMi : M₀ i = M₁ i
  · have hhyb_eq : hybridMessage M₀ M₁ (i.1 + 1) = hybridMessage M₀ M₁ i.1 := by
      ext l
      simp only [hybridMessage_apply]
      by_cases hli : l = i
      · subst hli; simp [hMi]
      · have hval : l.1 ≠ i.1 := fun hv ↦ hli (Fin.ext hv)
        have hlt_iff : l.1 < i.1 + 1 ↔ l.1 < i.1 := by omega
        simp [hlt_iff]
    have hzero : |φ m - φ 0| = 0 := by
      have hdiff0 : |φ (i.1 + 1) - φ i.1| = 0 := by simp [φ, hhyb_eq]
      have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
      have hle0 : |φ m - φ 0| / (m : ℝ) ≤ 0 := hdiff0 ▸ hidx_ge
      have hle0' : |φ m - φ 0| ≤ 0 := by simpa using (div_le_iff₀ hmpos).mp hle0
      exact le_antisymm hle0' (abs_nonneg _)
    refine ⟨i, A₁, fun _ _ _ ↦ false, rfl, ?_⟩
    have hlhs0 : |φ m - φ 0| / (2 * (m : ℝ)) = 0 := by
      rw [hzero, zero_div]
    dsimp only [φ] at hlhs0
    rw [hybridMessage_self, hybridMessage_zero] at hlhs0
    rw [hlhs0]
    exact abs_nonneg _
  · have hNpos : (0 : ℝ) < (Fintype.card Ω : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hsum_prob :
        (μ.real {p : Ω | hybridBitDecoder M₀ M₁ i false A₂ (A₁ p.1) p.2
            (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2) +
          (μ.real {p : Ω | hybridBitDecoder M₀ M₁ i true A₂ (A₁ p.1) p.2
            (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2) =
        φ (i.1 + 1) - φ i.1 := by
      dsimp only [φ]
      rw [uniformProb_real_setOf, uniformProb_real_setOf, uniformProb_real_setOf,
        uniformProb_real_setOf]
      have hcount : ∀ (P : Ω → Prop) [DecidablePred P],
          ((Finset.univ.filter P).card : ℝ) =
            ∑ p : Ω, if P p then (1 : ℝ) else 0 := fun P _ ↦ by
        rw [Finset.sum_boole]
      rw [hcount, hcount, hcount, hcount]
      have hpt :
          ∑ p : Ω,
            ((if hybridBitDecoder M₀ M₁ i false A₂ (A₁ p.1) p.2
                (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i then (1 : ℝ) else 0) +
              (if hybridBitDecoder M₀ M₁ i true A₂ (A₁ p.1) p.2
                (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i then (1 : ℝ) else 0)) =
          ∑ p : Ω,
            (1 + (if A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ (i.1 + 1)) p.1 p.2) = true
                  then (1 : ℝ) else 0) -
              (if A₂ (A₁ p.1) p.2 (encrypt (hybridMessage M₀ M₁ i.1) p.1 p.2) = true
                then (1 : ℝ) else 0)) :=
        Finset.sum_congr rfl fun p _ ↦ hybridBitDecoder_sum_indicator M₀ M₁ i hMi A₁ A₂ p
      rw [sub_add_sub_comm, ← add_div, ← Finset.sum_add_distrib, hpt, Finset.sum_sub_distrib,
        Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      field_simp
      ring
    have habs_step : |φ (i.1 + 1) - φ i.1| ≤
        |μ.real {p : Ω | hybridBitDecoder M₀ M₁ i false A₂ (A₁ p.1) p.2
            (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2| +
          |μ.real {p : Ω | hybridBitDecoder M₀ M₁ i true A₂ (A₁ p.1) p.2
            (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2| := by
      rw [← hsum_prob]
      exact abs_add_le _ _
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hdiv_step : |φ m - φ 0| / (2 * (m : ℝ)) ≤
        (|μ.real {p : Ω | hybridBitDecoder M₀ M₁ i false A₂ (A₁ p.1) p.2
            (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2| +
          |μ.real {p : Ω | hybridBitDecoder M₀ M₁ i true A₂ (A₁ p.1) p.2
            (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2|) / 2 := by
      calc |φ m - φ 0| / (2 * (m : ℝ))
          = (|φ m - φ 0| / (m : ℝ)) / 2 := by ring
        _ ≤ |φ (i.1 + 1) - φ i.1| / 2 := div_le_div_of_nonneg_right hidx_ge (by norm_num)
        _ ≤ _ := div_le_div_of_nonneg_right habs_step (by norm_num)
    dsimp only [φ] at hdiv_step
    rw [hybridMessage_self, hybridMessage_zero] at hdiv_step
    rcases le_total
        |μ.real {p : Ω | hybridBitDecoder M₀ M₁ i false A₂ (A₁ p.1) p.2
            (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2|
        |μ.real {p : Ω | hybridBitDecoder M₀ M₁ i true A₂ (A₁ p.1) p.2
            (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2| with hle | hle
    · refine ⟨i, A₁, hybridBitDecoder M₀ M₁ i true A₂, rfl, ?_⟩
      linarith
    · refine ⟨i, A₁, hybridBitDecoder M₀ M₁ i false A₂, rfl, ?_⟩
      linarith

/-! ### Semantic Security (Theorem 1) -/

/-- Multi-bit semantic-security reduction (`Theorem 1`, `\label{Bounded-s-th}`, lines 207–212;
proof lines 459–464): whenever bit-prediction advantage with recording function $A_1$ is strictly
bounded by $B$ across all bit positions $i \in \mathrm{Fin}\, m$ ($m \ge 1$), the semantic-security
distinguishing advantage between any two messages $\mathbf{M}^0, \mathbf{M}^1 \in \{0,1\}^m$ is
strictly less than $2 m B$. -/
theorem semantic_security_of_bit_security {k n m β : ℕ} [NeZero n] (hm1 : 1 ≤ m)
    (M₀ M₁ : Message m)
    (A₁ : AlphaSpace k n → (Fin β → Bool))
    (A₂ : (Fin β → Bool) → KeySpace k n → Message m → Bool)
    {B : ℝ}
    (hbit : ∀ (i : Fin m)
        (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool),
      |(uniformProb (AlphaSpace k n × KeySpace k n)).real
          {p | B₂ (A₁ p.1) p.2 (puncturedKey p.1 p.2 i) = finalKeyBit p.1 p.2 i} - 1 / 2| < B) :
    |(uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | A₂ (A₁ p.1) p.2 (encrypt M₁ p.1 p.2) = true} -
      (uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | A₂ (A₁ p.1) p.2 (encrypt M₀ p.1 p.2) = true}| < (m : ℝ) * (2 * B) := by
  obtain ⟨i, B₁, B₂, rfl, hred⟩ := semantic_to_bit_security hm1 M₀ M₁ A₁ A₂
  have hlt := lt_of_le_of_lt hred (hbit i B₂)
  have h2m : 0 < 2 * (m : ℝ) := by
    have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  rw [div_lt_iff₀ h2m] at hlt
  linarith

/-- Unconditional single-bit semantic security (`Theorem 1` for $m = 1$, `\label{Bounded-s-th}`,
lines 207–212): for all $k \ge 0$, $n \ge 167$, $\beta \le 0.45 kn$, any two $1$-bit messages
$\mathbf{M}^0, \mathbf{M}^1 \in \{0,1\}^1$, any recording function $A_1$, and any decoding
algorithm $A_2$, the distinguishing advantage is strictly less than
$1 \cdot (2^{-k/6 + 1} + 2^{-0.002kn + 2})$. -/
theorem semantic_security_single_bit {k n β : ℕ} [NeZero n] (hn : 167 ≤ n)
    (hβ : (β : ℝ) ≤ (45 : ℝ) / 100 * k * n)
    (M₀ M₁ : Message 1)
    (A₁ : AlphaSpace k n → (Fin β → Bool))
    (A₂ : (Fin β → Bool) → KeySpace k n → Message 1 → Bool) :
    |(uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | A₂ (A₁ p.1) p.2 (encrypt M₁ p.1 p.2) = true} -
      (uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | A₂ (A₁ p.1) p.2 (encrypt M₀ p.1 p.2) = true}| <
      (1 : ℝ) * ((2 : ℝ) ^ (-(k : ℝ) / 6 + 1) + (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 2)) := by
  have hsem := semantic_security_of_bit_security (le_refl 1) M₀ M₁ A₁ A₂
    (fun i B₂ ↦ bit_security_single_bit hn hβ i A₁ B₂)
  have hexp1 : 2 * (2 : ℝ) ^ (-(k : ℝ) / 6) = (2 : ℝ) ^ (-(k : ℝ) / 6 + 1) := by
    rw [mul_comm, Real.rpow_add (by positivity), Real.rpow_one]
  have hexp2 : 2 * (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) =
      (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 2) := by
    have h1 : (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 2) =
        (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) * 2 := by
      rw [show -(2 : ℝ) / 1000 * k * n + 2 = (-(2 : ℝ) / 1000 * k * n + 1) + 1 by ring,
        Real.rpow_add (by positivity), Real.rpow_one]
    linarith
  have hrhs : ((1 : ℕ) : ℝ) *
      (2 * ((2 : ℝ) ^ (-(k : ℝ) / 6) + (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1))) =
      (1 : ℝ) * ((2 : ℝ) ^ (-(k : ℝ) / 6 + 1) + (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 2)) := by
    push_cast
    linarith
  rwa [hrhs] at hsem

/-! ### Randomized Adversary Reduction (Remark 4, lines 258–260) -/

/-- Averaging reduction from randomized bit-prediction adversaries to deterministic adversaries
(`Remark 4`, lines 258–260): if every deterministic fixing `(ω₁, ω₂)` of the adversary's internal
random help strings achieves bit-prediction advantage strictly less than `B`, then the randomized
adversary over uniform `(α, Z, ω₁, ω₂)` also achieves advantage strictly less than `B`. -/
theorem randomized_bit_security_of_deterministic {k n m β : ℕ} [NeZero n]
    {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [Nonempty Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [Nonempty Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (i : Fin m)
    (B₁ : AlphaSpace k n → Ω₁ → (Fin β → Bool))
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Ω₂ → Bool)
    {B : ℝ}
    (hdet : ∀ (ω₁ : Ω₁) (ω₂ : Ω₂),
      |(uniformProb (AlphaSpace k n × KeySpace k n)).real
          {p | B₂ (B₁ p.1 ω₁) p.2 (puncturedKey p.1 p.2 i) ω₂ = finalKeyBit p.1 p.2 i} -
        1 / 2| < B) :
    |(uniformProb ((Ω₁ × Ω₂) × (AlphaSpace k n × KeySpace k n))).real
        {q | B₂ (B₁ q.2.1 q.1.1) q.2.2 (puncturedKey q.2.1 q.2.2 i) q.1.2 =
          finalKeyBit q.2.1 q.2.2 i} - 1 / 2| < B := by
  classical
  let instFintype₁ : Fintype Ω₁ := Fintype.ofFinite Ω₁
  let instFintype₂ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  let f : Ω₁ × Ω₂ → ℝ := fun ω ↦
    (uniformProb (AlphaSpace k n × KeySpace k n)).real
      {p | B₂ (B₁ p.1 ω.1) p.2 (puncturedKey p.1 p.2 i) ω.2 = finalKeyBit p.1 p.2 i}
  have havg :
      (uniformProb ((Ω₁ × Ω₂) × (AlphaSpace k n × KeySpace k n))).real
          {q | B₂ (B₁ q.2.1 q.1.1) q.2.2 (puncturedKey q.2.1 q.2.2 i) q.1.2 =
            finalKeyBit q.2.1 q.2.2 i} =
        (∑ ω : Ω₁ × Ω₂, f ω) / (Fintype.card (Ω₁ × Ω₂) : ℝ) :=
    product_prob_eq_avg fun (ω : Ω₁ × Ω₂) (p : AlphaSpace k n × KeySpace k n) ↦
      B₂ (B₁ p.1 ω.1) p.2 (puncturedKey p.1 p.2 i) ω.2 = finalKeyBit p.1 p.2 i
  have hNpos : (0 : ℝ) < (Fintype.card (Ω₁ × Ω₂) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Finset.univ : Finset (Ω₁ × Ω₂)).Nonempty := Finset.univ_nonempty
  rw [havg, abs_lt]
  constructor
  · rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos]
    calc (-B + 1 / 2) * (Fintype.card (Ω₁ × Ω₂) : ℝ)
        = ∑ _ω : Ω₁ × Ω₂, (-B + 1 / 2) := by simp [mul_comm]; ring
      _ < ∑ ω : Ω₁ × Ω₂, f ω :=
          Finset.sum_lt_sum_of_nonempty hne fun ω _ ↦ by
            have h := (abs_lt.mp (hdet ω.1 ω.2)).1
            dsimp only [f]; linarith
  · rw [sub_lt_iff_lt_add, div_lt_iff₀ hNpos]
    calc ∑ ω : Ω₁ × Ω₂, f ω
        < ∑ _ω : Ω₁ × Ω₂, (B + 1 / 2) :=
          Finset.sum_lt_sum_of_nonempty hne fun ω _ ↦ by
            have h := (abs_lt.mp (hdet ω.1 ω.2)).2
            dsimp only [f]; linarith
      _ = (B + 1 / 2) * (Fintype.card (Ω₁ × Ω₂) : ℝ) := by simp [mul_comm]; ring

/-- Averaging reduction from randomized semantic-security adversaries to deterministic adversaries
(`Remark 4`, lines 258–260): if every deterministic fixing `(ω₁, ω₂)` of the adversary's internal
random help strings has distinguishing advantage strictly less than `B`, then the randomized
adversary over uniform `(α, Z, ω₁, ω₂)` also has distinguishing advantage strictly less than `B`. -/
theorem randomized_semantic_security_of_deterministic {k n m β : ℕ} [NeZero n]
    {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [Nonempty Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [Nonempty Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (M₀ M₁ : Message m)
    (A₁ : AlphaSpace k n → Ω₁ → (Fin β → Bool))
    (A₂ : (Fin β → Bool) → KeySpace k n → Message m → Ω₂ → Bool)
    {B : ℝ}
    (hdet : ∀ (ω₁ : Ω₁) (ω₂ : Ω₂),
      |(uniformProb (AlphaSpace k n × KeySpace k n)).real
          {p | A₂ (A₁ p.1 ω₁) p.2 (encrypt M₁ p.1 p.2) ω₂ = true} -
        (uniformProb (AlphaSpace k n × KeySpace k n)).real
          {p | A₂ (A₁ p.1 ω₁) p.2 (encrypt M₀ p.1 p.2) ω₂ = true}| < B) :
    |(uniformProb ((Ω₁ × Ω₂) × (AlphaSpace k n × KeySpace k n))).real
        {q | A₂ (A₁ q.2.1 q.1.1) q.2.2 (encrypt M₁ q.2.1 q.2.2) q.1.2 = true} -
      (uniformProb ((Ω₁ × Ω₂) × (AlphaSpace k n × KeySpace k n))).real
        {q | A₂ (A₁ q.2.1 q.1.1) q.2.2 (encrypt M₀ q.2.1 q.2.2) q.1.2 = true}| < B := by
  classical
  let instFintype₁ : Fintype Ω₁ := Fintype.ofFinite Ω₁
  let instFintype₂ : Fintype Ω₂ := Fintype.ofFinite Ω₂
  let d : Ω₁ × Ω₂ → ℝ := fun ω ↦
    (uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | A₂ (A₁ p.1 ω.1) p.2 (encrypt M₁ p.1 p.2) ω.2 = true} -
      (uniformProb (AlphaSpace k n × KeySpace k n)).real
        {p | A₂ (A₁ p.1 ω.1) p.2 (encrypt M₀ p.1 p.2) ω.2 = true}
  have havg1 := product_prob_eq_avg fun (ω : Ω₁ × Ω₂) (p : AlphaSpace k n × KeySpace k n) ↦
    A₂ (A₁ p.1 ω.1) p.2 (encrypt M₁ p.1 p.2) ω.2 = true
  have havg0 := product_prob_eq_avg fun (ω : Ω₁ × Ω₂) (p : AlphaSpace k n × KeySpace k n) ↦
    A₂ (A₁ p.1 ω.1) p.2 (encrypt M₀ p.1 p.2) ω.2 = true
  have hNpos : (0 : ℝ) < (Fintype.card (Ω₁ × Ω₂) : ℝ) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hne : (Finset.univ : Finset (Ω₁ × Ω₂)).Nonempty := Finset.univ_nonempty
  have hdiff_eq :
      (uniformProb ((Ω₁ × Ω₂) × (AlphaSpace k n × KeySpace k n))).real
          {q | A₂ (A₁ q.2.1 q.1.1) q.2.2 (encrypt M₁ q.2.1 q.2.2) q.1.2 = true} -
        (uniformProb ((Ω₁ × Ω₂) × (AlphaSpace k n × KeySpace k n))).real
          {q | A₂ (A₁ q.2.1 q.1.1) q.2.2 (encrypt M₀ q.2.1 q.2.2) q.1.2 = true} =
      (∑ ω : Ω₁ × Ω₂, d ω) / (Fintype.card (Ω₁ × Ω₂) : ℝ) := by
    rw [havg1, havg0, ← sub_div, ← Finset.sum_sub_distrib]
  rw [hdiff_eq, abs_div, abs_of_pos hNpos, div_lt_iff₀ hNpos]
  calc |∑ ω : Ω₁ × Ω₂, d ω|
      ≤ ∑ ω : Ω₁ × Ω₂, |d ω| := Finset.abs_sum_le_sum_abs _ _
    _ < ∑ _ω : Ω₁ × Ω₂, B := Finset.sum_lt_sum_of_nonempty hne fun ω _ ↦ hdet ω.1 ω.2
    _ = B * (Fintype.card (Ω₁ × Ω₂) : ℝ) := by simp [mul_comm]

/-- Randomized single-bit bit security (`Proposition 1` + `Remark 4`, lines 247–260): for $m = 1$,
$n \ge 167$, and $\beta \le 0.45 kn$, any randomized recording function $B_1$ and randomized
decoding algorithm $B_2$ over finite nonempty help-string spaces $(\Omega_1, \Omega_2)$ satisfy
$|\Pr[B_2(B_1(\boldsymbol{\alpha}, \omega_1), \mathbf{Z}, \mathbf{X}^{-0}, \omega_2) = X_0]
- 1/2| < 2^{-k/6} + 2^{-0.002kn + 1}$. -/
theorem randomized_bit_security_single_bit {k n β : ℕ} [NeZero n] (hn : 167 ≤ n)
    (hβ : (β : ℝ) ≤ (45 : ℝ) / 100 * k * n)
    {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [Nonempty Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [Nonempty Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (i : Fin 1)
    (B₁ : AlphaSpace k n → Ω₁ → (Fin β → Bool))
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin 1 // l ≠ i} → Bool) → Ω₂ → Bool) :
    |(uniformProb ((Ω₁ × Ω₂) × (AlphaSpace k n × KeySpace k n))).real
        {q | B₂ (B₁ q.2.1 q.1.1) q.2.2 (puncturedKey q.2.1 q.2.2 i) q.1.2 =
          finalKeyBit q.2.1 q.2.2 i} - 1 / 2| <
      (2 : ℝ) ^ (-(k : ℝ) / 6) + (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) :=
  randomized_bit_security_of_deterministic i B₁ B₂ fun ω₁ ω₂ ↦
    bit_security_single_bit hn hβ i (fun α ↦ B₁ α ω₁) (fun η Z xMinus ↦ B₂ η Z xMinus ω₂)

/-- Randomized single-bit semantic security (`Theorem 1` + `Remark 4`, lines 207–212 and 258–260):
for $m = 1$, $n \ge 167$, and $\beta \le 0.45 kn$, any randomized adversary $(A_1, A_2)$ over
finite nonempty help-string spaces $(\Omega_1, \Omega_2)$ has distinguishing advantage strictly less
than $1 \cdot (2^{-k/6 + 1} + 2^{-0.002kn + 2})$. -/
theorem randomized_semantic_security_single_bit {k n β : ℕ} [NeZero n] (hn : 167 ≤ n)
    (hβ : (β : ℝ) ≤ (45 : ℝ) / 100 * k * n)
    {Ω₁ Ω₂ : Type*}
    [Finite Ω₁] [Nonempty Ω₁] [MeasurableSpace Ω₁] [MeasurableSingletonClass Ω₁]
    [Finite Ω₂] [Nonempty Ω₂] [MeasurableSpace Ω₂] [MeasurableSingletonClass Ω₂]
    (M₀ M₁ : Message 1)
    (A₁ : AlphaSpace k n → Ω₁ → (Fin β → Bool))
    (A₂ : (Fin β → Bool) → KeySpace k n → Message 1 → Ω₂ → Bool) :
    |(uniformProb ((Ω₁ × Ω₂) × (AlphaSpace k n × KeySpace k n))).real
        {q | A₂ (A₁ q.2.1 q.1.1) q.2.2 (encrypt M₁ q.2.1 q.2.2) q.1.2 = true} -
      (uniformProb ((Ω₁ × Ω₂) × (AlphaSpace k n × KeySpace k n))).real
        {q | A₂ (A₁ q.2.1 q.1.1) q.2.2 (encrypt M₀ q.2.1 q.2.2) q.1.2 = true}| <
      (1 : ℝ) * ((2 : ℝ) ^ (-(k : ℝ) / 6 + 1) + (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 2)) :=
  randomized_semantic_security_of_deterministic M₀ M₁ A₁ A₂ fun ω₁ ω₂ ↦
    semantic_security_single_bit hn hβ M₀ M₁ (fun α ↦ A₁ α ω₁) (fun η Z C ↦ A₂ η Z C ω₂)

/-! ### Non-Vacuity / Intended-Domain Sanity Check -/

/-- Non-vacuity check on concrete intended-domain parameters ($k = 12$, $n = 200$, $\beta = 1000$,
$m = 1$): all hypotheses of `semantic_security_single_bit` hold jointly and yield a strictly
nontrivial distinguishing-advantage bound `< 1`. -/
theorem semantic_security_single_bit_nonvacuous :
    167 ≤ (200 : ℕ) ∧ ((1000 : ℕ) : ℝ) ≤ (45 : ℝ) / 100 * 12 * 200 ∧
      (1 : ℝ) * ((2 : ℝ) ^ (-(12 : ℝ) / 6 + 1) +
        (2 : ℝ) ^ (-(2 : ℝ) / 1000 * 12 * 200 + 2)) < 1 := by
  refine ⟨by omega, by norm_num, ?_⟩
  have h1 : (2 : ℝ) ^ (-(12 : ℝ) / 6 + 1) = 1 / 2 := by
    rw [show -(12 : ℝ) / 6 + 1 = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    norm_num
  have h2 : (2 : ℝ) ^ (-(2 : ℝ) / 1000 * 12 * 200 + 2) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
    exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by norm_num)
  linarith

end Papers.arxiv_2403_18935
