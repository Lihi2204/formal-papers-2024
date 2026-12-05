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

public import Papers.arxiv_2403_18935.Discrepancy

import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Goodness of Decoding Algorithms and Preimage Counting Bounds

Formalization of Section III Definitions 4–5 and Lemmas 6–9 (appendix subsections
`\label{app_lem7}`–`\label{app_lem10}`) of Mohammad Moltafet, Hamid R. Sadjadpour, and Zouheir
Rezki, *"On the Semantic Security in the General Bounded Storage Model: A New Proof"*
(`arXiv:2403.18935v1`, `Main.tex`).

## Main declarations

- `Papers.«arxiv-2403.18935».isGoodDecoder`, `Papers.«arxiv-2403.18935».decoderVec`,
  `Papers.«arxiv-2403.18935».decoderNuDot`: goodness predicate
  $|\Pr[B_2(\underline{\eta}, \mathbf{Z}, \underline{X}^{-i}) = \mathbf{Z}(i, \underline{\alpha})]
  - 1/2| \ge 2^{-k/6}$, key-indexed output vector $\underline{H}(i, \underline{\eta})$, and
  sign-encoded inner product $\overline{\underline{H}(i, \underline{\eta})} \cdot
  \underline{\nu}(i, \underline{\alpha})$.
- `Papers.«arxiv-2403.18935».goodnessProb_eq`, `Papers.«arxiv-2403.18935».isGoodDecoder_iff`:
  exact identity $\Pr[B_2 = X_i] = 1/2 + (\overline{\underline{H}} \cdot \underline{\nu})/(2K)$
  and equivalence with $|\overline{\underline{H}} \cdot \underline{\nu}| \ge 2K / 2^{k/6}$.
- `Papers.«arxiv-2403.18935».goodAlphaPosSet`, `Papers.«arxiv-2403.18935».goodAlphaNegSet`,
  `Papers.«arxiv-2403.18935».goodAlphaSet`, `Papers.«arxiv-2403.18935».card_goodAlphaPosSet_le`,
  `Papers.«arxiv-2403.18935».card_goodAlphaNegSet_le`,
  `Papers.«arxiv-2403.18935».card_goodAlphaSet_lt`: good string sets $L^+$, $L^-$, $L$ and
  Cauchy–Schwarz / Gram-matrix bounds ($|L^\pm| \le 2^{0.544kn + k/3}/3$, $|L| < 2^{0.544kn + k/3}$
  for $n \ge 16$).
- `Papers.«arxiv-2403.18935».preimageFiber`,
  `Papers.«arxiv-2403.18935».prob_card_preimageFiber_lt_le`,
  `Papers.«arxiv-2403.18935».prob_isGoodDecoder_le`: preimage fiber tail bound
  $\Pr[|B_1^{-1}(B_1(\boldsymbol{\alpha}))| < 2^{0.548kn}] \le 2^{-0.002kn}$ ($\beta \le 0.45kn$)
  and goodness probability bound $\Pr[\text{good}] \le 2^{-0.002kn + 1}$ ($n \ge 167$,
  $\beta \le 0.45kn$).

## Source correspondence

- Definition 4 `\label{gooddef}` (lines 351–355): `isGoodDecoder`, `isGoodDecoder_def`.
- Definition 5 (lines 357–360): `decoderVec`, `decoderNuDot`.
- Lemma 6 `\label{equi-good-def}` (lines 363–373; proof `\label{app_lem7}`, lines 570–591):
  `goodnessProb_eq`, `isGoodDecoder_iff`.
- Lemma 7 `\label{boundongoods}` (lines 376–385; proof `\label{app_lem8}`, lines 595–630):
  `goodAlphaPosSet`, `goodAlphaNegSet`, `goodAlphaSet`, `card_goodAlphaPosSet_le`,
  `card_goodAlphaNegSet_le`, `card_goodAlphaSet_lt`.
- Lemma 8 `\label{preimage}` (lines 392–400; proof `\label{app_lem9}`, lines 635–639):
  `preimageFiber`, `prob_card_preimageFiber_lt_le`.
- Lemma 9 `\label{probalphaisgood}` (lines 403–412; proof `\label{app_lem10}`, lines 642–659):
  `prob_isGoodDecoder_le`.

## Formalization notes

- Lemma 6 `\label{equi-good-def}` states only the sufficiency direction ("is good ... if") in its
  displayed statement; `isGoodDecoder_iff` establishes both directions (`↔`).
- Lemma 7 `\label{boundongoods}` requires $n \ge 16$ (`hn : 16 ≤ n`) via `\label{alphagooddelta}`.
- Lemma 8 `\label{preimage}` requires the storage budget $\beta \le 0.45kn$ (`hβ`) used in its
  proof.
- Lemma 9 `\label{probalphaisgood}` additionally requires $n \ge 167$ (`hn : 167 ≤ n`) for step
  `(c)` ($-0.002kn + k/3 \le 0$) and evaluates $\boldsymbol{\eta} = B_1(\boldsymbol{\alpha})$ at a
  fixed punctured key $\underline{X}^{-i}$ (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2403_18935

open MeasureTheory ProbabilityTheory

private theorem card_keySpace (k n : ℕ) [NeZero n] :
    Fintype.card (KeySpace k n) = numKeys k n := by
  simp [ZMod.card, Fintype.card_fin, numKeys_def]

private theorem numKeys_pos (k n : ℕ) [NeZero n] : (0 : ℝ) < (numKeys k n : ℝ) := by
  have hn : 0 < n := NeZero.pos n
  rw [numKeys_def]
  positivity

private theorem card_alphaSpace (k n : ℕ) :
    Fintype.card (AlphaSpace k n) = 2 ^ (k * n) := by
  simp [Fintype.card_bool, Fintype.card_fin, ← pow_mul, mul_comm]

private theorem bitSign_mul_eq_ite (a b : Bool) :
    bitSign a * bitSign b = if a = b then (1 : ℝ) else -1 := by
  cases a <;> cases b <;> simp

private theorem bitSign_not (a : Bool) : bitSign (!a) = -bitSign a := by
  cases a <;> simp

/-- A decoding algorithm `B₂` using recorded output `η` and punctured key `xMinus` is good for
public random string `α` at bit index `i` when its success probability over a uniform secret key
deviates from `1 / 2` by at least `2 ^ (-k / 6)`. -/
def isGoodDecoder {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) : Prop :=
  (2 : ℝ) ^ (-(k : ℝ) / 6) ≤
    |(uniformProb (KeySpace k n)).real {Z | B₂ η Z xMinus = finalKeyBit α Z i} - 1 / 2|

/-- Definitional characterization of `isGoodDecoder`. -/
theorem isGoodDecoder_def {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) :
    isGoodDecoder i B₂ η xMinus α ↔
      (2 : ℝ) ^ (-(k : ℝ) / 6) ≤
        |(uniformProb (KeySpace k n)).real {Z | B₂ η Z xMinus = finalKeyBit α Z i} - 1 / 2| := by
  exact Iff.rfl

/-- Key-indexed output vector of `B₂` at recorded output `η` and punctured key `xMinus`. -/
def decoderVec {k n m β : ℕ} (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) : KeySpace k n → Bool :=
  fun Z ↦ B₂ η Z xMinus

/-- Pointwise evaluation of `decoderVec`. -/
@[simp]
theorem decoderVec_apply {k n m β : ℕ} (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (Z : KeySpace k n) :
    decoderVec i B₂ η xMinus Z = B₂ η Z xMinus := by
  rfl

/-- Sign-encoded inner product between `decoderVec i B₂ η xMinus` and `nuVec i α` over
`KeySpace k n`. -/
def decoderNuDot {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) : ℝ :=
  ∑ Z : KeySpace k n, vecSign (decoderVec i B₂ η xMinus) Z * nuVec i α Z

/-- Definitional expansion of `decoderNuDot`. -/
theorem decoderNuDot_def {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) :
    decoderNuDot i B₂ η xMinus α =
      ∑ Z : KeySpace k n, vecSign (decoderVec i B₂ η xMinus) Z * nuVec i α Z := by
  rfl

/-- Exact probability identity relating `B₂ η Z xMinus = finalKeyBit α Z i` under a uniform
secret key to the sign-encoded inner product `decoderNuDot i B₂ η xMinus α`. -/
theorem goodnessProb_eq {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) :
    (uniformProb (KeySpace k n)).real {Z | B₂ η Z xMinus = finalKeyBit α Z i} =
      1 / 2 + decoderNuDot i B₂ η xMinus α / (2 * (numKeys k n : ℝ)) := by
  let P : KeySpace k n → Prop := fun Z ↦ B₂ η Z xMinus = finalKeyBit α Z i
  let cEq : ℕ := (Finset.univ.filter P).card
  let cNe : ℕ := (Finset.univ.filter (fun Z ↦ ¬P Z)).card
  have hprob : (uniformProb (KeySpace k n)).real {Z | P Z} = (cEq : ℝ) / (numKeys k n : ℝ) := by
    rw [uniformProb_real_setOf, card_keySpace]
  have hdot : decoderNuDot i B₂ η xMinus α = (cEq : ℝ) - (cNe : ℝ) := by
    rw [decoderNuDot_def]
    have hterm : ∀ Z : KeySpace k n,
        vecSign (decoderVec i B₂ η xMinus) Z * nuVec i α Z = if P Z then (1 : ℝ) else -1 :=
      fun Z ↦ by simp only [vecSign_apply, decoderVec_apply, nuVec_apply, bitSign_mul_eq_ite, P]
    simp_rw [hterm]
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (KeySpace k n)) P
      (fun Z ↦ if P Z then (1 : ℝ) else -1)]
    have h1 : ∑ Z ∈ Finset.univ.filter P, (if P Z then (1 : ℝ) else -1) = (cEq : ℝ) := by
      have hconst : ∑ Z ∈ Finset.univ.filter P, (if P Z then (1 : ℝ) else -1) =
          ∑ _Z ∈ Finset.univ.filter P, (1 : ℝ) :=
        Finset.sum_congr rfl fun Z hZ ↦ by simp [(Finset.mem_filter.mp hZ).2]
      simp [hconst, cEq]
    have h2 : ∑ Z ∈ Finset.univ.filter (fun Z ↦ ¬P Z), (if P Z then (1 : ℝ) else -1) =
        -(cNe : ℝ) := by
      have hconst : ∑ Z ∈ Finset.univ.filter (fun Z ↦ ¬P Z), (if P Z then (1 : ℝ) else -1) =
          ∑ _Z ∈ Finset.univ.filter (fun Z ↦ ¬P Z), (-1 : ℝ) :=
        Finset.sum_congr rfl fun Z hZ ↦ by simp [(Finset.mem_filter.mp hZ).2]
      simp [hconst, cNe]
    rw [h1, h2]; ring
  have hcard : (cEq : ℝ) + (cNe : ℝ) = (numKeys k n : ℝ) := by
    exact_mod_cast (by rw [← card_keySpace k n]; exact Finset.card_filter_add_card_filter_not P :
      cEq + cNe = numKeys k n)
  have hK : (numKeys k n : ℝ) ≠ 0 := (numKeys_pos k n).ne'
  rw [hprob, hdot, show (cNe : ℝ) = (numKeys k n : ℝ) - (cEq : ℝ) by linarith]
  field_simp
  ring

/-- Inner-product characterization of decoder goodness: `B₂` is good for `α` if and only if
`|decoderNuDot i B₂ η xMinus α| ≥ 2 * K / 2 ^ (k / 6)`. -/
theorem isGoodDecoder_iff {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) :
    isGoodDecoder i B₂ η xMinus α ↔
      2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6) ≤ |decoderNuDot i B₂ η xMinus α| := by
  rw [isGoodDecoder_def, goodnessProb_eq]
  have hsub : 1 / 2 + decoderNuDot i B₂ η xMinus α / (2 * (numKeys k n : ℝ)) - 1 / 2 =
      decoderNuDot i B₂ η xMinus α / (2 * (numKeys k n : ℝ)) := by ring
  have hK : 0 < 2 * (numKeys k n : ℝ) := by
    have := numKeys_pos k n
    positivity
  rw [hsub, abs_div, abs_of_pos hK, le_div_iff₀ hK]
  have hpow : (2 : ℝ) ^ (-(k : ℝ) / 6) * (2 * (numKeys k n : ℝ)) =
      2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6) := by
    rw [show -(k : ℝ) / 6 = -((k : ℝ) / 6) by ring, Real.rpow_neg (by positivity)]
    ring
  rw [hpow]

/-- Positive-bias good random strings `L⁺_{H(i, η)}` where `decoderNuDot ≥ 2 * K / 2 ^ (k / 6)`. -/
noncomputable def goodAlphaPosSet {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) : Finset (AlphaSpace k n) :=
  Finset.univ.filter (fun α ↦
    2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6) ≤ decoderNuDot i B₂ η xMinus α)

/-- Negative-bias good random strings `L⁻_{H(i, η)}` where
`decoderNuDot ≤ -(2 * K / 2 ^ (k / 6))`. -/
noncomputable def goodAlphaNegSet {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) : Finset (AlphaSpace k n) :=
  Finset.univ.filter (fun α ↦
    decoderNuDot i B₂ η xMinus α ≤ -(2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6)))

/-- Full set `L_{H(i, η)}` of public random strings for which `B₂` using `η` and `xMinus` is
good. -/
noncomputable def goodAlphaSet {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) : Finset (AlphaSpace k n) :=
  Finset.univ.filter (fun α ↦
    2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6) ≤ |decoderNuDot i B₂ η xMinus α|)

/-- Membership criterion for `goodAlphaPosSet`. -/
@[simp]
theorem mem_goodAlphaPosSet {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) :
    α ∈ goodAlphaPosSet i B₂ η xMinus ↔
      2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6) ≤ decoderNuDot i B₂ η xMinus α := by
  change α ∈ Finset.univ.filter _ ↔ _
  simp

/-- Membership criterion for `goodAlphaNegSet`. -/
@[simp]
theorem mem_goodAlphaNegSet {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) :
    α ∈ goodAlphaNegSet i B₂ η xMinus ↔
      decoderNuDot i B₂ η xMinus α ≤ -(2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6)) := by
  change α ∈ Finset.univ.filter _ ↔ _
  simp

/-- Membership criterion for `goodAlphaSet`. -/
@[simp]
theorem mem_goodAlphaSet {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) :
    α ∈ goodAlphaSet i B₂ η xMinus ↔
      2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6) ≤ |decoderNuDot i B₂ η xMinus α| := by
  change α ∈ Finset.univ.filter _ ↔ _
  simp

/-- Equivalence between membership in `goodAlphaSet` and the goodness predicate `isGoodDecoder`. -/
theorem mem_goodAlphaSet_iff_isGoodDecoder {k n m β : ℕ} [NeZero n] (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) (α : AlphaSpace k n) :
    α ∈ goodAlphaSet i B₂ η xMinus ↔ isGoodDecoder i B₂ η xMinus α := by
  rw [mem_goodAlphaSet, isGoodDecoder_iff]

private theorem card_signDot_ge_le {k n m : ℕ} [NeZero n] (hn : 16 ≤ n) (i : Fin m)
    (h : KeySpace k n → Bool) :
    ((Finset.univ.filter (fun α : AlphaSpace k n ↦
        2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6) ≤
          ∑ Z : KeySpace k n, vecSign h Z * nuVec i α Z)).card : ℝ) ≤
      (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n + (k : ℝ) / 3) / 3 := by
  classical
  let K : ℝ := numKeys k n
  let R6 : ℝ := (2 : ℝ) ^ ((k : ℝ) / 6)
  let R : ℝ := (2 : ℝ) ^ ((k : ℝ) / 3)
  let thresh : ℝ := K * (2 : ℝ) ^ (-(k : ℝ) / 3)
  let S : Finset (AlphaSpace k n) :=
    Finset.univ.filter (fun α : AlphaSpace k n ↦
      2 * K / R6 ≤ ∑ Z : KeySpace k n, vecSign h Z * nuVec i α Z)
  change (S.card : ℝ) ≤ (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n + (k : ℝ) / 3) / 3
  by_cases hS0 : S.card = 0
  · rw [hS0]; simp only [Nat.cast_zero]; positivity
  · have hSpos : 0 < S.card := Nat.pos_of_ne_zero hS0
    have hKpos : 0 < K := numKeys_pos k n
    have hRpos : 0 < R := by dsimp only [R]; positivity
    have hR6_sq : R6 ^ 2 = R := by
      dsimp only [R6, R]
      rw [← Real.rpow_natCast ((2 : ℝ) ^ ((k : ℝ) / 6)) 2, ← Real.rpow_mul (by positivity)]
      ring_nf
    have hR_inv : (2 : ℝ) ^ (-(k : ℝ) / 3) = R⁻¹ := by
      dsimp only [R]
      rw [show -(k : ℝ) / 3 = -((k : ℝ) / 3) by ring, Real.rpow_neg (by positivity)]
    have hsum_lb : (S.card : ℝ) * (2 * K / R6) ≤
        ∑ Z : KeySpace k n, vecSign h Z * (∑ α ∈ S, nuVec i α Z) := by
      calc (S.card : ℝ) * (2 * K / R6)
          = ∑ _α ∈ S, (2 * K / R6) := by simp
        _ ≤ ∑ α ∈ S, ∑ Z : KeySpace k n, vecSign h Z * nuVec i α Z :=
            Finset.sum_le_sum fun α hα ↦ (Finset.mem_filter.mp hα).2
        _ = ∑ Z : KeySpace k n, ∑ α ∈ S, vecSign h Z * nuVec i α Z := Finset.sum_comm
        _ = ∑ Z : KeySpace k n, vecSign h Z * (∑ α ∈ S, nuVec i α Z) :=
            Finset.sum_congr rfl fun Z _ ↦ by rw [Finset.mul_sum]
    have hsq_lb : ((S.card : ℝ) * (2 * K / R6)) ^ 2 ≤
        (∑ Z : KeySpace k n, vecSign h Z * (∑ α ∈ S, nuVec i α Z)) ^ 2 :=
      pow_le_pow_left₀ (by dsimp only [R6]; positivity) hsum_lb 2
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (KeySpace k n))
      (fun Z ↦ vecSign h Z) (fun Z ↦ ∑ α ∈ S, nuVec i α Z)
    have hnorm_h : ∑ Z : KeySpace k n, vecSign h Z ^ 2 = K := by
      simp [vecSign_apply, bitSign_sq, K]
    have hgram_eq : ∑ Z : KeySpace k n, (∑ α ∈ S, nuVec i α Z) ^ 2 =
        ∑ α ∈ S, ∑ α' ∈ S, gramMatrix i α α' := by
      simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ ↦ ?_
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun α' _ ↦ (gramMatrix_def i α α').symm
    have hgram_abs_le : ∀ α α' : AlphaSpace k n, |gramMatrix i α α'| ≤ K := fun α α' ↦ by
      rw [gramMatrix_def]
      calc |∑ Z : KeySpace k n, nuVec i α Z * nuVec i α' Z|
          ≤ ∑ Z : KeySpace k n, |nuVec i α Z * nuVec i α' Z| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ _Z : KeySpace k n, (1 : ℝ) :=
            Finset.sum_congr rfl fun Z _ ↦ by simp [nuVec_apply, abs_bitSign]
        _ = K := by simp [K]
    have hrow_le : ∀ α : AlphaSpace k n,
        ∑ α' ∈ S, gramMatrix i α α' ≤
          K * (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) + (S.card : ℝ) * thresh := fun α ↦ by
      let Sgt := S.filter (fun α' ↦ thresh < |gramMatrix i α α'|)
      let Sle := S.filter (fun α' ↦ ¬thresh < |gramMatrix i α α'|)
      have hsplit := Finset.sum_filter_add_sum_filter_not S
        (fun α' ↦ thresh < |gramMatrix i α α'|) (fun α' ↦ |gramMatrix i α α'|)
      have hle_abs : ∑ α' ∈ S, gramMatrix i α α' ≤ ∑ α' ∈ S, |gramMatrix i α α'| :=
        Finset.sum_le_sum fun α' _ ↦ le_abs_self _
      have hgt_card : (Sgt.card : ℝ) ≤ (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) := by
        have hc1 : Sgt.card ≤ (Finset.univ.filter (fun α' : AlphaSpace k n ↦
            thresh < |gramMatrix i α α'|)).card :=
          Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
        have hc2 : (Finset.univ.filter (fun α' : AlphaSpace k n ↦
            thresh < |gramMatrix i α α'|)).card = (badDiscrepancySet k n i).card := by
          simpa [thresh, K] using card_gramMatrix_alpha_row_gt_eq (k := k) i α
        have hc12 : (Sgt.card : ℝ) ≤ ((badDiscrepancySet k n i).card : ℝ) := by
          exact_mod_cast hc1.trans_eq hc2
        exact hc12.trans (card_badDiscrepancySet_lt (k := k) hn i).le
      have hgt_sum : ∑ α' ∈ Sgt, |gramMatrix i α α'| ≤
          K * (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) := by
        calc ∑ α' ∈ Sgt, |gramMatrix i α α'|
            ≤ ∑ _α' ∈ Sgt, K := Finset.sum_le_sum fun α' _ ↦ hgram_abs_le α α'
          _ = (Sgt.card : ℝ) * K := by simp
          _ ≤ (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) * K :=
              mul_le_mul_of_nonneg_right hgt_card hKpos.le
          _ = K * (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) := mul_comm _ _
      have hle_sum : ∑ α' ∈ Sle, |gramMatrix i α α'| ≤ (S.card : ℝ) * thresh := by
        have hcard_le : (Sle.card : ℝ) ≤ (S.card : ℝ) := by
          exact_mod_cast Finset.card_le_card (Finset.filter_subset _ S)
        calc ∑ α' ∈ Sle, |gramMatrix i α α'|
            ≤ ∑ _α' ∈ Sle, thresh :=
              Finset.sum_le_sum fun α' hα' ↦ not_lt.mp (Finset.mem_filter.mp hα').2
          _ = (Sle.card : ℝ) * thresh := by simp
          _ ≤ (S.card : ℝ) * thresh :=
              mul_le_mul_of_nonneg_right hcard_le (by dsimp only [thresh]; positivity)
      linarith
    have hgram_bound : ∑ Z : KeySpace k n, (∑ α ∈ S, nuVec i α Z) ^ 2 ≤
        (S.card : ℝ) * (K * (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) + (S.card : ℝ) * thresh) := by
      rw [hgram_eq]
      calc ∑ α ∈ S, ∑ α' ∈ S, gramMatrix i α α'
          ≤ ∑ _α ∈ S, (K * (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) + (S.card : ℝ) * thresh) :=
            Finset.sum_le_sum fun α _ ↦ hrow_le α
        _ = (S.card : ℝ) * (K * (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) + (S.card : ℝ) * thresh) :=
            by simp [mul_add]
    have hcomb : ((S.card : ℝ) * K ^ 2) * (4 * ((S.card : ℝ) / R)) ≤
        ((S.card : ℝ) * K ^ 2) * ((2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) + (S.card : ℝ) / R) := by
      have h1 : ((S.card : ℝ) * (2 * K / R6)) ^ 2 ≤
          K * ((S.card : ℝ) * (K * (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) +
            (S.card : ℝ) * thresh)) := by
        calc ((S.card : ℝ) * (2 * K / R6)) ^ 2
            ≤ (∑ Z : KeySpace k n, vecSign h Z * (∑ α ∈ S, nuVec i α Z)) ^ 2 := hsq_lb
          _ ≤ (∑ Z : KeySpace k n, vecSign h Z ^ 2) *
                ∑ Z : KeySpace k n, (∑ α ∈ S, nuVec i α Z) ^ 2 := hcs
          _ = K * ∑ Z : KeySpace k n, (∑ α ∈ S, nuVec i α Z) ^ 2 := by rw [hnorm_h]
          _ ≤ K * ((S.card : ℝ) * (K * (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) +
                (S.card : ℝ) * thresh)) := mul_le_mul_of_nonneg_left hgram_bound hKpos.le
      have hfac_l : ((S.card : ℝ) * (2 * K / R6)) ^ 2 =
          ((S.card : ℝ) * K ^ 2) * (4 * ((S.card : ℝ) / R)) := by
        rw [mul_pow, div_pow, mul_pow, hR6_sq]; ring
      have hfac_r : K * ((S.card : ℝ) * (K * (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) +
            (S.card : ℝ) * thresh)) =
          ((S.card : ℝ) * K ^ 2) * ((2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) + (S.card : ℝ) / R) := by
        dsimp only [thresh]; rw [hR_inv]; ring
      rw [← hfac_l, ← hfac_r]
      exact h1
    have hlin : 4 * ((S.card : ℝ) / R) ≤
        (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) + (S.card : ℝ) / R :=
      le_of_mul_le_mul_left hcomb (by positivity)
    have hmulR : 3 * (S.card : ℝ) ≤ (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) * R := by
      rw [← div_le_iff₀ hRpos, mul_div_assoc]
      linarith
    have hrpow : (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n) * R =
        (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n + (k : ℝ) / 3) := by
      dsimp only [R]; rw [← Real.rpow_add (by positivity)]
    linarith [hrpow ▸ hmulR]

/-- For all `n ≥ 16`, the positive-bias good set `goodAlphaPosSet i B₂ η xMinus` has
cardinality at most `2 ^ (0.544 * k * n + k / 3) / 3`. -/
theorem card_goodAlphaPosSet_le {k n m β : ℕ} [NeZero n] (hn : 16 ≤ n) (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) :
    ((goodAlphaPosSet i B₂ η xMinus).card : ℝ) ≤
      (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n + (k : ℝ) / 3) / 3 := by
  have heq : goodAlphaPosSet i B₂ η xMinus =
      Finset.univ.filter (fun α : AlphaSpace k n ↦
        2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6) ≤
          ∑ Z : KeySpace k n, vecSign (decoderVec i B₂ η xMinus) Z * nuVec i α Z) := by
    ext α; simp [mem_goodAlphaPosSet, decoderNuDot_def]
  rw [heq]
  exact card_signDot_ge_le hn i (decoderVec i B₂ η xMinus)

/-- For all `n ≥ 16`, the negative-bias good set `goodAlphaNegSet i B₂ η xMinus` has
cardinality at most `2 ^ (0.544 * k * n + k / 3) / 3`. -/
theorem card_goodAlphaNegSet_le {k n m β : ℕ} [NeZero n] (hn : 16 ≤ n) (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) :
    ((goodAlphaNegSet i B₂ η xMinus).card : ℝ) ≤
      (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n + (k : ℝ) / 3) / 3 := by
  have heq : goodAlphaNegSet i B₂ η xMinus =
      Finset.univ.filter (fun α : AlphaSpace k n ↦
        2 * (numKeys k n : ℝ) / (2 : ℝ) ^ ((k : ℝ) / 6) ≤
          ∑ Z : KeySpace k n,
            vecSign (fun Z ↦ !(decoderVec i B₂ η xMinus Z)) Z * nuVec i α Z) := by
    ext α
    have hneg : ∑ Z : KeySpace k n,
          vecSign (fun Z ↦ !(decoderVec i B₂ η xMinus Z)) Z * nuVec i α Z =
        -decoderNuDot i B₂ η xMinus α := by
      rw [decoderNuDot_def, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun Z _ ↦ by simp [vecSign_apply, bitSign_not]
    rw [mem_goodAlphaNegSet, Finset.mem_filter, hneg]
    exact ⟨fun h ↦ ⟨Finset.mem_univ _, le_neg.mp h⟩, fun h ↦ le_neg.mpr h.2⟩
  rw [heq]
  exact card_signDot_ge_le hn i (fun Z ↦ !(decoderVec i B₂ η xMinus Z))

/-- For all `n ≥ 16`, the full good set `goodAlphaSet i B₂ η xMinus` has cardinality strictly
less than `2 ^ (0.544 * k * n + k / 3)`. -/
theorem card_goodAlphaSet_lt {k n m β : ℕ} [NeZero n] (hn : 16 ≤ n) (i : Fin m)
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (η : Fin β → Bool) (xMinus : {l : Fin m // l ≠ i} → Bool) :
    ((goodAlphaSet i B₂ η xMinus).card : ℝ) <
      (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n + (k : ℝ) / 3) := by
  have hsub : goodAlphaSet i B₂ η xMinus ⊆
      goodAlphaPosSet i B₂ η xMinus ∪ goodAlphaNegSet i B₂ η xMinus := by
    intro α hα
    rw [mem_goodAlphaSet] at hα
    rw [Finset.mem_union, mem_goodAlphaPosSet, mem_goodAlphaNegSet]
    rcases le_abs.mp hα with hpos | hneg
    · exact Or.inl hpos
    · exact Or.inr (le_neg.mpr hneg)
  have hcard : ((goodAlphaSet i B₂ η xMinus).card : ℝ) ≤
      ((goodAlphaPosSet i B₂ η xMinus).card : ℝ) +
        ((goodAlphaNegSet i B₂ η xMinus).card : ℝ) := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hpos := card_goodAlphaPosSet_le hn i B₂ η xMinus
  have hneg := card_goodAlphaNegSet_le hn i B₂ η xMinus
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n + (k : ℝ) / 3) := by positivity
  linarith

/-- Preimage fiber `{θ | B₁ θ = B₁ α}` of a recording function `B₁` at `α`. -/
noncomputable def preimageFiber {k n β : ℕ}
    (B₁ : AlphaSpace k n → (Fin β → Bool)) (α : AlphaSpace k n) : Finset (AlphaSpace k n) :=
  Finset.univ.filter (fun θ ↦ B₁ θ = B₁ α)

/-- Membership criterion for `preimageFiber`. -/
@[simp]
theorem mem_preimageFiber {k n β : ℕ} (B₁ : AlphaSpace k n → (Fin β → Bool))
    (α θ : AlphaSpace k n) :
    θ ∈ preimageFiber B₁ α ↔ B₁ θ = B₁ α := by
  change θ ∈ Finset.univ.filter _ ↔ _
  simp

/-- For any recording function `B₁` with output length `β ≤ 0.45 k n`, the probability over
uniform `α` that the preimage fiber of `B₁ α` has fewer than `2 ^ (0.548 k n)` elements is at
most `2 ^ (-0.002 k n)`. -/
theorem prob_card_preimageFiber_lt_le {k n β : ℕ}
    (B₁ : AlphaSpace k n → (Fin β → Bool)) (hβ : (β : ℝ) ≤ (45 : ℝ) / 100 * k * n) :
    (uniformProb (AlphaSpace k n)).real
        {α | ((preimageFiber B₁ α).card : ℝ) < (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n)} ≤
      (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) := by
  classical
  rw [uniformProb_real_setOf, card_alphaSpace]
  let fiber : (Fin β → Bool) → Finset (AlphaSpace k n) :=
    fun η ↦ Finset.univ.filter (fun α ↦ B₁ α = η)
  let smallOut : Finset (Fin β → Bool) :=
    Finset.univ.filter (fun η ↦ ((fiber η).card : ℝ) < (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n))
  have hfib_eq : ∀ α : AlphaSpace k n, preimageFiber B₁ α = fiber (B₁ α) := fun α ↦ by
    ext θ; simp [mem_preimageFiber, fiber]
  have hpart : Finset.univ.filter (fun α : AlphaSpace k n ↦
        ((preimageFiber B₁ α).card : ℝ) < (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n)) =
      smallOut.biUnion fiber := by
    ext α
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, smallOut]
    constructor
    · intro hα
      exact ⟨B₁ α, by rwa [← hfib_eq α], by simp [fiber]⟩
    · rintro ⟨η, hη, hmem⟩
      rw [hfib_eq, (Finset.mem_filter.mp hmem).2]
      exact hη
  have hdisj : Set.PairwiseDisjoint (smallOut : Set (Fin β → Bool)) fiber := by
    intro η₁ _ η₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hnum_le : ((Finset.univ.filter (fun α : AlphaSpace k n ↦
        ((preimageFiber B₁ α).card : ℝ) < (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n))).card : ℝ) ≤
      (2 : ℝ) ^ ((998 : ℝ) / 1000 * k * n) := by
    rw [hpart, Finset.card_biUnion hdisj]
    push_cast
    calc ∑ η ∈ smallOut, ((fiber η).card : ℝ)
        ≤ ∑ _η ∈ smallOut, (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n) :=
          Finset.sum_le_sum fun η hη ↦ (Finset.mem_filter.mp hη).2.le
      _ = (smallOut.card : ℝ) * (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n) := by simp
      _ ≤ (Fintype.card (Fin β → Bool) : ℝ) * (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast smallOut.card_le_univ) (by positivity)
      _ = (2 : ℝ) ^ (β : ℝ) * (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n) := by
          rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          push_cast; rw [Real.rpow_natCast]
      _ ≤ (2 : ℝ) ^ ((45 : ℝ) / 100 * k * n) * (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n) :=
          mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le (by norm_num) hβ) (by positivity)
      _ = (2 : ℝ) ^ ((998 : ℝ) / 1000 * k * n) := by
          rw [← Real.rpow_add (by positivity)]; ring_nf
  have hden_eq : ((2 ^ (k * n) : ℕ) : ℝ) = (2 : ℝ) ^ ((k : ℝ) * n) := by
    push_cast; rw [← Real.rpow_natCast (2 : ℝ) (k * n), Nat.cast_mul]
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ ((k : ℝ) * n) := by positivity
  rw [hden_eq, div_le_iff₀ hden_pos]
  calc ((Finset.univ.filter (fun α : AlphaSpace k n ↦
          ((preimageFiber B₁ α).card : ℝ) < (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n))).card : ℝ)
      ≤ (2 : ℝ) ^ ((998 : ℝ) / 1000 * k * n) := hnum_le
    _ = (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) * (2 : ℝ) ^ ((k : ℝ) * n) := by
        rw [← Real.rpow_add (by positivity)]; ring_nf

/-- For any recording function `B₁` with output length `β ≤ 0.45 k n`, any decoding algorithm
`B₂`, any `n ≥ 167`, and any punctured key `xMinus`, the probability over uniform `α` that `B₂`
using `B₁ α` is good for `α` is at most `2 ^ (-0.002 k n + 1)`. -/
theorem prob_isGoodDecoder_le {k n m β : ℕ} [NeZero n] (hn : 167 ≤ n)
    (hβ : (β : ℝ) ≤ (45 : ℝ) / 100 * k * n) (i : Fin m)
    (B₁ : AlphaSpace k n → (Fin β → Bool))
    (B₂ : (Fin β → Bool) → KeySpace k n → ({l : Fin m // l ≠ i} → Bool) → Bool)
    (xMinus : {l : Fin m // l ≠ i} → Bool) :
    (uniformProb (AlphaSpace k n)).real {α | isGoodDecoder i B₂ (B₁ α) xMinus α} ≤
      (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) := by
  classical
  let G : Finset (AlphaSpace k n) :=
    Finset.univ.filter (fun α ↦ isGoodDecoder i B₂ (B₁ α) xMinus α)
  let smallPre : Finset (AlphaSpace k n) :=
    Finset.univ.filter (fun α ↦
      ((preimageFiber B₁ α).card : ℝ) < (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n))
  let fiber : (Fin β → Bool) → Finset (AlphaSpace k n) :=
    fun η ↦ Finset.univ.filter (fun α ↦ B₁ α = η)
  let largeOut : Finset (Fin β → Bool) :=
    Finset.univ.filter (fun η ↦ (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n) ≤ ((fiber η).card : ℝ))
  have hfib_eq : ∀ α : AlphaSpace k n, preimageFiber B₁ α = fiber (B₁ α) := fun α ↦ by
    ext θ; simp [mem_preimageFiber, fiber]
  have hG_sub : G ⊆
      largeOut.biUnion (fun η ↦ fiber η ∩ goodAlphaSet i B₂ η xMinus) ∪ smallPre := by
    intro α hα
    have hgood : isGoodDecoder i B₂ (B₁ α) xMinus α := (Finset.mem_filter.mp hα).2
    rw [Finset.mem_union]
    by_cases hsm : ((preimageFiber B₁ α).card : ℝ) < (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsm⟩)
    · refine Or.inl (Finset.mem_biUnion.mpr ⟨B₁ α, ?_, ?_⟩)
      · rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by rw [← hfib_eq α]; exact not_lt.mp hsm⟩
      · rw [Finset.mem_inter, Finset.mem_filter, mem_goodAlphaSet_iff_isGoodDecoder]
        exact ⟨⟨Finset.mem_univ _, rfl⟩, hgood⟩
  have hdisj_good : Set.PairwiseDisjoint (largeOut : Set (Fin β → Bool))
      (fun η ↦ fiber η ∩ goodAlphaSet i B₂ η xMinus) := by
    intro η₁ _ η₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    exact hne ((Finset.mem_filter.mp (Finset.mem_inter.mp h1).1).2.symm.trans
      (Finset.mem_filter.mp (Finset.mem_inter.mp h2).1).2)
  have hdisj_fib : Set.PairwiseDisjoint (largeOut : Set (Fin β → Bool)) fiber := by
    intro η₁ _ η₂ _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro α h1 h2
    exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfib_bound : ∀ η ∈ largeOut,
      ((fiber η ∩ goodAlphaSet i B₂ η xMinus).card : ℝ) ≤
        ((fiber η).card : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) := by
    intro η hη
    have hη_large : (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n) ≤ ((fiber η).card : ℝ) :=
      (Finset.mem_filter.mp hη).2
    have hgood_le : ((fiber η ∩ goodAlphaSet i B₂ η xMinus).card : ℝ) ≤
        ((goodAlphaSet i B₂ η xMinus).card : ℝ) := by
      exact_mod_cast Finset.card_le_card Finset.inter_subset_right
    have hlt := card_goodAlphaSet_lt (by omega : 16 ≤ n) i B₂ η xMinus
    have hexp_split : (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n + (k : ℝ) / 3) =
        (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n) *
          (2 : ℝ) ^ (-(4 : ℝ) / 1000 * k * n + (k : ℝ) / 3) := by
      rw [← Real.rpow_add (by positivity)]; ring_nf
    have hnR : (167 : ℝ) ≤ n := by exact_mod_cast hn
    have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have htail_le : (2 : ℝ) ^ (-(4 : ℝ) / 1000 * k * n + (k : ℝ) / 3) ≤
        (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    calc ((fiber η ∩ goodAlphaSet i B₂ η xMinus).card : ℝ)
        ≤ ((goodAlphaSet i B₂ η xMinus).card : ℝ) := hgood_le
      _ ≤ (2 : ℝ) ^ ((544 : ℝ) / 1000 * k * n + (k : ℝ) / 3) := hlt.le
      _ = (2 : ℝ) ^ ((548 : ℝ) / 1000 * k * n) *
            (2 : ℝ) ^ (-(4 : ℝ) / 1000 * k * n + (k : ℝ) / 3) := hexp_split
      _ ≤ ((fiber η).card : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) :=
          mul_le_mul hη_large htail_le (by positivity) (Nat.cast_nonneg _)
  have hlarge_sum :
      ((largeOut.biUnion (fun η ↦ fiber η ∩ goodAlphaSet i B₂ η xMinus)).card : ℝ) ≤
        (Fintype.card (AlphaSpace k n) : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) := by
    rw [Finset.card_biUnion hdisj_good]; push_cast
    calc ∑ η ∈ largeOut, ((fiber η ∩ goodAlphaSet i B₂ η xMinus).card : ℝ)
        ≤ ∑ η ∈ largeOut, ((fiber η).card : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) :=
          Finset.sum_le_sum hfib_bound
      _ = ((largeOut.biUnion fiber).card : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) := by
          rw [← Finset.sum_mul, Finset.card_biUnion hdisj_fib]; push_cast; rfl
      _ ≤ (Fintype.card (AlphaSpace k n) : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) := by
          have hle : ((largeOut.biUnion fiber).card : ℝ) ≤ (Fintype.card (AlphaSpace k n) : ℝ) := by
            exact_mod_cast (largeOut.biUnion fiber).card_le_univ
          exact mul_le_mul_of_nonneg_right hle (by positivity)
  have hApos : (0 : ℝ) < (Fintype.card (AlphaSpace k n) : ℝ) := by rw [card_alphaSpace]; positivity
  have hG_le : (G.card : ℝ) ≤
      (Fintype.card (AlphaSpace k n) : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) +
        (smallPre.card : ℝ) := by
    have h1 : (G.card : ℝ) ≤
        ((largeOut.biUnion (fun η ↦ fiber η ∩ goodAlphaSet i B₂ η xMinus)).card : ℝ) +
          (smallPre.card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hG_sub).trans (Finset.card_union_le _ _)
    linarith
  have hsmall_prob : (smallPre.card : ℝ) / (Fintype.card (AlphaSpace k n) : ℝ) ≤
      (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) := by
    have hpre := prob_card_preimageFiber_lt_le B₁ hβ
    rw [uniformProb_real_setOf] at hpre
    simpa [smallPre] using hpre
  rw [uniformProb_real_setOf]
  have hdiv : (G.card : ℝ) / (Fintype.card (AlphaSpace k n) : ℝ) ≤
      (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) +
        (smallPre.card : ℝ) / (Fintype.card (AlphaSpace k n) : ℝ) := by
    calc (G.card : ℝ) / (Fintype.card (AlphaSpace k n) : ℝ)
        ≤ ((Fintype.card (AlphaSpace k n) : ℝ) * (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) +
            (smallPre.card : ℝ)) / (Fintype.card (AlphaSpace k n) : ℝ) :=
          div_le_div_of_nonneg_right hG_le hApos.le
      _ = (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) +
            (smallPre.card : ℝ) / (Fintype.card (AlphaSpace k n) : ℝ) := by field_simp
  have hdouble : (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) + (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n) =
      (2 : ℝ) ^ (-(2 : ℝ) / 1000 * k * n + 1) := by
    rw [← two_mul, mul_comm, Real.rpow_add (by positivity), Real.rpow_one]
  linarith

end Papers.arxiv_2403_18935
