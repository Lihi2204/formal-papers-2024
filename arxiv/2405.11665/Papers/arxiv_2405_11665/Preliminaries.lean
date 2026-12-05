module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Amartya Goswami and Themba Dube, "Revisiting Baer elements", arXiv:2405.11665 (v1),
https://arxiv.org/abs/2405.11665v1 (published in Int. Electron. J. Algebra, 37 (2025), pp. 201-219).
Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Order.MultiplicativeLattice.Basic

/-!
# Preliminaries for Revisiting Baer Elements (`arXiv:2405.11665`, Section 2)

This module formalizes the standing multiplicative-lattice preliminaries of Section 2 of
Goswami--Dube, *Revisiting Baer elements* (`arXiv:2405.11665`), connecting the paper's notation
and preliminary lemmas directly to `PaperLib.Order.MultiplicativeLattice.Basic`.

## Main declarations

- `Papers.arxiv_2405_11665.mul_le_left_paper`,
  `Papers.arxiv_2405_11665.mul_le_inf_paper`,
  `Papers.arxiv_2405_11665.mul_bot_paper`,
  `Papers.arxiv_2405_11665.mul_le_mul_right_paper`,
  `Papers.arxiv_2405_11665.mul_le_mul_paper`: Lemma `\label{bip}` (1)--(5).
- `Papers.arxiv_2405_11665.exists_isMaximal_le_paper`: Lemma `\label{flm}` (existence of
  maximal elements above every proper element when `⊤` is compact).
- `Papers.arxiv_2405_11665.radical_eq_sInf_isPrime_paper`,
  `Papers.arxiv_2405_11665.radical_eq_sInf_isMinimalPrimeOver_paper`: display
  `\label{empp}` characterizing the radical as the infimum of prime / minimal prime elements over
  `x`.
- `Papers.arxiv_2405_11665.ann_anti_paper`,
  `Papers.arxiv_2405_11665.le_ann_ann_paper`,
  `Papers.arxiv_2405_11665.ann_ann_ann_paper`,
  `Papers.arxiv_2405_11665.ann_ann_mul_eq_inf_paper`,
  `Papers.arxiv_2405_11665.ann_mul_le_ann_mul_paper`: Lemma `\label{pae}` (1)--(5).
- `Papers.arxiv_2405_11665.annihilatorSet_eq_range_ann_ann`: the set-equality
  $\{x^\perp \mid x \in L\} = \{y^{\perp\perp} \mid y \in L\}$ and its Boolean algebra structure
  (`MultiplicativeLattice.Annihilator.instCompleteBooleanAlgebra`).

## Source correspondence

All references are to `main.tex` (`arXiv:2405.11665`):
- Section 2 (`\label{prlm}`, lines 119--197):
  - `\label{bip}` (lines 126--141): `mul_le_left_paper`, `mul_le_inf_paper`, `mul_bot_paper`,
    `mul_le_mul_right_paper`, `mul_le_mul_paper`.
  - `\label{flm}` (lines 155--157): `exists_isMaximal_le_paper`.
  - `\label{empp}` (lines 167--170): `radical_eq_sInf_isPrime_paper`,
    `radical_eq_sInf_isMinimalPrimeOver_paper`.
  - `\label{pae}` (lines 176--190): `ann_anti_paper`, `le_ann_ann_paper`, `ann_ann_ann_paper`,
    `ann_ann_mul_eq_inf_paper`, `ann_mul_le_ann_mul_paper`.
  - Annihilator set equality & Boolean algebra remark (lines 192--196):
    `annihilatorSet_eq_range_ann_ann` and `Annihilator.instCompleteBooleanAlgebra`.
-/

@[expose] public section

namespace Papers.arxiv_2405_11665

open MultiplicativeLattice

section ElementaryMul

section QuantaleMul

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L]

/-- Lemma `\label{bip}`(3): $x \cdot 0 = 0$ for all $x \in L$. -/
theorem mul_bot_paper (x : L) : x * ⊥ = ⊥ :=
  Quantale.mul_bot

/-- Lemma `\label{bip}`(4): if $x \le y$, then $x z \le y z$ for all $x, y, z \in L$. -/
theorem mul_le_mul_right_paper {x y : L} (h : x ≤ y) (z : L) : x * z ≤ y * z :=
  mul_le_mul_right' h z

/-- Lemma `\label{bip}`(5): if $x \le y$ and $u \le v$, then $x u \le y v$. -/
theorem mul_le_mul_paper {x y u v : L} (hxy : x ≤ y) (huv : u ≤ v) : x * u ≤ y * v :=
  mul_le_mul hxy huv

/-- Lemma `\label{pae}`(1): if $a \le b$, then $b^\perp \le a^\perp$. -/
theorem ann_anti_paper {a b : L} (h : a ≤ b) : ann b ≤ ann a :=
  ann_anti h

/-- Lemma `\label{pae}`(2): $a \le a^{\perp\perp}$. -/
theorem le_ann_ann_paper (a : L) : a ≤ ann (ann a) :=
  le_ann_ann a

/-- Lemma `\label{pae}`(3): $a^{\perp\perp\perp} = a^\perp$. -/
theorem ann_ann_ann_paper (a : L) : ann (ann (ann a)) = ann a :=
  ann_ann_ann a

/-- Lemma `\label{pae}`(5): if $a^\perp \le b^\perp$, then $(a c)^\perp \le (b c)^\perp$. -/
theorem ann_mul_le_ann_mul_paper {a b : L} (h : ann a ≤ ann b) (c : L) :
    ann (a * c) ≤ ann (b * c) :=
  ann_mul_le_ann_mul h c

/-- The annihilator set $\mathfrak{A}(L)$ satisfies
$\{x^\perp \mid x \in L\} = \{y^{\perp\perp} \mid y \in L\}$. -/
theorem annihilatorSet_eq_range_ann_ann :
    {z : L | ∃ x : L, z = ann x} = {z : L | ∃ y : L, z = ann (ann y)} := by
  ext z
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨ann x, (ann_ann_ann x).symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨ann y, rfl⟩

end QuantaleMul

/-- Lemma `\label{flm}`: if $\top$ is compact in $L$, then every proper element $a$ lies below a
maximal element $m$. -/
theorem exists_isMaximal_le_paper {L : Type*} [CompleteLattice L]
    (htop : IsCompactElement (⊤ : L)) {a : L} (ha : IsProper a) :
    ∃ m : L, IsMaximal m ∧ a ≤ m :=
  exists_isMaximal_le htop ha

section IntegralMul

variable {L : Type*} [CommMonoid L] [CompleteLattice L] [IsQuantale L] [IsIntegral L]

/-- Lemma `\label{bip}`(1): $x y \le x$ for all $x, y \in L$. -/
theorem mul_le_left_paper (x y : L) : x * y ≤ x :=
  mul_le_left x y

/-- Lemma `\label{bip}`(2): $x y \le x \wedge y$ for all $x, y \in L$. -/
theorem mul_le_inf_paper (x y : L) : x * y ≤ x ⊓ y :=
  mul_le_inf x y

/-- Display `\label{empp}` (first identity): $\sqrt{x} = \bigwedge \{p \in \mathfrak{P}(L) \mid
x \le p\}$. -/
theorem radical_eq_sInf_isPrime_paper [IsCompactlyGeneratedMul L] (x : L) :
    radical x = sInf {p : L | IsPrime p ∧ x ≤ p} :=
  radical_eq_sInf_isPrime x

/-- Display `\label{empp}` (second identity): $\sqrt{x} = \bigwedge \{p \in \mathfrak{P}(L) \mid
p\text{ minimal prime over } x\}$. -/
theorem radical_eq_sInf_isMinimalPrimeOver_paper [IsCompactlyGeneratedMul L] (x : L) :
    radical x = sInf {p : L | IsMinimalPrimeOver x p} :=
  radical_eq_sInf_isMinimalPrimeOver x

/-- Lemma `\label{pae}`(4): $a^{\perp\perp} \wedge b^{\perp\perp} = (a b)^{\perp\perp}$ in a
reduced multiplicative lattice. -/
theorem ann_ann_mul_eq_inf_paper [IsReduced L] (a b : L) :
    ann (ann a) ⊓ ann (ann b) = ann (ann (a * b)) :=
  ann_ann_mul_eq_inf a b

end IntegralMul

end ElementaryMul

end Papers.arxiv_2405_11665
