module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anita Pasotti, "Shiftable
   Heffter spaces", arXiv:2412.15685, https://arxiv.org/abs/2412.15685v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_15685.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Recursive Construction for Shiftable Heffter Spaces

Formalization of the recursive product construction from Section 2 of Marco Buratti and Anita
Pasotti, *Shiftable Heffter Spaces* (`arXiv:2412.15685v1`), proved under standard Lean axioms.

Given a shiftable $(v, k; r)$ Heffter space and a resolvable $(w, n; r)$ space, the signed shift
operation $a \star_v b$ produces a shiftable $(vw, kn; r)$ Heffter space of the same degree $r$.

## Main declarations

- `Papers.arxiv_2412_15685.starOp`: binary operation $a \star_v b$ equal to $a + bv$ for
  $0 \le a$ and $a - bv$ for $a < 0$, together with sign-preservation, oddness away from zero,
  and injectivity on bounded integer intervals.
- `Papers.arxiv_2412_15685.starBlock`, `Papers.arxiv_2412_15685.starClass`: block-level and
  parallel-class-level $\star_v$ products, positive/negative part decompositions, cardinalities,
  zero-sum preservation (`sum_starBlock_eq_zero`), and integer half-set preservation
  (`IsIntHalfSet.starBlock`).
- `Papers.arxiv_2412_15685.IsShiftableHeffterSystem.star`: degree-$1$ product of a shiftable
  $(v, k)$ Heffter system with a $(w, n; 1)$ resolvable space on $[0, w - 1]$.
- `Papers.arxiv_2412_15685.card_inter_starBlock_le_one`,
  `Papers.arxiv_2412_15685.isShiftableHeffterSpace_star_two`: block-intersection bound and
  degree-$2$ product construction.
- `Papers.arxiv_2412_15685.IsShiftableHeffterSpace.star`,
  `Papers.arxiv_2412_15685.exists_isShiftableHeffterSpace_mul`: explicit construction on
  $[0, w - 1]$ and general universe-polymorphic existence of a shiftable $(vw, kn; r)$ Heffter
  space from a shiftable $(v, k; r)$ Heffter space and any $(w, n; r)$ resolvable space.

## Source correspondence

- `main.tex` (`arXiv:2412.15685v1`):
  - Lines 265–268 (Theorem 2.1): `exists_isShiftableHeffterSpace_mul` and explicit `[0, w - 1]`
    form `IsShiftableHeffterSpace.star`.
  - Lines 270–275: binary operation $\star$ (`starOp`), block product $A \star B$ (`starBlock`),
    and family product $\mathcal{A} \star \mathcal{B}$ (`starClass`).
  - Lines 278–304 (Case 1, $r = 1$): positive/negative decompositions, zero-sum identity
    (`sum_starBlock_eq_zero`), half-set property (`IsIntHalfSet.starBlock`), and
    `IsShiftableHeffterSystem.star`.
  - Lines 306–320 (Case 2, $r = 2$): orthogonality bound `card_inter_starBlock_le_one` and
    `isShiftableHeffterSpace_star_two`.
  - Lines 322–331 (Case 3, general $r$): `IsShiftableHeffterSpace.star` and
    `exists_isShiftableHeffterSpace_mul`.
-/

public section

namespace Papers.arxiv_2412_15685

open Finset BlockDesign

/-! ### Signed Shift Binary Operation $\star$ -/

/-- Signed shift binary operation on integers defined by $a + bv$ if $0 \le a$ and $a - bv$ if
$a < 0$. -/
def starOp (v : ℕ) (a b : ℤ) : ℤ :=
  if 0 ≤ a then a + b * (v : ℤ) else a - b * (v : ℤ)

/-- Definitional equation for `starOp`. -/
lemma starOp_def (v : ℕ) (a b : ℤ) :
    starOp v a b = if 0 ≤ a then a + b * (v : ℤ) else a - b * (v : ℤ) := by
  rfl

/-- Evaluation of `starOp` on a nonnegative first argument. -/
lemma starOp_of_nonneg {v : ℕ} {a : ℤ} (ha : 0 ≤ a) (b : ℤ) :
    starOp v a b = a + b * (v : ℤ) := by
  rw [starOp_def, ite_eq_left_iff.mpr fun h ↦ absurd ha h]

/-- Evaluation of `starOp` on a strictly positive first argument. -/
lemma starOp_of_pos {v : ℕ} {a : ℤ} (ha : 0 < a) (b : ℤ) :
    starOp v a b = a + b * (v : ℤ) :=
  starOp_of_nonneg ha.le b

/-- Evaluation of `starOp` on a strictly negative first argument. -/
lemma starOp_of_neg {v : ℕ} {a : ℤ} (ha : a < 0) (b : ℤ) :
    starOp v a b = a - b * (v : ℤ) := by
  rw [starOp_def, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr ha)]

/-- For nonzero `a`, negating `starOp v a b` negates the first argument. -/
lemma neg_starOp {v : ℕ} {a : ℤ} (ha : a ≠ 0) (b : ℤ) :
    -(starOp v a b) = starOp v (-a) b := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [starOp_of_neg hneg, starOp_of_pos (neg_pos.mpr hneg)]
    ring
  · rw [starOp_of_pos hpos, starOp_of_neg (neg_lt_zero.mpr hpos)]
    ring

/-- For nonzero `a` and nonnegative `b`, `starOp v a b` is positive iff `a` is positive. -/
lemma starOp_pos_iff {v : ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : 0 ≤ b) :
    0 < starOp v a b ↔ 0 < a := by
  have hbv : 0 ≤ b * (v : ℤ) := mul_nonneg hb (Nat.cast_nonneg v)
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · rw [starOp_of_neg hneg]
    omega
  · rw [starOp_of_pos hpos]
    omega

/-- For nonnegative `b`, `starOp v a b` is negative iff `a` is negative. -/
lemma starOp_neg_iff {v : ℕ} {a b : ℤ} (hb : 0 ≤ b) :
    starOp v a b < 0 ↔ a < 0 := by
  have hbv : 0 ≤ b * (v : ℤ) := mul_nonneg hb (Nat.cast_nonneg v)
  by_cases ha : 0 ≤ a
  · rw [starOp_of_nonneg ha]
    omega
  · have hneg : a < 0 := not_le.mp ha
    rw [starOp_of_neg hneg]
    omega

/-- For nonzero `a` and nonnegative `b`, `starOp v a b` is never zero. -/
lemma starOp_ne_zero {v : ℕ} {a b : ℤ} (ha : a ≠ 0) (hb : 0 ≤ b) :
    starOp v a b ≠ 0 := by
  rcases lt_or_gt_of_ne ha with hneg | hpos
  · exact ((starOp_neg_iff hb).mpr hneg).ne
  · exact ((starOp_pos_iff ha hb).mpr hpos).ne'

private lemma starOp_pos_eq_imp {v : ℕ} {a₁ a₂ b₁ b₂ : ℤ}
    (ha₁ : 1 ≤ a₁) (ha₁v : a₁ ≤ v) (ha₂ : 1 ≤ a₂) (ha₂v : a₂ ≤ v)
    (h : a₁ + b₁ * (v : ℤ) = a₂ + b₂ * (v : ℤ)) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hv : (0 : ℤ) ≤ v := Nat.cast_nonneg v
  have hb_eq : b₁ = b₂ := by
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · have hle : (b₁ + 1) * (v : ℤ) ≤ b₂ * (v : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) hv
      linarith
    · rfl
    · have hle : (b₂ + 1) * (v : ℤ) ≤ b₁ * (v : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) hv
      linarith
  subst hb_eq
  exact ⟨by linarith, rfl⟩

/-- Injectivity of `starOp v` on pairs `(a, b)` with `1 ≤ |a| ≤ v` and `0 ≤ b`. -/
lemma starOp_eq_imp {v : ℕ} {a₁ a₂ b₁ b₂ : ℤ}
    (ha₁ : 1 ≤ a₁.natAbs) (ha₁v : a₁.natAbs ≤ v)
    (ha₂ : 1 ≤ a₂.natAbs) (ha₂v : a₂.natAbs ≤ v)
    (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h : starOp v a₁ b₁ = starOp v a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hne₁ : a₁ ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  have hne₂ : a₂ ≠ 0 := Int.natAbs_ne_zero.mp (by omega)
  by_cases hpos₁ : 0 < a₁
  · have hpos₂ : 0 < a₂ := by
      rw [← starOp_pos_iff hne₂ hb₂, ← h, starOp_pos_iff hne₁ hb₁]
      exact hpos₁
    rw [starOp_of_pos hpos₁, starOp_of_pos hpos₂] at h
    exact starOp_pos_eq_imp (by omega) (by omega) (by omega) (by omega) h
  · have hneg₁ : a₁ < 0 := by omega
    have hneg₂ : a₂ < 0 := by
      rw [← starOp_neg_iff hb₂, ← h, starOp_neg_iff hb₁]
      exact hneg₁
    have hneg_eq : starOp v (-a₁) b₁ = starOp v (-a₂) b₂ := by
      rw [← neg_starOp hne₁, ← neg_starOp hne₂, h]
    rw [starOp_of_pos (neg_pos.mpr hneg₁), starOp_of_pos (neg_pos.mpr hneg₂)] at hneg_eq
    obtain ⟨hna, hb⟩ := starOp_pos_eq_imp (by omega) (by omega) (by omega) (by omega) hneg_eq
    exact ⟨by omega, hb⟩

/-- `starOp v` is injective on `A ×ˢ B` whenever `0 ∉ A`, `∀ a ∈ A, |a| ≤ v`, and
`∀ b ∈ B, 0 ≤ b`. -/
lemma injOn_starOp {v : ℕ} {A B : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) (hAv : ∀ a ∈ A, a.natAbs ≤ v) (hB : ∀ b ∈ B, 0 ≤ b) :
    Set.InjOn (fun p : ℤ × ℤ ↦ starOp v p.1 p.2) (A ×ˢ B : Finset (ℤ × ℤ)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  rcases mem_product.mp (mem_coe.mp hp₁) with ⟨ha₁, hb₁⟩
  rcases mem_product.mp (mem_coe.mp hp₂) with ⟨ha₂, hb₂⟩
  have h1 : 1 ≤ p₁.1.natAbs := Nat.one_le_iff_ne_zero.mpr
    (Int.natAbs_ne_zero.mpr fun h ↦ h0 (h ▸ ha₁))
  have h2 : 1 ≤ p₂.1.natAbs := Nat.one_le_iff_ne_zero.mpr
    (Int.natAbs_ne_zero.mpr fun h ↦ h0 (h ▸ ha₂))
  obtain ⟨ha, hb⟩ := starOp_eq_imp h1 (hAv p₁.1 ha₁) h2 (hAv p₂.1 ha₂)
    (hB p₁.2 hb₁) (hB p₂.2 hb₂) heq
  exact Prod.ext ha hb

/-- `starOp v` is injective on `([-v, v] \ {0}) × [0, w - 1]`. -/
lemma injOn_starOp_Icc (v w : ℕ) :
    Set.InjOn (fun p : ℤ × ℤ ↦ starOp v p.1 p.2)
      (((Icc (-(v : ℤ)) v \ {0}) ×ˢ Icc (0 : ℤ) ((w : ℤ) - 1) : Finset (ℤ × ℤ)) :
        Set (ℤ × ℤ)) := by
  refine injOn_starOp ?_ ?_ ?_
  · simp
  · intro a ha
    rcases mem_sdiff.mp ha with ⟨haIcc, _⟩
    rcases mem_Icc.mp haIcc with ⟨hlo, hhi⟩
    omega
  · intro b hb
    exact (mem_Icc.mp hb).1

/-! ### Block and Parallel-Class Products -/

/-- Set product $A \star_v B = \{a \star_v b \mid (a, b) \in A \times B\}$ of finite integer
sets. -/
def starBlock (v : ℕ) (A B : Finset ℤ) : Finset ℤ :=
  (A ×ˢ B).image (fun p ↦ starOp v p.1 p.2)

/-- Definitional equation for `starBlock`. -/
lemma starBlock_def (v : ℕ) (A B : Finset ℤ) :
    starBlock v A B = (A ×ˢ B).image (fun p ↦ starOp v p.1 p.2) := by
  rfl

@[simp, grind =]
lemma mem_starBlock {v : ℕ} {A B : Finset ℤ} {x : ℤ} :
    x ∈ starBlock v A B ↔ ∃ a ∈ A, ∃ b ∈ B, starOp v a b = x := by
  rw [starBlock_def, mem_image]
  simp only [mem_product, Prod.exists]
  exact ⟨fun ⟨a, b, ⟨ha, hb⟩, h⟩ ↦ ⟨a, ha, b, hb, h⟩,
    fun ⟨a, ha, b, hb, h⟩ ↦ ⟨a, b, ⟨ha, hb⟩, h⟩⟩

/-- Monotonicity of `starBlock` in both set arguments. -/
lemma starBlock_mono {v : ℕ} {A₁ A₂ B₁ B₂ : Finset ℤ} (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) :
    starBlock v A₁ B₁ ⊆ starBlock v A₂ B₂ := by
  intro x hx
  rcases mem_starBlock.mp hx with ⟨a, ha, b, hb, rfl⟩
  exact mem_starBlock.mpr ⟨a, hA ha, b, hB hb, rfl⟩

/-- Family product $\mathcal{A} \star_v \mathcal{B} = \{A \star_v B \mid A \in \mathcal{A},
B \in \mathcal{B}\}$. -/
def starClass (v : ℕ) (𝒜 ℬ : Finset (Finset ℤ)) : Finset (Finset ℤ) :=
  (𝒜 ×ˢ ℬ).image (fun p ↦ starBlock v p.1 p.2)

/-- Definitional equation for `starClass`. -/
lemma starClass_def (v : ℕ) (𝒜 ℬ : Finset (Finset ℤ)) :
    starClass v 𝒜 ℬ = (𝒜 ×ˢ ℬ).image (fun p ↦ starBlock v p.1 p.2) := by
  rfl

@[simp, grind =]
lemma mem_starClass {v : ℕ} {𝒜 ℬ : Finset (Finset ℤ)} {C : Finset ℤ} :
    C ∈ starClass v 𝒜 ℬ ↔ ∃ A ∈ 𝒜, ∃ B ∈ ℬ, starBlock v A B = C := by
  rw [starClass_def, mem_image]
  simp only [mem_product, Prod.exists]
  exact ⟨fun ⟨A, B, ⟨hA, hB⟩, h⟩ ↦ ⟨A, hA, B, hB, h⟩,
    fun ⟨A, hA, B, hB, h⟩ ↦ ⟨A, B, ⟨hA, hB⟩, h⟩⟩

/-- Zero does not belong to `starBlock v A B` when `0 ∉ A` and `B` consists of nonnegative
integers. -/
lemma zero_notMem_starBlock {v : ℕ} {A B : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) (hB : ∀ b ∈ B, 0 ≤ b) :
    (0 : ℤ) ∉ starBlock v A B := by
  rintro hx
  rcases mem_starBlock.mp hx with ⟨a, ha, b, hb, heq⟩
  exact starOp_ne_zero (fun h ↦ h0 (h ▸ ha)) (hB b hb) heq

/-- Positive part of `starBlock v A B` equals `starBlock v (posPart A) B` when `0 ∉ A` and `B` is
nonnegative. -/
lemma posPart_starBlock {v : ℕ} {A B : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) (hB : ∀ b ∈ B, 0 ≤ b) :
    posPart (starBlock v A B) = starBlock v (posPart A) B := by
  ext x
  simp only [mem_posPart, mem_starBlock]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hpos⟩
    have hne : a ≠ 0 := fun h ↦ h0 (h ▸ ha)
    exact ⟨a, ⟨ha, (starOp_pos_iff hne (hB b hb)).mp hpos⟩, b, hb, rfl⟩
  · rintro ⟨a, ⟨ha, hapos⟩, b, hb, rfl⟩
    exact ⟨⟨a, ha, b, hb, rfl⟩, (starOp_pos_iff hapos.ne' (hB b hb)).mpr hapos⟩

/-- Explicit additive image formula for `(A ⋆ B)^+`. -/
lemma posPart_starBlock_eq_image {v : ℕ} {A B : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) (hB : ∀ b ∈ B, 0 ≤ b) :
    posPart (starBlock v A B) = (posPart A ×ˢ B).image (fun p ↦ p.1 + p.2 * (v : ℤ)) := by
  rw [posPart_starBlock h0 hB, starBlock_def]
  refine image_congr fun p hp ↦ ?_
  rcases mem_product.mp (mem_coe.mp hp) with ⟨ha, _⟩
  exact starOp_of_pos (mem_posPart.mp ha).2 p.2

/-- Negative part of `starBlock v A B` equals `starBlock v (negPart A) B` when `B` is
nonnegative. -/
lemma negPart_starBlock {v : ℕ} {A B : Finset ℤ} (hB : ∀ b ∈ B, 0 ≤ b) :
    negPart (starBlock v A B) = starBlock v (negPart A) B := by
  ext x
  simp only [mem_negPart, mem_starBlock]
  constructor
  · rintro ⟨⟨a, ha, b, hb, rfl⟩, hneg⟩
    exact ⟨a, ⟨ha, (starOp_neg_iff (hB b hb)).mp hneg⟩, b, hb, rfl⟩
  · rintro ⟨a, ⟨ha, haneg⟩, b, hb, rfl⟩
    exact ⟨⟨a, ha, b, hb, rfl⟩, (starOp_neg_iff (hB b hb)).mpr haneg⟩

/-- Explicit subtractive image formula for `(A ⋆ B)^-`. -/
lemma negPart_starBlock_eq_image {v : ℕ} {A B : Finset ℤ} (hB : ∀ b ∈ B, 0 ≤ b) :
    negPart (starBlock v A B) = (negPart A ×ˢ B).image (fun p ↦ p.1 - p.2 * (v : ℤ)) := by
  rw [negPart_starBlock hB, starBlock_def]
  refine image_congr fun p hp ↦ ?_
  rcases mem_product.mp (mem_coe.mp hp) with ⟨ha, _⟩
  exact starOp_of_neg (mem_negPart.mp ha).2 p.2

/-- Cardinality of `starBlock v A B` when `0 ∉ A`, `A ⊆ [-v, v]`, and `B` is nonnegative. -/
lemma card_starBlock {v : ℕ} {A B : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) (hAv : ∀ a ∈ A, a.natAbs ≤ v) (hB : ∀ b ∈ B, 0 ≤ b) :
    #(starBlock v A B) = #A * #B := by
  rw [starBlock_def, card_image_of_injOn (injOn_starOp h0 hAv hB), card_product]

/-- Cardinality of `posPart (starBlock v A B)` as `#(posPart A) * #B`. -/
lemma card_posPart_starBlock {v : ℕ} {A B : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) (hAv : ∀ a ∈ A, a.natAbs ≤ v) (hB : ∀ b ∈ B, 0 ≤ b) :
    #(posPart (starBlock v A B)) = #(posPart A) * #B := by
  rw [posPart_starBlock h0 hB]
  exact card_starBlock (fun h ↦ (mem_posPart.mp h).2.ne' rfl)
    (fun a ha ↦ hAv a (posPart_subset A ha)) hB

/-- Half-size positive-part cardinality `#(posPart (starBlock v A B)) = (k * n) / 2` for an even
block size `k`. -/
lemma card_posPart_starBlock_eq_div_two {v k n : ℕ} {A B : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) (hAv : ∀ a ∈ A, a.natAbs ≤ v)
    (hk : Even k) (hpos : #(posPart A) = k / 2) (hBn : #B = n) (hB : ∀ b ∈ B, 0 ≤ b) :
    #(posPart (starBlock v A B)) = (k * n) / 2 := by
  rw [card_posPart_starBlock h0 hAv hB, hpos, hBn]
  rcases hk with ⟨m, rfl⟩
  have hm : (m + m) / 2 = m := by omega
  have hmn : (m + m) * n = 2 * (m * n) := by ring
  rw [hm, hmn]
  omega

/-- Cardinality of `negPart (starBlock v A B)` as `#(negPart A) * #B`. -/
lemma card_negPart_starBlock {v : ℕ} {A B : Finset ℤ}
    (hAv : ∀ a ∈ A, a.natAbs ≤ v) (hB : ∀ b ∈ B, 0 ≤ b) :
    #(negPart (starBlock v A B)) = #(negPart A) * #B := by
  rw [negPart_starBlock hB]
  exact card_starBlock (fun h ↦ (mem_negPart.mp h).2.ne rfl)
    (fun a ha ↦ hAv a (negPart_subset A ha)) hB

private lemma sum_posPart_starBlock {v : ℕ} {A B : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) (hAv : ∀ a ∈ A, a.natAbs ≤ v) (hB : ∀ b ∈ B, 0 ≤ b) :
    ∑ x ∈ posPart (starBlock v A B), x =
      (#B : ℤ) * (∑ a ∈ posPart A, a) + (#(posPart A) : ℤ) * (∑ b ∈ B, b) * (v : ℤ) := by
  have h0pos : (0 : ℤ) ∉ posPart A := fun h ↦ (mem_posPart.mp h).2.ne' rfl
  have hAvpos : ∀ a ∈ posPart A, a.natAbs ≤ v := fun a ha ↦ hAv a (posPart_subset A ha)
  rw [posPart_starBlock h0 hB, starBlock_def,
    sum_image (injOn_starOp h0pos hAvpos hB), sum_product]
  have hcongr : ∑ a ∈ posPart A, ∑ b ∈ B, starOp v a b =
      ∑ a ∈ posPart A, ∑ b ∈ B, (a + b * (v : ℤ)) := by
    refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b _ ↦ ?_
    exact starOp_of_pos (mem_posPart.mp ha).2 b
  rw [hcongr]
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
  rw [← mul_sum]
  ring

private lemma sum_negPart_starBlock {v : ℕ} {A B : Finset ℤ}
    (hAv : ∀ a ∈ A, a.natAbs ≤ v) (hB : ∀ b ∈ B, 0 ≤ b) :
    ∑ x ∈ negPart (starBlock v A B), x =
      (#B : ℤ) * (∑ a ∈ negPart A, a) - (#(negPart A) : ℤ) * (∑ b ∈ B, b) * (v : ℤ) := by
  have h0neg : (0 : ℤ) ∉ negPart A := fun h ↦ (mem_negPart.mp h).2.ne rfl
  have hAvneg : ∀ a ∈ negPart A, a.natAbs ≤ v := fun a ha ↦ hAv a (negPart_subset A ha)
  rw [negPart_starBlock hB, starBlock_def,
    sum_image (injOn_starOp h0neg hAvneg hB), sum_product]
  have hcongr : ∑ a ∈ negPart A, ∑ b ∈ B, starOp v a b =
      ∑ a ∈ negPart A, ∑ b ∈ B, (a - b * (v : ℤ)) := by
    refine sum_congr rfl fun a ha ↦ sum_congr rfl fun b _ ↦ ?_
    exact starOp_of_neg (mem_negPart.mp ha).2 b
  rw [hcongr]
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, ← sum_mul]
  rw [← mul_sum]
  ring

/-- Zero-sum preservation for `starBlock v A B` when `A ⊆ [-v, v] \ {0}` is a zero-sum block of
even size with `#(posPart A) = #A / 2` and `B` consists of nonnegative integers. -/
theorem sum_starBlock_eq_zero {v : ℕ} {A B : Finset ℤ}
    (h0 : (0 : ℤ) ∉ A) (hAv : ∀ a ∈ A, a.natAbs ≤ v)
    (heven : Even #A) (hpos : #(posPart A) = #A / 2)
    (hsum : ∑ x ∈ A, x = 0) (hB : ∀ b ∈ B, 0 ≤ b) :
    ∑ x ∈ starBlock v A B, x = 0 := by
  have hneg : #(negPart A) = #(posPart A) := by
    have hadd := card_posPart_add_card_negPart h0
    rcases heven with ⟨m, hm⟩
    omega
  rw [← sum_posPart_add_sum_negPart (starBlock v A B),
    sum_posPart_starBlock h0 hAv hB, sum_negPart_starBlock hAv hB, hneg]
  have htot : (∑ a ∈ posPart A, a) + (∑ a ∈ negPart A, a) = 0 := by
    rw [sum_posPart_add_sum_negPart, hsum]
  linear_combination (#B : ℤ) * htot

/-- If `V` is an integer half-set of `[-v, v]`, then `V ⋆ [0, w - 1]` is an integer half-set of
`[-vw, vw]` for every `w : ℕ`. -/
theorem IsIntHalfSet.starBlock {v : ℕ} {V : Finset ℤ}
    (hV : IsIntHalfSet v V) (w : ℕ) :
    IsIntHalfSet (v * w) (starBlock v V (Icc (0 : ℤ) ((w : ℤ) - 1))) := by
  let W : Finset ℤ := Icc (0 : ℤ) ((w : ℤ) - 1)
  have hW_nonneg : ∀ b ∈ W, 0 ≤ b := fun b hb ↦ (mem_Icc.mp hb).1
  rw [isIntHalfSet_iff]
  refine ⟨?_, zero_notMem_starBlock hV.zero_notMem hW_nonneg, ?_, ?_⟩
  · intro u hu
    rcases mem_starBlock.mp hu with ⟨a, ha, b, hb, rfl⟩
    rcases mem_Icc.mp (hV.mem_Icc ha) with ⟨halo, hahi⟩
    rcases mem_Icc.mp hb with ⟨hblo, hbhi⟩
    have ha0 : a ≠ 0 := fun h ↦ hV.zero_notMem (h ▸ ha)
    have hbv_lo : 0 ≤ b * (v : ℤ) := mul_nonneg hblo (Nat.cast_nonneg v)
    have hbv_hi : b * (v : ℤ) ≤ ((w : ℤ) - 1) * (v : ℤ) :=
      mul_le_mul_of_nonneg_right hbhi (Nat.cast_nonneg v)
    push_cast
    rcases lt_or_gt_of_ne ha0 with haneg | hapos
    · rw [starOp_of_neg haneg]
      exact ⟨by linarith, by linarith⟩
    · rw [starOp_of_pos hapos]
      exact ⟨by linarith, by linarith⟩
  · intro u hu hnu
    rcases mem_starBlock.mp hu with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
    rcases mem_starBlock.mp hnu with ⟨a₂, ha₂, b₂, hb₂, heq⟩
    have ha₁0 : a₁ ≠ 0 := fun h ↦ hV.zero_notMem (h ▸ ha₁)
    rw [neg_starOp ha₁0] at heq
    rcases mem_Icc.mp (hV.natAbs_mem_Icc ha₁) with ⟨h1lo, h1hi⟩
    rcases mem_Icc.mp (hV.natAbs_mem_Icc ha₂) with ⟨h2lo, h2hi⟩
    have hna1lo : 1 ≤ (-a₁).natAbs := by rw [Int.natAbs_neg]; exact h1lo
    have hna1hi : (-a₁).natAbs ≤ v := by rw [Int.natAbs_neg]; exact h1hi
    obtain ⟨ha_eq, _⟩ := starOp_eq_imp hna1lo hna1hi h2lo h2hi
      (hW_nonneg b₁ hb₁) (hW_nonneg b₂ hb₂) heq.symm
    exact hV.neg_notMem ha₁ (ha_eq ▸ ha₂)
  · intro u hu1 huvw
    push_cast at huvw
    have hv_pos : 0 < v := by
      by_contra hle
      have hv0 : v = 0 := by omega
      rw [hv0] at huvw
      norm_num at huvw
      omega
    let m : ℕ := (u - 1).toNat
    have hm_eq : (m : ℤ) = u - 1 := by dsimp [m]; omega
    let q : ℕ := m / v
    let rem : ℕ := m % v
    have hdiv_nat : v * q + rem = m := Nat.div_add_mod m v
    have hdiv : (v : ℤ) * (q : ℤ) + (rem : ℤ) = u - 1 := by
      have hcast : ((v * q + rem : ℕ) : ℤ) = (m : ℤ) := congrArg Nat.cast hdiv_nat
      push_cast at hcast
      exact hcast.trans hm_eq
    have hrv : rem < v := Nat.mod_lt m hv_pos
    let b : ℤ := q
    let a : ℤ := (rem : ℤ) + 1
    have ha1 : 1 ≤ a := by dsimp [a]; omega
    have hav : a ≤ v := by dsimp [a]; omega
    have hu_eq : a + b * (v : ℤ) = u := by dsimp [a, b]; linarith
    have hb0 : 0 ≤ b := Nat.cast_nonneg q
    have hbw : b ≤ (w : ℤ) - 1 := by
      by_contra hgt
      have hle : (w : ℤ) * (v : ℤ) ≤ b * (v : ℤ) :=
        mul_le_mul_of_nonneg_right (by omega) (Nat.cast_nonneg v)
      linarith
    have hbW : b ∈ W := mem_Icc.mpr ⟨hb0, hbw⟩
    rcases (isIntHalfSet_iff.mp hV).2.2.2 a ha1 hav with haV | hnaV
    · left
      refine mem_starBlock.mpr ⟨a, haV, b, hbW, ?_⟩
      rw [starOp_of_pos (by omega), hu_eq]
    · right
      refine mem_starBlock.mpr ⟨-a, hnaV, b, hbW, ?_⟩
      rw [starOp_of_neg (by omega)]
      linarith

/-! ### Case 1 ($r = 1$): Shiftable Heffter Systems -/

private lemma isResolvableSpace_one_slice {α : Type*} {V : Finset α} {v k r : ℕ}
    {classes : Fin r → Finset (Finset α)} (h : IsResolvableSpace V v k r classes) (i : Fin r) :
    IsResolvableSpace V v k 1 (fun _ ↦ classes i) := by
  rw [isResolvableSpace_def] at h ⊢
  refine ⟨h.1, h.2.1, Nat.zero_lt_one, h.2.2.2.1, fun _ ↦ h.2.2.2.2.1 i, ?_⟩
  intro a b hab
  exact absurd (Subsingleton.elim a b) hab

private lemma isShiftableHeffterSystem_slice {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V v k r classes)
    (i : Fin r) :
    IsShiftableHeffterSystem V v k (classes i) := by
  rw [isShiftableHeffterSystem_iff, isShiftableHeffterSpace_iff, isIntHeffterSpace_iff]
  refine ⟨⟨h.isIntHeffterSpace.isIntHalfSet,
    isResolvableSpace_one_slice h.isIntHeffterSpace.isResolvableSpace i,
    fun _ ↦ h.isIntHeffterSpace.isZeroSumBlocks i⟩,
    h.even_k, fun _ B hB ↦ h.card_posPart i hB⟩

/-- Product of a shiftable $(v, k)$ Heffter system with a $(w, n; 1)$ resolvable space on
$[0, w - 1]$ yields a shiftable $(vw, kn)$ Heffter system. -/
theorem IsShiftableHeffterSystem.star {V : Finset ℤ} {v k w n : ℕ}
    {𝒜 ℬ : Finset (Finset ℤ)} (hA : IsShiftableHeffterSystem V v k 𝒜)
    (hB : IsResolvableSpace (Icc (0 : ℤ) ((w : ℤ) - 1)) w n 1 (fun _ ↦ ℬ)) :
    IsShiftableHeffterSystem (starBlock v V (Icc (0 : ℤ) ((w : ℤ) - 1))) (v * w) (k * n)
      (starClass v 𝒜 ℬ) := by
  let W : Finset ℤ := Icc (0 : ℤ) ((w : ℤ) - 1)
  let U : Finset ℤ := starBlock v V W
  have hA' : IsShiftableHeffterSpace V v k 1 (fun _ ↦ 𝒜) := isShiftableHeffterSystem_iff.mp hA
  have hV : IsIntHalfSet v V := hA'.isIntHeffterSpace.isIntHalfSet
  have hRA : IsResolvableSpace V v k 1 (fun _ ↦ 𝒜) := hA'.isIntHeffterSpace.isResolvableSpace
  have hU : IsIntHalfSet (v * w) U := IsIntHalfSet.starBlock hV w
  have hW_nonneg : ∀ b ∈ W, 0 ≤ b := fun b hb ↦ (mem_Icc.mp hb).1
  have hAv_sub : ∀ A ∈ 𝒜, (0 : ℤ) ∉ A ∧ ∀ a ∈ A, a.natAbs ≤ v := by
    intro A hAmem
    have hsub := hRA.subset_ground 0 hAmem
    exact ⟨fun h0 ↦ hV.zero_notMem (hsub h0),
      fun a ha ↦ (mem_Icc.mp (hV.natAbs_mem_Icc (hsub ha))).2⟩
  rw [isShiftableHeffterSystem_iff, isShiftableHeffterSpace_iff, isIntHeffterSpace_iff]
  refine ⟨⟨hU, ?_, ?_⟩, hA'.even_k.mul_right n, ?_⟩
  · rw [isResolvableSpace_iff]
    refine ⟨Nat.mul_pos hRA.v_pos hB.v_pos, Nat.mul_pos hRA.k_pos hB.k_pos, Nat.zero_lt_one,
      hU.card, fun _ ↦ ⟨?_, ?_, ?_, ?_⟩, fun i j hij ↦ absurd (Subsingleton.elim i j) hij⟩
    · intro C hC
      rcases mem_starClass.mp hC with ⟨A, hAmem, B, hBmem, rfl⟩
      obtain ⟨h0A, hAv⟩ := hAv_sub A hAmem
      rw [card_starBlock h0A hAv (fun b hb ↦ hW_nonneg b (hB.subset_ground 0 hBmem hb)),
        hRA.card_block 0 hAmem, hB.card_block 0 hBmem]
    · intro C₁ hC₁ C₂ hC₂ hne
      rw [disjoint_left]
      intro x hx₁ hx₂
      rcases mem_starClass.mp hC₁ with ⟨A₁, hA₁, B₁, hB₁, rfl⟩
      rcases mem_starClass.mp hC₂ with ⟨A₂, hA₂, B₂, hB₂, rfl⟩
      rcases mem_starBlock.mp hx₁ with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
      rcases mem_starBlock.mp hx₂ with ⟨a₂, ha₂, b₂, hb₂, heq⟩
      have ha₁V := hRA.subset_ground 0 hA₁ ha₁
      have ha₂V := hRA.subset_ground 0 hA₂ ha₂
      rcases mem_Icc.mp (hV.natAbs_mem_Icc ha₁V) with ⟨h1lo, h1hi⟩
      rcases mem_Icc.mp (hV.natAbs_mem_Icc ha₂V) with ⟨h2lo, h2hi⟩
      obtain ⟨rfl, rfl⟩ := starOp_eq_imp h1lo h1hi h2lo h2hi
        (hW_nonneg b₁ (hB.subset_ground 0 hB₁ hb₁))
        (hW_nonneg b₂ (hB.subset_ground 0 hB₂ hb₂)) heq.symm
      have hAeq : A₁ = A₂ := by
        by_contra hAne
        exact disjoint_left.mp (hRA.pairwiseDisjoint 0 hA₁ hA₂ hAne) ha₁ ha₂
      have hBeq : B₁ = B₂ := by
        by_contra hBne
        exact disjoint_left.mp (hB.pairwiseDisjoint 0 hB₁ hB₂ hBne) hb₁ hb₂
      exact hne (by rw [hAeq, hBeq])
    · intro C hC
      rcases mem_starClass.mp hC with ⟨A, hAmem, B, hBmem, rfl⟩
      exact starBlock_mono (hRA.subset_ground 0 hAmem) (hB.subset_ground 0 hBmem)
    · intro x hx
      rcases mem_starBlock.mp hx with ⟨a, haV, b, hbW, rfl⟩
      obtain ⟨A, hAmem, haA⟩ := hRA.exists_mem 0 haV
      obtain ⟨B, hBmem, hbB⟩ := hB.exists_mem 0 hbW
      exact ⟨starBlock v A B, mem_starClass.mpr ⟨A, hAmem, B, hBmem, rfl⟩,
        mem_starBlock.mpr ⟨a, haA, b, hbB, rfl⟩⟩
  · intro _
    rw [Finset.isZeroSumBlocks_iff]
    intro C hC
    rcases mem_starClass.mp hC with ⟨A, hAmem, B, hBmem, rfl⟩
    obtain ⟨h0A, hAv⟩ := hAv_sub A hAmem
    have hcardA : #A = k := hRA.card_block 0 hAmem
    exact sum_starBlock_eq_zero h0A hAv (hcardA ▸ hA'.even_k)
      (by rw [hcardA]; exact hA'.card_posPart 0 hAmem)
      (hA'.isIntHeffterSpace.sum_eq_zero 0 hAmem)
      (fun b hb ↦ hW_nonneg b (hB.subset_ground 0 hBmem hb))
  · intro _ C hC
    rcases mem_starClass.mp hC with ⟨A, hAmem, B, hBmem, rfl⟩
    obtain ⟨h0A, hAv⟩ := hAv_sub A hAmem
    exact card_posPart_starBlock_eq_div_two h0A hAv hA'.even_k (hA'.card_posPart 0 hAmem)
      (hB.card_block 0 hBmem) (fun b hb ↦ hW_nonneg b (hB.subset_ground 0 hBmem hb))

/-! ### Case 2 ($r = 2$): Orthogonality of Product Parallel Classes -/

/-- Two product blocks `A₁ ⋆ B₁` and `A₂ ⋆ B₂` share at most one element whenever `A₁, A₂` share
at most one element in `[-v, v] \ {0}` and `B₁, B₂` share at most one nonnegative element. -/
theorem card_inter_starBlock_le_one {v : ℕ} {A₁ A₂ B₁ B₂ : Finset ℤ}
    (h0₁ : (0 : ℤ) ∉ A₁) (hA₁v : ∀ a ∈ A₁, a.natAbs ≤ v)
    (h0₂ : (0 : ℤ) ∉ A₂) (hA₂v : ∀ a ∈ A₂, a.natAbs ≤ v)
    (hB₁ : ∀ b ∈ B₁, 0 ≤ b) (hB₂ : ∀ b ∈ B₂, 0 ≤ b)
    (hA_inter : #(A₁ ∩ A₂) ≤ 1) (hB_inter : #(B₁ ∩ B₂) ≤ 1) :
    #(starBlock v A₁ B₁ ∩ starBlock v A₂ B₂) ≤ 1 := by
  rw [card_le_one]
  intro x₁ hx₁ x₂ hx₂
  rcases mem_inter.mp hx₁ with ⟨hx₁L, hx₁R⟩
  rcases mem_inter.mp hx₂ with ⟨hx₂L, hx₂R⟩
  rcases mem_starBlock.mp hx₁L with ⟨a₁, ha₁, b₁, hb₁, rfl⟩
  rcases mem_starBlock.mp hx₁R with ⟨a₁', ha₁', b₁', hb₁', heq₁⟩
  rcases mem_starBlock.mp hx₂L with ⟨a₂, ha₂, b₂, hb₂, rfl⟩
  rcases mem_starBlock.mp hx₂R with ⟨a₂', ha₂', b₂', hb₂', heq₂⟩
  have h1 : 1 ≤ a₁.natAbs := Nat.one_le_iff_ne_zero.mpr
    (Int.natAbs_ne_zero.mpr fun h ↦ h0₁ (h ▸ ha₁))
  have h1' : 1 ≤ a₁'.natAbs := Nat.one_le_iff_ne_zero.mpr
    (Int.natAbs_ne_zero.mpr fun h ↦ h0₂ (h ▸ ha₁'))
  have h2 : 1 ≤ a₂.natAbs := Nat.one_le_iff_ne_zero.mpr
    (Int.natAbs_ne_zero.mpr fun h ↦ h0₁ (h ▸ ha₂))
  have h2' : 1 ≤ a₂'.natAbs := Nat.one_le_iff_ne_zero.mpr
    (Int.natAbs_ne_zero.mpr fun h ↦ h0₂ (h ▸ ha₂'))
  obtain ⟨rfl, rfl⟩ := starOp_eq_imp h1' (hA₂v a₁' ha₁') h1 (hA₁v a₁ ha₁)
    (hB₂ b₁' hb₁') (hB₁ b₁ hb₁) heq₁
  obtain ⟨rfl, rfl⟩ := starOp_eq_imp h2' (hA₂v a₂' ha₂') h2 (hA₁v a₂ ha₂)
    (hB₂ b₂' hb₂') (hB₁ b₂ hb₂) heq₂
  have ha_eq : a₁' = a₂' := card_le_one.mp hA_inter
    a₁' (mem_inter.mpr ⟨ha₁, ha₁'⟩) a₂' (mem_inter.mpr ⟨ha₂, ha₂'⟩)
  have hb_eq : b₁' = b₂' := card_le_one.mp hB_inter
    b₁' (mem_inter.mpr ⟨hb₁, hb₁'⟩) b₂' (mem_inter.mpr ⟨hb₂, hb₂'⟩)
  rw [ha_eq, hb_eq]

/-- Degree-$2$ product of a shiftable $(v, k; 2)$ Heffter space with a $(w, n; 2)$ resolvable
space on $[0, w - 1]$. -/
theorem isShiftableHeffterSpace_star_two {V : Finset ℤ} {v k w n : ℕ}
    {𝒜 ℬ : Fin 2 → Finset (Finset ℤ)} (hA : IsShiftableHeffterSpace V v k 2 𝒜)
    (hB : IsResolvableSpace (Icc (0 : ℤ) ((w : ℤ) - 1)) w n 2 ℬ) :
    IsShiftableHeffterSpace (starBlock v V (Icc (0 : ℤ) ((w : ℤ) - 1))) (v * w) (k * n) 2
      (fun i ↦ starClass v (𝒜 i) (ℬ i)) := by
  let W : Finset ℤ := Icc (0 : ℤ) ((w : ℤ) - 1)
  have hsys : ∀ i : Fin 2, IsShiftableHeffterSpace (starBlock v V W) (v * w) (k * n) 1
      (fun _ ↦ starClass v (𝒜 i) (ℬ i)) := fun i ↦
    isShiftableHeffterSystem_iff.mp
      (IsShiftableHeffterSystem.star (isShiftableHeffterSystem_slice hA i)
        (isResolvableSpace_one_slice hB i))
  have h0 := hsys 0
  have hV : IsIntHalfSet v V := hA.isIntHeffterSpace.isIntHalfSet
  have hRA := hA.isIntHeffterSpace.isResolvableSpace
  rw [isShiftableHeffterSpace_iff, isIntHeffterSpace_iff]
  refine ⟨⟨h0.isIntHeffterSpace.isIntHalfSet, ?_,
    fun i ↦ (hsys i).isIntHeffterSpace.isZeroSumBlocks 0⟩,
    h0.even_k, fun i B hB ↦ (hsys i).card_posPart 0 hB⟩
  rw [isResolvableSpace_iff]
  refine ⟨h0.isIntHeffterSpace.isResolvableSpace.v_pos,
    h0.isIntHeffterSpace.isResolvableSpace.k_pos, Nat.zero_lt_two,
    h0.isIntHeffterSpace.isResolvableSpace.card_ground,
    fun i ↦ (isResolvableSpace_iff.mp (hsys i).isIntHeffterSpace.isResolvableSpace).2.2.2.2.1 0,
    ?_⟩
  intro i j hij C₁ hC₁ C₂ hC₂
  rcases mem_starClass.mp hC₁ with ⟨A₁, hA₁, B₁, hB₁, rfl⟩
  rcases mem_starClass.mp hC₂ with ⟨A₂, hA₂, B₂, hB₂, rfl⟩
  have hsubA₁ := hRA.subset_ground i hA₁
  have hsubA₂ := hRA.subset_ground j hA₂
  exact card_inter_starBlock_le_one
    (fun h ↦ hV.zero_notMem (hsubA₁ h))
    (fun a ha ↦ (mem_Icc.mp (hV.natAbs_mem_Icc (hsubA₁ ha))).2)
    (fun h ↦ hV.zero_notMem (hsubA₂ h))
    (fun a ha ↦ (mem_Icc.mp (hV.natAbs_mem_Icc (hsubA₂ ha))).2)
    (fun b hb ↦ (mem_Icc.mp (hB.subset_ground i hB₁ hb)).1)
    (fun b hb ↦ (mem_Icc.mp (hB.subset_ground j hB₂ hb)).1)
    (hRA.card_inter_le_one hij hA₁ hA₂)
    (hB.card_inter_le_one hij hB₁ hB₂)

/-! ### General Degree $r$: Constructive and Universe-Polymorphic Product Theorems -/

private lemma isResolvableSpace_pair_slice {α : Type*} {V : Finset α} {v k r : ℕ}
    {classes : Fin r → Finset (Finset α)} (h : IsResolvableSpace V v k r classes)
    {i j : Fin r} (hij : i ≠ j) :
    IsResolvableSpace V v k 2 (fun t ↦ if t = 0 then classes i else classes j) := by
  rw [isResolvableSpace_def] at h ⊢
  refine ⟨h.1, h.2.1, Nat.zero_lt_two, h.2.2.2.1, fun t ↦ ?_, ?_⟩
  · split_ifs
    · exact h.2.2.2.2.1 i
    · exact h.2.2.2.2.1 j
  · intro t₁ t₂ ht A hA B hB
    fin_cases t₁ <;> fin_cases t₂
    · exact absurd rfl ht
    · exact h.2.2.2.2.2 i j hij A hA B hB
    · exact h.2.2.2.2.2 j i hij.symm A hA B hB
    · exact absurd rfl ht

private lemma isShiftableHeffterSpace_pair_slice {V : Finset ℤ} {v k r : ℕ}
    {classes : Fin r → Finset (Finset ℤ)} (h : IsShiftableHeffterSpace V v k r classes)
    {i j : Fin r} (hij : i ≠ j) :
    IsShiftableHeffterSpace V v k 2 (fun t ↦ if t = 0 then classes i else classes j) := by
  rw [isShiftableHeffterSpace_iff, isIntHeffterSpace_iff]
  refine ⟨⟨h.isIntHeffterSpace.isIntHalfSet,
    isResolvableSpace_pair_slice h.isIntHeffterSpace.isResolvableSpace hij,
    fun t ↦ by split_ifs <;> [exact h.isIntHeffterSpace.isZeroSumBlocks i;
      exact h.isIntHeffterSpace.isZeroSumBlocks j]⟩,
    h.even_k,
    fun t B hB ↦ by split_ifs at hB <;> [exact h.card_posPart i hB; exact h.card_posPart j hB]⟩

/-- Constructive degree-$r$ product of a shiftable $(v, k; r)$ Heffter space with a $(w, n; r)$
resolvable space on $[0, w - 1]$, yielding a shiftable $(vw, kn; r)$ Heffter space. -/
theorem IsShiftableHeffterSpace.star {V : Finset ℤ} {v k w n r : ℕ}
    {𝒜 ℬ : Fin r → Finset (Finset ℤ)} (hA : IsShiftableHeffterSpace V v k r 𝒜)
    (hB : IsResolvableSpace (Icc (0 : ℤ) ((w : ℤ) - 1)) w n r ℬ) :
    IsShiftableHeffterSpace (starBlock v V (Icc (0 : ℤ) ((w : ℤ) - 1))) (v * w) (k * n) r
      (fun i ↦ starClass v (𝒜 i) (ℬ i)) := by
  let W : Finset ℤ := Icc (0 : ℤ) ((w : ℤ) - 1)
  have hr : 0 < r := hB.r_pos
  let i₀ : Fin r := ⟨0, hr⟩
  have hsys : ∀ i : Fin r, IsShiftableHeffterSpace (starBlock v V W) (v * w) (k * n) 1
      (fun _ ↦ starClass v (𝒜 i) (ℬ i)) := fun i ↦
    isShiftableHeffterSystem_iff.mp
      (IsShiftableHeffterSystem.star (isShiftableHeffterSystem_slice hA i)
        (isResolvableSpace_one_slice hB i))
  have h0 := hsys i₀
  rw [isShiftableHeffterSpace_iff, isIntHeffterSpace_iff]
  refine ⟨⟨h0.isIntHeffterSpace.isIntHalfSet, ?_,
    fun i ↦ (hsys i).isIntHeffterSpace.isZeroSumBlocks 0⟩,
    h0.even_k, fun i B hB ↦ (hsys i).card_posPart 0 hB⟩
  rw [isResolvableSpace_iff]
  refine ⟨h0.isIntHeffterSpace.isResolvableSpace.v_pos,
    h0.isIntHeffterSpace.isResolvableSpace.k_pos, hr,
    h0.isIntHeffterSpace.isResolvableSpace.card_ground,
    fun i ↦ (isResolvableSpace_iff.mp (hsys i).isIntHeffterSpace.isResolvableSpace).2.2.2.2.1 0,
    ?_⟩
  intro i j hij C₁ hC₁ C₂ hC₂
  have htwo := isShiftableHeffterSpace_star_two (isShiftableHeffterSpace_pair_slice hA hij)
    (isResolvableSpace_pair_slice hB hij)
  exact htwo.isIntHeffterSpace.isResolvableSpace.card_inter_le_one (by decide : (0 : Fin 2) ≠ 1)
    hC₁ hC₂

/-- Recursive existence of a shiftable $(vw, kn; r)$ Heffter space from a shiftable $(v, k; r)$
Heffter space and a resolvable $(w, n; r)$ space on an arbitrary point set. -/
theorem exists_isShiftableHeffterSpace_mul {α : Type*} {V : Finset ℤ} {W : Finset α}
    {v k w n r : ℕ} {𝒜 : Fin r → Finset (Finset ℤ)} {ℬ : Fin r → Finset (Finset α)}
    (hA : IsShiftableHeffterSpace V v k r 𝒜) (hB : IsResolvableSpace W w n r ℬ) :
    ∃ (U : Finset ℤ) (𝒬 : Fin r → Finset (Finset ℤ)),
      IsShiftableHeffterSpace U (v * w) (k * n) r 𝒬 := by
  classical
  let e : ↥W ≃ Fin #W := W.equivFin
  let f : α → ℤ := fun x ↦ if hx : x ∈ W then ((e ⟨x, hx⟩).1 : ℤ) else 0
  have hf_inj : Set.InjOn f W := by
    intro x hx y hy heq
    have hx' : x ∈ W := mem_coe.mp hx
    have hy' : y ∈ W := mem_coe.mp hy
    simp only [f, hx', hy', ↓reduceDIte, Nat.cast_inj] at heq
    exact congrArg Subtype.val (e.injective (Fin.ext heq))
  have hw_card : #W = w := hB.card_ground
  have hw_pos : 0 < w := hB.v_pos
  have hf_img : W.image f = Icc (0 : ℤ) ((w : ℤ) - 1) := by
    ext z
    simp only [mem_image, mem_Icc]
    refine ⟨?_, ?_⟩
    · rintro ⟨x, hx, rfl⟩
      simp only [f, hx, ↓reduceDIte]
      have hlt : (e ⟨x, hx⟩).1 < w := hw_card ▸ (e ⟨x, hx⟩).2
      omega
    · rintro ⟨hz0, hzw⟩
      have hm_lt : z.toNat < #W := by omega
      let p : ↥W := e.symm ⟨z.toNat, hm_lt⟩
      refine ⟨p.1, p.2, ?_⟩
      simp only [f, p.2, ↓reduceDIte, Subtype.coe_eta]
      have hep : e p = ⟨z.toNat, hm_lt⟩ := e.apply_symm_apply ⟨z.toNat, hm_lt⟩
      rw [hep]
      dsimp
      omega
  have hB' : IsResolvableSpace (Icc (0 : ℤ) ((w : ℤ) - 1)) w n r
      (fun i ↦ (ℬ i).image (Finset.image f)) := by
    rw [← hf_img]
    exact hB.image_of_injOn hf_inj
  exact ⟨starBlock v V (Icc (0 : ℤ) ((w : ℤ) - 1)),
    fun i ↦ starClass v (𝒜 i) ((ℬ i).image (Finset.image f)),
    IsShiftableHeffterSpace.star hA hB'⟩

/-- Multiplying any shiftable $(v, k; r)$ Heffter space by the trivial $(w, 1; r)$ resolvable
space on $[0, w - 1]$ yields a shiftable $(vw, k; r)$ Heffter space of the same block size and
degree for every positive integer $w$. -/
theorem IsShiftableHeffterSpace.mul_trivial {V : Finset ℤ} {v k r : ℕ}
    {𝒜 : Fin r → Finset (Finset ℤ)} (hA : IsShiftableHeffterSpace V v k r 𝒜)
    {w : ℕ} (hw : 0 < w) :
    IsShiftableHeffterSpace (starBlock v V (Icc (0 : ℤ) ((w : ℤ) - 1))) (v * w) k r
      (fun i ↦ starClass v (𝒜 i)
        ((Icc (0 : ℤ) ((w : ℤ) - 1)).image (fun x ↦ ({x} : Finset ℤ)))) := by
  let W : Finset ℤ := Icc (0 : ℤ) ((w : ℤ) - 1)
  have hcardW : #W = w := by
    dsimp [W]
    rw [Int.card_Icc]
    omega
  have htriv : IsResolvableSpace W w 1 r (fun _ ↦ W.image (fun x ↦ ({x} : Finset ℤ))) := by
    rw [← hcardW]
    exact isResolvableSpace_one W (by omega) hA.isIntHeffterSpace.isResolvableSpace.r_pos
  simpa only [mul_one] using hA.star htriv

end Papers.arxiv_2412_15685
