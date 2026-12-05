module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evagoras Stylianou, Vladimir Sidorenko,
   Christian Deppe, Holger Boche, "Minimal Trellises for non-Degenerate and Degenerate Decoding
   of Quantum Stabilizer Codes", arXiv:2410.07897 (v1), https://arxiv.org/abs/2410.07897v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_07897.PauliStabilizer
public import Papers.arxiv_2410_07897.Trellis

import Mathlib.Tactic

/-!
# Shannon Product, Atomic Trellises, and Trellis-Oriented Form (TOF)

Formalizes Section 4.2 (`def:LR`, Shannon product, Lemma `L1`, Example 3 for the `[[4,2,2]]`
code, the TOF minimality theorem, and Algorithm 2 `algLR`) of Stylianou, Sidorenko, Deppe,
and Boche (`arXiv:2410.07897v1`).

## Main Results
- `leftIndex`, `rightIndex`, `spanLength`, `matrixSpanLength`, `HasLProperty`, `HasRProperty`,
  `IsTOF`: Trellis-Oriented Form (LR-matrix) definitions and span-length bounds.
- `codeProd`, `shannonProd`, `shannonProd_comm`, `shannonProd_code`, `shannonProdFin`:
  binary and `Fin r`-indexed Shannon products of layered trellises.
- `atomicTrellis`, `generatorTrellis`, `generatorTrellis_isBiproper_of_isTOF`,
  `generatorTrellis_isMinimal_of_isTOF`: biproperness and minimality of the Shannon product
  of atomic trellises for any generator matrix in TOF.
- `fourQubitTOFMatrix`: Example 3 verification (`IsTOF`, `1, 4, 4, 4, 1` layer sizes, `14`
  vertices, `40` edges, normalizer generation).
- `algLR`, `algLR_isTOF`, `algLR_closure`: greedy TOF conversion algorithm terminating by
  `matrixSpanLength`.
-/

@[expose] public section

namespace Papers.arxiv_2410_07897

universe u u' v u₁ u₂

/-! ## 1. Left/Right Indices, Span Length, and TOF / LR-Matrices -/

section LRIndices

lemma nonempty_support_of_ne_one {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    ((Finset.univ.filter fun i : Fin n ↦ g i ≠ 1).image Fin.val).Nonempty := by
  have hex : ∃ i : Fin n, g i ≠ 1 := by
    by_contra hall; push Not at hall; exact hg (funext hall)
  obtain ⟨i, hi⟩ := hex
  exact ⟨i.1, Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩⟩

/-- Leftmost coordinate index `L(g)` with `g t ≠ 1` (or `n` when `g = 1`). -/
def leftIndex {n : ℕ} (g : Fin n → Pauli1) : ℕ :=
  if hg : g ≠ 1 then
    ((Finset.univ.filter fun i : Fin n ↦ g i ≠ 1).image Fin.val).min'
      (nonempty_support_of_ne_one hg)
  else n

/-- Rightmost coordinate index `R(g)` with `g t ≠ 1` (or `0` when `g = 1`). -/
def rightIndex {n : ℕ} (g : Fin n → Pauli1) : ℕ :=
  if hg : g ≠ 1 then
    ((Finset.univ.filter fun i : Fin n ↦ g i ≠ 1).image Fin.val).max'
      (nonempty_support_of_ne_one hg)
  else 0

/-- Span length `R(g) - L(g) + 1` of a non-identity vector `g`, and `0` for `g = 1`. -/
def spanLength {n : ℕ} (g : Fin n → Pauli1) : ℕ :=
  if g = 1 then 0 else rightIndex g - leftIndex g + 1

/-- Total span length of a generator matrix `G`. -/
def matrixSpanLength {r n : ℕ} (G : Fin r → Fin n → Pauli1) : ℕ :=
  ∑ i : Fin r, spanLength (G i)

@[simp] lemma leftIndex_one (n : ℕ) : leftIndex (1 : Fin n → Pauli1) = n := by
  simp [leftIndex]

@[simp] lemma rightIndex_one (n : ℕ) : rightIndex (1 : Fin n → Pauli1) = 0 := by
  simp [rightIndex]

@[simp] lemma spanLength_one (n : ℕ) : spanLength (1 : Fin n → Pauli1) = 0 := by
  simp [spanLength]

lemma leftIndex_lt_n_of_ne_one {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    leftIndex g < n := by
  have hmem := Finset.min'_mem ((Finset.univ.filter fun i : Fin n ↦ g i ≠ 1).image Fin.val)
    (nonempty_support_of_ne_one hg)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  simp [leftIndex, hg, ← hi]

lemma rightIndex_lt_n_of_ne_one {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    rightIndex g < n := by
  have hmem := Finset.max'_mem ((Finset.univ.filter fun i : Fin n ↦ g i ≠ 1).image Fin.val)
    (nonempty_support_of_ne_one hg)
  rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
  simp [rightIndex, hg, ← hi]

lemma g_leftIndex_ne_one {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    g ⟨leftIndex g, leftIndex_lt_n_of_ne_one hg⟩ ≠ 1 := by
  have hmem := Finset.min'_mem ((Finset.univ.filter fun i : Fin n ↦ g i ≠ 1).image Fin.val)
    (nonempty_support_of_ne_one hg)
  rcases Finset.mem_image.mp hmem with ⟨i, hi, hiv⟩
  rw [Finset.mem_filter] at hi
  have heq : (⟨leftIndex g, leftIndex_lt_n_of_ne_one hg⟩ : Fin n) = i :=
    Fin.ext (by simpa [leftIndex, hg] using hiv.symm)
  rw [heq]; exact hi.2

lemma g_rightIndex_ne_one {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    g ⟨rightIndex g, rightIndex_lt_n_of_ne_one hg⟩ ≠ 1 := by
  have hmem := Finset.max'_mem ((Finset.univ.filter fun i : Fin n ↦ g i ≠ 1).image Fin.val)
    (nonempty_support_of_ne_one hg)
  rcases Finset.mem_image.mp hmem with ⟨i, hi, hiv⟩
  rw [Finset.mem_filter] at hi
  have heq : (⟨rightIndex g, rightIndex_lt_n_of_ne_one hg⟩ : Fin n) = i :=
    Fin.ext (by simpa [rightIndex, hg] using hiv.symm)
  rw [heq]; exact hi.2

lemma leftIndex_le_of_ne_one {n : ℕ} {g : Fin n → Pauli1} {i : Fin n} (hi : g i ≠ 1) :
    leftIndex g ≤ i.1 := by
  have hg : g ≠ 1 := fun h ↦ hi (by simp [h])
  have hmem : i.1 ∈ (Finset.univ.filter fun j : Fin n ↦ g j ≠ 1).image Fin.val :=
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
  simpa [leftIndex, hg] using Finset.min'_le _ _ hmem

lemma le_rightIndex_of_ne_one {n : ℕ} {g : Fin n → Pauli1} {i : Fin n} (hi : g i ≠ 1) :
    i.1 ≤ rightIndex g := by
  have hg : g ≠ 1 := fun h ↦ hi (by simp [h])
  have hmem : i.1 ∈ (Finset.univ.filter fun j : Fin n ↦ g j ≠ 1).image Fin.val :=
    Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩, rfl⟩
  simpa [rightIndex, hg] using Finset.le_max' _ _ hmem

lemma eq_one_of_lt_leftIndex {n : ℕ} {g : Fin n → Pauli1} {i : Fin n} (hi : i.1 < leftIndex g) :
    g i = 1 := by
  by_contra hne
  exact absurd (leftIndex_le_of_ne_one hne) (Nat.not_le_of_lt hi)

lemma eq_one_of_rightIndex_lt {n : ℕ} {g : Fin n → Pauli1} {i : Fin n}
    (hi : rightIndex g < i.1) : g i = 1 := by
  by_contra hne
  exact absurd (le_rightIndex_of_ne_one hne) (Nat.not_le_of_lt hi)

lemma leftIndex_le_rightIndex_of_ne_one {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    leftIndex g ≤ rightIndex g :=
  le_rightIndex_of_ne_one (g_leftIndex_ne_one hg)

lemma spanLength_pos_of_ne_one {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    0 < spanLength g := by
  simp [spanLength, hg]

lemma spanLength_eq_of_ne_one {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    spanLength g = rightIndex g - leftIndex g + 1 := by
  simp [spanLength, hg]

lemma leftIndex_add_spanLength_sub_one {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    leftIndex g + spanLength g - 1 = rightIndex g := by
  have hlr := leftIndex_le_rightIndex_of_ne_one hg
  rw [spanLength_eq_of_ne_one hg]; omega

lemma rightIndex_add_one_sub_spanLength {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    rightIndex g + 1 - spanLength g = leftIndex g := by
  have hlr := leftIndex_le_rightIndex_of_ne_one hg
  rw [spanLength_eq_of_ne_one hg]; omega

lemma leftIndex_mul_ge_min {n : ℕ} (g₁ g₂ : Fin n → Pauli1)
    (h12 : g₁ * g₂ ≠ 1) : min (leftIndex g₁) (leftIndex g₂) ≤ leftIndex (g₁ * g₂) := by
  by_contra hlt
  have hlt' : leftIndex (g₁ * g₂) < min (leftIndex g₁) (leftIndex g₂) := Nat.lt_of_not_le hlt
  let idx : Fin n := ⟨leftIndex (g₁ * g₂), leftIndex_lt_n_of_ne_one h12⟩
  have heq : (g₁ * g₂) idx = 1 := by
    rw [Pi.mul_apply,
      eq_one_of_lt_leftIndex (g := g₁) (i := idx) (lt_of_lt_of_le hlt' (min_le_left _ _)),
      eq_one_of_lt_leftIndex (g := g₂) (i := idx) (lt_of_lt_of_le hlt' (min_le_right _ _)),
      mul_one]
  exact g_leftIndex_ne_one h12 heq

lemma rightIndex_mul_le_max {n : ℕ} (g₁ g₂ : Fin n → Pauli1)
    (h12 : g₁ * g₂ ≠ 1) : rightIndex (g₁ * g₂) ≤ max (rightIndex g₁) (rightIndex g₂) := by
  by_contra hlt
  have hlt' : max (rightIndex g₁) (rightIndex g₂) < rightIndex (g₁ * g₂) := Nat.lt_of_not_le hlt
  let idx : Fin n := ⟨rightIndex (g₁ * g₂), rightIndex_lt_n_of_ne_one h12⟩
  have heq : (g₁ * g₂) idx = 1 := by
    rw [Pi.mul_apply,
      eq_one_of_rightIndex_lt (g := g₁) (i := idx) (lt_of_le_of_lt (le_max_left _ _) hlt'),
      eq_one_of_rightIndex_lt (g := g₂) (i := idx) (lt_of_le_of_lt (le_max_right _ _) hlt'),
      mul_one]
  exact g_rightIndex_ne_one h12 heq

lemma leftIndex_mul_gt_of_eq {n : ℕ} {g₁ g₂ : Fin n → Pauli1} (h1 : g₁ ≠ 1)
    (hL : leftIndex g₁ = leftIndex g₂)
    (hval : g₁ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩ =
      g₂ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩)
    (h12 : g₁ * g₂ ≠ 1) : leftIndex g₁ < leftIndex (g₁ * g₂) := by
  by_contra hle
  have hle' : leftIndex (g₁ * g₂) ≤ leftIndex g₁ := Nat.le_of_not_lt hle
  let idx : Fin n := ⟨leftIndex (g₁ * g₂), leftIndex_lt_n_of_ne_one h12⟩
  rcases Nat.lt_or_eq_of_le hle' with hlt | heq
  · have hm : (g₁ * g₂) idx = 1 := by
      rw [Pi.mul_apply, eq_one_of_lt_leftIndex (g := g₁) (i := idx) hlt,
        eq_one_of_lt_leftIndex (g := g₂) (i := idx) (hL ▸ hlt), mul_one]
    exact g_leftIndex_ne_one h12 hm
  · have hi : idx = ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩ := Fin.ext heq
    have hm : (g₁ * g₂) idx = 1 := by rw [hi, Pi.mul_apply, hval, Pauli1.mul_self]
    exact g_leftIndex_ne_one h12 hm

lemma rightIndex_mul_lt_of_eq {n : ℕ} {g₁ g₂ : Fin n → Pauli1} (h1 : g₁ ≠ 1)
    (hR : rightIndex g₁ = rightIndex g₂)
    (hval : g₁ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩ =
      g₂ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩)
    (h12 : g₁ * g₂ ≠ 1) : rightIndex (g₁ * g₂) < rightIndex g₁ := by
  by_contra hle
  have hle' : rightIndex g₁ ≤ rightIndex (g₁ * g₂) := Nat.le_of_not_lt hle
  let idx : Fin n := ⟨rightIndex (g₁ * g₂), rightIndex_lt_n_of_ne_one h12⟩
  rcases Nat.lt_or_eq_of_le hle' with hlt | heq
  · have hm : (g₁ * g₂) idx = 1 := by
      rw [Pi.mul_apply, eq_one_of_rightIndex_lt (g := g₁) (i := idx) hlt,
        eq_one_of_rightIndex_lt (g := g₂) (i := idx) (hR ▸ hlt), mul_one]
    exact g_rightIndex_ne_one h12 hm
  · have hi : idx = ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩ := Fin.ext heq.symm
    have hm : (g₁ * g₂) idx = 1 := by rw [hi, Pi.mul_apply, hval, Pauli1.mul_self]
    exact g_rightIndex_ne_one h12 hm

lemma spanLength_mul_lt_of_left_eq {n : ℕ} {g₁ g₂ : Fin n → Pauli1} (h1 : g₁ ≠ 1) (h2 : g₂ ≠ 1)
    (hL : leftIndex g₁ = leftIndex g₂)
    (hval : g₁ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩ =
      g₂ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩) :
    spanLength (g₁ * g₂) < max (spanLength g₁) (spanLength g₂) := by
  by_cases h12 : g₁ * g₂ = 1
  · rw [h12, spanLength_one]
    exact lt_of_lt_of_le (spanLength_pos_of_ne_one h1) (le_max_left _ _)
  · have hLt := leftIndex_mul_gt_of_eq h1 hL hval h12
    have hRt := rightIndex_mul_le_max g₁ g₂ h12
    have hlr := leftIndex_le_rightIndex_of_ne_one h12
    have hR1 := leftIndex_add_spanLength_sub_one h1
    have hR2 := leftIndex_add_spanLength_sub_one h2
    have hp1 := spanLength_pos_of_ne_one h1
    have hp2 := spanLength_pos_of_ne_one h2
    rw [spanLength_eq_of_ne_one h12]
    omega

lemma spanLength_mul_lt_of_right_eq {n : ℕ} {g₁ g₂ : Fin n → Pauli1} (h1 : g₁ ≠ 1) (h2 : g₂ ≠ 1)
    (hR : rightIndex g₁ = rightIndex g₂)
    (hval : g₁ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩ =
      g₂ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩) :
    spanLength (g₁ * g₂) < max (spanLength g₁) (spanLength g₂) := by
  by_cases h12 : g₁ * g₂ = 1
  · rw [h12, spanLength_one]
    exact lt_of_lt_of_le (spanLength_pos_of_ne_one h1) (le_max_left _ _)
  · have hRt := rightIndex_mul_lt_of_eq h1 hR hval h12
    have hLt := leftIndex_mul_ge_min g₁ g₂ h12
    have hlr := leftIndex_le_rightIndex_of_ne_one h12
    have hL1 := rightIndex_add_one_sub_spanLength h1
    have hL2 := rightIndex_add_one_sub_spanLength h2
    have hp1 := spanLength_pos_of_ne_one h1
    have hp2 := spanLength_pos_of_ne_one h2
    rw [spanLength_eq_of_ne_one h12]
    omega

private lemma pauli1_triple_mul_eq_one {a b c : Pauli1} (ha : a ≠ 1) (hb : b ≠ 1) (hc : c ≠ 1)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : a * b * c = 1 := by
  cases a <;> cases b <;> cases c <;> simp_all [Pauli1.one_def]

lemma spanLength_mul3_lt_of_left_eq {n : ℕ} {g₁ g₂ g₃ : Fin n → Pauli1}
    (h1 : g₁ ≠ 1) (h2 : g₂ ≠ 1) (h3 : g₃ ≠ 1)
    (hL12 : leftIndex g₁ = leftIndex g₂) (hL13 : leftIndex g₁ = leftIndex g₃)
    (h12 : g₁ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩ ≠
      g₂ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩)
    (h13 : g₁ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩ ≠
      g₃ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩)
    (h23 : g₂ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩ ≠
      g₃ ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩) :
    spanLength (g₁ * g₂ * g₃) < max (spanLength g₁) (max (spanLength g₂) (spanLength g₃)) := by
  by_cases h123 : g₁ * g₂ * g₃ = 1
  · rw [h123, spanLength_one]
    exact lt_of_lt_of_le (spanLength_pos_of_ne_one h1) (le_max_left _ _)
  · let t : Fin n := ⟨leftIndex g₁, leftIndex_lt_n_of_ne_one h1⟩
    have hgt1 : g₁ t ≠ 1 := g_leftIndex_ne_one h1
    have hgt2 : g₂ t ≠ 1 := by simpa [t, hL12] using g_leftIndex_ne_one h2
    have hgt3 : g₃ t ≠ 1 := by simpa [t, hL13] using g_leftIndex_ne_one h3
    have ht1 : (g₁ * g₂ * g₃) t = 1 := by
      rw [Pi.mul_apply, Pi.mul_apply]
      exact pauli1_triple_mul_eq_one hgt1 hgt2 hgt3 h12 h13 h23
    have hLt : leftIndex g₁ < leftIndex (g₁ * g₂ * g₃) := by
      by_contra hle
      let idx : Fin n := ⟨leftIndex (g₁ * g₂ * g₃), leftIndex_lt_n_of_ne_one h123⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
      · exact g_leftIndex_ne_one h123 (by
          rw [Pi.mul_apply, Pi.mul_apply, eq_one_of_lt_leftIndex (g := g₁) (i := idx) hlt,
            eq_one_of_lt_leftIndex (g := g₂) (i := idx) (hL12 ▸ hlt),
            eq_one_of_lt_leftIndex (g := g₃) (i := idx) (hL13 ▸ hlt), mul_one, mul_one])
      · exact g_leftIndex_ne_one h123 (by
          change (g₁ * g₂ * g₃) idx = 1; rw [show idx = t from Fin.ext heq, ht1])
    have hRt : rightIndex (g₁ * g₂ * g₃) ≤
        max (rightIndex g₁) (max (rightIndex g₂) (rightIndex g₃)) := by
      by_cases h12' : g₁ * g₂ = 1
      · simp [h12']
      · exact (rightIndex_mul_le_max (g₁ * g₂) g₃ h123).trans (max_le
          ((rightIndex_mul_le_max g₁ g₂ h12').trans (max_le (le_max_left _ _)
            (le_trans (le_max_left _ _) (le_max_right _ _))))
          (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hlr := leftIndex_le_rightIndex_of_ne_one h123
    have hR1 := leftIndex_add_spanLength_sub_one h1
    have hR2 := leftIndex_add_spanLength_sub_one h2
    have hR3 := leftIndex_add_spanLength_sub_one h3
    have hp1 := spanLength_pos_of_ne_one h1
    have hp2 := spanLength_pos_of_ne_one h2
    have hp3 := spanLength_pos_of_ne_one h3
    rw [spanLength_eq_of_ne_one h123]; omega

lemma spanLength_mul3_lt_of_right_eq {n : ℕ} {g₁ g₂ g₃ : Fin n → Pauli1}
    (h1 : g₁ ≠ 1) (h2 : g₂ ≠ 1) (h3 : g₃ ≠ 1)
    (hR12 : rightIndex g₁ = rightIndex g₂) (hR13 : rightIndex g₁ = rightIndex g₃)
    (h12 : g₁ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩ ≠
      g₂ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩)
    (h13 : g₁ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩ ≠
      g₃ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩)
    (h23 : g₂ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩ ≠
      g₃ ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩) :
    spanLength (g₁ * g₂ * g₃) < max (spanLength g₁) (max (spanLength g₂) (spanLength g₃)) := by
  by_cases h123 : g₁ * g₂ * g₃ = 1
  · rw [h123, spanLength_one]
    exact lt_of_lt_of_le (spanLength_pos_of_ne_one h1) (le_max_left _ _)
  · let t : Fin n := ⟨rightIndex g₁, rightIndex_lt_n_of_ne_one h1⟩
    have hgt1 : g₁ t ≠ 1 := g_rightIndex_ne_one h1
    have hgt2 : g₂ t ≠ 1 := by simpa [t, hR12] using g_rightIndex_ne_one h2
    have hgt3 : g₃ t ≠ 1 := by simpa [t, hR13] using g_rightIndex_ne_one h3
    have ht1 : (g₁ * g₂ * g₃) t = 1 := by
      rw [Pi.mul_apply, Pi.mul_apply]; exact pauli1_triple_mul_eq_one hgt1 hgt2 hgt3 h12 h13 h23
    have hRt : rightIndex (g₁ * g₂ * g₃) < rightIndex g₁ := by
      by_contra hle
      let idx : Fin n := ⟨rightIndex (g₁ * g₂ * g₃), rightIndex_lt_n_of_ne_one h123⟩
      rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hle) with hlt | heq
      · exact g_rightIndex_ne_one h123 (by
          rw [Pi.mul_apply, Pi.mul_apply, eq_one_of_rightIndex_lt (g := g₁) (i := idx) hlt,
            eq_one_of_rightIndex_lt (g := g₂) (i := idx) (hR12 ▸ hlt),
            eq_one_of_rightIndex_lt (g := g₃) (i := idx) (hR13 ▸ hlt), mul_one, mul_one])
      · exact g_rightIndex_ne_one h123 (by
          change (g₁ * g₂ * g₃) idx = 1; rw [show idx = t from Fin.ext heq.symm, ht1])
    have hLt : min (leftIndex g₁) (min (leftIndex g₂) (leftIndex g₃)) ≤
        leftIndex (g₁ * g₂ * g₃) := by
      by_cases h12' : g₁ * g₂ = 1
      · simp [h12']
      · exact le_trans (le_min (le_min (min_le_left _ _)
          (le_trans (min_le_right _ _) (min_le_left _ _)))
          (le_trans (min_le_right _ _) (min_le_right _ _)))
          ((min_le_min_right (leftIndex g₃) (leftIndex_mul_ge_min g₁ g₂ h12')).trans
            (leftIndex_mul_ge_min (g₁ * g₂) g₃ h123))
    have hlr := leftIndex_le_rightIndex_of_ne_one h123
    have hL1 := rightIndex_add_one_sub_spanLength h1
    have hL2 := rightIndex_add_one_sub_spanLength h2
    have hL3 := rightIndex_add_one_sub_spanLength h3
    have hp1 := spanLength_pos_of_ne_one h1
    have hp2 := spanLength_pos_of_ne_one h2
    have hp3 := spanLength_pos_of_ne_one h3
    rw [spanLength_eq_of_ne_one h123]; omega

/-- Rows of `G` whose left index equals `t`. -/
def leftRowsAt {r n : ℕ} (G : Fin r → Fin n → Pauli1) (t : Fin n) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ G i ≠ 1 ∧ leftIndex (G i) = t.1

/-- Rows of `G` whose right index equals `t`. -/
def rightRowsAt {r n : ℕ} (G : Fin r → Fin n → Pauli1) (t : Fin n) : Finset (Fin r) :=
  Finset.univ.filter fun i ↦ G i ≠ 1 ∧ rightIndex (G i) = t.1

@[simp] lemma mem_leftRowsAt {r n : ℕ} {G : Fin r → Fin n → Pauli1} {t : Fin n} {i : Fin r} :
    i ∈ leftRowsAt G t ↔ G i ≠ 1 ∧ leftIndex (G i) = t.1 := by
  simp [leftRowsAt]

@[simp] lemma mem_rightRowsAt {r n : ℕ} {G : Fin r → Fin n → Pauli1} {t : Fin n} {i : Fin r} :
    i ∈ rightRowsAt G t ↔ G i ≠ 1 ∧ rightIndex (G i) = t.1 := by
  simp [rightRowsAt]

/-- Left-property (Definition `def:LR`): at every position `t`, at most two non-identity rows
have left index `t`, and any two such distinct rows have distinct `t`-th entries. -/
def HasLProperty {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Prop :=
  ∀ t : Fin n, (leftRowsAt G t).card ≤ 2 ∧
    ∀ i ∈ leftRowsAt G t, ∀ j ∈ leftRowsAt G t, i ≠ j → G i t ≠ G j t

/-- Right-property (Definition `def:LR`): at every position `t`, at most two non-identity rows
have right index `t`, and any two such distinct rows have distinct `t`-th entries. -/
def HasRProperty {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Prop :=
  ∀ t : Fin n, (rightRowsAt G t).card ≤ 2 ∧
    ∀ i ∈ rightRowsAt G t, ∀ j ∈ rightRowsAt G t, i ≠ j → G i t ≠ G j t

/-- A generator matrix `G` is in Trellis-Oriented Form (TOF / LR-matrix). -/
def IsTOF {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Prop :=
  HasLProperty G ∧ HasRProperty G

instance instDecidableHasLProperty {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    Decidable (HasLProperty G) :=
  Fintype.decidableForallFintype

instance instDecidableHasRProperty {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    Decidable (HasRProperty G) :=
  Fintype.decidableForallFintype

instance instDecidableIsTOF {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Decidable (IsTOF G) :=
  instDecidableAnd

end LRIndices

/-! ## 2. Shannon Product of Trellises (Definition and Lemma `L1`) -/

section ShannonProduct

/-- Elementwise product of two codes `C₁ * C₂ = { c₁ * c₂ | c₁ ∈ C₁, c₂ ∈ C₂ }`. -/
def codeProd {n : ℕ} {A : Fin n → Type v} [∀ t, Mul (A t)]
    (C₁ C₂ : Set ((t : Fin n) → A t)) : Set ((t : Fin n) → A t) :=
  { c | ∃ c₁ ∈ C₁, ∃ c₂ ∈ C₂, c = c₁ * c₂ }

@[simp] lemma mem_codeProd_iff {n : ℕ} {A : Fin n → Type v} [∀ t, Mul (A t)]
    {C₁ C₂ : Set ((t : Fin n) → A t)} {c : (t : Fin n) → A t} :
    c ∈ codeProd C₁ C₂ ↔ ∃ c₁ ∈ C₁, ∃ c₂ ∈ C₂, c = c₁ * c₂ := Iff.rfl

/-- Shannon product `T₁ × T₂` of two layered trellises over multiplicative alphabets. -/
def shannonProd {n : ℕ} {A : Fin n → Type v} [∀ t, Mul (A t)] [∀ t, DecidableEq (A t)]
    (T₁ : Trellis.{u₁, v} n A) (T₂ : Trellis.{u₂, v} n A) : Trellis.{max u₁ u₂, v} n A where
  V t := T₁.V t × T₂.V t
  fintypeV _ := inferInstance
  decEqV _ := inferInstance
  E t := ((T₁.E t) ×ˢ (T₂.E t)).image fun p ↦
    ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), p.1.2.2 * p.2.2.2)

lemma mem_shannonProd_E {n : ℕ} {A : Fin n → Type v} [∀ t, Mul (A t)] [∀ t, DecidableEq (A t)]
    {T₁ : Trellis.{u₁, v} n A} {T₂ : Trellis.{u₂, v} n A} {t : Fin n}
    {u : T₁.V t.castSucc × T₂.V t.castSucc} {w : T₁.V t.succ × T₂.V t.succ} {a : A t} :
    ((u : (shannonProd T₁ T₂).V t.castSucc), (w : (shannonProd T₁ T₂).V t.succ), a) ∈
        (shannonProd T₁ T₂).E t ↔
      ∃ a₁ a₂, (u.1, w.1, a₁) ∈ T₁.E t ∧ (u.2, w.2, a₂) ∈ T₂.E t ∧ a₁ * a₂ = a := by
  change (u, w, a) ∈ ((T₁.E t) ×ˢ (T₂.E t)).image _ ↔ _
  simp only [Finset.mem_image, Finset.mem_product, Prod.ext_iff]
  constructor
  · rintro ⟨⟨⟨u₁, w₁, a₁⟩, ⟨u₂, w₂, a₂⟩⟩, ⟨h1, h2⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩
    exact ⟨a₁, a₂, h1, h2, rfl⟩
  · rintro ⟨a₁, a₂, h1, h2, rfl⟩
    exact ⟨((u.1, w.1, a₁), (u.2, w.2, a₂)), ⟨h1, h2⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl⟩

/-- Lemma `L1` (commutativity): when alphabets are commutative, `T₁ × T₂ ≅ T₂ × T₁`. -/
def shannonProd_comm {n : ℕ} {A : Fin n → Type v} [∀ t, CommMagma (A t)] [∀ t, DecidableEq (A t)]
    (T₁ : Trellis.{u₁, v} n A) (T₂ : Trellis.{u₂, v} n A) :
    TrellisIso (shannonProd T₁ T₂) (shannonProd T₂ T₁) where
  vertEquiv t := (Equiv.prodComm (T₁.V t) (T₂.V t) :
    (shannonProd T₁ T₂).V t ≃ (shannonProd T₂ T₁).V t)
  edge_iff t u w a := by
    rcases u with ⟨u₁, u₂⟩; rcases w with ⟨w₁, w₂⟩
    change ((u₁, u₂), (w₁, w₂), a) ∈ ((T₁.E t) ×ˢ (T₂.E t)).image
        (fun p ↦ ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), p.1.2.2 * p.2.2.2)) ↔
      ((u₂, u₁), (w₂, w₁), a) ∈ ((T₂.E t) ×ˢ (T₁.E t)).image
        (fun p ↦ ((p.1.1, p.2.1), (p.1.2.1, p.2.2.1), p.1.2.2 * p.2.2.2))
    simp only [Finset.mem_image, Finset.mem_product, Prod.ext_iff]
    constructor
    · rintro ⟨⟨⟨_, _, a₁⟩, ⟨_, _, a₂⟩⟩, ⟨h1, h2⟩, ⟨hu1, hu2⟩, ⟨hw1, hw2⟩, rfl⟩
      exact ⟨((_, _, a₂), (_, _, a₁)), ⟨h2, h1⟩, ⟨hu2, hu1⟩, ⟨hw2, hw1⟩, mul_comm a₂ a₁⟩
    · rintro ⟨⟨⟨_, _, a₂⟩, ⟨_, _, a₁⟩⟩, ⟨h2, h1⟩, ⟨hu2, hu1⟩, ⟨hw2, hw1⟩, rfl⟩
      exact ⟨((_, _, a₁), (_, _, a₂)), ⟨h1, h2⟩, ⟨hu1, hu2⟩, ⟨hw1, hw2⟩, mul_comm a₁ a₂⟩

lemma shannonProd_code {n : ℕ} {A : Fin n → Type v} [∀ t, Mul (A t)] [∀ t, DecidableEq (A t)]
    (T₁ : Trellis.{u₁, v} n A) (T₂ : Trellis.{u₂, v} n A) :
    (shannonProd T₁ T₂).code = codeProd T₁.code T₂.code := by
  ext c
  rw [Trellis.mem_code_iff, mem_codeProd_iff]
  constructor
  · rintro ⟨p, rfl⟩
    choose a₁ a₂ ha₁ ha₂ haeq using fun t ↦ mem_shannonProd_E.mp (p.edge_mem t)
    refine ⟨a₁, ⟨⟨fun t ↦ (p.verts t).1, a₁, ha₁⟩, rfl⟩,
      a₂, ⟨⟨fun t ↦ (p.verts t).2, a₂, ha₂⟩, rfl⟩, funext fun t ↦ (haeq t).symm⟩
  · rintro ⟨c₁, h1, c₂, h2, rfl⟩
    rw [Trellis.mem_code_iff] at h1 h2
    obtain ⟨p₁, rfl⟩ := h1
    obtain ⟨p₂, rfl⟩ := h2
    refine ⟨⟨fun t ↦ (p₁.verts t, p₂.verts t), p₁.word * p₂.word, fun t ↦ ?_⟩, rfl⟩
    exact mem_shannonProd_E.mpr ⟨p₁.word t, p₂.word t, p₁.edge_mem t, p₂.edge_mem t, rfl⟩

lemma shannonProd_isSimple {n : ℕ} {A : Fin n → Type v} [∀ t, Mul (A t)] [∀ t, DecidableEq (A t)]
    {T₁ : Trellis.{u₁, v} n A} {T₂ : Trellis.{u₂, v} n A}
    (h1 : T₁.IsSimple) (h2 : T₂.IsSimple) : (shannonProd T₁ T₂).IsSimple := by
  refine ⟨?_, ?_⟩
  · change Fintype.card (T₁.V 0 × T₂.V 0) = 1
    rw [Fintype.card_prod, h1.1, h2.1, mul_one]
  · change Fintype.card (T₁.V (Fin.last n) × T₂.V (Fin.last n)) = 1
    rw [Fintype.card_prod, h1.2, h2.2, mul_one]

lemma shannonProd_isReduced {n : ℕ} {A : Fin n → Type v} [∀ t, Mul (A t)]
    [∀ t, DecidableEq (A t)] {T₁ : Trellis.{u₁, v} n A} {T₂ : Trellis.{u₂, v} n A}
    (h1 : T₁.IsReduced) (h2 : T₂.IsReduced) : (shannonProd T₁ T₂).IsReduced := by
  intro t ⟨v₁, v₂⟩
  obtain ⟨p₁, hp₁⟩ := h1 t v₁
  obtain ⟨p₂, hp₂⟩ := h2 t v₂
  refine ⟨⟨fun s ↦ (p₁.verts s, p₂.verts s), p₁.word * p₂.word, fun s ↦ ?_⟩, Prod.ext hp₁ hp₂⟩
  exact mem_shannonProd_E.mpr ⟨p₁.word s, p₂.word s, p₁.edge_mem s, p₂.edge_mem s, rfl⟩

lemma shannonProd_presentsCode {n : ℕ} {A : Fin n → Type v} [∀ t, Mul (A t)]
    [∀ t, DecidableEq (A t)] {T₁ : Trellis.{u₁, v} n A} {T₂ : Trellis.{u₂, v} n A}
    {C₁ C₂ : Set ((t : Fin n) → A t)} (h1 : T₁.PresentsCode C₁) (h2 : T₂.PresentsCode C₂) :
    (shannonProd T₁ T₂).PresentsCode (codeProd C₁ C₂) :=
  ⟨shannonProd_isSimple h1.1 h2.1, by rw [shannonProd_code, h1.2, h2.2]⟩

/-- Iterated Shannon product of a `Fin r`-indexed family of trellises. -/
noncomputable def shannonProdFin {n : ℕ} (r : ℕ) {A : Fin n → Type v} [∀ t, CommMonoid (A t)]
    [∀ t, DecidableEq (A t)] (Ts : Fin r → Trellis.{u, v} n A) : Trellis.{u, v} n A where
  V t := ∀ i : Fin r, (Ts i).V t
  fintypeV _ := inferInstance
  decEqV _ := inferInstance
  E t := (Fintype.piFinset fun i : Fin r ↦ (Ts i).E t).image fun es ↦
    (fun i ↦ (es i).1, fun i ↦ (es i).2.1, ∏ i : Fin r, (es i).2.2)

lemma mem_shannonProdFin_E {n : ℕ} {r : ℕ} {A : Fin n → Type v} [∀ t, CommMonoid (A t)]
    [∀ t, DecidableEq (A t)] {Ts : Fin r → Trellis.{u, v} n A} {t : Fin n}
    {u : ∀ i, (Ts i).V t.castSucc} {w : ∀ i, (Ts i).V t.succ} {a : A t} :
    ((u : (shannonProdFin r Ts).V t.castSucc), (w : (shannonProdFin r Ts).V t.succ), a) ∈
        (shannonProdFin r Ts).E t ↔
      ∃ es : Fin r → A t, (∀ i, (u i, w i, es i) ∈ (Ts i).E t) ∧ (∏ i, es i) = a := by
  change (u, w, a) ∈ (Fintype.piFinset fun i : Fin r ↦ (Ts i).E t).image _ ↔ _
  simp only [Finset.mem_image, Fintype.mem_piFinset, Prod.mk.injEq]
  constructor
  · rintro ⟨es, hes, rfl, rfl, rfl⟩
    exact ⟨fun i ↦ (es i).2.2, fun i ↦ by simpa using hes i, rfl⟩
  · rintro ⟨es, hes, rfl⟩
    exact ⟨fun i ↦ (u i, w i, es i), hes, rfl, rfl, rfl⟩

lemma shannonProdFin_code {n : ℕ} {r : ℕ} {A : Fin n → Type v} [∀ t, CommMonoid (A t)]
    [∀ t, DecidableEq (A t)] (Ts : Fin r → Trellis.{u, v} n A) :
    (shannonProdFin r Ts).code =
      { c | ∃ cs : Fin r → ((t : Fin n) → A t), (∀ i, cs i ∈ (Ts i).code) ∧ c = ∏ i, cs i } := by
  ext c
  rw [Trellis.mem_code_iff]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨p, rfl⟩
    choose es hes haeq using fun t ↦ mem_shannonProdFin_E.mp (p.edge_mem t)
    refine ⟨fun i t ↦ es t i, fun i ↦ ?_, funext fun t ↦ ?_⟩
    · rw [Trellis.mem_code_iff]
      exact ⟨⟨fun t ↦ p.verts t i, fun t ↦ es t i, fun t ↦ hes t i⟩, rfl⟩
    · simp only [Finset.prod_apply]; exact (haeq t).symm
  · rintro ⟨cs, hcs, rfl⟩
    choose ps hps using fun i ↦ (Trellis.mem_code_iff (Ts i)).mp (hcs i)
    refine ⟨⟨fun t i ↦ (ps i).verts t, ∏ i : Fin r, (ps i).word, fun t ↦ ?_⟩, ?_⟩
    · exact mem_shannonProdFin_E.mpr
        ⟨fun i ↦ (ps i).word t, fun i ↦ (ps i).edge_mem t, (Finset.prod_apply t _ _).symm⟩
    · ext t; simp [hps]

lemma shannonProdFin_isSimple {n : ℕ} {r : ℕ} {A : Fin n → Type v} [∀ t, CommMonoid (A t)]
    [∀ t, DecidableEq (A t)] {Ts : Fin r → Trellis.{u, v} n A} (hS : ∀ i, (Ts i).IsSimple) :
    (shannonProdFin r Ts).IsSimple := by
  refine ⟨?_, ?_⟩
  · change Fintype.card (∀ i : Fin r, (Ts i).V 0) = 1
    simp [Fintype.card_pi, fun i ↦ (hS i).1]
  · change Fintype.card (∀ i : Fin r, (Ts i).V (Fin.last n)) = 1
    simp [Fintype.card_pi, fun i ↦ (hS i).2]

lemma shannonProdFin_isReduced {n : ℕ} {r : ℕ} {A : Fin n → Type v} [∀ t, CommMonoid (A t)]
    [∀ t, DecidableEq (A t)] {Ts : Fin r → Trellis.{u, v} n A} (hR : ∀ i, (Ts i).IsReduced) :
    (shannonProdFin r Ts).IsReduced := by
  intro t v
  choose ps hps using fun i ↦ hR i t (v i)
  refine ⟨⟨fun s i ↦ (ps i).verts s, ∏ i : Fin r, (ps i).word, fun s ↦ ?_⟩, funext hps⟩
  exact mem_shannonProdFin_E.mpr
    ⟨fun i ↦ (ps i).word s, fun i ↦ (ps i).edge_mem s, (Finset.prod_apply s _ _).symm⟩

end ShannonProduct

/-! ## 3. Atomic Trellises, Generator Trellis, and Minimality for TOF Matrices -/

section AtomicAndTOF

/-- Active predicate for `atomicTrellis g` at vertex layer `t`: `L(g) < t ≤ R(g)`. -/
def activeAt {n : ℕ} (g : Fin n → Pauli1) (t : Fin (n + 1)) : Prop :=
  g ≠ 1 ∧ leftIndex g < t.1 ∧ t.1 ≤ rightIndex g

instance instDecidableActiveAt {n : ℕ} (g : Fin n → Pauli1) (t : Fin (n + 1)) :
    Decidable (activeAt g t) :=
  inferInstanceAs (Decidable (g ≠ 1 ∧ leftIndex g < t.1 ∧ t.1 ≤ rightIndex g))

@[simp] lemma not_activeAt_zero {n : ℕ} (g : Fin n → Pauli1) : ¬ activeAt g 0 := by
  simp [activeAt]

@[simp] lemma not_activeAt_last {n : ℕ} (g : Fin n → Pauli1) : ¬ activeAt g (Fin.last n) := by
  intro ⟨hg, _, hle⟩
  have hlt := rightIndex_lt_n_of_ne_one hg
  simp only [Fin.val_last] at hle
  omega

/-- Minimal trellis `T(g)` presenting the two-word atomic code `{1, g}`. -/
def atomicTrellis {n : ℕ} (g : Fin n → Pauli1) : Trellis.{0, 0} n (fun _ ↦ Pauli1) where
  V t := { b : Bool // b = false ∨ activeAt g t }
  fintypeV _ := inferInstance
  decEqV _ := inferInstance
  E t := Finset.univ.filter fun e ↦
    (e.1.1 = false ∧ e.2.1.1 = false ∧ e.2.2 = 1) ∨
      (g ≠ 1 ∧ e.1.1 = decide (activeAt g t.castSucc) ∧
        e.2.1.1 = decide (activeAt g t.succ) ∧ e.2.2 = g t)

lemma mem_atomicTrellis_E {n : ℕ} {g : Fin n → Pauli1} {t : Fin n}
    {u : (atomicTrellis g).V t.castSucc} {w : (atomicTrellis g).V t.succ} {a : Pauli1} :
    (u, w, a) ∈ (atomicTrellis g).E t ↔
      (u.1 = false ∧ w.1 = false ∧ a = 1) ∨
        (g ≠ 1 ∧ u.1 = decide (activeAt g t.castSucc) ∧
          w.1 = decide (activeAt g t.succ) ∧ a = g t) := by
  exact (Finset.mem_filter (a := (u, w, a))).trans (and_iff_right (Finset.mem_univ _))

lemma card_atomicTrellis_V {n : ℕ} (g : Fin n → Pauli1) (t : Fin (n + 1)) :
    Fintype.card ((atomicTrellis g).V t) = if activeAt g t then 2 else 1 := by
  change Fintype.card { b : Bool // b = false ∨ activeAt g t } = _
  split_ifs with h
  · refine Fintype.card_eq.mpr ⟨{
      toFun := fun x : { b : Bool // b = false ∨ activeAt g t } ↦ x.1
      invFun := fun b : Bool ↦ ⟨b, Or.inr h⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ rfl }⟩
  · exact Fintype.card_eq_one_iff.mpr ⟨⟨false, Or.inl rfl⟩, fun ⟨b, hb⟩ ↦ Subtype.ext (by
      rcases hb with rfl | ha; exacts [rfl, absurd ha h])⟩

private def atomicZeroPath {n : ℕ} (g : Fin n → Pauli1) : (atomicTrellis g).Path where
  verts _ := ⟨false, Or.inl rfl⟩
  word := 1
  edge_mem _ := mem_atomicTrellis_E.mpr (Or.inl ⟨rfl, rfl, rfl⟩)

private def atomicGenPath {n : ℕ} {g : Fin n → Pauli1} (hg : g ≠ 1) :
    (atomicTrellis g).Path where
  verts t := ⟨decide (activeAt g t),
    if h : activeAt g t then Or.inr h else Or.inl (decide_eq_false h)⟩
  word := g
  edge_mem _ := mem_atomicTrellis_E.mpr (Or.inr ⟨hg, rfl, rfl, rfl⟩)

lemma atomicTrellis_isSimple {n : ℕ} (g : Fin n → Pauli1) : (atomicTrellis g).IsSimple := by
  refine ⟨?_, ?_⟩
  · rw [card_atomicTrellis_V, ite_eq_right_iff.mpr fun h ↦ absurd h (not_activeAt_zero g)]
  · rw [card_atomicTrellis_V, ite_eq_right_iff.mpr fun h ↦ absurd h (not_activeAt_last g)]

lemma atomicTrellis_isReduced {n : ℕ} (g : Fin n → Pauli1) : (atomicTrellis g).IsReduced := by
  intro t v
  rcases v with ⟨_ | _, hv⟩
  · exact ⟨atomicZeroPath g, rfl⟩
  · rcases hv with h | ha
    · exact absurd h (by decide)
    · exact ⟨atomicGenPath ha.1, Subtype.ext (by simp [atomicGenPath, ha])⟩

lemma atomicTrellis_code {n : ℕ} (g : Fin n → Pauli1) : (atomicTrellis g).code = {1, g} := by
  ext c
  rw [Trellis.mem_code_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨p, rfl⟩
    by_cases hg : g = 1
    · left; ext t
      have he := mem_atomicTrellis_E.mp (p.edge_mem t)
      rcases he with ⟨_, _, hw⟩ | ⟨hne, _⟩
      · exact hw
      · exact absurd hg hne
    · by_cases hlr : leftIndex g = rightIndex g
      · have hne_one : ∀ t : Fin n, t.1 ≠ leftIndex g → p.word t = 1 := fun t ht ↦ by
          have he := mem_atomicTrellis_E.mp (p.edge_mem t)
          rcases he with ⟨_, _, hw⟩ | ⟨_, _, _, hw⟩
          · exact hw
          · rw [hw]
            by_cases hlt : t.1 < leftIndex g
            · exact eq_one_of_lt_leftIndex hlt
            · exact eq_one_of_rightIndex_lt (by omega)
        let t₀ : Fin n := ⟨leftIndex g, leftIndex_lt_n_of_ne_one hg⟩
        by_cases hw0 : p.word t₀ = 1
        · left; ext t
          by_cases ht : t = t₀
          · exact ht ▸ hw0
          · exact hne_one t (fun h ↦ ht (Fin.ext h))
        · have he0 := mem_atomicTrellis_E.mp (p.edge_mem t₀)
          rcases he0 with ⟨_, _, h1⟩ | ⟨_, _, _, hgt⟩
          · exact absurd h1 hw0
          · right; ext t
            by_cases ht : t = t₀
            · exact ht ▸ hgt
            · rw [hne_one t (fun h ↦ ht (Fin.ext h))]
              symm
              by_cases hlt : t.1 < leftIndex g
              · exact eq_one_of_lt_leftIndex hlt
              · have hne : t.1 ≠ leftIndex g := fun h ↦ ht (Fin.ext h)
                exact eq_one_of_rightIndex_lt (by omega)
      · have hlt_lr : leftIndex g < rightIndex g :=
          lt_of_le_of_ne (leftIndex_le_rightIndex_of_ne_one hg) hlr
        have hstep : ∀ s : Fin n, leftIndex g < s.1 → s.1 < rightIndex g →
            (p.verts s.succ).1 = (p.verts s.castSucc).1 := fun s h1 h2 ↦ by
          have ha1 : activeAt g s.castSucc := ⟨hg, h1, h2.le⟩
          have ha2 : activeAt g s.succ := ⟨hg, by simp; omega, by simp; omega⟩
          rcases mem_atomicTrellis_E.mp (p.edge_mem s) with ⟨hu, hw, _⟩ | ⟨_, hu, hw, _⟩
          · rw [hu, hw]
          · rw [hu, hw, decide_eq_true ha1, decide_eq_true ha2]
        let s₀ : Fin (n + 1) := ⟨leftIndex g + 1, by
          have := rightIndex_lt_n_of_ne_one hg; omega⟩
        have hconst : ∀ s : Fin (n + 1), leftIndex g < s.1 → s.1 ≤ rightIndex g →
            (p.verts s).1 = (p.verts s₀).1 := fun s hs1 hs2 ↦ by
          obtain ⟨k, hk⟩ : ∃ k : ℕ, s.1 = leftIndex g + 1 + k := ⟨s.1 - (leftIndex g + 1), by omega⟩
          induction k generalizing s with
          | zero =>
            have : s = s₀ := Fin.ext (by simpa [s₀] using hk)
            rw [this]
          | succ k ih =>
            have hlt_r : leftIndex g + 1 + k < rightIndex g := by omega
            have hlt_n : leftIndex g + 1 + k < n :=
              lt_trans hlt_r (rightIndex_lt_n_of_ne_one hg)
            let p_idx : Fin n := ⟨leftIndex g + 1 + k, hlt_n⟩
            have hp_succ : p_idx.succ = s := Fin.ext (by simp [p_idx, hk]; omega)
            have ih_p := ih p_idx.castSucc (by simp [p_idx]; omega) (by simp [p_idx]; omega)
              (by simp [p_idx])
            rw [← hp_succ, hstep p_idx (by simp [p_idx]; omega) hlt_r, ih_p]
        have hword_at : ∀ t : Fin n,
            p.word t = if (p.verts s₀).1 = false then 1 else g t := fun t ↦ by
          by_cases hlt : t.1 < leftIndex g
          · have he := mem_atomicTrellis_E.mp (p.edge_mem t)
            rcases he with ⟨_, _, hw⟩ | ⟨_, _, _, hw⟩
            · rw [hw]; split_ifs <;> simp [eq_one_of_lt_leftIndex hlt]
            · rw [hw, eq_one_of_lt_leftIndex hlt]; split_ifs <;> rfl
          · by_cases hgt : rightIndex g < t.1
            · have he := mem_atomicTrellis_E.mp (p.edge_mem t)
              rcases he with ⟨_, _, hw⟩ | ⟨_, _, _, hw⟩
              · rw [hw]; split_ifs <;> simp [eq_one_of_rightIndex_lt hgt]
              · rw [hw, eq_one_of_rightIndex_lt hgt]; split_ifs <;> rfl
            · have ha_or : activeAt g t.castSucc ∨ activeAt g t.succ := by
                by_cases heq : t.1 = leftIndex g
                · right; exact ⟨hg, by simp [heq], by simp [heq]; omega⟩
                · left; exact ⟨hg, by simp; omega, by simp; omega⟩
              have hvb : (p.verts s₀).1 = false → p.word t = 1 := fun hbf ↦ by
                rcases ha_or with ha | ha
                · have hvs : (p.verts t.castSucc).1 = false := by
                    rw [hconst t.castSucc ha.2.1 ha.2.2, hbf]
                  rcases mem_atomicTrellis_E.mp (p.edge_mem t) with ⟨_, _, hw⟩ | ⟨_, hu, _, _⟩
                  · exact hw
                  · rw [hvs, decide_eq_true ha] at hu; exact absurd hu (by decide)
                · have hvs : (p.verts t.succ).1 = false := by
                    rw [hconst t.succ ha.2.1 ha.2.2, hbf]
                  rcases mem_atomicTrellis_E.mp (p.edge_mem t) with ⟨_, _, hw⟩ | ⟨_, _, hw, _⟩
                  · exact hw
                  · rw [hvs, decide_eq_true ha] at hw; exact absurd hw (by decide)
              have hvt : (p.verts s₀).1 ≠ false → p.word t = g t := fun hbt ↦ by
                rcases ha_or with ha | ha
                · have hvs : (p.verts t.castSucc).1 ≠ false := by
                    rw [hconst t.castSucc ha.2.1 ha.2.2]; exact hbt
                  rcases mem_atomicTrellis_E.mp (p.edge_mem t) with ⟨hu, _, _⟩ | ⟨_, _, _, hw⟩
                  · exact absurd hu hvs
                  · exact hw
                · have hvs : (p.verts t.succ).1 ≠ false := by
                    rw [hconst t.succ ha.2.1 ha.2.2]; exact hbt
                  rcases mem_atomicTrellis_E.mp (p.edge_mem t) with ⟨_, hw, _⟩ | ⟨_, _, _, hw⟩
                  · exact absurd hw hvs
                  · exact hw
              split_ifs with hbf
              · exact hvb hbf
              · exact hvt hbf
        by_cases hbf : (p.verts s₀).1 = false
        · left; ext t; simpa [hbf] using hword_at t
        · right; ext t; simpa [hbf] using hword_at t
  · rintro (rfl | hc)
    · exact ⟨atomicZeroPath g, rfl⟩
    · by_cases hg : g = 1
      · exact ⟨atomicZeroPath g, (hc.trans hg).symm⟩
      · exact ⟨atomicGenPath hg, hc.symm⟩

private lemma atomicEdge_not_active_succ {n : ℕ} {g : Fin n → Pauli1} {t : Fin n}
    (hg : g ≠ 1) (hgt : g t = 1) (hna : ¬ activeAt g t.castSucc) : ¬ activeAt g t.succ := by
  have hneL : t.1 ≠ leftIndex g := fun h ↦
    g_leftIndex_ne_one hg ((Fin.ext h.symm : ⟨leftIndex g, leftIndex_lt_n_of_ne_one hg⟩ = t) ▸ hgt)
  have hneR : t.1 ≠ rightIndex g := fun h ↦
    g_rightIndex_ne_one hg
      ((Fin.ext h.symm : ⟨rightIndex g, rightIndex_lt_n_of_ne_one hg⟩ = t) ▸ hgt)
  intro ⟨_, hl, hr⟩; apply hna; refine ⟨hg, ?_, ?_⟩
  · simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at hl; omega
  · simp only [Fin.val_castSucc]; simp only [Fin.val_succ] at hr; omega

private lemma atomicEdge_not_active_castSucc {n : ℕ} {g : Fin n → Pauli1} {t : Fin n}
    (hg : g ≠ 1) (hgt : g t = 1) (hna : ¬ activeAt g t.succ) : ¬ activeAt g t.castSucc := by
  have hneL : t.1 ≠ leftIndex g := fun h ↦
    g_leftIndex_ne_one hg ((Fin.ext h.symm : ⟨leftIndex g, leftIndex_lt_n_of_ne_one hg⟩ = t) ▸ hgt)
  have hneR : t.1 ≠ rightIndex g := fun h ↦
    g_rightIndex_ne_one hg
      ((Fin.ext h.symm : ⟨rightIndex g, rightIndex_lt_n_of_ne_one hg⟩ = t) ▸ hgt)
  intro ⟨_, hl, hr⟩; apply hna; refine ⟨hg, ?_, ?_⟩
  · simp only [Fin.val_succ]; simp only [Fin.val_castSucc] at hl; omega
  · simp only [Fin.val_succ]; simp only [Fin.val_castSucc] at hr; omega

lemma atomicTrellis_isBiproper {n : ℕ} (g : Fin n → Pauli1) : (atomicTrellis g).IsBiproper := by
  refine ⟨fun t u w₁ w₂ a h1 h2 ↦ ?_, fun t u₁ u₂ w a h1 h2 ↦ ?_⟩
  · rcases mem_atomicTrellis_E.mp h1 with ⟨hu1, hw1, ha1⟩ | ⟨hg1, hu1, hw1, ha1⟩ <;>
      rcases mem_atomicTrellis_E.mp h2 with ⟨hu2, hw2, ha2⟩ | ⟨hg2, hu2, hw2, ha2⟩
    · exact Subtype.ext (hw1.trans hw2.symm)
    · have hna1 : ¬ activeAt g t.castSucc := fun ha ↦ by
        rw [hu1, decide_eq_true ha] at hu2; exact absurd hu2 (by decide)
      exact Subtype.ext (hw1.trans (by
        rw [hw2, decide_eq_false (atomicEdge_not_active_succ hg2 (ha2.symm.trans ha1) hna1)]))
    · have hna1 : ¬ activeAt g t.castSucc := fun ha ↦ by
        rw [hu2, decide_eq_true ha] at hu1; exact absurd hu1 (by decide)
      exact Subtype.ext (by
        rw [hw1, decide_eq_false (atomicEdge_not_active_succ hg1 (ha1.symm.trans ha2) hna1), hw2])
    · exact Subtype.ext (hw1.trans hw2.symm)
  · rcases mem_atomicTrellis_E.mp h1 with ⟨hu1, hw1, ha1⟩ | ⟨hg1, hu1, hw1, ha1⟩ <;>
      rcases mem_atomicTrellis_E.mp h2 with ⟨hu2, hw2, ha2⟩ | ⟨hg2, hu2, hw2, ha2⟩
    · exact Subtype.ext (hu1.trans hu2.symm)
    · have hna2 : ¬ activeAt g t.succ := fun ha ↦ by
        rw [hw1, decide_eq_true ha] at hw2; exact absurd hw2 (by decide)
      exact Subtype.ext (hu1.trans (by
        rw [hu2, decide_eq_false (atomicEdge_not_active_castSucc hg2 (ha2.symm.trans ha1) hna2)]))
    · have hna2 : ¬ activeAt g t.succ := fun ha ↦ by
        rw [hw2, decide_eq_true ha] at hw1; exact absurd hw1 (by decide)
      exact Subtype.ext (by
        rw [hu1, decide_eq_false (atomicEdge_not_active_castSucc hg1 (ha1.symm.trans ha2) hna2),
          hu2])
    · exact Subtype.ext (hu1.trans hu2.symm)

lemma atomicTrellis_presentsCode {n : ℕ} (g : Fin n → Pauli1) :
    (atomicTrellis g).PresentsCode {1, g} :=
  ⟨atomicTrellis_isSimple g, atomicTrellis_code g⟩

lemma atomicTrellis_isMinimal {n : ℕ} (g : Fin n → Pauli1) :
    (atomicTrellis g).IsMinimal {1, g} :=
  (th2Ksch_equiv_and_unique.{0, 0} ⟨1, Set.mem_insert _ _⟩).2
    (atomicTrellis g) (atomicTrellis_presentsCode g) (atomicTrellis_isReduced g)
    (atomicTrellis_isBiproper g) |>.1

/-- Generator trellis `T(G)` obtained as the Shannon product of atomic trellises `T(G i)`. -/
noncomputable def generatorTrellis {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    Trellis.{0, 0} n (fun _ ↦ Pauli1) :=
  shannonProdFin r fun i ↦ atomicTrellis (G i)

lemma generatorTrellis_isSimple {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    (generatorTrellis G).IsSimple :=
  shannonProdFin_isSimple fun i ↦ atomicTrellis_isSimple (G i)

lemma generatorTrellis_isReduced {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    (generatorTrellis G).IsReduced :=
  shannonProdFin_isReduced fun i ↦ atomicTrellis_isReduced (G i)

lemma generatorTrellis_code {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    (generatorTrellis G).code = (Subgroup.closure (Set.range G) : Set (Fin n → Pauli1)) := by
  change (shannonProdFin r fun i ↦ atomicTrellis (G i)).code = _
  rw [shannonProdFin_code]
  ext c
  simp only [Set.mem_ofPred_eq, SetLike.mem_coe, atomicTrellis_code, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨cs, hcs, rfl⟩
    refine Subgroup.prod_mem _ fun i _ ↦ ?_
    rcases hcs i with hci | hci <;> rw [hci]
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure ⟨i, rfl⟩
  · intro hc
    induction hc using Subgroup.closure_induction with
    | mem x hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨fun j ↦ if j = i then G i else 1, fun j ↦ ?_, ?_⟩
      · dsimp only; split_ifs with h <;> simp [h]
      · simp
    | one => exact ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, by simp⟩
    | mul x y _ _ hx hy =>
      obtain ⟨cs₁, h1, rfl⟩ := hx
      obtain ⟨cs₂, h2, rfl⟩ := hy
      refine ⟨fun i ↦ cs₁ i * cs₂ i, fun i ↦ ?_, Finset.prod_mul_distrib.symm⟩
      rcases h1 i with h1i | h1i <;> rcases h2 i with h2i | h2i <;>
        simp [h1i, h2i, mul_self_effective]
    | inv x _ hx =>
      simpa [show x⁻¹ = x from funext fun i ↦ Pauli1.inv_eq_self (x i)] using hx

lemma generatorTrellis_presentsCode {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    (generatorTrellis G).PresentsCode (Subgroup.closure (Set.range G) : Set (Fin n → Pauli1)) :=
  ⟨generatorTrellis_isSimple G, generatorTrellis_code G⟩

private lemma atomicEdge_unique_right {n : ℕ} {g : Fin n → Pauli1} {t : Fin n}
    (hnot : ¬ (g ≠ 1 ∧ leftIndex g = t.1))
    {u : (atomicTrellis g).V t.castSucc} {w₁ w₂ : (atomicTrellis g).V t.succ} {a₁ a₂ : Pauli1}
    (h1 : (u, w₁, a₁) ∈ (atomicTrellis g).E t) (h2 : (u, w₂, a₂) ∈ (atomicTrellis g).E t) :
    w₁ = w₂ ∧ a₁ = a₂ := by
  have ha_eq : a₁ = a₂ := by
    rcases mem_atomicTrellis_E.mp h1 with ⟨hu1, _, rfl⟩ | ⟨hg1, hu1, _, rfl⟩ <;>
      rcases mem_atomicTrellis_E.mp h2 with ⟨hu2, _, rfl⟩ | ⟨hg2, hu2, _, rfl⟩
    · rfl
    · by_cases hlt : t.1 < leftIndex g
      · exact (eq_one_of_lt_leftIndex hlt).symm
      · by_cases hgt : rightIndex g < t.1
        · exact (eq_one_of_rightIndex_lt hgt).symm
        · have heq : leftIndex g ≠ t.1 := fun he ↦ hnot ⟨hg2, he⟩
          have ha : activeAt g t.castSucc := ⟨hg2, by simp; omega, by simp; omega⟩
          rw [hu1, decide_eq_true ha] at hu2; exact absurd hu2 (by decide)
    · by_cases hlt : t.1 < leftIndex g
      · exact eq_one_of_lt_leftIndex hlt
      · by_cases hgt : rightIndex g < t.1
        · exact eq_one_of_rightIndex_lt hgt
        · have heq : leftIndex g ≠ t.1 := fun he ↦ hnot ⟨hg1, he⟩
          have ha : activeAt g t.castSucc := ⟨hg1, by simp; omega, by simp; omega⟩
          rw [hu2, decide_eq_true ha] at hu1; exact absurd hu1 (by decide)
    · rfl
  exact ⟨(atomicTrellis_isBiproper g).1 t u w₁ w₂ a₁ h1 (ha_eq ▸ h2), ha_eq⟩

private lemma atomicEdge_unique_left {n : ℕ} {g : Fin n → Pauli1} {t : Fin n}
    (hnot : ¬ (g ≠ 1 ∧ rightIndex g = t.1))
    {u₁ u₂ : (atomicTrellis g).V t.castSucc} {w : (atomicTrellis g).V t.succ} {a₁ a₂ : Pauli1}
    (h1 : (u₁, w, a₁) ∈ (atomicTrellis g).E t) (h2 : (u₂, w, a₂) ∈ (atomicTrellis g).E t) :
    u₁ = u₂ ∧ a₁ = a₂ := by
  have ha_eq : a₁ = a₂ := by
    rcases mem_atomicTrellis_E.mp h1 with ⟨_, hw1, rfl⟩ | ⟨hg1, _, hw1, rfl⟩ <;>
      rcases mem_atomicTrellis_E.mp h2 with ⟨_, hw2, rfl⟩ | ⟨hg2, _, hw2, rfl⟩
    · rfl
    · by_cases hlt : t.1 < leftIndex g
      · exact (eq_one_of_lt_leftIndex hlt).symm
      · by_cases hgt : rightIndex g < t.1
        · exact (eq_one_of_rightIndex_lt hgt).symm
        · have heq : rightIndex g ≠ t.1 := fun he ↦ hnot ⟨hg2, he⟩
          have ha : activeAt g t.succ := ⟨hg2, by simp; omega, by simp; omega⟩
          rw [hw1, decide_eq_true ha] at hw2; exact absurd hw2 (by decide)
    · by_cases hlt : t.1 < leftIndex g
      · exact eq_one_of_lt_leftIndex hlt
      · by_cases hgt : rightIndex g < t.1
        · exact eq_one_of_rightIndex_lt hgt
        · have heq : rightIndex g ≠ t.1 := fun he ↦ hnot ⟨hg1, he⟩
          have ha : activeAt g t.succ := ⟨hg1, by simp; omega, by simp; omega⟩
          rw [hw2, decide_eq_true ha] at hw1; exact absurd hw1 (by decide)
    · rfl
  exact ⟨(atomicTrellis_isBiproper g).2 t u₁ u₂ w a₁ h1 (ha_eq ▸ h2), ha_eq⟩

private lemma pauli1_pair_prod_eq_inj {a b : Pauli1} (ha : a ≠ 1) (hb : b ≠ 1) (hab : a ≠ b)
    {x₁ y₁ x₂ y₂ : Pauli1} (hx1 : x₁ = 1 ∨ x₁ = a) (hy1 : y₁ = 1 ∨ y₁ = b)
    (hx2 : x₂ = 1 ∨ x₂ = a) (hy2 : y₂ = 1 ∨ y₂ = b) (heq : x₁ * y₁ = x₂ * y₂) :
    x₁ = x₂ ∧ y₁ = y₂ := by
  have hmul : ∀ u v : Pauli1, u ≠ 1 → v ≠ 1 → u ≠ v → u * v ≠ 1 ∧ u * v ≠ u ∧ u * v ≠ v := by
    intro u v hu hv huv; cases u <;> cases v <;> simp_all [Pauli1.one_def]
  have ⟨h1, h2, h3⟩ := hmul a b ha hb hab
  rcases hx1 with rfl | rfl <;> rcases hy1 with rfl | rfl <;>
    rcases hx2 with rfl | rfl <;> rcases hy2 with rfl | rfl <;>
    simp_all [eq_comm]

private lemma atomicEdge_label_mem {n : ℕ} {g : Fin n → Pauli1} {t : Fin n}
    {u : (atomicTrellis g).V t.castSucc} {w : (atomicTrellis g).V t.succ} {a : Pauli1}
    (h : (u, w, a) ∈ (atomicTrellis g).E t) : a = 1 ∨ a = g t := by
  rcases mem_atomicTrellis_E.mp h with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma prod_filter_eq_of_compl {r : ℕ} (S : Finset (Fin r)) (f₁ f₂ : Fin r → Pauli1)
    (hprod : (∏ i : Fin r, f₁ i) = ∏ i : Fin r, f₂ i)
    (hcompl : ∀ i ∉ S, f₁ i = f₂ i) : (∏ i ∈ S, f₁ i) = ∏ i ∈ S, f₂ i := by
  have hc : (∏ i ∈ S, f₁ i) * ∏ i ∈ Sᶜ, f₁ i = (∏ i ∈ S, f₂ i) * ∏ i ∈ Sᶜ, f₂ i := by
    rw [Finset.prod_mul_prod_compl S f₁, Finset.prod_mul_prod_compl S f₂, hprod]
  have heqc : (∏ i ∈ Sᶜ, f₁ i) = ∏ i ∈ Sᶜ, f₂ i :=
    Finset.prod_congr rfl fun i hi ↦ hcompl i (Finset.mem_compl.mp hi)
  rw [heqc] at hc
  exact mul_right_cancel hc

private lemma eq_on_rows_of_card_le_two {r n : ℕ} {G : Fin r → Fin n → Pauli1} (t : Fin n)
    (S : Finset (Fin r)) (hcard : S.card ≤ 2) (hne1 : ∀ i ∈ S, G i t ≠ 1)
    (hdiff : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G i t ≠ G j t) {es₁ es₂ : Fin r → Pauli1}
    (hmem₁ : ∀ i, es₁ i = 1 ∨ es₁ i = G i t) (hmem₂ : ∀ i, es₂ i = 1 ∨ es₂ i = G i t)
    (hS : (∏ i ∈ S, es₁ i) = ∏ i ∈ S, es₂ i) : ∀ i ∈ S, es₁ i = es₂ i := by
  rcases (by omega : S.card = 0 ∨ S.card = 1 ∨ S.card = 2) with h0 | h1c | h2c
  · rw [Finset.card_eq_zero.mp h0]; intro _ h; simp at h
  · obtain ⟨i₀, hi₀⟩ := Finset.card_eq_one.mp h1c
    intro i hi; rw [hi₀, Finset.mem_singleton] at hi; subst hi; simpa [hi₀] using hS
  · obtain ⟨i₁, i₂, hne, hi12⟩ := Finset.card_eq_two.mp h2c
    have hi₁ : i₁ ∈ S := by rw [hi12]; simp
    have hi₂ : i₂ ∈ S := by rw [hi12]; simp
    have hp := pauli1_pair_prod_eq_inj (hne1 i₁ hi₁) (hne1 i₂ hi₂) (hdiff i₁ hi₁ i₂ hi₂ hne)
      (hmem₁ i₁) (hmem₁ i₂) (hmem₂ i₁) (hmem₂ i₂)
      (by simpa [hi12, Finset.prod_pair hne] using hS)
    intro i hi; rw [hi12] at hi; rcases Finset.mem_insert.mp hi with rfl | hsi
    · exact hp.1
    · rw [Finset.mem_singleton.mp hsi]; exact hp.2

private lemma eq_on_leftRowsAt_of_hasLProperty {r n : ℕ} {G : Fin r → Fin n → Pauli1}
    (hL : HasLProperty G) (t : Fin n) {es₁ es₂ : Fin r → Pauli1}
    (hmem₁ : ∀ i, es₁ i = 1 ∨ es₁ i = G i t) (hmem₂ : ∀ i, es₂ i = 1 ∨ es₂ i = G i t)
    (hS : (∏ i ∈ leftRowsAt G t, es₁ i) = ∏ i ∈ leftRowsAt G t, es₂ i) :
    ∀ i ∈ leftRowsAt G t, es₁ i = es₂ i :=
  eq_on_rows_of_card_le_two t (leftRowsAt G t) (hL t).1 (fun i hi ↦ by
    have hg := mem_leftRowsAt.mp hi
    have := g_leftIndex_ne_one hg.1
    rwa [show (⟨leftIndex (G i), leftIndex_lt_n_of_ne_one hg.1⟩ : Fin n) = t from
      Fin.ext hg.2] at this) (hL t).2 hmem₁ hmem₂ hS

private lemma eq_on_rightRowsAt_of_hasRProperty {r n : ℕ} {G : Fin r → Fin n → Pauli1}
    (hR : HasRProperty G) (t : Fin n) {es₁ es₂ : Fin r → Pauli1}
    (hmem₁ : ∀ i, es₁ i = 1 ∨ es₁ i = G i t) (hmem₂ : ∀ i, es₂ i = 1 ∨ es₂ i = G i t)
    (hS : (∏ i ∈ rightRowsAt G t, es₁ i) = ∏ i ∈ rightRowsAt G t, es₂ i) :
    ∀ i ∈ rightRowsAt G t, es₁ i = es₂ i :=
  eq_on_rows_of_card_le_two t (rightRowsAt G t) (hR t).1 (fun i hi ↦ by
    have hg := mem_rightRowsAt.mp hi
    have := g_rightIndex_ne_one hg.1
    rwa [show (⟨rightIndex (G i), rightIndex_lt_n_of_ne_one hg.1⟩ : Fin n) = t from
      Fin.ext hg.2] at this) (hR t).2 hmem₁ hmem₂ hS

theorem generatorTrellis_isBiproper_of_isTOF {r n : ℕ} {G : Fin r → Fin n → Pauli1}
    (hTOF : IsTOF G) : (generatorTrellis G).IsBiproper := by
  refine ⟨fun t u w₁ w₂ a h1 h2 ↦ ?_, fun t u₁ u₂ w a h1 h2 ↦ ?_⟩
  · obtain ⟨es₁, hes₁, rfl⟩ := mem_shannonProdFin_E.mp h1
    obtain ⟨es₂, hes₂, hprod⟩ := mem_shannonProdFin_E.mp h2
    have hnot : ∀ i ∉ leftRowsAt G t, w₁ i = w₂ i ∧ es₁ i = es₂ i := fun i hi ↦
      atomicEdge_unique_right (fun h ↦ hi (mem_leftRowsAt.mpr h)) (hes₁ i) (hes₂ i)
    have hS : (∏ i ∈ leftRowsAt G t, es₁ i) = ∏ i ∈ leftRowsAt G t, es₂ i :=
      prod_filter_eq_of_compl (leftRowsAt G t) es₁ es₂ hprod.symm fun i hi ↦ (hnot i hi).2
    have hes_eq := eq_on_leftRowsAt_of_hasLProperty hTOF.1 t
      (fun i ↦ atomicEdge_label_mem (hes₁ i)) (fun i ↦ atomicEdge_label_mem (hes₂ i)) hS
    exact funext fun i ↦ if hi : i ∈ leftRowsAt G t then
      (atomicTrellis_isBiproper (G i)).1 t (u i) (w₁ i) (w₂ i) (es₁ i)
        (hes₁ i) ((hes_eq i hi) ▸ hes₂ i)
    else (hnot i hi).1
  · obtain ⟨es₁, hes₁, rfl⟩ := mem_shannonProdFin_E.mp h1
    obtain ⟨es₂, hes₂, hprod⟩ := mem_shannonProdFin_E.mp h2
    have hnot : ∀ i ∉ rightRowsAt G t, u₁ i = u₂ i ∧ es₁ i = es₂ i := fun i hi ↦
      atomicEdge_unique_left (fun h ↦ hi (mem_rightRowsAt.mpr h)) (hes₁ i) (hes₂ i)
    have hS : (∏ i ∈ rightRowsAt G t, es₁ i) = ∏ i ∈ rightRowsAt G t, es₂ i :=
      prod_filter_eq_of_compl (rightRowsAt G t) es₁ es₂ hprod.symm fun i hi ↦ (hnot i hi).2
    have hes_eq := eq_on_rightRowsAt_of_hasRProperty hTOF.2 t
      (fun i ↦ atomicEdge_label_mem (hes₁ i)) (fun i ↦ atomicEdge_label_mem (hes₂ i)) hS
    exact funext fun i ↦ if hi : i ∈ rightRowsAt G t then
      (atomicTrellis_isBiproper (G i)).2 t (u₁ i) (u₂ i) (w i) (es₁ i)
        (hes₁ i) ((hes_eq i hi) ▸ hes₂ i)
    else (hnot i hi).1

/-- Main TOF minimality theorem (lines 600–612): for any generator matrix `G` in TOF,
`generatorTrellis G` is reduced, biproper, and minimal for `Subgroup.closure (Set.range G)`
across all vertex universes `u'`. -/
theorem generatorTrellis_isMinimal_of_isTOF {r n : ℕ} {G : Fin r → Fin n → Pauli1}
    (hTOF : IsTOF G) :
    (generatorTrellis G).IsMinimal (Subgroup.closure (Set.range G) : Set (Fin n → Pauli1)) ∧
      ∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)),
        T'.PresentsCode (Subgroup.closure (Set.range G) : Set (Fin n → Pauli1)) →
          (generatorTrellis G).numVertices ≤ T'.numVertices := by
  have hP := generatorTrellis_presentsCode G
  have hR := generatorTrellis_isReduced G
  have hB := generatorTrellis_isBiproper_of_isTOF hTOF
  exact ⟨(th2Ksch_equiv_and_unique.{0, 0} ⟨1, (Subgroup.closure _).one_mem⟩).2
      (generatorTrellis G) hP hR hB |>.1,
    fun T' hP' ↦ ((min_of_isReduced_isBiproper hP hR hB).2 T' hP').2.1⟩

/-- Example 3 (`[[4, 2, 2]]` TOF generator matrix for the normalizer `N`). -/
def fourQubitTOFMatrix : Fin 6 → Fin 4 → Pauli1 :=
  ![![.X, .X, .I, .I],
    ![.Z, .Z, .I, .I],
    ![.I, .X, .X, .I],
    ![.I, .Z, .Z, .I],
    ![.I, .I, .X, .X],
    ![.I, .I, .Z, .Z]]

lemma fourQubitTOFMatrix_isTOF : IsTOF fourQubitTOFMatrix := by decide

private lemma effOfPauli_equiv_four {x z : Fin 4 → Bool} :
    effOfPauli (QuantumInformation.equivPauliQubitGroup 4 (0, x, z)) =
      fun i ↦ Pauli1.ofBool (x i) (z i) := by
  have h : QuantumInformation.equivPauliQubitGroup 4 (0, x, z) =
      ⟨QuantumInformation.pauliNUnitary 0 x z,
        QuantumInformation.pauliNUnitary_mem_pauliQubitGroup 0 x z⟩ :=
    Subtype.ext (QuantumInformation.equivPauliQubitGroup_apply (0, x, z))
  rw [h]; exact effOfPauli_pauliNUnitary 0 x z

private lemma fourQubit_effGen0 : fourQubitCode.effGen 0 = fun _ ↦ Pauli1.X := by
  change effOfPauli fourQubitGenX = _
  change effOfPauli (QuantumInformation.equivPauliQubitGroup 4
    (0, fun _ ↦ true, fun _ ↦ false)) = _
  rw [effOfPauli_equiv_four]; rfl

private lemma fourQubit_effGen1 : fourQubitCode.effGen 1 = fun _ ↦ Pauli1.Z := by
  change effOfPauli fourQubitGenZ = _
  change effOfPauli (QuantumInformation.equivPauliQubitGroup 4
    (0, fun _ ↦ false, fun _ ↦ true)) = _
  rw [effOfPauli_equiv_four]; rfl

lemma fourQubitTOFMatrix_closure :
    Subgroup.closure (Set.range fourQubitTOFMatrix) = fourQubitCode.N_group := by
  have hle : Subgroup.closure (Set.range fourQubitTOFMatrix) ≤ fourQubitCode.N_group := by
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, ← fourQubitCode.syndrome_eq_zero_iff_mem_N_group]
    ext j
    fin_cases j <;> rw [StabilizerCode.syndrome_def] <;> dsimp only
    · change pauliInner (fourQubitCode.effGen 0) (fourQubitTOFMatrix i) = 0
      rw [fourQubit_effGen0]; fin_cases i <;> decide
    · change pauliInner (fourQubitCode.effGen 1) (fourQubitTOFMatrix i) = 0
      rw [fourQubit_effGen1]; fin_cases i <;> decide
  refine le_antisymm hle fun c hc ↦ ?_
  let p : Fin 4 → Pauli1 :=
    (if c 0 = .X ∨ c 0 = .Y then fourQubitTOFMatrix 0 else 1) *
    (if c 0 = .Z ∨ c 0 = .Y then fourQubitTOFMatrix 1 else 1) *
    (if c 3 = .X ∨ c 3 = .Y then fourQubitTOFMatrix 4 else 1) *
    (if c 3 = .Z ∨ c 3 = .Y then fourQubitTOFMatrix 5 else 1)
  have hite : ∀ (P : Prop) [Decidable P] (i : Fin 6),
      (if P then fourQubitTOFMatrix i else 1) ∈ Subgroup.closure (Set.range fourQubitTOFMatrix) :=
    fun P _ i ↦ by
      split_ifs
      · exact Subgroup.subset_closure ⟨i, rfl⟩
      · exact Subgroup.one_mem _
  have hp_sub : p ∈ Subgroup.closure (Set.range fourQubitTOFMatrix) :=
    Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hite _ 0) (hite _ 1))
      (hite _ 4)) (hite _ 5)
  let m := c * p
  have hmN : m ∈ fourQubitCode.N_group := fourQubitCode.N_group.mul_mem hc (hle hp_sub)
  rw [← fourQubitCode.syndrome_eq_zero_iff_mem_N_group] at hmN
  have hmx : pauliInner (fun _ ↦ Pauli1.X) m = 0 := by
    simpa [StabilizerCode.syndrome_def, fourQubit_effGen0] using congrFun hmN 0
  have hmz : pauliInner (fun _ ↦ Pauli1.Z) m = 0 := by
    simpa [StabilizerCode.syndrome_def, fourQubit_effGen1] using congrFun hmN 1
  have hm0 : m 0 = .I := by
    change c 0 * p 0 = .I
    dsimp only [p]; simp only [Pi.mul_apply]
    rw [show (if c 3 = .X ∨ c 3 = .Y then fourQubitTOFMatrix 4 else 1) 0 = 1 from by
        split_ifs <;> rfl,
      show (if c 3 = .Z ∨ c 3 = .Y then fourQubitTOFMatrix 5 else 1) 0 = 1 from by
        split_ifs <;> rfl,
      mul_one, mul_one]
    cases c 0 <;> decide
  have hm3 : m 3 = .I := by
    change c 3 * p 3 = .I
    dsimp only [p]; simp only [Pi.mul_apply]
    rw [show (if c 0 = .X ∨ c 0 = .Y then fourQubitTOFMatrix 0 else 1) 3 = 1 from by
        split_ifs <;> rfl,
      show (if c 0 = .Z ∨ c 0 = .Y then fourQubitTOFMatrix 1 else 1) 3 = 1 from by
        split_ifs <;> rfl,
      one_mul]
    cases c 3 <;> decide
  have hm_vec : m = ![.I, m 1, m 2, .I] := by
    ext i; fin_cases i <;> first | exact hm0 | rfl | exact hm3
  rw [hm_vec] at hmx hmz
  have hm_sub : m ∈ Subgroup.closure (Set.range fourQubitTOFMatrix) := by
    have h2 : fourQubitTOFMatrix 2 ∈ Subgroup.closure (Set.range fourQubitTOFMatrix) :=
      Subgroup.subset_closure ⟨2, rfl⟩
    have h3 : fourQubitTOFMatrix 3 ∈ Subgroup.closure (Set.range fourQubitTOFMatrix) :=
      Subgroup.subset_closure ⟨3, rfl⟩
    have hm12 : (m 1 = .I ∧ m 2 = .I) ∨ (m 1 = .X ∧ m 2 = .X) ∨
        (m 1 = .Z ∧ m 2 = .Z) ∨ (m 1 = .Y ∧ m 2 = .Y) := by
      cases h1 : m 1 <;> cases h2c : m 2 <;> rw [h1, h2c] at hmx hmz <;>
        first | exact absurd hmx (by decide) | exact absurd hmz (by decide) | simp
    rcases hm12 with ⟨h1, h2c⟩ | ⟨h1, h2c⟩ | ⟨h1, h2c⟩ | ⟨h1, h2c⟩
    · rw [hm_vec, h1, h2c, show ![Pauli1.I, .I, .I, .I] = (1 : Fin 4 → Pauli1) from by
        ext i; fin_cases i <;> rfl]; exact Subgroup.one_mem _
    · rw [hm_vec, h1, h2c, show ![Pauli1.I, .X, .X, .I] = fourQubitTOFMatrix 2 from by
        ext i; fin_cases i <;> rfl]; exact h2
    · rw [hm_vec, h1, h2c, show ![Pauli1.I, .Z, .Z, .I] = fourQubitTOFMatrix 3 from by
        ext i; fin_cases i <;> rfl]; exact h3
    · rw [hm_vec, h1, h2c, show ![Pauli1.I, .Y, .Y, .I] =
          fourQubitTOFMatrix 2 * fourQubitTOFMatrix 3 from by ext i; fin_cases i <;> decide]
      exact Subgroup.mul_mem _ h2 h3
  have hcm : c = m * p := by simp [m, mul_assoc]
  rw [hcm]
  exact Subgroup.mul_mem _ hm_sub hp_sub

lemma card_generatorTrellis_E_of_isTOF {r n : ℕ} {G : Fin r → Fin n → Pauli1}
    (hTOF : IsTOF G) (t : Fin n) :
    ((generatorTrellis G).E t).card = ∏ i : Fin r, ((atomicTrellis (G i)).E t).card := by
  dsimp only [generatorTrellis, shannonProdFin]
  rw [Finset.card_image_of_injOn, Fintype.card_piFinset]
  intro es₁ hes₁ es₂ hes₂ heq
  rw [Finset.mem_coe, Fintype.mem_piFinset] at hes₁ hes₂
  have hu : ∀ i, (es₁ i).1 = (es₂ i).1 := fun i ↦ congrFun (Prod.mk.inj heq).1 i
  have hw : ∀ i, (es₁ i).2.1 = (es₂ i).2.1 := fun i ↦
    congrFun (Prod.mk.inj (Prod.mk.inj heq).2).1 i
  have hprod : (∏ i : Fin r, (es₁ i).2.2) = ∏ i : Fin r, (es₂ i).2.2 :=
    (Prod.mk.inj (Prod.mk.inj heq).2).2
  have hes₂' : ∀ i, ((es₁ i).1, (es₂ i).2.1, (es₂ i).2.2) ∈ (atomicTrellis (G i)).E t :=
    fun i ↦ by rw [hu i]; exact hes₂ i
  have hnot : ∀ i ∉ leftRowsAt G t, (es₁ i).2.2 = (es₂ i).2.2 := fun i hi ↦
    (atomicEdge_unique_right (fun h ↦ hi (mem_leftRowsAt.mpr h))
      (hes₁ i) (hes₂' i)).2
  have hS : (∏ i ∈ leftRowsAt G t, (es₁ i).2.2) = ∏ i ∈ leftRowsAt G t, (es₂ i).2.2 :=
    prod_filter_eq_of_compl (leftRowsAt G t) (fun i ↦ (es₁ i).2.2) (fun i ↦ (es₂ i).2.2)
      hprod fun i hi ↦ hnot i hi
  have hes_eq := eq_on_leftRowsAt_of_hasLProperty hTOF.1 t
    (fun i ↦ atomicEdge_label_mem (hes₁ i)) (fun i ↦ atomicEdge_label_mem (hes₂ i)) hS
  funext i
  have ha : (es₁ i).2.2 = (es₂ i).2.2 :=
    if hi : i ∈ leftRowsAt G t then hes_eq i hi else hnot i hi
  exact Prod.ext (hu i) (Prod.ext (hw i) ha)

lemma fourQubitTOFMatrix_layerCards (t : Fin 5) :
    Fintype.card ((generatorTrellis fourQubitTOFMatrix).V t) = ![1, 4, 4, 4, 1] t := by
  change Fintype.card (∀ i : Fin 6, (atomicTrellis (fourQubitTOFMatrix i)).V t) = _
  rw [Fintype.card_pi]
  simp_rw [card_atomicTrellis_V]
  fin_cases t <;> decide

lemma fourQubitTOFMatrix_numVertices :
    (generatorTrellis fourQubitTOFMatrix).numVertices = 14 := by
  change (∑ t : Fin 5, Fintype.card ((generatorTrellis fourQubitTOFMatrix).V t)) = 14
  simp_rw [fourQubitTOFMatrix_layerCards]
  decide

lemma fourQubitTOFMatrix_numEdges :
    (generatorTrellis fourQubitTOFMatrix).numEdges = 40 := by
  change (∑ t : Fin 4, ((generatorTrellis fourQubitTOFMatrix).E t).card) = 40
  simp_rw [card_generatorTrellis_E_of_isTOF fourQubitTOFMatrix_isTOF]
  decide

end AtomicAndTOF

/-! ## 4. Greedy TOF Conversion Algorithm (`algLR`, Lines 614–630) -/

section GreedyTOF

private lemma closure_update_eq {r n : ℕ} (G : Fin r → Fin n → Pauli1) (k : Fin r)
    (p : Fin n → Pauli1) (hp : p ∈ Subgroup.closure (Set.range G))
    (hk : G k ∈ Subgroup.closure (Set.range (Function.update G k p))) :
    Subgroup.closure (Set.range (Function.update G k p)) = Subgroup.closure (Set.range G) := by
  refine le_antisymm ?_ ?_ <;> rw [Subgroup.closure_le] <;> rintro _ ⟨s, rfl⟩
  · by_cases hs : s = k
    · subst hs; simpa using hp
    · rw [Function.update_of_ne hs]; exact Subgroup.subset_closure ⟨s, rfl⟩
  · by_cases hs : s = k
    · subst hs; exact hk
    · rw [← Function.update_of_ne hs p G]; exact Subgroup.subset_closure ⟨s, rfl⟩

private lemma closure_update_mul_pair {r n : ℕ} (G : Fin r → Fin n → Pauli1) {i j k : Fin r}
    (hne : i ≠ j) (hk : k = i ∨ k = j) :
    Subgroup.closure (Set.range (Function.update G k (G i * G j))) =
      Subgroup.closure (Set.range G) := by
  refine closure_update_eq G k (G i * G j)
    (Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) (Subgroup.subset_closure ⟨j, rfl⟩)) ?_
  have hmem : ∀ s, Function.update G k (G i * G j) s ∈
      Subgroup.closure (Set.range (Function.update G k (G i * G j))) :=
    fun s ↦ Subgroup.subset_closure ⟨s, rfl⟩
  rcases hk with rfl | rfl
  · have hm := Subgroup.mul_mem _ (hmem k) (hmem j)
    rw [Function.update_self, Function.update_of_ne hne.symm, mul_assoc, mul_self_effective,
      mul_one] at hm
    exact hm
  · have hm := Subgroup.mul_mem _ (hmem i) (hmem k)
    rw [Function.update_of_ne hne, Function.update_self, ← mul_assoc, mul_self_effective,
      one_mul] at hm
    exact hm

private lemma closure_update_mul_triple {r n : ℕ} (G : Fin r → Fin n → Pauli1) {i j m k : Fin r}
    (hij : i ≠ j) (him : i ≠ m) (hjm : j ≠ m) (hk : k = i ∨ k = j ∨ k = m) :
    Subgroup.closure (Set.range (Function.update G k (G i * G j * G m))) =
      Subgroup.closure (Set.range G) := by
  refine closure_update_eq G k (G i * G j * G m) (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.subset_closure ⟨i, rfl⟩) (Subgroup.subset_closure ⟨j, rfl⟩))
    (Subgroup.subset_closure ⟨m, rfl⟩)) ?_
  have hmem : ∀ s, Function.update G k (G i * G j * G m) s ∈
      Subgroup.closure (Set.range (Function.update G k (G i * G j * G m))) :=
    fun s ↦ Subgroup.subset_closure ⟨s, rfl⟩
  rcases hk with rfl | rfl | rfl
  · have hm := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmem k) (hmem j)) (hmem m)
    rw [Function.update_self, Function.update_of_ne hij.symm, Function.update_of_ne him.symm] at hm
    rwa [show (G k * G j * G m) * G j * G m = G k from by
      ext t; simp only [Pi.mul_apply]; cases G k t <;> cases G j t <;> cases G m t <;> rfl] at hm
  · have hm := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmem i) (hmem k)) (hmem m)
    rw [Function.update_of_ne hij, Function.update_self, Function.update_of_ne hjm.symm] at hm
    rwa [show G i * (G i * G k * G m) * G m = G k from by
      ext t; simp only [Pi.mul_apply]; cases G i t <;> cases G k t <;> cases G m t <;> rfl] at hm
  · have hm := Subgroup.mul_mem _ (Subgroup.mul_mem _ (hmem i) (hmem j)) (hmem k)
    rw [Function.update_of_ne him, Function.update_of_ne hjm, Function.update_self] at hm
    rwa [show G i * G j * (G i * G j * G k) = G k from by
      ext t; simp only [Pi.mul_apply]; cases G i t <;> cases G j t <;> cases G k t <;> rfl] at hm

private lemma matrixSpanLength_update_lt {r n : ℕ} (G : Fin r → Fin n → Pauli1) (k : Fin r)
    (g' : Fin n → Pauli1) (hlt : spanLength g' < spanLength (G k)) :
    matrixSpanLength (Function.update G k g') < matrixSpanLength G := by
  change (∑ i : Fin r, spanLength (Function.update G k g' i)) < ∑ i : Fin r, spanLength (G i)
  refine Finset.sum_lt_sum (fun i _ ↦ ?_) ⟨k, Finset.mem_univ k, ?_⟩
  · by_cases hi : i = k
    · subst hi; rw [Function.update_self]; exact hlt.le
    · rw [Function.update_of_ne hi]
  · rw [Function.update_self]; exact hlt

private lemma exists_triple_of_two_lt_card {α : Type*} {s : Finset α}
    (hs : 2 < s.card) : ∃ a b c, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a ∈ s ∧ b ∈ s ∧ c ∈ s := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  have hpos : 0 < ((s.erase a).erase b).card := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, hb⟩),
      Finset.card_erase_of_mem ha]
    omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp hpos
  have hc1 := Finset.mem_erase.mp hc
  have hc2 := Finset.mem_erase.mp hc1.2
  exact ⟨a, b, c, hab, hc2.1.symm, hc1.1.symm, ha, hb, hc2.2⟩

/-- Condition (a) on left indices: two distinct rows share left index `t` and agree at `t`. -/
def LeftPairConflict {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Prop :=
  ∃ (t : Fin n) (i j : Fin r), i ≠ j ∧ i ∈ leftRowsAt G t ∧ j ∈ leftRowsAt G t ∧ G i t = G j t

/-- Condition (b) on left indices: three distinct rows share left index `t`. -/
def LeftTripleConflict {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Prop :=
  ∃ (t : Fin n) (i j m : Fin r), i ≠ j ∧ i ≠ m ∧ j ≠ m ∧
    i ∈ leftRowsAt G t ∧ j ∈ leftRowsAt G t ∧ m ∈ leftRowsAt G t

/-- Condition (a) on right indices: two distinct rows share right index `t` and agree at `t`. -/
def RightPairConflict {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Prop :=
  ∃ (t : Fin n) (i j : Fin r), i ≠ j ∧ i ∈ rightRowsAt G t ∧ j ∈ rightRowsAt G t ∧ G i t = G j t

/-- Condition (b) on right indices: three distinct rows share right index `t`. -/
def RightTripleConflict {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Prop :=
  ∃ (t : Fin n) (i j m : Fin r), i ≠ j ∧ i ≠ m ∧ j ≠ m ∧
    i ∈ rightRowsAt G t ∧ j ∈ rightRowsAt G t ∧ m ∈ rightRowsAt G t

private lemma not_isTOF_cases {r n : ℕ} {G : Fin r → Fin n → Pauli1} (h : ¬ IsTOF G) :
    LeftPairConflict G ∨ LeftTripleConflict G ∨ RightPairConflict G ∨ RightTripleConflict G := by
  by_contra hnone
  push Not at hnone
  rcases hnone with ⟨hLP, hLT, hRP, hRT⟩
  apply h
  refine ⟨fun t ↦ ⟨?_, fun i hi j hj hij heq ↦ hLP ⟨t, i, j, hij, hi, hj, heq⟩⟩,
      fun t ↦ ⟨?_, fun i hi j hj hij heq ↦ hRP ⟨t, i, j, hij, hi, hj, heq⟩⟩⟩
  · by_contra hgt
    obtain ⟨i, j, m, hij, him, hjm, hi, hj, hm⟩ :=
      exists_triple_of_two_lt_card (Nat.lt_of_not_le hgt)
    exact hLT ⟨t, i, j, m, hij, him, hjm, hi, hj, hm⟩
  · by_contra hgt
    obtain ⟨i, j, m, hij, him, hjm, hi, hj, hm⟩ :=
      exists_triple_of_two_lt_card (Nat.lt_of_not_le hgt)
    exact hRT ⟨t, i, j, m, hij, him, hjm, hi, hj, hm⟩

/-- Row among `i, j` of `G` with the larger span length. -/
def maxPairRow {r n : ℕ} (G : Fin r → Fin n → Pauli1) (i j : Fin r) : Fin r :=
  if spanLength (G i) ≤ spanLength (G j) then j else i

/-- Row among `i, j, m` of `G` with the largest span length. -/
def maxTripleRow {r n : ℕ} (G : Fin r → Fin n → Pauli1) (i j m : Fin r) : Fin r :=
  maxPairRow G (maxPairRow G i j) m

private lemma maxPairRow_mem {r n : ℕ} (G : Fin r → Fin n → Pauli1) (i j : Fin r) :
    maxPairRow G i j = i ∨ maxPairRow G i j = j := by
  dsimp [maxPairRow]; split_ifs <;> simp

private lemma spanLength_maxPairRow {r n : ℕ} (G : Fin r → Fin n → Pauli1) (i j : Fin r) :
    spanLength (G (maxPairRow G i j)) = max (spanLength (G i)) (spanLength (G j)) := by
  dsimp [maxPairRow]; split_ifs with h <;> omega

private lemma maxTripleRow_mem {r n : ℕ} (G : Fin r → Fin n → Pauli1) (i j m : Fin r) :
    maxTripleRow G i j m = i ∨ maxTripleRow G i j m = j ∨ maxTripleRow G i j m = m := by
  rcases maxPairRow_mem G (maxPairRow G i j) m with h | h
  · rcases maxPairRow_mem G i j with h2 | h2
    · left; exact h.trans h2
    · right; left; exact h.trans h2
  · right; right; exact h

private lemma spanLength_maxTripleRow {r n : ℕ} (G : Fin r → Fin n → Pauli1) (i j m : Fin r) :
    spanLength (G (maxTripleRow G i j m)) =
      max (spanLength (G i)) (max (spanLength (G j)) (spanLength (G m))) := by
  dsimp [maxTripleRow]
  rw [spanLength_maxPairRow, spanLength_maxPairRow, max_assoc]

/-- One greedy replacement step (Conditions/Actions (a) and (b) for left or right indices)
of Algorithm 2 (`algLR`, lines 614–630). -/
noncomputable def algLRStep {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Fin r → Fin n → Pauli1 := by
  classical
  exact
    if hLP : LeftPairConflict G then
      let i := hLP.choose_spec.choose
      let j := hLP.choose_spec.choose_spec.choose
      Function.update G (maxPairRow G i j) (G i * G j)
    else if hLT : LeftTripleConflict G then
      let i := hLT.choose_spec.choose
      let j := hLT.choose_spec.choose_spec.choose
      let m := hLT.choose_spec.choose_spec.choose_spec.choose
      Function.update G (maxTripleRow G i j m) (G i * G j * G m)
    else if hRP : RightPairConflict G then
      let i := hRP.choose_spec.choose
      let j := hRP.choose_spec.choose_spec.choose
      Function.update G (maxPairRow G i j) (G i * G j)
    else if hRT : RightTripleConflict G then
      let i := hRT.choose_spec.choose
      let j := hRT.choose_spec.choose_spec.choose
      let m := hRT.choose_spec.choose_spec.choose_spec.choose
      Function.update G (maxTripleRow G i j m) (G i * G j * G m)
    else G

lemma algLRStep_closure {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    Subgroup.closure (Set.range (algLRStep G)) = Subgroup.closure (Set.range G) := by
  classical
  dsimp only [algLRStep]
  split_ifs with hLP hLT hRP hRT
  · have h := hLP.choose_spec.choose_spec.choose_spec
    exact closure_update_mul_pair G h.1 (maxPairRow_mem G _ _)
  · have h := hLT.choose_spec.choose_spec.choose_spec.choose_spec
    exact closure_update_mul_triple G h.1 h.2.1 h.2.2.1 (maxTripleRow_mem G _ _ _)
  · have h := hRP.choose_spec.choose_spec.choose_spec
    exact closure_update_mul_pair G h.1 (maxPairRow_mem G _ _)
  · have h := hRT.choose_spec.choose_spec.choose_spec.choose_spec
    exact closure_update_mul_triple G h.1 h.2.1 h.2.2.1 (maxTripleRow_mem G _ _ _)
  · rfl

lemma algLRStep_spanLength_lt {r n : ℕ} (G : Fin r → Fin n → Pauli1) (hnot : ¬ IsTOF G) :
    matrixSpanLength (algLRStep G) < matrixSpanLength G := by
  classical
  dsimp only [algLRStep]
  split_ifs with hLP hLT hRP hRT
  · let t := hLP.choose; let i := hLP.choose_spec.choose
    let j := hLP.choose_spec.choose_spec.choose
    obtain ⟨_, hiL, hjL, heq⟩ := hLP.choose_spec.choose_spec.choose_spec
    have hi := mem_leftRowsAt.mp hiL; have hj := mem_leftRowsAt.mp hjL
    have ht_eq : (⟨leftIndex (G i), leftIndex_lt_n_of_ne_one hi.1⟩ : Fin n) = t :=
      Fin.ext hi.2
    refine matrixSpanLength_update_lt G _ _ ?_
    rw [spanLength_maxPairRow]
    exact spanLength_mul_lt_of_left_eq hi.1 hj.1 (hi.2.trans hj.2.symm) (by rwa [ht_eq])
  · let t := hLT.choose; let i := hLT.choose_spec.choose
    let j := hLT.choose_spec.choose_spec.choose
    let m := hLT.choose_spec.choose_spec.choose_spec.choose
    obtain ⟨hij, him, hjm, hiL, hjL, hmL⟩ := hLT.choose_spec.choose_spec.choose_spec.choose_spec
    have hi := mem_leftRowsAt.mp hiL; have hj := mem_leftRowsAt.mp hjL
    have hm := mem_leftRowsAt.mp hmL
    have ht_eq : (⟨leftIndex (G i), leftIndex_lt_n_of_ne_one hi.1⟩ : Fin n) = t :=
      Fin.ext hi.2
    refine matrixSpanLength_update_lt G _ _ ?_
    rw [spanLength_maxTripleRow]
    exact spanLength_mul3_lt_of_left_eq hi.1 hj.1 hm.1 (hi.2.trans hj.2.symm)
      (hi.2.trans hm.2.symm) (fun h ↦ hLP ⟨t, i, j, hij, hiL, hjL, by rwa [← ht_eq]⟩)
      (fun h ↦ hLP ⟨t, i, m, him, hiL, hmL, by rwa [← ht_eq]⟩)
      (fun h ↦ hLP ⟨t, j, m, hjm, hjL, hmL, by rwa [← ht_eq]⟩)
  · let t := hRP.choose; let i := hRP.choose_spec.choose
    let j := hRP.choose_spec.choose_spec.choose
    obtain ⟨_, hiR, hjR, heq⟩ := hRP.choose_spec.choose_spec.choose_spec
    have hi := mem_rightRowsAt.mp hiR; have hj := mem_rightRowsAt.mp hjR
    have ht_eq : (⟨rightIndex (G i), rightIndex_lt_n_of_ne_one hi.1⟩ : Fin n) = t :=
      Fin.ext hi.2
    refine matrixSpanLength_update_lt G _ _ ?_
    rw [spanLength_maxPairRow]
    exact spanLength_mul_lt_of_right_eq hi.1 hj.1 (hi.2.trans hj.2.symm) (by rwa [ht_eq])
  · let t := hRT.choose; let i := hRT.choose_spec.choose
    let j := hRT.choose_spec.choose_spec.choose
    let m := hRT.choose_spec.choose_spec.choose_spec.choose
    obtain ⟨hij, him, hjm, hiR, hjR, hmR⟩ := hRT.choose_spec.choose_spec.choose_spec.choose_spec
    have hi := mem_rightRowsAt.mp hiR; have hj := mem_rightRowsAt.mp hjR
    have hm := mem_rightRowsAt.mp hmR
    have ht_eq : (⟨rightIndex (G i), rightIndex_lt_n_of_ne_one hi.1⟩ : Fin n) = t :=
      Fin.ext hi.2
    refine matrixSpanLength_update_lt G _ _ ?_
    rw [spanLength_maxTripleRow]
    exact spanLength_mul3_lt_of_right_eq hi.1 hj.1 hm.1 (hi.2.trans hj.2.symm)
      (hi.2.trans hm.2.symm) (fun h ↦ hRP ⟨t, i, j, hij, hiR, hjR, by rwa [← ht_eq]⟩)
      (fun h ↦ hRP ⟨t, i, m, him, hiR, hmR, by rwa [← ht_eq]⟩)
      (fun h ↦ hRP ⟨t, j, m, hjm, hjR, hmR, by rwa [← ht_eq]⟩)
  · exfalso; exact absurd (not_isTOF_cases hnot) (by tauto)

/-- Greedy TOF conversion algorithm (Algorithm 2, lines 614–630): repeatedly applies
`algLRStep` until `IsTOF G` holds, terminating by strict decrease of `matrixSpanLength`. -/
noncomputable def algLR {r n : ℕ} (G : Fin r → Fin n → Pauli1) : Fin r → Fin n → Pauli1 := by
  classical
  exact if h : IsTOF G then G else algLR (algLRStep G)
termination_by matrixSpanLength G
decreasing_by exact algLRStep_spanLength_lt G h

private lemma algLR_spec {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    IsTOF (algLR G) ∧ Subgroup.closure (Set.range (algLR G)) = Subgroup.closure (Set.range G) := by
  classical
  rw [algLR]
  split_ifs with h
  · exact ⟨h, rfl⟩
  · have ih := algLR_spec (algLRStep G)
    exact ⟨ih.1, ih.2.trans (algLRStep_closure G)⟩
termination_by matrixSpanLength G
decreasing_by exact algLRStep_spanLength_lt G h

theorem algLR_isTOF {r n : ℕ} (G : Fin r → Fin n → Pauli1) : IsTOF (algLR G) :=
  (algLR_spec G).1

theorem algLR_closure {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    Subgroup.closure (Set.range (algLR G)) = Subgroup.closure (Set.range G) :=
  (algLR_spec G).2

theorem algLR_generatorTrellis_isMinimal {r n : ℕ} (G : Fin r → Fin n → Pauli1) :
    (generatorTrellis (algLR G)).IsMinimal
        (Subgroup.closure (Set.range G) : Set (Fin n → Pauli1)) ∧
      ∀ (T' : Trellis.{u', 0} n (fun _ ↦ Pauli1)),
        T'.PresentsCode (Subgroup.closure (Set.range G) : Set (Fin n → Pauli1)) →
          (generatorTrellis (algLR G)).numVertices ≤ T'.numVertices := by
  rw [← algLR_closure G]
  exact generatorTrellis_isMinimal_of_isTOF (algLR_isTOF G)

end GreedyTOF

end Papers.arxiv_2410_07897
end
